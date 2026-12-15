import Compact.FS.LadVTailXi

/-! 調整つきの素の近似（`AdjCaseGen`）：`t = Ψ^0_π(X)`、`X = pre ⊕ R`（`R` は ω 型）、
`t[n] = Ψ^0_π(pre ⊕ (c ⊕ R[n+j]))`（調整 `c ≠ 0` は目標の引数の下限 `r = pre ⊕ T` の `T` の接頭辞）。

降下列 `A ∈ D(W)` は一般に成り立たない（`W` の降下列が `A` を飛び越える）ので、次の二つで示す。

* 単調性 `adj_mono`：`A ≤ V < X` で `Ψ^0_π(V)` が標準形なら `Ψ^0_π(A) ≤ Ψ^0_π(V)`。`V = pre ⊕ u`（`u < R`）の
  `u` は `R[m]` を降下列に持つ（`R` の梯子）ので、`R[m]` は `C(V, Ψ^0_π(V))` に入る。`c` は目標の成分。
  したがって `A ∈ C(V, Ψ^0_π(V))`（閉包による比較）。
* 鍵 `adj_key`：区間の極限の `W` の素の近似の 0 番目の引数 `V` は `A` 以上。`W[0] ≥ A` なら明らか。
  `W[0] < A` なら、`W = pre ⊕ Q ⊕ L` で `c` の吸収されない部分が `Q ++ E`（`E ≠ []`、`L > E` の先頭）の形
  （それ以外は `R` の梯子に反する）。`W` の調整 `c_W` と `x₀ = L[0]`（均質）の有効性 `r < pre ⊕ Q ⊕ (c_W ⊕ x₀)` と
  リストの比較 `b1_core` から `A ≤ V`。`R[m]` は主要項（`R` の列が倍数なら `L` が入る余地がない）。 -/

namespace RTKA.Fund

open Tm W

/-! ### 列の比較 -/

theorem cmpP_le_trans {a b c : Tm} (ha : WNF a ∧ isPrincipal a = true) (hb : WNF b ∧ isPrincipal b = true)
    (hc : WNF c ∧ isPrincipal c = true) (h1 : cmpP a b ≠ .gt) (h2 : cmpP b c ≠ .gt) : cmpP a c ≠ .gt := by
  rw [← cmp_principal ha.2 hb.2] at h1
  rw [← cmp_principal hb.2 hc.2] at h2
  rw [← cmp_principal ha.2 hc.2]
  exact ne_gt_of_le (le_transY ha.1 hb.1 hc.1 (le_of_ne_gtY ha.1 hb.1 h1) (le_of_ne_gtY hb.1 hc.1 h2))

theorem cmpList_single_le {x d : Tm} (rest : List Tm) (h : cmpP x d ≠ .gt) :
    cmpList [x] (d :: rest) ≠ .gt := by
  cases e : cmpP x d with
  | lt => rw [cmpList_head_lt _ _ e]; decide
  | eq =>
    rw [cmpList_cons_cons_eq _ _ e]
    cases rest with
    | nil => rw [cmpList_nil_nil]; decide
    | cons _ _ => rw [cmpList_nil_cons]; decide
  | gt => exact absurd e h

/-- 同じ接頭辞 `Q` の二つの列に挟まれた列は `Q` で始まる -/
theorem cmpList_sandwich : ∀ (Q : List Tm) {Y Z₁ Z₂ : List Tm},
    (∀ s, s ∈ Q ++ Y → WNF s ∧ isPrincipal s = true) →
    cmpList (Q ++ Z₁) Y = .lt → cmpList Y (Q ++ Z₂) = .lt →
    ∃ Z, Y = Q ++ Z ∧ cmpList Z₁ Z = .lt ∧ cmpList Z Z₂ = .lt
  | [], Y, _, _, _, h1, h2 => ⟨Y, rfl, h1, h2⟩
  | q :: Q, Y, Z₁, Z₂, hP, h1, h2 => by
    cases Y with
    | nil => rw [List.cons_append, cmpList_cons_nil] at h1; cases h1
    | cons y Y =>
      have hq := hP q List.mem_cons_self
      have hy := hP y (List.mem_append_right _ List.mem_cons_self)
      rw [List.cons_append] at h1 h2
      cases e : cmpP q y with
      | lt =>
        have e' : cmpP y q = .gt := by rw [cmpP_swapP hq hy, e]; rfl
        rw [cmpList_cons_cons_ne _ _ (by rw [e']; decide), e'] at h2
        cases h2
      | gt =>
        rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at h1
        cases h1
      | eq =>
        have hqy : q = y := eq_of_cmpP_eqY hq.1 hy.1 hq.2 hy.2 e
        subst hqy
        rw [cmpList_cons_cons_eq _ _ e] at h1
        rw [cmpList_cons_cons_eq _ _ (cmpP_self q)] at h2
        obtain ⟨Z, hZ, h3, h4⟩ := cmpList_sandwich Q (fun s hs => hP s (by
          rcases List.mem_append.mp hs with h | h
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))) h1 h2
        exact ⟨Z, by rw [hZ]; rfl, h3, h4⟩

/-- 調整の吸収の段の比較：`E ++ G < Ĉ ++ X0`（`X0` は `[p]` か `[p, p]`、`Ĉ` の各項は `X0` の先頭以上、
    `x` は `X0` の先頭以下で `E` の各項以下）なら `E ++ [x] ≤ Ĉ ++ X0` -/
theorem b1_core {G X0 : List Tm} {x : Tm} (hx : WNF x ∧ isPrincipal x = true)
    (hX0 : ∃ p, WNF p ∧ isPrincipal p = true ∧ (X0 = [p] ∨ X0 = [p, p]))
    (hxX : ∀ h, X0.head? = some h → cmpP x h ≠ .gt) :
    ∀ (E Ĉ : List Tm), E ≠ [] →
      (∀ s, s ∈ E → WNF s ∧ isPrincipal s = true ∧ cmpP x s ≠ .gt) →
      (∀ s, s ∈ Ĉ → WNF s ∧ isPrincipal s = true ∧ ∀ h, X0.head? = some h → cmpP h s ≠ .gt) →
      cmpList (E ++ G) (Ĉ ++ X0) = .lt → cmpList (E ++ [x]) (Ĉ ++ X0) ≠ .gt
  | [], _, hE, _, _, _ => absurd rfl hE
  | e :: E, Ĉ, _, hEs, hĈ, hlt => by
    obtain ⟨p, hpF, hpp, hX0e⟩ := hX0
    have he := hEs e List.mem_cons_self
    have hph : X0.head? = some p := by rcases hX0e with rfl | rfl <;> rfl
    cases Ĉ with
    | cons c Ĉ =>
      have hc := hĈ c List.mem_cons_self
      rw [List.cons_append, List.cons_append] at hlt
      rw [List.cons_append, List.cons_append]
      cases ec : cmpP e c with
      | lt => rw [cmpList_head_lt _ _ ec]; decide
      | gt => rw [cmpList_cons_cons_ne _ _ (by rw [ec]; decide), ec] at hlt; cases hlt
      | eq =>
        rw [cmpList_cons_cons_eq _ _ ec] at hlt
        rw [cmpList_cons_cons_eq _ _ ec]
        cases E with
        | nil =>
          rw [List.nil_append]
          cases Ĉ with
          | cons c' Ĉ' =>
            have hc' := hĈ c' (List.mem_cons_of_mem _ List.mem_cons_self)
            exact cmpList_single_le _ (cmpP_le_trans hx ⟨hpF, hpp⟩ ⟨hc'.1, hc'.2.1⟩ (hxX p hph) (hc'.2.2 p hph))
          | nil =>
            rw [List.nil_append]
            rcases hX0e with rfl | rfl
            · exact cmpList_single_le _ (hxX p rfl)
            · exact cmpList_single_le _ (hxX p rfl)
        | cons e' E' =>
          exact b1_core hx ⟨p, hpF, hpp, hX0e⟩ hxX (e' :: E') Ĉ (List.cons_ne_nil _ _)
            (fun s hs => hEs s (List.mem_cons_of_mem _ hs)) (fun s hs => hĈ s (List.mem_cons_of_mem _ hs)) hlt
    | nil =>
      rw [List.nil_append] at hlt ⊢
      rw [List.cons_append] at hlt ⊢
      rcases hX0e with rfl | rfl
      · cases ep : cmpP e p with
        | lt => rw [cmpList_head_lt _ _ ep]; decide
        | gt => rw [cmpList_cons_cons_ne _ _ (by rw [ep]; decide), ep] at hlt; cases hlt
        | eq =>
          rw [cmpList_cons_cons_eq _ _ ep] at hlt
          cases h : E ++ G with
          | nil => rw [h, cmpList_nil_nil] at hlt; cases hlt
          | cons _ _ => rw [h, cmpList_cons_nil] at hlt; cases hlt
      · cases ep : cmpP e p with
        | lt => rw [cmpList_head_lt _ _ ep]; decide
        | gt => rw [cmpList_cons_cons_ne _ _ (by rw [ep]; decide), ep] at hlt; cases hlt
        | eq =>
          rw [cmpList_cons_cons_eq _ _ ep] at hlt
          rw [cmpList_cons_cons_eq _ _ ep]
          have hep : e = p := eq_of_cmpP_eqY he.1 hpF he.2.1 hpp ep
          cases E with
          | nil =>
            rw [List.nil_append]
            exact cmpList_single_le _ (hep ▸ he.2.2)
          | cons e' E' =>
            rw [List.cons_append] at hlt ⊢
            cases ep' : cmpP e' p with
            | lt => rw [cmpList_head_lt _ _ ep']; decide
            | gt => rw [cmpList_cons_cons_ne _ _ (by rw [ep']; decide), ep'] at hlt; cases hlt
            | eq =>
              rw [cmpList_cons_cons_eq _ _ ep'] at hlt
              cases h : E' ++ G with
              | nil => rw [h, cmpList_nil_nil] at hlt; cases hlt
              | cons _ _ => rw [h, cmpList_cons_nil] at hlt; cases hlt

/-! ### ω 型の主要項の列の項 -/

/-- 列の記述の形（`isC2`）から：項は全て主要項か `0`、または列は倍数 -/
theorem isC2_nat_cases (s : SeqD) (hs : s.isC2 = true) :
    (∀ n, isPrincipal (s.nat n) = true ∨ s.nat n = .zero) ∨ ∃ B, s = .mul B 2 := by
  cases s with
  | none => exact Or.inl fun n => Or.inr rfl
  | tower G => exact Or.inl fun n => Or.inl rfl
  | app τ g pre R r P c =>
    refine Or.inl fun n => ?_
    unfold SeqD.nat
    split
    · split
      · exact Or.inr rfl
      · split <;> exact Or.inl (gen_ap_principal _ _)
    · exact Or.inl (gen_ap_principal _ _)
  | mul B k =>
    have hk : k = 2 := by simpa [SeqD.isC2] using hs
    subst hk
    exact Or.inr ⟨B, rfl⟩
  | shift s =>
    cases s with
    | app τ g pre R r P c =>
      refine Or.inl fun n => ?_
      show isPrincipal (SeqD.nat (.app τ g pre R r P c) (n + 1)) = true ∨
        SeqD.nat (.app τ g pre R r P c) (n + 1) = .zero
      unfold SeqD.nat
      split
      · split
        · exact Or.inr rfl
        · split <;> exact Or.inl (gen_ap_principal _ _)
      · exact Or.inl (gen_ap_principal _ _)
    | _ => simp [SeqD.isC2] at hs
  | _ => simp [SeqD.isC2] at hs

/-- ω 型の主要項の列の項は全て主要項か `0`、または列は倍数 -/
theorem nat_prin_or_mul {R : Tm} (hp : isPrincipal R = true) (hd : dom R = .omega) :
    (∀ n, isPrincipal ((info R).seq.nat n) = true ∨ (info R).seq.nat n = .zero) ∨
      ∃ B, (info R).seq = .mul B 2 := by
  have hdom : (info R).seq.dom = .omega := hd
  cases R with
  | zero => cases hp
  | one => simp [info, SeqD.dom] at hdom
  | plus a b => cases hp
  | K m => simp [info, SeqD.dom] at hdom
  | Om c =>
    by_cases hc : isSucc c = true
    · have e : (info (.Om c)).seq = .reg (.Om c) (base (.Om c)) := by simp [info, hc]
      rw [e] at hdom
      simp [SeqD.dom] at hdom
    · have e : (info (.Om c)).seq = .om (info c).seq := by simp [info, hc]
      rw [e]
      exact Or.inl fun n => Or.inl rfl
  | Xi m q => simp [info, SeqD.dom] at hdom
  | Psi ζ π X =>
    by_cases hζ : ζ = .zero
    · subst hζ
      rw [info_seq_psi0]
      exact isC2_nat_cases _ (cseq_isC2 π (info π).fam X (info X).sums)
    · have e : (info (.Psi ζ π X)).seq = .reg (.Psi ζ π X) (base (.Psi ζ π X)) := by simp [info, hζ]
      rw [e] at hdom
      simp [SeqD.dom] at hdom

/-- 倍数の列の主要項 `R`（`R[n] = B·(n+2)`）の下には `B` より大きい主要項はない -/
theorem mul_excl {R B L : Tm} (hR : WNF R) (hd : dom R = .omega) (he : (info R).seq = .mul B 2)
    (hL : WNF L) (hLp : isPrincipal L = true) (hBL : Lt B L) (hLR : Lt L R) : False := by
  have hC := seqC_all R hR
  unfold SeqC at hC
  rw [show (info R).seq.dom = dom R from rfl, hd] at hC
  obtain ⟨i, hi⟩ := hC L hL hLR
  have hF : WNF ((info R).seq.nat i) := ((seqI_dom_nat hR hd).1.good i).1
  rw [he] at hi hF
  have e : (SeqD.mul B 2).nat i = mulNat B (i + 2) := rfl
  rw [e] at hi hF
  have hBp := principal_of_mulNat hF
  exact Lt.asymmY hL hF hi (mulNat_lt_prin hBp hLp hBL (i + 2))

/-! ### 閉包の所属と単調性 -/

/-- 調整つきの近似 `A = pre ⊕ (c ⊕ R[m])` の閉包の所属：`A ≤ U < X` の `U` が `C(g, d)` に入り、目標も入るなら
    `A` も入る（`U = pre ⊕ u` の `u` は `R[m]` を降下列に持つ） -/
theorem adj_inC {π X A : Tm} {pre : List Tm} {R c : Tm} (hXF : WNF X) (hsum : summands X = pre ++ [R])
    (hdR : dom R = .omega) (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1))) (m : Nat)
    (hcF : WNF c) (hcR : Lt c R)
    (hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true)
    (hAe : A = oadd (ofSummands pre) (oadd c ((info R).seq.nat m)))
    {U g d : Tm} (hUF : WNF U) (hAU : Le A U) (hUX : Lt U X)
    (hg : WNF g) (hd : WNF d) (hg0 : Lt .zero g) (hdπ : Le d π)
    (hB : ∀ σ, WNF σ → BigOK σ g d) (hUC : inC U g d = true) (hπC : inC π g d = true) :
    inC A g d = true := by
  subst hAe
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hxF := (hU.good m).1
  have hxR := (hU.good m).2.1
  have hyF := wnf_oadd hcF hxF
  have hyR : Lt (oadd c ((info R).seq.nat m)) R := oadd_lt_prin hcF hxF hRN.2 hcR hxR
  have hXe := eq_oadd_last hXF hsum
  rw [hXe] at hUX
  obtain ⟨u, huF, hyu, huR, hUe, hge⟩ := between_pre hN hyF hyR hUF hAU hUX
  have hsU : summands U = pre ++ summands u := by rw [hUe]; exact summands_oadd_le hpreN huF hge
  have hpreC : inC (ofSummands pre) g d = true := by
    rw [inC_ofSummands]
    intro s hs
    exact inC_of_mem_summands hUF hUC (by rw [hsU]; exact List.mem_append_left _ hs)
  have huC : inC u g d = true := by
    rw [inC_iff_summands huF]
    intro s hs
    exact inC_of_mem_summands hUF hUC (by rw [hsU]; exact List.mem_append_right _ hs)
  have hxu : Le ((info R).seq.nat m) u := le_transY hxF hyF huF (le_oadd_right hcF hxF) hyu
  have hD : DescT ((info R).seq.nat m) u := by
    rcases hxu with e | h
    · rw [e]; exact .refl
    · exact desc_of_chain hRN.1 hdR hLR m u huF h huR
  have hxC : inC ((info R).seq.nat m) g d = true :=
    inC_of_descT hg hd hg0 hD huF (fun v σ hv _ _ hdv => hB σ (seqI_dom_big hv hdv).1.hσF) huC
  exact inC_oadd hpreF hyF hpreC (inC_oadd hcF hxF (hcC g d hd hdπ hπC) hxC)

/-- 調整つきの近似の単調性：`A ≤ V < X` で `Ψ^0_π(V)` が標準形なら `Ψ^0_π(A) ≤ Ψ^0_π(V)` -/
theorem adj_mono {π X A : Tm} {pre : List Tm} {R c : Tm} (hXF : WNF X) (hsum : summands X = pre ++ [R])
    (hdR : dom R = .omega) (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1))) (m : Nat)
    (hcF : WNF c) (hcR : Lt c R) (hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true)
    (hAe : A = oadd (ofSummands pre) (oadd c ((info R).seq.nat m))) (hy : WNF (.Psi .zero π A)) :
    ∀ V : Tm, WNF (.Psi .zero π V) → Le A V → Lt V X → Le (.Psi .zero π A) (.Psi .zero π V) := by
  have hπF := hy.psi.piF
  have hAF := hy.psi.aF
  intro V hq
  refine WellFounded.induction (C := fun V : NF => WNF (.Psi .zero π V.1) → Le A V.1 → Lt V.1 X →
    Le (.Psi .zero π A) (.Psi .zero π V.1)) wellFounded_isNF ⟨V, hq.psi.aF⟩ ?_ hq
  intro V ih hq hAV hVX
  rcases hAV with e | hlt
  · rw [e]; exact Or.inl rfl
  by_cases hs : isSucc V.1 = true
  · have hpF := wnf_pred V.2
    have hAp : Le A (pred V.1) := le_pred V.2 hs hAF hlt
    have hv : validR π (pred V.1) = true := by
      unfold validR
      cases hr : argR? π with
      | none => rfl
      | some r =>
        simp only
        exact ltB_iff.mpr (lt_of_lt_of_leY (wnf_of_argR hπF hr) hAF hpF (arg_lt_of_psi hy hr) hAp)
    have hq' := (zside_succ_gen hq hs hv).1
    have h1 := ih ⟨pred V.1, hpF⟩ (pred_lt V.2 hs) hq' hAp (lt_transY hpF V.2 hXF (pred_lt V.2 hs) hVX)
    exact le_transY hy hq' hq h1 (Or.inr (psi_pred_lt hq' hq hs))
  · have hV0 : Lt .zero V.1 := lt_of_le_of_ltY WNF.zero hAF V.2 (zero_le A) hlt
    refine le_psi_of_inC hy hq (Or.inr hlt) ?_
    exact adj_inC hXF hsum hdR hLR m hcF hcR hcC hAe V.2 (Or.inr hlt) hVX V.2 hq hV0
      (Or.inr (lt_psi_targetY hq))
      (fun σ hσ => Or.inr fun q hq' hqV => succT_lt_of_not_succ (wnf_of_argR hσ hq') V.2 hs hqV)
      (inC_arg_psi hq) (inC_tgt_of_k2t hq fun v hv => FWOrder.k2t hq v hv)

/-! ### 素の近似の 0 番目の評価 -/

/-- 共終数 `K_m` の主要項の `Ξ_m(D)` 番目の項は主要項 -/
theorem big_K_principal {R : Tm} {m : Nat} (hRp : isPrincipal R = true)
    (hd : (info R).seq.dom = .big (.K m)) {D : Tm} (hy : WNF (.Xi m D)) :
    isPrincipal ((info R).seq.big (.Xi m D)) = true := by
  cases R with
  | zero => cases hRp
  | one => simp [info, SeqD.dom] at hd
  | plus a b => cases hRp
  | K m' =>
    have e : m' = m := by simpa [info, SeqD.dom] using hd
    subst e
    have hb : (info (.K m')).seq.big (.Xi m' D) = oadd (floorLev m') (.Xi m' D) := rfl
    rw [hb]
    have hlt := floorLev_lt_xi hy
    unfold floorLev at hlt ⊢
    split
    · rw [zero_oadd hy]; rfl
    · rename_i h
      rw [ite_eq_right h] at hlt
      rw [oadd_absorb rfl (WNF.K' (by omega)) hy rfl hlt]
      rfl
  | Om c =>
    by_cases hc : isSucc c = true
    · have e : (info (.Om c)).seq = .reg (.Om c) (base (.Om c)) := by simp [info, hc]
      rw [e] at hd
      simp [SeqD.dom] at hd
    · have e : (info (.Om c)).seq = .om (info c).seq := by simp [info, hc]
      rw [e]
      rfl
  | Xi m' q => simp [info, SeqD.dom] at hd
  | Psi ζ π X =>
    by_cases hζ : ζ = .zero
    · subst hζ
      exact prin_big_psi0 (σ := .K m) hd
    · have e : (info (.Psi ζ π X)).seq = .reg (.Psi ζ π X) (base (.Psi ζ π X)) := by simp [info, hζ]
      rw [e] at hd
      simp [SeqD.dom] at hd

/-- 素の近似の 0 番目 `Ψ^0_π(V)` の評価：調整 `k` と均質な `x₀ ≥ W` の最後の加数の 0 番目について、
    `pre ⊕ (k ⊕ x₀) ≤ V` で、`pre ⊕ (k ⊕ x₀)` は目標の引数の下限より大きい -/
theorem plain_valid_homog {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    {V : Tm}
    (hVe : ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V) :
    ∃ k x₀, WNF k ∧ WNF x₀ ∧ Homog x₀ ∧ Le (fund (lastT (info W).sums) .zero) x₀ ∧
      Lt (oadd k x₀) (lastT (info W).sums) ∧
      Le (oadd (ofSummands (preT (info W).sums)) (oadd k x₀)) V ∧
      ∀ q, argR? π = some q → Lt q (oadd (ofSummands (preT (info W).sums)) (oadd k x₀)) := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info W).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info W).sums := ⟨_, rfl⟩
  have hr : lastS (info W).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums W)
  have hsum : summands W = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hW0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreN := nfl_append_left hNs
  have hpreF := wnf_ofSummands hpreN
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands W).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have hfRF := fund_wnf hRN.1 WNF.zero
  have hf0 : fund R .zero = (info R).seq.first := fund_zero_first hd0 hd1
  cases h0 : mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero .zero with
  | none => exact absurd h0 (mkApp_plain_ne_none hWF hW0 hw.psi π _)
  | some s0 =>
    rw [h0] at hVe
    simp only [Option.getD_some] at hVe
    rw [← hpre_def, ← hR_def, hr] at h0
    rw [← hpre_def, ← hR_def]
    have hRI := seqI_all R hRN.1
    obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
    have hk := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
      fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
    have hsum' : summands W = pre ++ R :: [] := hsum
    obtain ⟨c, adj, -, -, ⟨rfl, hval⟩ | ⟨rfl, hcsv⟩⟩ :=
      mkApp_psi (genPsi0 π) hw hsum' (seed_zero hw.psi.tgt.ne_zero hR0) hR1 hx0F hx0R hk h0
    · -- 素の近似そのもの（0 番目の調整 `k'` は `c` か `adjCut`）
      obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 π π pre R (info R).seq .zero c
      obtain ⟨hxF, hRx, -⟩ := first_x_spec hRN.1 hd0 hd1 adj.hF WNF.zero hxd
      obtain ⟨adj', hk'c⟩ := first_adj hw hsum' (seed_zero hw.psi.tgt.ne_zero hR0) hR1 adj
        (fun σ hd q hq => by have := hval q hq; rwa [first_of_big hd] at this) hk'
      rw [hx] at hVe
      injection hVe with _ _ hV
      have hkx : WNF (oadd k' x) := wnf_oadd adj'.hF hxF
      have hVe' : V = oadd (ofSummands pre) (oadd k' x) := by
        rw [← hV]
        show oadd (ofSummands pre) (nsum (oadd k' x) .zero) = _
        rw [nsum_zero _ hkx]
      refine ⟨k', fund R .zero, adj'.hF, hfRF, homog_first hRN.1 hRN.2, Or.inl rfl,
        oadd_lt_prin adj'.hF hfRF hRN.2 adj'.hR (hf0 ▸ hx0R), ?_, ?_⟩
      · rw [hVe']
        exact oadd_le_oadd hpreF (wnf_oadd adj'.hF hfRF) hkx (oadd_le_oadd adj'.hF hfRF hxF hRx)
      · intro q hq
        rcases hk'c with rfl | ⟨⟨σ, hd⟩, hxe, hval', -⟩
        · have h1 := hval q hq
          unfold approx at h1
          rwa [nsum_zero _ (wnf_oadd adj.hF hx0F), ← hf0] at h1
        · have h1 := hval' q hq
          unfold approx at h1
          rw [nsum_zero _ hkx, hxe, ← first_of_big hd, ← hf0] at h1
          exact h1
    · -- K の対角化を一つずらしたもの
      obtain ⟨m, hd, hlt, hcan, hv1⟩ := canonSecond_spec hcsv
      obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
      have hRG : BigGap R (.K m) (info R).seq := by
        have h := seqI_all R hRN.1
        unfold SeqI at h
        rw [hd] at h
        exact h.2.1 hRN.2
      have hm : 1 ≤ m := hU.hσF.k
      have hKF := WNF.K' hm
      have hπK : Lt π (.K m) := by
        have hle : Le π (.K m) := le_of_not_ltY hKF hπ fun h => by rw [ltB_iff.mpr h] at hlt; cases hlt
        rcases hle with e | h
        · exfalso
          have ht := hw.psi.tgt
          rw [e] at ht
          rcases ht with ⟨c', h', -⟩ | ⟨m', q, h'⟩ | ⟨ζ, κ, b, h', -⟩ <;> cases h'
        · exact h
      obtain ⟨hGF, hGK, -⟩ := start_spec hm adj.hF WNF.zero
      have hT : Lt (oadd (ofSummands pre) R) (succK m) := by
        rw [canonK_psi (genPsi0 π)] at hcan
        have h1 : ¬ leB (succK m) (oadd (ofSummands pre) R) = true := by
          intro h
          have h2 : kOld m pre R = true := h
          rw [h2] at hcan
          cases hcan
        refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hRN.1) ?_
        rw [leB_iff] at h1
        simpa using h1
      have H : KCanon m W pre [] R (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) :=
        ⟨hm, hWF, inC_mono_d hπ hKF (Or.inr hπK) hWF hw.psi.Ca, hsum', ⟨hU, hRG⟩, hT, hGF, hGK⟩
      have hx1F := H.x_F 1
      have hx1R : Lt ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) R :=
        H.hxR (H.tower 1).1 (H.tower 1).2
      have hkx : WNF (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1))) :=
        wnf_oadd adj.hF hx1F
      have hfirst : (SeqD.shift (.app π (.psi0 π) pre R (info R).seq .zero c)).first =
          .Psi .zero π (oadd (ofSummands pre)
            (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)))) := by
        have hdt : (SeqD.shift (.app π (.psi0 π) pre R (info R).seq .zero c)).dom = .omega := by
          show (SeqD.app π (.psi0 π) pre R (info R).seq .zero c).dom = .omega
          simp only [SeqD.dom, hd, hlt]
          rfl
        unfold SeqD.first
        rw [hdt]
        show (SeqD.app π (.psi0 π) pre R (info R).seq .zero c).nat (0 + 1) = _
        rw [app_nat_bigS hd hlt (0 + 1) (Or.inr (Nat.succ_ne_zero 0)), gam_canon hcan, argOf_canon hcan,
          seedN_zero]
        show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c _) .zero)) = _
        rw [nsum_zero _ hkx]
      rw [hfirst] at hVe
      injection hVe with _ _ hV
      have hR0e : fund R .zero = (info R).seq.big .zero := by
        rw [fund_zero_first hd0 hd1, first_of_big hd]
      have h01 : Le ((info R).seq.big .zero)
          ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) := by
        refine le_transY (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 (H.x_F 0) hx1F ?_
          (Or.inr (H.x_mono 0))
        show Le ((info R).seq.big .zero) ((info R).seq.big (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero))
        rcases zero_le (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) with e | h
        · rw [← e]
          exact Or.inl rfl
        · exact Or.inr (hU.good.2 _ _ WNF.zero hGF h hGK)
      obtain ⟨D, eD, hyD, -⟩ := H.form 0
      have hHom : Homog ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) := by
        rw [eD]
        exact homog_of_principal (big_K_principal hRN.2 hd hyD)
      refine ⟨c, _, adj.hF, hx1F, hHom, hR0e ▸ h01, oadd_lt_prin adj.hF hx1F hRN.2 adj.hR hx1R,
        hV ▸ Or.inl rfl, ?_⟩
      intro q hq
      have h1 := validR_lt hv1 hq
      have e1 : kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1 =
          col (.K m) (oadd (ofSummands pre) ((info R).seq.big (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero))) 0 := rfl
      rw [← e1] at h1
      show Lt q (oadd (ofSummands pre) (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1))))
      have e2 : combine (.psi0 π) pre c .zero ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) =
          oadd (ofSummands pre) (nsum (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)))
            .zero) := rfl
      rw [e2, nsum_zero _ hkx] at h1
      exact h1

/-- 極限の引数の z 側（素の近似の 0 番目 `Ψ^0_π(V)` を固定）：`Ψ^0_π(V) ≤ w[0]` か、`Ψ^0_π(V)` より大きい前線がある -/
theorem zcase_plain {π W V : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    (hVe : ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V) (hqF : WNF (.Psi .zero π V)) :
    Le (.Psi .zero π V) (fund (.Psi .zero π W) .zero) ∨ ∃ p, p ∈ fr π W ∧ Lt (.Psi .zero π V) p := by
  have hWF := hw.psi.aF
  have e0 : fund (.Psi .zero π W) .zero = (limitSeq π (info π).fam π W (info W).sums none).first := by
    rw [fund_psi0_first hw, cs_lim hw hW0 hs]
  generalize hs0 : (mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
    .zero).getD .none = s0 at hVe
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  cases hm : maxL (frB π W) with
  | none =>
    left
    have e1 : fund (.Psi .zero π W) .zero = s0.first := by
      rw [e0]
      unfold limitSeq
      dsimp only
      rw [hs0, hmo, hm]
    rw [e1, hVe]
    exact Or.inl rfl
  | some p =>
    have hpm : p ∈ fr π W := by
      have := maxL_mem hm
      rwa [frB_eq_fr] at this
    have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
    have hpw : Lt p (fund (.Psi .zero π W) .zero) := fr_lt_fund0 hw hpm
    by_cases h1 : ltB p s0.first = true
    · left
      have e1 : fund (.Psi .zero π W) .zero = s0.first := by
        rw [e0]
        unfold limitSeq
        dsimp only
        rw [hs0, hmo, hm]
        dsimp only
        rw [ite_eq_left h1]
      rw [e1, hVe]
      exact Or.inl rfl
    · by_cases h2 : s0.first = p
      · left
        have hpq : p = .Psi .zero π V := by rw [← h2, hVe]
        exact Or.inr (hpq ▸ hpw)
      · right
        refine ⟨p, hpm, ?_⟩
        rw [hVe] at h1 h2
        rcases le_of_not_ltY hpF hqF (fun h => h1 (ltB_iff.mpr h)) with e | h
        · exact absurd e h2
        · exact h

/-! ### 鍵の補題 -/

/-- 主要項 `x ≤ y` なら `x` は `y` の先頭以下 -/
theorem prin_le_head {x y h : Tm} {rest : List Tm} (hxp : isPrincipal x = true)
    (hxy : Le x y) (hs : summands y = h :: rest) : cmpP x h ≠ .gt := by
  intro e
  have h1 := ne_gt_of_le hxy
  rw [cmp_eq, summands_principal hxp, hs, cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at h1
  exact h1 rfl

/-- 均質な項の加数は `[p]` か `[p, p]` -/
theorem homog_summands {x₀ : Tm} (hF : WNF x₀) (hH : Homog x₀) (h0 : x₀ ≠ .zero) :
    ∃ p, WNF p ∧ isPrincipal p = true ∧ (summands x₀ = [p] ∨ summands x₀ = [p, p]) := by
  rcases hH with e | hp | ⟨B, hBp, rfl⟩
  · exact absurd e h0
  · exact ⟨x₀, hF, hp, Or.inl (summands_principal hp)⟩
  · have e : mulNat B 2 = .plus B B := rfl
    have hBF : WNF B := by rw [e] at hF; exact hF.plus.1
    refine ⟨B, hBF, hBp, Or.inr ?_⟩
    unfold mulNat
    rw [summands_ofSummands _ (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact hBp)]
    rfl

theorem eq_zero_of_le_zero' {x : Tm} (h : Le x .zero) : x = .zero := by
  rcases h with e | h
  · exact e
  · exact absurd h (not_lt_zero _)

/-- 鍵：区間の極限の `W`（`A < W < X`）の素の近似の 0 番目の引数 `V` は `A` 以上 -/
theorem adj_key {π X A : Tm} {pre : List Tm} {R c r : Tm} {T : List Tm} {k : Nat}
    (hXF : WNF X) (hsum : summands X = pre ++ [R])
    (hdR : dom R = .omega) (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1))) (m : Nat)
    (hr : argR? π = some r) (hrT : summands r = pre ++ T) (hcT : c = ofSummands (T.take k))
    (hcF : WNF c) (hcR : Lt c R)
    (hAe : A = oadd (ofSummands pre) (oadd c ((info R).seq.nat m)))
    {W V : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    (hAW : Lt A W) (hWX : Lt W X)
    (hVe : ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V) (hVF : WNF V) (hW0V : Le (fund W .zero) V) : Le A V := by
  have hWF := hw.psi.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hU := (seqI_dom_nat hRN.1 hdR).1
  obtain ⟨x, hxe⟩ : ∃ x, x = (info R).seq.nat m := ⟨_, rfl⟩
  rw [← hxe] at hAe
  have hxF : WNF x := hxe ▸ (hU.good m).1
  have hxR : Lt x R := hxe ▸ (hU.good m).2.1
  have hx0 : x ≠ .zero := hxe ▸ hU.pos m
  have hyF := wnf_oadd hcF hxF
  have hyR : Lt (oadd c x) R := oadd_lt_prin hcF hxF hRN.2 hcR hxR
  have hAF : WNF A := hAe ▸ wnf_oadd hpreF hyF
  have hW0F := fund_wnf hWF WNF.zero
  by_cases hA0 : Le A (fund W .zero)
  · exact le_transY hAF hW0F hVF hA0 hW0V
  have hW0A : Lt (fund W .zero) A := by
    rcases triY hAF hW0F with h | h | h
    · exact absurd (Or.inr h) hA0
    · exact absurd (Or.inl h) hA0
    · exact h
  -- `W = pre ⊕ u`
  have hXe := eq_oadd_last hXF hsum
  obtain ⟨u, huF, hyu, huR, hWe, hge⟩ := between_pre hN hyF hyR hWF (hAe ▸ Or.inr hAW) (hXe ▸ hWX)
  have hsW : summands W = pre ++ summands u := by rw [hWe]; exact summands_oadd_le hpreN huF hge
  have hu0 : u ≠ .zero := by
    intro e
    rw [e] at hyu
    exact hx0 (eq_zero_of_le_zero' (le_transY hxF hyF WNF.zero (le_oadd_right hcF hxF) hyu))
  have hsu := summands_ne_nil hu0
  have hsW' := summands_pre_last hW0
  have hcomb : (pre ++ (summands u).dropLast) ++ [(summands u).getLast hsu] =
      preT (info W).sums ++ [lastT (info W).sums] := by
    rw [← hsW', hsW, List.append_assoc, List.dropLast_concat_getLast hsu]
  obtain ⟨hpreT, hLe⟩ := List.append_inj' hcomb rfl
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (summands u).dropLast := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info W).sums := ⟨_, rfl⟩
  have hgl : (summands u).getLast hsu = L := by rw [hL]; exact List.singleton_inj.mp hLe
  have hsuQ : summands u = Q ++ [L] := by rw [hQ, ← hgl]; exact (List.dropLast_concat_getLast hsu).symm
  have hpreT' : preT (info W).sums = pre ++ Q := by rw [hQ]; exact hpreT.symm
  have hsWL : summands W = (pre ++ Q) ++ [L] := by rw [hsW, hsuQ, List.append_assoc]
  have hWN : NFL ((pre ++ Q) ++ L :: []) := hsWL ▸ nfl_summands hWF
  have hLN := hWN.1 L (List.mem_append_right _ List.mem_cons_self)
  have hL0 : L ≠ .zero := fun e => by rw [e] at hLN; cases hLN.2
  have hfLF := fund_wnf hLN.1 WNF.zero
  have hfLL : Lt (fund L .zero) L := fund_zero_lt hLN.1 hL0
  have huN : NFL (Q ++ [L]) := hsuQ ▸ nfl_summands huF
  have hLu : Le L u := by
    have := summand_le huF (show L ∈ summands u by rw [hsuQ]; exact List.mem_append_right _ List.mem_cons_self)
    exact this
  have hLRl : Lt L R := lt_of_le_of_ltY hLN.1 huF hRN.1 hLu huR
  -- 加数の列
  have hsfW : summands (fund W .zero) = pre ++ (Q ++ summands (fund L .zero)) := by
    rw [fund_of_summands_last (pre ++ Q) hWF hsWL,
      summands_oadd_pre (nfl_append_left hWN) hfLF (head_le_pre (rest := []) hWN hfLF hfLL), List.append_assoc]
  obtain ⟨h, rest, hS⟩ := List.exists_cons_of_ne_nil (summands_ne_nil hx0)
  have hcN := nfl_summands hcF
  have hxN := nfl_summands hxF
  have hyN := nfl_summands hyF
  have hsy : summands (oadd c x) = (summands c).takeWhile (fun s => leB h s) ++ summands x :=
    summands_oadd hS (nfl_principal hcN) (nfl_principal hxN)
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = (summands c).takeWhile (fun s => leB h s) := ⟨_, rfl⟩
  rw [← hcc] at hsy
  have hsA : summands A = pre ++ (cc ++ summands x) := by
    rw [hAe, summands_oadd_pre hpreN hyF (head_le_pre (rest := []) hN hyF hyR), hsy]
  have hlt1 : cmpList (Q ++ summands (fund L .zero)) (cc ++ summands x) = .lt := by
    have := hW0A
    unfold Lt at this
    rwa [cmp_eq, hsfW, hsA, cmpList_append_same] at this
  have hlt2 : cmpList (cc ++ summands x) (Q ++ [L]) = .lt := by
    have := hAW
    unfold Lt at this
    rwa [cmp_eq, hsA, hsWL, List.append_assoc, cmpList_append_same] at this
  have hP : ∀ s, s ∈ Q ++ (cc ++ summands x) → WNF s ∧ isPrincipal s = true := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact huN.1 s (List.mem_append_left _ hs)
    · rw [← hsy] at hs
      exact hyN.1 s hs
  obtain ⟨Z, hZ, hLZ, hZL⟩ := cmpList_sandwich Q hP hlt1 hlt2
  -- `Q` が `c` の吸収されない部分を含むことはない（`R` の梯子に反する）
  have hB2 : ∀ a', Q = cc ++ a' → summands x = a' ++ Z → False := by
    intro a' hQa hSa
    have hsu' : summands u = cc ++ (a' ++ [L]) := by rw [hsuQ, hQa, List.append_assoc]
    have huN' := nfl_summands huF
    rw [hsu'] at huN'
    have hu'N : NFL (a' ++ L :: []) := nfl_append_right huN'
    have hu'F := wnf_ofSummands hu'N
    have hsu'' : summands (ofSummands (a' ++ [L])) = a' ++ [L] := summands_ofSummands _ (nfl_principal hu'N)
    have hxu' : Lt x (ofSummands (a' ++ [L])) := by
      unfold Lt
      rw [cmp_eq, hsu'', hSa, cmpList_append_same]
      exact hZL
    have hu'u : Le (ofSummands (a' ++ [L])) u := by
      have := le_ofSummands_prepend huN'
      rwa [← hsu', ofSummands_summands u huF] at this
    have hu'R := lt_of_le_of_ltY hu'F huF hRN.1 hu'u huR
    have hD := desc_of_chain hRN.1 hdR hLR m _ hu'F (hxe ▸ hxu') hu'R
    rw [← hxe] at hD
    have hne : x ≠ ofSummands (a' ++ [L]) := fun e => by rw [e] at hxu'; exact Lt.irrefl _ hxu'
    have hle := DescT.le hxF (fund_wnf hu'F WNF.zero) (hD.of_ne hne)
    rw [fund_of_summands_last a' hu'F hsu''] at hle
    have hsf : summands (oadd (ofSummands a') (fund L .zero)) = a' ++ summands (fund L .zero) :=
      summands_oadd_pre (nfl_append_left hu'N) hfLF (head_le_pre (rest := []) hu'N hfLF hfLL)
    have h3 := ne_gt_of_le hle
    rw [cmp_eq, hsf, hSa, cmpList_append_same] at h3
    have hZN : NFL Z := by
      have := hxN
      rw [hSa] at this
      exact nfl_append_right this
    have hZF := wnf_ofSummands hZN
    have hsZ := summands_ofSummands _ (nfl_principal hZN)
    have h4 : Le (ofSummands Z) (fund L .zero) := by
      apply le_of_ne_gtY hZF hfLF
      rw [cmp_eq, hsZ]
      exact h3
    have h5 : Lt (fund L .zero) (ofSummands Z) := by
      unfold Lt
      rw [cmp_eq, hsZ]
      exact hLZ
    exact not_lt_of_leY hZF hfLF h4 h5
  rcases List.append_eq_append_iff.mp hZ with ⟨a', hQa, hSa⟩ | ⟨E, hcE, hZE⟩
  · exact absurd (hB2 a' hQa hSa) id
  by_cases hE0 : E = []
  · subst hE0
    exact absurd (hB2 [] (by simp [hcE]) (by simp [hZE])) id
  -- 吸収の段：`cc = Q ++ E`
  obtain ⟨e₁, E', rfl⟩ := List.exists_cons_of_ne_nil hE0
  have hccm : ∀ s, s ∈ cc → leB h s = true := fun s hs => by
    rw [hcc] at hs
    exact mem_takeWhile_imp hs
  have hccN : NFL cc := by rw [hcc]; exact nfl_takeWhile _ hcN
  have he₁c : e₁ ∈ cc := by rw [hcE]; exact List.mem_append_right _ List.mem_cons_self
  have he₁ := hccN.1 e₁ he₁c
  have he₁L : cmpP e₁ L = .lt := by
    rw [hZE, List.cons_append] at hZL
    cases e : cmpP e₁ L with
    | lt => rfl
    | gt => rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at hZL; cases hZL
    | eq =>
      rw [cmpList_cons_cons_eq _ _ e] at hZL
      cases hh : E' ++ summands x with
      | nil => rw [hh, cmpList_nil_nil] at hZL; cases hZL
      | cons _ _ => rw [hh, cmpList_cons_nil] at hZL; cases hZL
  have he₁L' : Lt e₁ L := by unfold Lt; rw [cmp_principal he₁.2 hLN.2]; exact he₁L
  -- `R[m]` は主要項
  have hxp : isPrincipal x = true := by
    rcases nat_prin_or_mul hRN.2 hdR with hP' | ⟨B, hB⟩
    · rcases hP' m with h' | h'
      · rw [← hxe] at h'; exact h'
      · rw [← hxe] at h'; exact absurd h' hx0
    · exfalso
      have hxm : x = mulNat B (m + 2) := by rw [hxe, hB]; rfl
      have hmF : WNF (mulNat B (m + 2)) := hxm ▸ hxF
      have hBp := principal_of_mulNat hmF
      have hsm : summands x = B :: List.replicate (m + 1) B := by
        rw [hxm]
        unfold mulNat
        rw [summands_ofSummands _ (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact hBp)]
        rfl
      rw [hsm] at hS
      have hhB : h = B := (List.cons.inj hS).1.symm
      have hBe : leB B e₁ = true := hhB ▸ hccm e₁ he₁c
      have hBF : WNF B := by
        have e2 : mulNat B (m + 2) = .plus B (mulNat B (m + 1)) := rfl
        rw [e2] at hmF
        exact hmF.plus.1
      have hBe' : Le B e₁ := le_of_ne_gtY hBF he₁.1 (leB_iff.mp hBe)
      exact mul_excl hRN.1 hdR hB hLN.1 hLN.2 (lt_of_le_of_ltY hBF he₁.1 hLN.1 hBe' he₁L') hLRl
  have hSx : summands x = [x] := summands_principal hxp
  have hhx : h = x := by rw [hSx] at hS; exact (List.cons.inj hS).1.symm
  have hxE : ∀ s, s ∈ e₁ :: E' → WNF s ∧ isPrincipal s = true ∧ cmpP x s ≠ .gt := by
    intro s hs
    have hsc : s ∈ cc := by rw [hcE]; exact List.mem_append_right _ hs
    have hsN := hccN.1 s hsc
    refine ⟨hsN.1, hsN.2, ?_⟩
    have := hccm s hsc
    rw [hhx] at this
    exact (leB_principal hxp hsN.2).mp this
  have hxe₁ : Le x e₁ := le_of_ne_gtY hxF he₁.1 (by rw [cmp_principal hxp he₁.2]; exact (hxE e₁ List.mem_cons_self).2.2)
  have hxL : Lt x L := lt_of_le_of_ltY hxF he₁.1 hLN.1 hxe₁ he₁L'
  have hxL0 : Le x (fund L .zero) := by
    have hD := desc_of_chain hRN.1 hdR hLR m L hLN.1 (hxe ▸ hxL) hLRl
    rw [← hxe] at hD
    have hne : x ≠ L := fun e => by rw [e] at hxL; exact Lt.irrefl _ hxL
    exact DescT.le hxF hfLF (hD.of_ne hne)
  -- `W` の素の近似の 0 番目の評価
  obtain ⟨kW, x₀, hkWF, hx₀F, hHx₀, hLx₀, hzL, hzV, hval⟩ := plain_valid_homog hw hW0 hs hVe
  rw [hpreT'] at hzV hval
  rw [← hL] at hLx₀ hzL
  have hxx₀ : Le x x₀ := le_transY hxF hfLF hx₀F hxL0 hLx₀
  have hx₀0 : x₀ ≠ .zero := fun e => by rw [e] at hxx₀; exact hx0 (eq_zero_of_le_zero' hxx₀)
  obtain ⟨p, hpF, hpp, hX0⟩ := homog_summands hx₀F hHx₀ hx₀0
  have hX0h : summands x₀ = p :: (summands x₀).tail := by rcases hX0 with e | e <;> rw [e] <;> rfl
  have hxX : ∀ h', (summands x₀).head? = some h' → cmpP x h' ≠ .gt := by
    intro h' hh'
    rw [hX0h] at hh'
    cases hh'
    exact prin_le_head hxp hxx₀ hX0h
  have hkWN := nfl_summands hkWF
  have hx₀N := nfl_summands hx₀F
  have hsz : summands (oadd kW x₀) = (summands kW).takeWhile (fun s => leB p s) ++ summands x₀ :=
    summands_oadd hX0h (nfl_principal hkWN) (nfl_principal hx₀N)
  have hĈ : ∀ s, s ∈ (summands kW).takeWhile (fun s => leB p s) →
      WNF s ∧ isPrincipal s = true ∧ ∀ h', (summands x₀).head? = some h' → cmpP h' s ≠ .gt := by
    intro s hs
    have hsN := (nfl_takeWhile _ hkWN).1 s hs
    refine ⟨hsN.1, hsN.2, fun h' hh' => ?_⟩
    rw [hX0h] at hh'
    cases hh'
    exact (leB_principal hpp hsN.2).mp (mem_takeWhile_imp hs)
  have hzF := wnf_oadd hkWF hx₀F
  have hpQN : NFL ((pre ++ Q) ++ L :: []) := hWN
  have hsPz : summands (oadd (ofSummands (pre ++ Q)) (oadd kW x₀)) = (pre ++ Q) ++ summands (oadd kW x₀) :=
    summands_oadd_pre (nfl_append_left hpQN) hzF (head_le_pre (rest := []) hpQN hzF hzL)
  -- 目標の引数の下限の加数：`pre ++ Q ++ E ++ G`
  have hsc : summands c = T.take k := by
    have hrN := nfl_summands (wnf_of_argR hw.psi.piF hr)
    rw [hrT] at hrN
    have hTk := (ofSummands_take_le (nfl_append_right hrN) k).1
    rw [hcT]
    exact summands_ofSummands _ (nfl_principal hTk)
  have hT : T = (Q ++ (e₁ :: E')) ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k) := by
    have e1 := List.takeWhile_append_dropWhile (p := fun s => leB h s) (l := summands c)
    rw [← hcc, hcE] at e1
    rw [← List.append_assoc, e1, hsc, List.take_append_drop]
  have hlt3 : cmpList ((e₁ :: E') ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k))
      ((summands kW).takeWhile (fun s => leB p s) ++ summands x₀) = .lt := by
    have := hval r hr
    unfold Lt at this
    rw [cmp_eq, hrT, hsPz, hsz, hT] at this
    rwa [show pre ++ ((Q ++ (e₁ :: E')) ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k)) =
      (pre ++ Q) ++ ((e₁ :: E') ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k)) by
        simp only [List.append_assoc], cmpList_append_same] at this
  have hres := b1_core ⟨hxF, hxp⟩ ⟨p, hpF, hpp, hX0⟩ hxX (e₁ :: E') _ (List.cons_ne_nil _ _) hxE hĈ hlt3
  have hle : Le A (oadd (ofSummands (pre ++ Q)) (oadd kW x₀)) := by
    apply le_of_ne_gtY hAF (wnf_oadd (wnf_ofSummands (nfl_append_left hpQN)) hzF)
    rw [cmp_eq, hsA, hsPz, hsz, hcE, hSx]
    rwa [show pre ++ ((Q ++ (e₁ :: E')) ++ [x]) = (pre ++ Q) ++ ((e₁ :: E') ++ [x]) by
      simp only [List.append_assoc], cmpList_append_same]
  exact le_transY hAF (wnf_oadd (wnf_ofSummands (nfl_append_left hpQN)) hzF) hVF hle hzV

/-! ### 調整つきの素の近似の列の区間の下界 -/

/-- 調整つきの素の近似の列（`t[n] = Ψ^0_π(pre ⊕ (c ⊕ R[n+j]))`、`c` は目標の引数の下限 `pre ⊕ T` の `T` の接頭辞）の
    隣り合う項の区間の下界。同じ目標の極小な崩壊は z 側（後者は `X - 1`、極限は素の近似の 0 番目）と単調性、
    別の目標の極小な崩壊は鎖の端の `mcanon` と単調性 -/
theorem lbi_adj {π X : Tm} {pre : List Tm} {R c : Tm} {j : Nat}
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ [R]) (hdR : dom R = .omega)
    (hd : dom (.Psi .zero π X) = .omega)
    (hseq : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c ((info R).seq.nat (n + j)))))
    (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (hcT : ∃ r T k, argR? π = some r ∧ summands r = pre ++ T ∧ c = ofSummands (T.take k)) (n : Nat) :
    LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨r, T, k, hr, hrT, hcT⟩ := hcT
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hy := hseq n
  obtain ⟨A, hAe⟩ : ∃ A, A = oadd (ofSummands pre) (oadd c ((info R).seq.nat (n + j))) := ⟨_, rfl⟩
  rw [← hAe] at hy
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hG n).1
  have hyt : Lt (.Psi .zero π A) (.Psi .zero π X) := hy ▸ (hG n).2.1
  have hy'F := (hG (n + 1)).1
  have hy't := (hG (n + 1)).2.1
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hAF := hyF.psi.aF
  have htπ := lt_psi_targetY ht
  have hy'π : Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) π := lt_transY hy'F ht hπF hy't htπ
  -- `X` の前線は `t[n]` 未満（隙間）
  have hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A) := fun f hf => by
    have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hy] at this
  have hAX : Lt A X := by
    rcases triY hAF hXF with h | h | h
    · exact h
    · rw [h] at hyt; exact absurd hyt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hyF h hgapX) (Lt.asymmY hyF ht hyt)
  -- 調整 `c` の性質
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hrF := wnf_of_argR hπF hr
  have hrN := nfl_summands hrF
  rw [hrT] at hrN
  have hTN := nfl_append_right hrN
  have hcF : WNF c := by rw [hcT]; exact wnf_ofSummands (ofSummands_take_le hTN k).1
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hxF := (hU.good (n + j)).1
  have hyR : Lt (oadd c ((info R).seq.nat (n + j))) R := by
    refine Classical.byContradiction fun hn => ?_
    have hRy : Le R (oadd c ((info R).seq.nat (n + j))) := le_of_not_ltY (wnf_oadd hcF hxF) hRN.1 hn
    have h1 := oadd_le_oadd hpreF hRN.1 (wnf_oadd hcF hxF) hRy
    rw [← eq_oadd_last hXF hsum, ← hAe] at h1
    exact not_lt_of_leY hXF hAF h1 hAX
  have hcR : Lt c R := lt_of_le_of_ltY hcF (wnf_oadd hcF hxF) hRN.1 (le_oadd_left hcF hxF) hyR
  have hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true := by
    intro g d hdF hdπ hC
    rw [hcT, inC_ofSummands]
    intro u hu
    have hu' : u ∈ summands r := by rw [hrT]; exact List.mem_append_right _ (List.mem_of_mem_take hu)
    exact inC_of_mem_summands hrF (arg_of_inC hr hC (not_lt_of_leY hdF hπF hdπ)).1 hu'
  have hMono := adj_mono hXF hsum hdR hLR (n + j) hcF hcR hcC hAe hyF
  -- 別の目標の極小な崩壊：鎖の端の `mcanon`
  have hM : ∀ ζ c', WNF (.Psi ζ π c') → ζ ≠ .zero → Le A c' → Lt c' X →
      (∀ f, f ∈ fr π c' → Lt f (.Psi .zero π A)) →
      Le (.Psi .zero π A) (mcanon (.Psi ζ π c') π c' ζ) := by
    intro ζ c' hk hζ hAc hcX _
    have hb := wnf_base_psi hk hζ
    obtain ⟨hcanF, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero π c') := (mctx_chain (X := sc c') hb (.refl _)).hw0
    exact le_transY hyF hq hcanF (hMono c' hq hAc hcX) h0le
  refine lbi_psi_reduce ht hd n hy hy'π (other_of_hM ht hd n hy hM) ?_
  -- 同じ目標の極小な崩壊 `w = Ψ^0_π(W)`
  intro W hw h1 h2 hmin
  have hWF := hw.psi.aF
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
    hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
  have hAW : Lt A W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
  have hwt : Lt (.Psi .zero π W) (.Psi .zero π X) := lt_of_le_of_ltY hw hy'F ht h2 hy't
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at hwt; exact absurd hwt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hw
        (hgapX f hf) h1) (Lt.asymmY hw ht hwt)
  have hw0F := fund_wnf hw WNF.zero
  by_cases hs : isSucc W = true
  · -- 後者：`Ψ^0_π(W - 1) ≤ w[0]`
    have hpF := wnf_pred hWF
    have hAp : Le A (pred W) := le_pred hWF hs hAF hAW
    have hv : validR π (pred W) = true := by
      unfold validR
      rw [hr]
      exact ltB_iff.mpr (lt_of_lt_of_leY hrF hAF hpF (arg_lt_of_psi hyF hr) hAp)
    obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
    exact le_transY hyF hq hw0F (hMono (pred W) hq hAp (lt_transY hpF hWF hXF (pred_lt hWF hs) hWX)) hle
  · -- 極限：素の近似の 0 番目 `Ψ^0_π(V)`（`V ≥ A`）
    have hW0 : W ≠ .zero := fun e => by rw [e] at hAW; exact not_lt_zero _ hAW
    obtain ⟨V, hVe, hqF, hle, hVW⟩ := plain_V_gen hw hW0 hs
    have hVF := hqF.psi.aF
    have hAV := adj_key hXF hsum hdR hLR (n + j) hr hrT hcT hcF hcR hAe hw hW0 hs hAW hWX hVe hVF hle
    have hmono := hMono V hqF hAV (lt_transY hVF hWF hXF hVW hWX)
    rcases zcase_plain hw hW0 hs hVe hqF with h | ⟨p, hp, hqp⟩
    · exact le_transY hyF hqF hw0F hmono h
    · exfalso
      have hpF : WNF p := hWF.of_mem_subs (fr_spec hp).1
      have hpy := hfrW p hp
      exact Lt.asymmY hyF hpF (lt_of_le_of_ltY hyF hqF hpF hmono hqp) hpy

/-- 葉 `AdjCaseGen` -/
theorem adjCaseGen_holds : AdjCaseGen := by
  intro π X pre R c j ht _ hsum hdR _ hcT hd hseq hIH n
  have hXF := ht.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  have hRne : R ≠ .Psi .zero π X := ne_of_size_lt (by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
    simp only [Tm.size]
    omega)
  exact lbi_adj ht hsum hdR hd hseq ((hIH R hRs hRne).nat hdR) hcT n

/-- 全体の帰着（`AdjCaseGen` は証明済み） -/
theorem ladderLB_of_leaves11 (hD : DiagRestGen3) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves10 adjCaseGen_holds hD hS hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund

