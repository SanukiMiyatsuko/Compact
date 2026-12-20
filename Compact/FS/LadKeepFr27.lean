import Compact.FS.LadKeepFr26

/-! 正準な K の塔のずらしで塔の始点が種そのもののとき：1 番目の近似は `pre ⊕ (c + R[γ₁])`、
`γ₁ = Ξ_n(pre ⊕ R[p])` で、`BigKeepKAt` を二度使うと種の前線は `R[γ₁]` に運ばれる。
これで対角化（`DiagRes`）は全て種を運ぶ。 -/

namespace RTKA.Fund

open Tm W

/-- 鎖の上の目標は、上限以上の `K_n` 以下 -/
theorem chain_le_K {ceil τ : Tm} {n : Nat} (hn : 1 ≤ n) (hceilF : WNF ceil) (hτF : WNF τ) (hch : Chain ceil τ)
    (hle : Le ceil (.K n)) : Le τ (.K n) := by
  rcases hle with e | hlt
  · subst e
    cases hch with
    | refl => exact Or.inl rfl
  · right
    have h1 := (lt_K_iffY hceilF hn).mp hlt
    exact (lt_K_iffY hτF hn).mpr (hch.lev_eq ▸ h1)

theorem kOld_false_of_canon {n : Nat} {g : Gen} {pre : List Tm} {R : Tm} (h : canonK (.K n) g pre R = true) :
    kOld n pre R = false := by
  cases g <;> simp_all [canonK]

theorem shift_start_carries {m n : Nat} {ceil p R c τ X : Tm} {g : Gen} {pre rest : List Tm} (hm : 1 ≤ m)
    (hBK : ∀ L, BigKeepKAt L) (hRF : WNF R) (hd : dom R = .big (.K n)) (hl : ltB (.K n) ceil = false)
    (hcK : canonK (.K n) g pre R = true) (hcut : startCut ceil (.K n) g pre R (info R).seq c p = true)
    (hg0 : gam ceil (.K n) g pre R (info R).seq c p 0 = p) (hceilF : WNF ceil) (hKc : Lt (.K m) ceil)
    (hpF : WNF p) (hpK : Lt p (.K n)) (hτF : WNF τ) (hch : Chain ceil τ)
    (hXF : WNF X) (hsum : summands X = pre ++ R :: rest) (hXC : inC X X τ = true) :
    Carries m p (.shift (.app ceil g pre R (info R).seq p c)) := by
  have hd' : (info R).seq.dom = .big (.K n) := hd
  have hKnF : WNF (.K n) := dom_big_wnf hRF hd
  have hn : 1 ≤ n := hKnF.k
  have hKF : WNF (.K m) := WNF.K' hm
  have hceilK : Le ceil (.K n) :=
    le_of_not_ltY hKnF hceilF fun h => by rw [ltB_iff.mpr h] at hl; cases hl
  have hKmn : Lt (.K m) (.K n) := lt_of_lt_of_leY hKF hceilF hKnF hKc hceilK
  have hmn : m + 1 ≤ n := (lt_K_iffY hKF hn).mp hKmn
  have hτK := chain_le_K hn hceilF hτF hch hceilK
  have hXCK : inC X X (.K n) = true := inC_mono_d hτF hKnF hτK hXF hXC
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hXF
  have hRp : isPrincipal R = true := (hN.1 R (List.mem_append_right _ List.mem_cons_self)).2
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hN)
  have hB : BigInv R (.K n) (info R).seq := by
    refine ⟨(seqI_dom_big hRF hd).1, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hd'] at h
    exact h.2.1 hRp
  have hT : Lt (oadd (ofSummands pre) R) (succK n) := by
    have h1 : ¬ leB (succK n) (oadd (ofSummands pre) R) = true := by
      intro h
      have h2 : kOld n pre R = true := h
      rw [kOld_false_of_canon hcK] at h2
      cases h2
    refine lt_of_gtY (WNF.succK hn) (wnf_oadd hpreF hRF) ?_
    rw [leB_iff] at h1
    simpa using h1
  have H : KCanon n X pre rest R (info R).seq p := ⟨hn, hXF, hXCK, hsum, hB, hT, hpF, hpK⟩
  obtain ⟨hδF, hδS, -, hC⟩ := H.step hpF hpK
  obtain ⟨D, eD, hyF, hD⟩ := col_form (k := 0) hn hδF hδS hC
  have hg1 : gam ceil (.K n) g pre R (info R).seq c p 1 =
      col (.K n) (oadd (ofSummands pre) ((info R).seq.big p)) 0 := by
    show (if canonK (.K n) g pre R = true then _ else _) = _
    rw [if_pos hcK, hg0]
  obtain ⟨hγF, hγK⟩ := H.tower 1
  have hγe : kTow n pre (info R).seq p 1 = gam ceil (.K n) g pre R (info R).seq c p 1 := by
    rw [hg1]; rfl
  rw [hγe] at hγF hγK
  have hsN : seedN ceil (.K n) g pre R (info R).seq c p = .zero := by
    unfold seedN; rw [hcut, hg0]; simp
  have hl' : ltB (.K n) ceil = false := hl
  have hdA : (SeqD.shift (.app ceil g pre R (info R).seq p c)).dom = .omega := by
    simp [SeqD.dom, hd', hl']
  intro hK f hf
  have e : (SeqD.shift (.app ceil g pre R (info R).seq p c)).nat 0 =
      (SeqD.app ceil g pre R (info R).seq p c).nat 1 := rfl
  rw [first_of_nat hdA, e, app_nat_bigS hd' hl' 1 (Or.inr (by decide)), hsN] at hK ⊢
  unfold argOf at hK ⊢
  rw [if_pos hcK] at hK ⊢
  refine fr_ap g hK (fr_combine_x g pre c _ ?_)
  -- 種の前線 ⊆ R[p] ⊆ δ ⊆ Ξ_n(δ) = γ₁ ⊆ R[γ₁]
  have h1 : f ∈ fr (.K m) ((info R).seq.big p) := hBK R m n p hm hRF hd hKmn hpF hpK f (Or.inr hf)
  have h2 : f ∈ fr (.K m) (oadd (ofSummands pre) ((info R).seq.big p)) := fr_oadd_right' h1
  have hδ0 : oadd (ofSummands pre) ((info R).seq.big p) ≠ .zero := by
    intro e0; rw [e0] at h2; simp [fr] at h2
  have hDe : D = oadd (ofSummands pre) ((info R).seq.big p) := by
    rcases hD with ⟨h0, -⟩ | ⟨-, h'⟩
    · exact absurd h0 hδ0
    · exact h'
  subst hDe
  have hyK : ¬ Lt (.Xi n (oadd (ofSummands pre) ((info R).seq.big p))) (.K m) :=
    not_lt_K_of_lev hm hyF (by simp only [lev]; omega)
  have h3 : f ∈ fr (.K m) (gam ceil (.K n) g pre R (info R).seq c p 1) := by
    rw [hg1, eD]; exact (mem_fr_xi_K hyK).mpr h2
  exact hBK R m n _ hm hRF hd hKmn hγF hγK f (Or.inr h3)

/-- 対角化の残り（塔の始点が種そのものの正準なずらし）も種を運ぶ -/
theorem diagRes2_carries {m : Nat} {ceil p : Tm} {s : SeqD} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hceilF : WNF ceil) (hKc : Lt (.K m) ceil) (hpF : WNF p)
    (hpK : ∀ n, 1 ≤ n → Le ceil (.K n) → Lt p (.K n)) (h : DiagRes2 ceil p s) : Carries m p s := by
  obtain ⟨g, pre, R, r, c, σ, hd, hl, ⟨rfl, hRF⟩, rfl, hcK, hcut, hg0, τ, -, hτF, hch, X, rest, hXF, hsum, hXC⟩ := h
  cases σ with
  | K n =>
    have hKnF : WNF (.K n) := dom_big_wnf hRF hd
    have hle : Le ceil (.K n) :=
      le_of_not_ltY hKnF hceilF fun h => by rw [ltB_iff.mpr h] at hl; cases hl
    exact shift_start_carries hm hBK hRF hd hl hcK hcut hg0 hceilF hKc hpF (hpK n hKnF.k hle) hτF hch hXF hsum hXC
  | _ => simp [canonK] at hcK

/-- 葉：`LostFrPsiRest34` で、対角化の場合はない -/
def LostFrPsiRest35 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ False) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          splitGtD p (info ζ).sums = none)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        ((p = lastT (info X).sums ∧ ∀ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') →
          idxOK π p = true ∨ dom R' ≠ .omega ∨ mkApp π (.psi0 π) pre' R' r' p .zero = none) ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    KeptOr m π X



theorem rest34_of_rest35 (hBK : BigKeepKRest) (h : LostFrPsiRest35) : LostFrPsiRest34 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hB := bigKeepK_all hBK
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hKc : Lt (.K m) π :=
    lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have viaLt : ∀ p, WNF p → Lt p π → ∀ n, 1 ≤ n → Le π (.K n) → Lt p (.K n) :=
    fun p hpF hpπ n hn hle => lt_of_lt_of_leY hpF hπF (WNF.K' hn) hpπ hle
  by_cases hk : KeptOr m π X
  · exact hk
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 ?_ ?_ ?_ h7 h8 h9 h10
  · intro hs hv
    obtain ⟨z, hzF, hD⟩ := h4 hs hv
    have hc := diagRes2_carries hm hB hπF hKc hzF (viaLt _ hzF (lt_psi_targetY hzF)) hD
    exact absurd (Or.inl (keptFr_of_carries hd hR0 hc (fr_sub_seed hm hRF hs hRK hzF))) hk
  · intro hs hv j q e
    rcases h5 hs hv j q e with h' | hD
    · exact Or.inl h'
    by_cases hq1 : q = .one
    · subst hq1; subst e
      have hpe : pred X = .one := pred_eq_arg hRF hs hv rfl
      have hXe : X = succT .one := by rw [← hpe, succT_pred hRF.psi.aF hs]
      subst hXe
      have hπK : ¬ Lt (.Xi j .one) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
      refine absurd (Or.inl fun f hf => ?_) hk
      have := fr_R_xi hRK hπK hf
      simp [fr] at this
    by_cases hqs : isSucc q = true
    · subst e
      have hpF : WNF (.Xi j (pred q)) := wnf_xi_pred_of hπF hqs hq1
      have hc := diagRes2_carries hm hB hπF hKc hpF (viaLt _ hpF (xi_pred_lt_xi hπF hqs hq1)) hD
      have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
      have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
      subst hXe
      exact absurd (Or.inl (keptFr_of_carries hd hR0 hc (fr_R_xi_pred hm hRF hRK hqs hq1))) hk
    · exact Or.inl ⟨hq1, hqs⟩
  · intro hs hv ζ κ γ e
    rcases h6 hs hv ζ κ γ e with h' | ⟨x, hxF, hx, hD⟩
    · exact Or.inl h'
    subst e
    have hlx : lev x = lev (.Psi ζ κ γ) := by
      rcases hx with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
    have hxK : ∀ n, 1 ≤ n → Le (.Psi ζ κ γ) (.K n) → Lt x (.K n) := by
      intro n hn hle
      rcases hle with e' | hlt
      · cases e'
      · exact (lt_K_iffY hxF hn).mpr (hlx ▸ (lt_K_iffY hπF hn).mp hlt)
    have hc := diagRes2_carries hm hB hπF hKc hxF hxK hD
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    exact absurd (Or.inl (keptFr_of_carries hd hR0 hc (fr_R_psi_bound hRF hRK hm hxF hx))) hk

theorem ladderLB_of_leaves147 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest3) (hBK : BigKeepKRest)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves146 hI hD hS hSA hSD hSI hFL (rest34_of_rest35 hBK hLP) hB hBK hFM

end RTKA.Fund
