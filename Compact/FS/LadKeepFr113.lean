import Compact.FS.LadKeepFr112

/-! 葉 `SuccIdxRest15`（`mi π = pre ++ R :: rest` が後者で、`R ∈ (K_m, K_m⁺)` が ω 型、種
`P = Ψ^{mi π - 1}_π(X - 1)`）の証明。`t[n] = Ψ^{z_n}_π(Y)`（`Y = X - 1`）、`z_n = x_n ⊕ P`、`x_n = pre ⊕ R[n]`。

添字の区間の下界 `LBI z_n z_{n+1}` は成り立たない（`ζ₀[0]` は `x_n ⊕ δ`（`δ < P`）になりうる）が、鎖の端の節点
`k = Ψ^{ζ₀}_π(Y)` への崩壊の列は `k` の前線の最大 `p ≥ P` を種に持つので、0 番目は `P` を越える。

* `big_le_init`：加数が全て `κ` 以上の項の上界は、`κ` 未満の加数を落としても上界。
* `chainZ_push2`：鎖の全ての目標への崩壊は、端の節点未満で閉包に入る点を越える。
* `idx_first_ge`：添字の `app` の 0 番目は `Ψ^{z'}_τ(Y)`、`z' ≥ pre ⊕ R[0]`。
* `OIdx`：文脈。`OIdx.star`：`P < Ψ^{z'}_π(Y)`、`x_n ≤ z'` なら `t[n] ≤ Ψ^{z'}_π(Y)`。
* `succIdxRest15_holds`・`ladderLB_of_leaves235`。 -/

namespace RTKA.Fund

open Tm W

/-! ### 加数の並び -/

/-- 加数が全て `κ` 以上の `a` について、`a ≤ B ⊕ T` で `T` の加数が全て `κ` 未満なら `a ≤ B` -/
theorem big_le_init {κ a : Tm} (hκF : WNF κ) (haF : WNF a) (hbig : ∀ u, u ∈ summands a → Le κ u) :
    ∀ (T B : List Tm), NFL (B ++ T) → (∀ u, u ∈ T → Lt u κ) → Le a (ofSummands (B ++ T)) → Le a (ofSummands B)
  | [], B, _, _, h => by simpa using h
  | t :: T, B, hN, hT, h => by
    have hN' : NFL ((B ++ [t]) ++ T) := by simpa using hN
    have h1 := big_le_init hκF haF hbig T (B ++ [t]) hN' (fun u hu => hT u (List.mem_cons_of_mem _ hu))
      (by simpa using h)
    have hN1 := nfl_append_left hN'
    have htm : t ∈ B ++ [t] := List.mem_append_right _ (List.mem_singleton_self _)
    have htF := (hN1.1 t htm).1
    have htκ := hT t List.mem_cons_self
    have hs1 : summands (ofSummands (B ++ [t])) = B ++ [t] := summands_ofSummands _ (nfl_principal hN1)
    have e : ofSummands (B ++ [t]) = oadd (ofSummands B) t := eq_oadd_last (wnf_ofSummands hN1) hs1
    rcases h1 with h1 | h1
    · exfalso
      refine not_lt_of_leY hκF htF (hbig t ?_) htκ
      rw [h1, hs1]
      exact htm
    · rw [e] at h1
      rcases lt_oadd_cases hN1 haF h1 with h2 | ⟨a', ha'F, ha't, hsa, ea⟩
      · exact Or.inr h2
      · cases hs : summands a' with
        | nil =>
          rw [ea, eq_zero_of_summands_nil hs, oadd_zero]
          exact Or.inl rfl
        | cons u r =>
          exfalso
          have hum : u ∈ summands a' := by rw [hs]; exact List.mem_cons_self
          have huF := ((nfl_summands ha'F).1 u hum).1
          have h3 := hbig u (by rw [hsa]; exact List.mem_append_right _ hum)
          exact not_lt_of_leY hκF huF h3
            (lt_transY huF htF hκF (lt_of_le_of_ltY huF ha'F htF (summand_le ha'F hum) ha't) htκ)

/-- `R[n] ≥ κ` なら `R[n]` の加数は全て `κ` 以上（`R[n]` は主要項の倍数） -/
theorem nat_summands_ge {κ R : Tm} (hκF : WNF κ) (hκp : isPrincipal κ = true) (hRF : WNF R)
    (hRp : isPrincipal R = true) (hdR : dom R = .omega) (n : Nat) (h : Le κ ((info R).seq.nat n)) :
    ∀ u, u ∈ summands ((info R).seq.nat n) → Le κ u := by
  have hF := ((seqI_dom_nat hRF hdR).1.good n).1
  intro u hu
  have huF := ((nfl_summands hF).1 u hu).1
  obtain ⟨B, k, hBp, e⟩ := homog_nat hRF hRp hdR n
  rw [e] at h hF hu
  rw [summands_mulNat hBp] at hu
  have e' := List.eq_of_mem_replicate hu
  subst e'
  exact le_of_not_ltY huF hκF fun hlt => not_lt_of_leY hκF hF h (mulNat_lt_prin hBp hκp hlt k)

/-- `K_m < R < K_m⁺` の ω 型の列は `K_m` を越えて始まる -/
theorem K_lt_nat {m : Nat} {R : Tm} (hm : 1 ≤ m) (hRF : WNF R) (hRp : isPrincipal R = true)
    (hdR : dom R = .omega) (h1 : Lt (.K m) R) (h2 : Lt R (succK m)) : ∀ n, Lt (.K m) ((info R).seq.nat n) := by
  have hg := (seqI_dom_nat hRF hdR).1.good
  have hKF := WNF.K' hm
  intro n
  induction n with
  | zero =>
    obtain ⟨-, hKR, hKn⟩ := between_K_succK hm hRF hRp h1 h2
    have h := gap_first hRF hRp (by rw [hdR]; intro e; cases e) (by rw [hdR]; intro e; cases e) hKR hKn h1
    have e : fund R .zero = (info R).seq.nat 0 := by
      have hd : (info R).seq.dom = .omega := hdR
      simp only [fund, hd]
      rfl
    rwa [e] at h
  | succ n ih => exact lt_transY hKF (hg n).1 (hg (n + 1)).1 ih (hg n).2.2

/-- 加数が全て `P` 以上なら `P # x = x ⊕ P` -/
theorem nsum_seed_eq {x P : Tm} (hx : WNF x) (hP : WNF P) (hPp : isPrincipal P = true)
    (h : ∀ u, u ∈ summands x → Le P u) : nsum P x = oadd x P := by
  refine nf_eq_of_perm (wnf_nsum hP hx) (wnf_oadd hx hP) ?_
  have e2 : summands (oadd (ofSummands (summands x)) P) = summands x ++ summands P :=
    summands_oadd_le (nfl_summands hx) hP fun s hs u hu => by
      rw [summands_principal hPp, List.mem_singleton] at hu
      rw [hu]
      exact h s hs
  rw [ofSummands_summands x hx] at e2
  rw [summands_nsum hP hx, e2, summands_principal hPp]
  exact (merge_perm _ _).trans List.perm_append_comm

/-! ### 鎖の押し込み -/

/-- 鎖の目標の閉包は端の節点を含む -/
theorem chainZ_comp {π A ξ y ζ₀ c₀ τ : Tm} (h : MChainZ π A ξ y ζ₀ c₀ τ) :
    WNF τ → ∀ g d, WNF d → Lt d τ → inC τ g d = true →
      inC (.Psi ζ₀ π c₀) g d = true ∧ Lt d (.Psi ζ₀ π c₀) := by
  induction h with
  | top => exact fun _ g d _ h1 h2 => ⟨h2, h1⟩
  | step _ _ _ ih =>
    intro hτ g d hd h1 h2
    rcases inC_psi_iff.mp h2 with h' | ⟨hκ, -, -, -⟩
    · exact absurd h' (Lt.asymmY hd hτ h1)
    · exact ih hτ.psi.piF g d hd (lt_transY hd hτ hτ.psi.piF h1 (lt_psi_targetY hτ)) hκ

/-- 端の節点未満で、鎖の目標への崩壊の閉包に入る `z` は、鎖の目標とそれへの崩壊より小さい -/
theorem chainZ_push2 {π A ξ y ζ₀ z τ : Tm} (hzF : WNF z)
    (hz : ∀ s κ g, MChainZ π A ξ y ζ₀ A κ → WNF (.Psi s κ g) → Lt A g → inC π g (.Psi s κ g) = true →
      inC A g (.Psi s κ g) = true → Lt (.Psi s κ g) π → inC z g (.Psi s κ g) = true)
    (htop : Lt z (.Psi ζ₀ π A)) (h : MChainZ π A ξ y ζ₀ A τ) :
    WNF τ → Lt z τ ∧ ∀ s g, WNF (.Psi s τ g) → Lt z (.Psi s τ g) := by
  have key : ∀ κ, MChainZ π A ξ y ζ₀ A κ → Lt z κ → ∀ s g, WNF (.Psi s κ g) → Lt z (.Psi s κ g) := by
    intro κ hch hzκ s g hv
    have hκF := hv.psi.piF
    have hκC : inC κ g (.Psi s κ g) = true := inC_tgt_of_k2t hv fun u hu => FWOrder.k2t hv u hu
    obtain ⟨hkC, hvk⟩ := chainZ_comp hch hκF g _ hv (lt_psi_targetY hv) hκC
    have hkF : WNF (.Psi ζ₀ π A) := hch.top_info.2.1
    rcases inC_psi_iff.mp hkC with h' | ⟨hπC, -, hAC, hAg⟩
    · exact absurd h' (Lt.asymmY hv hkF hvk)
    · exact coll_psiY hv z hzF (hz s κ g hch hv hAg hπC hAC
        (lt_transY hv hkF hkF.psi.piF hvk (lt_psi_targetY hkF))) hzκ
  revert h
  generalize hA : A = c₀ at *
  intro h
  induction h with
  | top h0 h1 h2 h3 h4 => exact fun _ => ⟨htop, key _ (MChainZ.top h0 h1 h2 h3 h4) htop⟩
  | @step ζ κ c h0 h1 hch ih =>
    intro hτ
    have h2 := (ih hτ.psi.piF).2 ζ c hτ
    exact ⟨h2, key _ (MChainZ.step h0 h1 hch) h2⟩

/-- 区間の極小な別の目標の崩壊：鎖の端は `Ψ^{ζ₀}_π(A)`、`ζ₀ ∈ (z, z']`（`idx_other_core` の前半） -/
theorem idx_other_data {π A z z' ρ a : Tm} (hyF : WNF (.Psi z π A)) (hy'F : WNF (.Psi z' π A))
    (hπ : ∀ c, π ≠ .Om c) (hc4 : IdxC4 π z (.Psi z π A))
    (hz'C : ∀ d, WNF d → Lt (.Psi z π A) d → inC z' A d = true)
    (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi z π A) (.Psi .zero ρ a)) (h2 : Le (.Psi .zero ρ a) (.Psi z' π A))
    (hmin : MinOver (.Psi z π A) (.Psi .zero ρ a)) :
    ∃ ζ₀, MChainZ π A z (.Psi z π A) ζ₀ A ρ ∧ Lt z ζ₀ ∧ Le ζ₀ z' := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hz'F := hy'F.psi.xiF
  have hy'π : Lt (.Psi z' π A) π := lt_psi_targetY hy'F
  have hρF := hw.psi.piF
  have hwπ : Lt (.Psi .zero ρ a) π := lt_of_le_of_ltY hw hy'F hπF h2 hy'π
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt_gen hyF hw hρπ h1 hwπ hmin
  obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hyF hπ hc4 _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨-, hk, hyk, hc, -⟩ := hch.top_info
  have hc0F : WNF c₀ := hk.psi.aF
  have hζ₀F : WNF ζ₀ := hk.psi.xiF
  have hyC := idx_top_inC hyF hy'F hz'C
  obtain ⟨-, hc0a⟩ := chain_arg hch.toM _ _ hw
  rcases hc with hAc | ⟨hcA, hzζ⟩
  · exfalso
    have hy'ρ : Lt (.Psi z' π A) ρ :=
      chain_push_lt hyF hAF hy'F hy'π hyC hch.toM hρF hyρ hρπ' hAc
    have hAa : Lt A a := lt_transY hAF hc0F hw.psi.aF hAc hc0a
    exact not_lt_of_leY hw hy'F h2 (coll_psiY hw _ hy'F (hyC _ _ _ hw hAa h1 hwπ) hy'ρ)
  · rw [hcA] at hk hyk hc0a hch
    refine ⟨ζ₀, hch, hzζ, le_of_not_ltY hz'F hζ₀F fun hz'ζ => ?_⟩
    have hne : Tm.Psi z' π A ≠ .Psi ζ₀ π A := fun e => by
      cases e
      exact Lt.irrefl _ hz'ζ
    have htop : Lt (.Psi z' π A) (.Psi ζ₀ π A) :=
      (lt_psi_psiY rfl hne).mpr (Or.inr ⟨lt_psi_targetY hk, hy'π,
        Or.inr (Or.inr (Or.inl ⟨cmp_self _, rfl, hz'ζ, hz'C _ hk hyk⟩))⟩)
    have hy'ρ : Lt (.Psi z' π A) ρ :=
      chainZ_push hyF hy'F (fun s κ g hdF hAg hyd hdπ => hyC s κ g hdF hAg hyd hdπ) htop hch hρF hyρ hρπ'
    exact not_lt_of_leY hw hy'F h2 (coll_psiY hw _ hy'F (hyC _ _ _ hw hc0a h1 hwπ) hy'ρ)

/-! ### 添字の `app` の 0 番目 -/

/-- 添字の `app` の 0 番目は `Ψ^{z'}_τ(Y)`、`z' ≥ pre ⊕ R[0]` -/
theorem idx_first_ge {ceil τ Y R p : Tm} {pre : List Tm} (hpreF : WNF (ofSummands pre)) (hRF : WNF R)
    (hd0 : dom R ≠ .zero) (hd1 : dom R ≠ .one) (hpF : WNF p) (hcF : WNF ceil) (hpc : Lt p ceil) :
    ∃ z', (SeqD.app ceil (.idx τ Y) pre R (info R).seq p .zero).first = .Psi z' τ Y ∧
      Le (oadd (ofSummands pre) (fund R .zero)) z' := by
  have hcomb : ∀ Q x, WNF Q → WNF x → Le (oadd (ofSummands pre) x) (combine (.idx τ Y) pre .zero Q x) := by
    intro Q x hQ hx
    show Le _ (oadd (ofSummands pre) (nsum .zero (nsum Q x)))
    rw [zero_nsum _ (wnf_nsum hQ hx)]
    exact oadd_le_oadd hpreF hx (wnf_nsum hQ hx) (le_nsum_right hQ hx)
  cases hdR : (info R).seq.dom with
  | zero => exact absurd hdR hd0
  | one => exact absurd hdR hd1
  | omega =>
    have hF := ((seqI_dom_nat hRF hdR).1.good 0).1
    have e1 : (SeqD.app ceil (.idx τ Y) pre R (info R).seq p .zero).dom = .omega := by
      simp only [SeqD.dom, hdR]
    have e2 : fund R .zero = (info R).seq.nat 0 := by
      simp only [fund, hdR]
      rfl
    unfold SeqD.first
    rw [e1]
    simp only [SeqD.nat, hdR]
    exact ⟨_, rfl, by rw [e2]; exact hcomb p _ hpF hF⟩
  | big σ =>
    have hU := (seqI_dom_big hRF hdR).1
    have hσF := hU.hσF
    have h0σ : Lt .zero σ := zero_lt (seqI_dom_big hRF hdR).2.ne_zero
    have hF := (hU.good.1 .zero WNF.zero h0σ).1
    have e2 : fund R .zero = (info R).seq.big .zero := by
      simp only [fund, hdR]
      split <;> rfl
    rw [e2]
    by_cases hσ : ltB σ ceil = true
    · have e1 : (SeqD.app ceil (.idx τ Y) pre R (info R).seq p .zero).dom = .big σ := by
        simp only [SeqD.dom, hdR, hσ, ↓reduceIte]
      unfold SeqD.first
      rw [e1]
      simp only [SeqD.big]
      exact ⟨_, rfl, hcomb p _ hpF hF⟩
    · have hσ' : ltB σ ceil = false := by simpa using hσ
      have hpσ : Lt p σ := lt_of_lt_of_leY hpF hcF hσF hpc
        (le_of_not_ltY hσF hcF fun h => hσ (ltB_iff.mpr h))
      have hpB := (hU.good.1 p hpF hpσ).1
      have hle : Le ((info R).seq.big .zero) ((info R).seq.big p) := by
        by_cases hp0 : p = .zero
        · rw [hp0]
          exact Or.inl rfl
        · exact Or.inr (hU.good.2 .zero p WNF.zero hpF (zero_lt hp0) hpσ)
      have e1 : (SeqD.app ceil (.idx τ Y) pre R (info R).seq p .zero).dom = .omega := by
        simp only [SeqD.dom, hdR, hσ', Bool.false_eq_true, ↓reduceIte]
      have hcan : canonK σ (.idx τ Y) pre R = false := by cases σ <;> rfl
      unfold SeqD.first
      rw [e1]
      by_cases ho : outsideMode ceil σ (.idx τ Y) pre R = true
      · have hg0 : gam ceil σ (.idx τ Y) pre R (info R).seq .zero p 0 = .zero := by
          cases σ <;> simp [gam, hcan, ho, seedOut]
        have hsc : startCut ceil σ (.idx τ Y) pre R (info R).seq .zero p = false := by
          simp [startCut, hg0]
        simp only [SeqD.nat, hdR, hσ', Bool.false_eq_true, ↓reduceIte, hsc, seedN_of_cut hsc, and_false]
        rw [hg0]
        refine ⟨_, rfl, ?_⟩
        simp only [argOf, hcan, ho, Bool.false_eq_true, ↓reduceIte]
        exact hcomb p _ hpF hF
      · have ho' : outsideMode ceil σ (.idx τ Y) pre R = false := by simpa using ho
        have hg0 : gam ceil σ (.idx τ Y) pre R (info R).seq .zero p 0 = p := by
          cases σ <;> simp [gam, hcan, ho', seedOut]
        have hsc : startCut ceil σ (.idx τ Y) pre R (info R).seq .zero p = false := by
          simp [startCut, hcan, ho']
        simp only [SeqD.nat, hdR, hσ', Bool.false_eq_true, ↓reduceIte, hsc, seedN_of_cut hsc, and_false]
        rw [hg0]
        refine ⟨_, rfl, ?_⟩
        simp only [argOf, hcan, ho', seedOut, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact le_transY (wnf_oadd hpreF hF) (wnf_oadd hpreF hpB)
          (wnf_oadd hpreF (by
            show WNF (nsum .zero (nsum .zero ((info R).seq.big p)))
            exact wnf_nsum WNF.zero (wnf_nsum WNF.zero hpB)))
          (oadd_le_oadd hpreF hF hpB hle) (hcomb .zero _ WNF.zero hpB)

/-! ### 文脈 -/

/-- `mi π` が後者で種つき、`π` 以上の最後の加数 `R ∈ (K_m, K_m⁺)` が ω 型の文脈（`m = lev π`、種は
    `P = Ψ^{mi π - 1}_π(X - 1)`） -/
structure OIdx (π X R : Tm) (pre rest : List Tm) : Prop where
  ht : WNF (.Psi .zero π X)
  hs : isSucc X = true
  hval : validR π (pred X) = true
  hmi : mi π ≠ .one
  hsμ : isSucc (mi π) = true
  hsum : summands (mi π) = pre ++ R :: rest
  hr : rest ≠ []
  hKR : Lt (.K (lev π)) R
  hRS : Lt R (succK (lev π))
  hdR : dom R = .omega
  hPF : WNF (.Psi (pred (mi π)) π (pred X))
  he : (info (.Psi .zero π X)).seq =
    .app π (.idx π (pred X)) pre R (info R).seq (.Psi (pred (mi π)) π (pred X)) .zero
  hsub : SubLad (.Psi .zero π X)

namespace OIdx

variable {π X R : Tm} {pre rest : List Tm}

/-- 種 -/
abbrev P (_ : OIdx π X R pre rest) : Tm := .Psi (pred (mi π)) π (pred X)
/-- `x_n = pre ⊕ R[n]` -/
abbrev x (_ : OIdx π X R pre rest) (n : Nat) : Tm := oadd (ofSummands pre) ((info R).seq.nat n)
/-- `z_n = x_n ⊕ P` -/
abbrev z (H : OIdx π X R pre rest) (n : Nat) : Tm := oadd (H.x n) H.P
/-- `x_n` の加数 -/
abbrev A (_ : OIdx π X R pre rest) (n : Nat) : List Tm := pre ++ summands ((info R).seq.nat n)

theorem hπO (H : OIdx π X R pre rest) : ∀ c, π ≠ .Om c := fun c e => H.hmi (by rw [e]; rfl)
theorem hπF (H : OIdx π X R pre rest) : WNF π := H.ht.psi.piF
theorem hπt (H : OIdx π X R pre rest) : IsTgt π := H.ht.psi.tgt
theorem ctx (H : OIdx π X R pre rest) : MCtx π X π (pred X) (mi π) (fun _ _ => False) :=
  mctx_succ H.ht H.hs H.hval
theorem hμF (H : OIdx π X R pre rest) : WNF (mi π) := H.ctx.hμF
theorem hYF (H : OIdx π X R pre rest) : WNF (pred X) := H.ctx.hYF
theorem hm (H : OIdx π X R pre rest) : 1 ≤ lev π := lev_posY H.hπF (IsTgt.ne_zero H.hπt)
theorem hKF (H : OIdx π X R pre rest) : WNF (.K (lev π)) := WNF.K' H.hm
theorem hπK (H : OIdx π X R pre rest) : Lt π (.K (lev π)) := (lt_K_iffY H.hπF H.hm).mpr (Nat.le_refl _)
theorem hPπ (H : OIdx π X R pre rest) : Lt H.P π := lt_psi_targetY H.hPF
theorem hPK (H : OIdx π X R pre rest) : Lt H.P (.K (lev π)) := lt_transY H.hPF H.hπF H.hKF H.hPπ H.hπK
theorem hRm (H : OIdx π X R pre rest) : R ∈ summands (mi π) := by
  rw [H.hsum]
  exact List.mem_append_right _ List.mem_cons_self
theorem hN (H : OIdx π X R pre rest) : NFL (pre ++ R :: rest) := H.hsum ▸ nfl_summands H.hμF
theorem hN1 (H : OIdx π X R pre rest) : NFL (pre ++ [R]) := by
  have h := H.hN
  rw [show pre ++ R :: rest = (pre ++ [R]) ++ rest by simp] at h
  exact nfl_append_left h
theorem hpreN (H : OIdx π X R pre rest) : NFL pre := nfl_append_left H.hN1
theorem hpreF (H : OIdx π X R pre rest) : WNF (ofSummands pre) := wnf_ofSummands H.hpreN
theorem hRF (H : OIdx π X R pre rest) : WNF R := H.hμF.of_mem_subs (mem_subs_of_mem_summands H.hRm)
theorem hRp (H : OIdx π X R pre rest) : isPrincipal R = true :=
  (H.hN.1 R (List.mem_append_right _ List.mem_cons_self)).2

theorem hg (H : OIdx π X R pre rest) (n : Nat) : WNF ((info R).seq.nat n) ∧ Lt ((info R).seq.nat n) R ∧
    Lt ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := (seqI_dom_nat H.hRF H.hdR).1.good n
theorem hxF (H : OIdx π X R pre rest) (n : Nat) : WNF (H.x n) := wnf_oadd H.hpreF (H.hg n).1
theorem hzF (H : OIdx π X R pre rest) (n : Nat) : WNF (H.z n) := wnf_oadd (H.hxF n) H.hPF

theorem hge (H : OIdx π X R pre rest) (n : Nat) :
    ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat n) → Le u s :=
  ge_of_last H.hN1 H.hRF (H.hg n).1 (H.hg n).2.1

theorem hsx (H : OIdx π X R pre rest) (n : Nat) : summands (H.x n) = H.A n :=
  summands_oadd_le H.hpreN (H.hg n).1 (H.hge n)

theorem hxe (H : OIdx π X R pre rest) (n : Nat) : H.x n = ofSummands (H.A n) := by
  rw [← H.hsx n, ofSummands_summands _ (H.hxF n)]

/-- `R[n]` の加数は `K_m` 以上 -/
theorem hRbig (H : OIdx π X R pre rest) (n : Nat) :
    ∀ u, u ∈ summands ((info R).seq.nat n) → Le (.K (lev π)) u :=
  nat_summands_ge H.hKF rfl H.hRF H.hRp H.hdR n
    (Or.inr (K_lt_nat H.hm H.hRF H.hRp H.hdR H.hKR H.hRS n))

theorem hprebig (H : OIdx π X R pre rest) : ∀ u, u ∈ pre → Le (.K (lev π)) u := fun u hu =>
  le_transY H.hKF H.hRF (H.hpreN.1 u hu).1 (Or.inr H.hKR)
    (le_of_ne_gtY H.hRF (H.hpreN.1 u hu).1 (le_of_nfl_append H.hN u hu))

theorem hAbig (H : OIdx π X R pre rest) (n : Nat) : ∀ u, u ∈ H.A n → Le (.K (lev π)) u := fun u hu => by
  rcases List.mem_append.mp hu with h | h
  · exact H.hprebig u h
  · exact H.hRbig n u h

/-- `x_n` の加数と種の並び -/
theorem hAN (H : OIdx π X R pre rest) (n : Nat) : NFL (H.A n ++ [H.P]) := by
  have hN' : NFL (H.A n) := H.hsx n ▸ nfl_summands (H.hxF n)
  refine nfl_append hN' (nfl_of_wnf_principal H.hPF rfl) fun a b ha hb => ?_
  have hb' : b = H.P := by simpa using hb.symm
  have ha' : a ∈ H.A n := List.mem_of_getLast? ha
  rw [hb']
  exact ne_gt_of_le (Or.inr (lt_of_lt_of_leY H.hPF H.hKF (hN'.1 a ha').1 H.hPK (H.hAbig n a ha')))

theorem hze (H : OIdx π X R pre rest) (n : Nat) : H.z n = ofSummands (H.A n ++ [H.P]) := by
  have h := eq_oadd_last (wnf_ofSummands (H.hAN n)) (summands_ofSummands _ (nfl_principal (H.hAN n)))
  rw [h, ← H.hxe n]

/-- 閉じた形 -/
theorem nat_eq (H : OIdx π X R pre rest) (n : Nat) :
    (info (.Psi .zero π X)).seq.nat n = .Psi (H.z n) π (pred X) := by
  have hd : (info R).seq.dom = .omega := H.hdR
  rw [H.he]
  simp only [SeqD.nat, hd]
  show Tm.Psi (oadd (ofSummands pre) (nsum .zero (nsum H.P ((info R).seq.nat n)))) π (pred X) = _
  rw [zero_nsum _ (wnf_nsum H.hPF (H.hg n).1), nsum_seed_eq (H.hg n).1 H.hPF rfl fun u hu =>
    Or.inr (lt_of_lt_of_leY H.hPF H.hKF ((nfl_summands (H.hg n).1).1 u hu).1 H.hPK (H.hRbig n u hu))]
  have hN' : NFL (H.A n) := H.hsx n ▸ nfl_summands (H.hxF n)
  have h := oadd_assoc_pre (y := H.P) hN' H.hPF fun s hs u hu => by
    rw [summands_principal rfl, List.mem_singleton] at hu
    rw [hu]
    exact Or.inr (lt_of_lt_of_leY H.hPF H.hKF (hN'.1 s hs).1 H.hPK (H.hAbig n s hs))
  rw [ofSummands_summands _ (H.hg n).1] at h
  rw [h, ← H.hxe n]

theorem hd (H : OIdx π X R pre rest) : dom (.Psi .zero π X) = .omega := by
  have hd : (info R).seq.dom = .omega := H.hdR
  show (info (.Psi .zero π X)).seq.dom = _
  rw [H.he]
  simp only [SeqD.dom, hd]

theorem hyF (H : OIdx π X R pre rest) (n : Nat) : WNF (.Psi (H.z n) π (pred X)) := by
  have h := ((seqI_dom_nat H.ht H.hd).1.good n).1
  rwa [H.nat_eq n] at h
theorem hyt (H : OIdx π X R pre rest) (n : Nat) : Lt (.Psi (H.z n) π (pred X)) (.Psi .zero π X) := by
  have h := ((seqI_dom_nat H.ht H.hd).1.good n).2.1
  rwa [H.nat_eq n] at h

theorem hpF (H : OIdx π X R pre rest) : WNF (pred (mi π)) := wnf_pred H.hμF

/-- `z_n < mi π - 1` -/
theorem hzlt (H : OIdx π X R pre rest) (n : Nat) : Lt (H.z n) (pred (mi π)) := by
  have hle : Le (oadd (ofSummands pre) R) (pred (mi π)) := by
    refine top_le (rest := rest.dropLast) H.hpF ?_
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands H.hμF) x (List.dropLast_subset _ hx), H.hsum,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil H.hr]
  have hTF := wnf_oadd H.hpreF H.hRF
  have hTs : summands (oadd (ofSummands pre) R) = pre ++ [R] := by
    have h := summands_ofSummands _ (nfl_principal H.hN1)
    rwa [eq_oadd_last (wnf_ofSummands H.hN1) h] at h
  refine lt_of_lt_of_leY (H.hzF n) hTF H.hpF ?_ hle
  have hxT : Lt (H.x n) (oadd (ofSummands pre) R) := oadd_lt_oadd H.hpreF (H.hg n).1 H.hRF (H.hg n).2.1
  refine Classical.byContradiction fun hn => ?_
  have h1 := le_of_not_ltY (H.hzF n) hTF hn
  rw [H.hze n] at h1
  have h2 := big_le_init H.hKF hTF (fun u hu => by
    rw [hTs] at hu
    rcases List.mem_append.mp hu with h | h
    · exact H.hprebig u h
    · rw [List.mem_singleton.mp h]
      exact Or.inr H.hKR) [H.P] (H.A n) (H.hAN n) (fun u hu => by
        rw [List.mem_singleton.mp hu]
        exact H.hPK) h1
  rw [← H.hxe n] at h2
  exact not_lt_of_leY hTF (H.hxF n) h2 hxT

/-- `mi π` の加数は種より大きい `d` の閉包に入る -/
theorem hmC (H : OIdx π X R pre rest) {d : Tm} (hdF : WNF d) (hPd : Lt H.P d) :
    ∀ u, u ∈ summands (mi π) → inC u (pred X) d = true := fun _ hu =>
  inC_mi_summand H.ht H.hs H.hval hu H.hPF (fun w hw => FWOrder.k2t H.hPF w hw) hdF hPd

theorem x_inC (H : OIdx π X R pre rest) (n : Nat) {d : Tm} (hdF : WNF d)
    (h : ∀ u, u ∈ summands (mi π) → inC u (pred X) d = true) : inC (H.x n) (pred X) d = true := by
  refine inC_oadd H.hpreF (H.hg n).1 ((inC_ofSummands pre).mpr fun u hu => h u ?_) ?_
  · rw [H.hsum]
    exact List.mem_append_left _ hu
  · exact (seqI_dom_nat H.hRF H.hdR).1.ub (pred X) d n H.hYF hdF (h R H.hRm)

theorem z_inC (H : OIdx π X R pre rest) (n : Nat) {d : Tm} (hdF : WNF d) (hPd : Lt H.P d) :
    inC (H.z n) (pred X) d = true :=
  inC_oadd (H.hxF n) H.hPF (H.x_inC n hdF (H.hmC hdF hPd)) (WFY.inC_of_ltY _ H.hPF hdF hPd)

/-- `P < t[n]` -/
theorem hPy (H : OIdx π X R pre rest) (n : Nat) : Lt H.P (.Psi (H.z n) π (pred X)) := by
  have hy := H.hyF n
  refine coll_psiY hy H.P H.hPF ?_ H.hPπ
  have h1 : inC (H.z n) (pred X) (.Psi (H.z n) π (pred X)) = true :=
    inC_of_fr_lt hy.psi.xiF H.hπF hy H.hYF H.hYF hy.psi.Cxi (Or.inr (lt_psi_targetY hy)) (Or.inl rfl)
      (FWOrder.k2s hy)
  rw [inC_iff_summands (H.hzF n)] at h1
  refine h1 _ ?_
  rw [H.hze n, summands_ofSummands _ (nfl_principal (H.hAN n))]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- 種を越える `Ψ^{z'}_π(Y)`（`x_n ≤ z'`）は `t[n]` 以上：`z' = x_n ⊕ δ`（`δ < P`）なら `Ψ^{z'}_π(Y) < P` になる -/
theorem star (H : OIdx π X R pre rest) (n : Nat) {z' : Tm} (hv : WNF (.Psi z' π (pred X)))
    (hPv : Lt H.P (.Psi z' π (pred X))) (hx : Le (H.x n) z') :
    Le (.Psi (H.z n) π (pred X)) (.Psi z' π (pred X)) := by
  have hz'F := hv.psi.xiF
  refine le_psi_idx' (H.hyF n) hv (le_of_not_ltY hz'F (H.hzF n) fun hlt => ?_) (H.z_inC n hv hPv)
  have hlt' := hlt
  rw [show H.z n = oadd (ofSummands (H.A n)) H.P by rw [← H.hxe n]] at hlt'
  rcases lt_oadd_cases (H.hAN n) hz'F hlt' with h | ⟨a, haF, haP, -, e⟩
  · rw [← H.hxe n] at h
    exact not_lt_of_leY (H.hxF n) hz'F hx h
  · rw [← H.hxe n] at e
    have hz'μ := lt_transY hz'F (H.hzF n) H.hpF hlt (H.hzlt n)
    have hC : inC z' (pred X) H.P = true := by
      rw [e]
      exact inC_oadd (H.hxF n) haF
        (H.x_inC n H.hPF fun _ hu => inC_mi_at H.ht H.hs H.hval hu H.hPF) (WFY.inC_of_ltY _ haF H.hPF haP)
    have hne : Tm.Psi z' π (pred X) ≠ H.P := fun e' => by
      rw [e'] at hPv
      exact Lt.irrefl _ hPv
    exact Lt.asymmY H.hPF hv hPv ((lt_psi_psiY rfl hne).mpr (Or.inr ⟨H.hPπ, lt_psi_targetY hv,
      Or.inr (Or.inr (Or.inl ⟨cmp_self _, rfl, hz'μ, hC⟩))⟩))

/-- `LBI P t[n]`（鎖の端の添字は `(mi π - 1, z_n]` に入れず空） -/
theorem seed_lbi (H : OIdx π X R pre rest) (n : Nat) : LBI H.P (.Psi (H.z n) π (pred X)) := by
  have hz'0 : H.z n ≠ .zero := by
    intro e
    have h1 := le_oadd_right (H.hxF n) H.hPF
    rw [show oadd (H.x n) H.P = .zero from e] at h1
    rcases h1 with h1 | h1
    · cases h1
    · exact not_lt_zero _ h1
  refine lbi_idx_core H.hPF (H.hyF n) H.hπO hz'0 ?_ (fun d hdF hy => H.z_inC n hdF hy) (idxC4_gen H.hPF) ?_
  · exact regLB_seed H.ht H.hs H.ctx.hw0 H.hPF (fun u hu hX => xm_subs_mi (xm_subs_pred hu hX) hX) (H.hyF n)
      (H.hyt n)
  · intro ζ₀ hk _ h1 h2
    have hζF := hk.psi.xiF
    exact absurd (lt_transY (H.hzF n) H.hpF hζF (H.hzlt n) h1) (not_lt_of_leY hζF (H.hzF n) h2)

/-- `LBI x_n x_{n+1}` -/
theorem x_lbi (H : OIdx π X R pre rest) (n : Nat) : LBI (H.x n) (H.x (n + 1)) := by
  have hLR : LBI ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := by
    have hRs : R ∈ subs (.Psi .zero π X) :=
      subs_psi_p (subs_mi_of_tgt H.hπO H.hπt (mem_subs_of_mem_summands H.hRm))
    have hRne : R ≠ .Psi .zero π X := by
      refine ne_of_size_lt ?_
      have h1 := size_le_of_mem_subs (subs_mi_of_tgt H.hπO H.hπt (mem_subs_of_mem_summands H.hRm))
      simp only [Tm.size]
      omega
    have h := H.hsub R hRs hRne
    unfold LadL at h
    rw [show (info R).seq.dom = .omega from H.hdR] at h
    exact h n
  exact lbi_oadd_pre H.hpreN (H.hg n).1 (H.hg (n + 1)).1 (Or.inr (H.hg n).2.2) (H.hge (n + 1)) hLR

theorem x_mono (H : OIdx π X R pre rest) (n : Nat) : Lt (H.x n) (H.x (n + 1)) :=
  oadd_lt_oadd H.hpreF (H.hg n).1 (H.hg (n + 1)).1 (H.hg n).2.2

/-! ### 鎖の端の節点への崩壊 -/

/-- 端の節点 `k = Ψ^{ζ₀}_π(Y)`（`z_n < ζ₀ ≤ z_{n+1}`）の添字には、種以上の前線がある -/
theorem fr_ge (H : OIdx π X R pre rest) (n : Nat) {ζ₀ : Tm} (hk : WNF (.Psi ζ₀ π (pred X)))
    (hyk : Lt (.Psi (H.z n) π (pred X)) (.Psi ζ₀ π (pred X))) (hζz : Le ζ₀ (H.z (n + 1))) :
    ∃ f, f ∈ fr π ζ₀ ∧ Le H.P f := by
  refine Classical.byContradiction fun hn => ?_
  have hζF := hk.psi.xiF
  have hPk := lt_transY H.hPF (H.hyF n) hk (H.hPy n) hyk
  have hC : inC ζ₀ (pred X) H.P = true :=
    inC_of_fr_lt hζF H.hπF H.hPF H.hYF H.hYF hk.psi.Cxi (Or.inr H.hPπ) (Or.inl rfl) fun f hf =>
      Classical.byContradiction fun h => hn ⟨f, hf, le_of_not_ltY (hζF.of_mem_subs (fr_spec hf).1) H.hPF h⟩
  have hne : Tm.Psi ζ₀ π (pred X) ≠ H.P := fun e => by
    rw [e] at hPk
    exact Lt.irrefl _ hPk
  exact Lt.asymmY H.hPF hk hPk ((lt_psi_psiY rfl hne).mpr (Or.inr ⟨H.hPπ, lt_psi_targetY hk,
    Or.inr (Or.inr (Or.inl ⟨cmp_self _, rfl,
      lt_of_le_of_ltY hζF (H.hzF (n + 1)) H.hpF hζz (H.hzlt (n + 1)), hC⟩))⟩))

/-- `x_n ≤ ζ₀[0]`（`z_n < ζ₀ ≤ z_{n+1}`） -/
theorem x_le_fund (H : OIdx π X R pre rest) (n : Nat) {ζ₀ : Tm} (hζF : WNF ζ₀)
    (h1 : Lt (H.z n) ζ₀) (h2 : Le ζ₀ (H.z (n + 1))) : Le (H.x n) (fund ζ₀ .zero) := by
  have hxζ : Lt (H.x n) ζ₀ := lt_of_le_of_ltY (H.hxF n) (H.hzF n) hζF (le_oadd_left (H.hxF n) H.hPF) h1
  by_cases hle : Le ζ₀ (H.x (n + 1))
  · exact H.x_lbi n ζ₀ hζF hxζ hle
  · have hxF := H.hxF (n + 1)
    have hlt : Lt (H.x (n + 1)) ζ₀ := Classical.byContradiction fun h => hle (le_of_not_ltY hxF hζF h)
    obtain ⟨a, haF, haP, e⟩ : ∃ a, WNF a ∧ Le a H.P ∧ ζ₀ = oadd (H.x (n + 1)) a := by
      rcases h2 with h2 | h2
      · exact ⟨H.P, H.hPF, Or.inl rfl, h2⟩
      · rw [show H.z (n + 1) = oadd (ofSummands (H.A (n + 1))) H.P by rw [← H.hxe (n + 1)]] at h2
        rcases lt_oadd_cases (H.hAN (n + 1)) hζF h2 with h | ⟨a, haF, haP, -, e⟩
        · rw [← H.hxe (n + 1)] at h
          exact absurd h (Lt.asymmY hxF hζF hlt)
        · rw [← H.hxe (n + 1)] at e
          exact ⟨a, haF, Or.inr haP, e⟩
    have ha0 : a ≠ .zero := by
      intro e0
      rw [e, e0, oadd_zero] at hlt
      exact Lt.irrefl _ hlt
    have hNA : NFL (H.A (n + 1)) := nfl_append_left (H.hAN (n + 1))
    have hf : fund ζ₀ .zero = oadd (H.x (n + 1)) (fund a .zero) := by
      rw [e, H.hxe (n + 1)]
      refine fund_oadd_pre hNA haF ha0 fun s hs u hu => ?_
      have huF := ((nfl_summands haF).1 u hu).1
      have huP := lt_of_le_of_ltY huF haF H.hKF (summand_le haF hu) (lt_of_le_of_ltY haF H.hPF H.hKF haP H.hPK)
      exact Or.inr (lt_of_lt_of_leY huF H.hKF (hNA.1 s hs).1 huP (H.hAbig (n + 1) s hs))
    rw [hf]
    have hfa := fund_wnf haF WNF.zero
    exact le_transY (H.hxF n) hxF (wnf_oadd hxF hfa) (Or.inr (H.x_mono n)) (le_oadd_left hxF hfa)

/-- 端の節点 `k = Ψ^{ζ₀}_π(Y)` への崩壊 `w = Ψ^0_k(a)` の底（`a` は後者で `a - 1` は有効でない）：`t[n] ≤ w[0]` -/
theorem base (H : OIdx π X R pre rest) (n : Nat) {ζ₀ a : Tm} (hw : WNF (.Psi .zero (.Psi ζ₀ π (pred X)) a))
    (hs : isSucc a = true) (hv : validR (.Psi ζ₀ π (pred X)) (pred a) = false)
    (h1 : Lt (H.z n) ζ₀) (h2 : Le ζ₀ (H.z (n + 1)))
    (hyk : Lt (.Psi (H.z n) π (pred X)) (.Psi ζ₀ π (pred X)))
    (hmin : MinOver (.Psi (H.z n) π (pred X)) (.Psi .zero (.Psi ζ₀ π (pred X)) a)) :
    Le (.Psi (H.z n) π (pred X)) (fund (.Psi .zero (.Psi ζ₀ π (pred X)) a) .zero) := by
  have hk : WNF (.Psi ζ₀ π (pred X)) := hw.psi.piF
  have hζF : WNF ζ₀ := hk.psi.xiF
  have hyF := H.hyF n
  have hkπ := lt_psi_targetY hk
  have hwF0 := fund_wnf hw WNF.zero
  have hxF := H.hxF n
  have hxζ : Lt (H.x n) ζ₀ := lt_of_le_of_ltY hxF (H.hzF n) hζF (le_oadd_left hxF H.hPF) h1
  have hζμ : Lt ζ₀ (pred (mi π)) := lt_of_le_of_ltY hζF (H.hzF (n + 1)) H.hpF h2 (H.hzlt (n + 1))
  -- `K_m ≤ x_n`
  have hKx : Lt (.K (lev π)) (H.x n) := lt_of_lt_of_leY H.hKF (H.hg n).1 hxF
    (K_lt_nat H.hm H.hRF H.hRp H.hdR H.hKR H.hRS n) (le_oadd_right H.hpreF (H.hg n).1)
  have hKζ := lt_transY H.hKF hxF hζF hKx hxζ
  have hζ0 : ζ₀ ≠ .zero := ne_zero_of_lt hKζ
  have hζ1 : ζ₀ ≠ .one := fun e => by
    rw [e] at hKζ
    have := lt_oneY H.hKF hKζ
    cases this
  -- 前線の最大
  obtain ⟨f, hf, hPf⟩ := H.fr_ge n hk hyk h2
  have hfF := hζF.of_mem_subs (fr_spec hf).1
  have hfk : Lt f (.Psi ζ₀ π (pred X)) := FWOrder.k2s hk f hf
  have hfkk : f ∈ fr (.Psi ζ₀ π (pred X)) (.Psi ζ₀ π (pred X)) :=
    fr_psi_self (Or.inl rfl) (fr_of_fr H.hπF hk (Or.inr hkπ) hζF hf hfk)
  obtain ⟨p, hp⟩ : ∃ p, maxL (frB (.Psi ζ₀ π (pred X)) (.Psi ζ₀ π (pred X))) = some p := by
    cases hmx : maxL (frB (.Psi ζ₀ π (pred X)) (.Psi ζ₀ π (pred X))) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have := maxL_none hmx
      rw [← frB_eq_fr, this] at hfkk
      cases hfkk
  obtain ⟨-, hpm, hpmax⟩ := maxL_frt hw hp
  have hpF : WNF p := hk.of_mem_subs (fr_spec hpm).1
  have hpk : Lt p (.Psi ζ₀ π (pred X)) := (fr_spec hpm).2
  have hPp : Le H.P p := le_transY H.hPF hfF hpF hPf (hpmax f hfkk)
  have hpw : Lt p (.Psi .zero (.Psi ζ₀ π (pred X)) a) := FWOrder.k2t hw p hpm
  have hpsub : p ∈ subs (.Psi .zero (.Psi ζ₀ π (pred X)) a) := subs_psi_p (fr_spec hpm).1
  have hpne : p ≠ .Psi .zero (.Psi ζ₀ π (pred X)) a := fun e => by
    rw [← e] at hpw
    exact Lt.irrefl _ hpw
  have hpy : Lt p (.Psi (H.z n) π (pred X)) := hmin p hpsub hpne hpw
  have hyπ : Lt (.Psi (H.z n) π (pred X)) π := lt_psi_targetY hyF
  have hpπ := lt_transY hpF hk H.hπF hpk hkπ
  -- `P ≤ p < w[0]`
  have hdw := dom_psi0_ne hw
  have hpw0 := gap_first hw rfl hdw.1 hdw.2 hpsub hpne hpw
  have hPw0 := lt_of_le_of_ltY H.hPF hpF hwF0 hPp hpw0
  obtain ⟨hcanF, hcanle⟩ := mcanon_le_fund0 hw
  by_cases hsζ : isSucc ζ₀ = true
  · -- 後者：定数の種 `Ψ^{ζ₀ - 1}_π(Y)`
    have e : mcanon (.Psi ζ₀ π (pred X)) π (pred X) ζ₀ = .Psi (pred ζ₀) π (pred X) := by
      unfold mcanon
      rw [ite_eq_right hζ1, ite_eq_left hsζ]
    rw [e] at hcanF hcanle
    have hpζF := wnf_pred hζF
    have hzp : Le (H.z n) (pred ζ₀) := le_of_lt_succT (H.hzF n) hpζF (by rw [succT_pred hζF hsζ]; exact h1)
    have hfp : f ∈ fr π (pred ζ₀) := by
      obtain ⟨s, hsm, hfs⟩ := (mem_fr_iff hζF).mp hf
      rw [summands_eq_dropLast_one hsζ] at hsm
      rcases List.mem_append.mp hsm with h | h
      · refine (mem_fr_iff hpζF).mpr ⟨s, ?_, hfs⟩
        unfold pred
        rwa [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hζF) x (List.dropLast_subset _ hx)]
      · rw [List.mem_singleton.mp h] at hfs
        simp [fr] at hfs
    have hPv := lt_of_le_of_ltY H.hPF hfF hcanF hPf (FWOrder.k2s hcanF f hfp)
    exact le_transY hyF hcanF hwF0
      (H.star n hcanF hPv (le_transY hxF (H.hzF n) hpζF (le_oadd_left hxF H.hPF) hzp)) hcanle
  · -- 極限
    have hf0F := fund_wnf hζF WNF.zero
    have hf0lt : Lt (fund ζ₀ .zero) ζ₀ := fund_zero_lt hζF hζ0
    have hcane := mcanon_lim (ρ := .Psi ζ₀ π (pred X)) (π := π) (A := pred X) hζF hζ0 hζ1 hsζ
    have hcane' := hcane
    rw [hcane] at hcanF hcanle
    have hx0 := H.x_le_fund n hζF h1 h2
    by_cases hPv : Lt H.P (.Psi (fund ζ₀ .zero) π (pred X))
    · exact le_transY hyF hcanF hwF0 (H.star n hcanF hPv hx0) hcanle
    · -- 素の 0 番目が種未満：種 `p` の挿入
      have hvP : Lt (.Psi (fund ζ₀ .zero) π (pred X)) H.P := by
        rcases le_of_not_ltY H.hPF hcanF hPv with e | h
        · exfalso
          have e' := (Tm.Psi.inj e).1
          rw [e'] at hf0lt
          exact Lt.asymmY hζF H.hpF hζμ hf0lt
        · exact h
      have hvp := lt_of_lt_of_leY hcanF H.hPF hpF hvP hPp
      obtain ⟨⟨pre', L, r⟩, hsp⟩ := splitGtD_some_of_le H.hπF H.hπt.principal hζF hpF
        (Or.inr (lt_transY H.hπF H.hKF hζF H.hπK hKζ)) hpπ
      obtain ⟨hr', ⟨rest', hsum'⟩, hpL⟩ := splitGtD_sums hζF ⟨[], by simp⟩ hsp
      subst hr'
      have hNζ : NFL (pre' ++ L :: rest') := hsum' ▸ nfl_summands hζF
      have hLm : L ∈ summands ζ₀ := by
        rw [hsum']
        exact List.mem_append_right _ List.mem_cons_self
      have hLN := hNζ.1 L (List.mem_append_right _ List.mem_cons_self)
      have hLF := hLN.1
      have hrest : ∀ s, s ∈ rest' → Le s p :=
        splitGtD_rest_le hsp hNζ (by rw [info_sums_fst, hsum']) hpF
      have hrestF : ∀ s, s ∈ rest' → WNF s := fun s hs' =>
        (hNζ.1 s (List.mem_append_right _ (List.mem_cons_of_mem _ hs'))).1
      have hrestK : ∀ s, s ∈ rest' → Lt s (.K (lev π)) := fun s hs' =>
        lt_of_le_of_ltY (hrestF s hs') hpF H.hKF (hrest s hs') (lt_transY hpF H.hπF H.hKF hpπ H.hπK)
      have hpreN' := nfl_append_left hNζ
      have hpreF' := wnf_ofSummands hpreN'
      have hL1 : L ≠ .one := fun e => by
        rw [e] at hpL
        have h3 := lt_oneY hpF hpL
        rw [h3] at hPp
        rcases hPp with h | h
        · cases h
        · exact not_lt_zero _ h
      obtain ⟨hLd0, hLd1⟩ := dom_ne_of_principal hLF hLN.2 hL1
      -- 列の 0 番目
      obtain ⟨z', hz'e, hz'le⟩ := idx_first_ge (τ := π) (Y := pred X) (ceil := .Psi ζ₀ π (pred X))
        hpreF' hLF hLd0 hLd1 hpF hk hpk
      have hfirst : fund (.Psi .zero (.Psi ζ₀ π (pred X)) a) .zero = .Psi z' π (pred X) := by
        rw [fund_psi0_first hw, cs_floor hw hs hv, hp, ← hz'e]
        have e1 : (info (.Psi ζ₀ π (pred X))).fam =
          .psi ζ₀ (info ζ₀).sums π (info π).fam (pred X) (info (pred X)).sums := rfl
        have hs0 : ((mkApp (.Psi ζ₀ π (pred X)) (.idx π (pred X)) (preT (info ζ₀).sums) (lastT (info ζ₀).sums)
            (lastS (info ζ₀).sums) .zero .zero).getD .none).first = .Psi (fund ζ₀ .zero) π (pred X) := by
          rw [← hcane']
          unfold mcanon s0Of
          rw [ite_eq_right hζ1, ite_eq_right hsζ]
        have hb1 : ltB p (.Psi (fund ζ₀ .zero) π (pred X)) = false :=
          Bool.eq_false_iff.mpr fun h => Lt.asymmY hpF hcanF (ltB_iff.mp h) hvp
        have hb2 : Tm.Psi (fund ζ₀ .zero) π (pred X) ≠ p := fun e => by
          rw [e] at hvp
          exact Lt.irrefl _ hvp
        rw [e1]
        unfold famSeq mahloSeq
        rw [ite_eq_right hζ1, ite_eq_right hsζ]
        dsimp only
        rw [hs0, hb1, ite_eq_right (by simp), ite_eq_right hb2, hsp]
        dsimp only
        rw [mkApp_idx (Or.inr (ltB_iff.mpr hpL))]
      rw [hfirst] at hPw0 hwF0 ⊢
      refine H.star n hwF0 hPw0 (le_transY hxF (wnf_oadd hpreF' (fund_wnf hLF WNF.zero)) hwF0.psi.xiF ?_ hz'le)
      -- `x_n ≤ pre' ⊕ L[0]`
      have hxbig : ∀ u, u ∈ summands (H.x n) → Le (.K (lev π)) u := fun u hu => by
        rw [H.hsx n] at hu
        exact H.hAbig n u hu
      have hζe : ζ₀ = ofSummands (pre' ++ L :: rest') := by rw [← hsum', ofSummands_summands _ hζF]
      have hL0F := fund_wnf hLF WNF.zero
      by_cases hLπ : Lt L π
      · have h3 := big_le_init H.hKF hxF hxbig (L :: rest') pre' hNζ (fun u hu => by
          rcases List.mem_cons.mp hu with e | h
          · rw [e]
            exact lt_transY hLF H.hπF H.hKF hLπ H.hπK
          · exact hrestK u h) (by rw [← hζe]; exact Or.inr hxζ)
        exact le_transY hxF hpreF' (wnf_oadd hpreF' hL0F) h3 (le_oadd_left hpreF' hL0F)
      · have hKL : Le (.K (lev π)) L :=
          ge_K_of_inC_mi H.hπF H.hπt H.hπO hLF (inC_of_mem_summands hζF hk.psi.mC hLm)
            (le_of_not_ltY hLF H.hπF hLπ)
        have hN2 : NFL ((pre' ++ [L]) ++ rest') := by simpa using hNζ
        have hNhi := nfl_append_left hN2
        have hhiF := wnf_ofSummands hNhi
        have hhis : summands (ofSummands (pre' ++ [L])) = pre' ++ [L] := summands_ofSummands _ (nfl_principal hNhi)
        have hζe2 : ζ₀ = ofSummands ((pre' ++ [L]) ++ rest') := by rw [hζe]; simp
        have h3 := big_le_init H.hKF hxF hxbig rest' (pre' ++ [L]) hN2 hrestK (by rw [← hζe2]; exact Or.inr hxζ)
        have hhif : fund (ofSummands (pre' ++ [L])) .zero = oadd (ofSummands pre') (fund L .zero) :=
          fund_of_summands_last pre' hhiF hhis
        rcases h3 with h3 | h3
        · -- `ζ₀ = x_n ⊕ tail`（`tail > P`）：`tail[0] ≥ P` から素の 0 番目が種を越える
          exfalso
          have hNr := nfl_append_right hN2
          have htF := wnf_ofSummands hNr
          have hζt : ζ₀ = oadd (H.x n) (ofSummands rest') := by
            rw [h3, ← ofSummands_append_eq hN2]
            exact hζe2
          have hts : summands (ofSummands rest') = rest' := summands_ofSummands _ (nfl_principal hNr)
          have hPt : Lt H.P (ofSummands rest') := by
            have h4 := h1
            rw [hζt] at h4
            exact lt_of_oadd_lt hxF H.hPF htF h4
          have hty : Lt (ofSummands rest') (.Psi (H.z n) π (pred X)) :=
            lt_prin_of_summands htF hyF rfl fun s hs' => by
              rw [hts] at hs'
              exact lt_of_le_of_ltY (hrestF s hs') hpF hyF (hrest s hs') hpy
          have hPt0 := H.seed_lbi n _ htF hPt (Or.inr hty)
          have ht0 : ofSummands rest' ≠ .zero := ne_zero_of_lt hPt
          have ht0F := fund_wnf htF WNF.zero
          have hNA : NFL (H.A n) := nfl_append_left (H.hAN n)
          have hgeA : ∀ s, s ∈ H.A n → ∀ u, WNF u → Lt u (.K (lev π)) → Le u s := fun s hs' u huF huK =>
            Or.inr (lt_of_lt_of_leY huF H.hKF (hNA.1 s hs').1 huK (H.hAbig n s hs'))
          have hf0 : fund ζ₀ .zero = oadd (ofSummands (H.A n)) (fund (ofSummands rest') .zero) := by
            rw [hζt, H.hxe n]
            exact fund_oadd_pre hNA htF ht0 fun s hs' u hu => by
              rw [hts] at hu
              exact hgeA s hs' u (hrestF u hu) (hrestK u hu)
          have ht0le : Le (fund (ofSummands rest') .zero) (ofSummands rest') := fund_zero_le htF
          have ht0π : Lt (fund (ofSummands rest') .zero) π :=
            lt_of_le_of_ltY ht0F htF H.hπF ht0le (lt_transY htF hyF H.hπF hty hyπ)
          have hC : inC (fund ζ₀ .zero) (pred X) (.Psi (fund ζ₀ .zero) π (pred X)) = true :=
            inC_of_fr_lt hf0F H.hπF hcanF H.hYF H.hYF hcanF.psi.Cxi (Or.inr (lt_psi_targetY hcanF)) (Or.inl rfl)
              (FWOrder.k2s hcanF)
          have hC2 : inC (fund (ofSummands rest') .zero) (pred X) (.Psi (fund ζ₀ .zero) π (pred X)) = true := by
            refine (inC_iff_summands ht0F).mpr fun s hs' => (inC_iff_summands hf0F).mp hC s ?_
            rw [hf0, summands_oadd_le hNA ht0F fun s' hs'' u hu => hgeA s' hs'' u ((nfl_summands ht0F).1 u hu).1
              (lt_transY ((nfl_summands ht0F).1 u hu).1 H.hπF H.hKF
                (lt_of_le_of_ltY ((nfl_summands ht0F).1 u hu).1 ht0F H.hπF (summand_le ht0F hu) ht0π) H.hπK)]
            exact List.mem_append_right _ hs'
          exact hPv (lt_of_le_of_ltY H.hPF ht0F hcanF hPt0 (coll_psiY hcanF _ ht0F hC2 ht0π))
        · -- `x_n < hi ≤ x_{n+1}`
          rw [← hhif]
          refine H.x_lbi n _ hhiF h3 ?_
          rw [H.hxe (n + 1)]
          refine big_le_init H.hKF hhiF (fun u hu => ?_) [H.P] _ (H.hAN (n + 1)) (fun u hu => by
            rw [List.mem_singleton.mp hu]
            exact H.hPK) ?_
          · rw [hhis] at hu
            rcases List.mem_append.mp hu with h | h
            · exact le_transY H.hKF hLF (hpreN'.1 u h).1 hKL
                (le_of_ne_gtY hLF (hpreN'.1 u h).1 (le_of_nfl_append hNζ u h))
            · rw [List.mem_singleton.mp h]
              exact hKL
          · rw [← H.hze (n + 1)]
            refine le_transY hhiF hζF (H.hzF (n + 1)) ?_ h2
            rw [hζe2, ofSummands_append_eq hN2]
            exact le_oadd_left hhiF (wnf_ofSummands (nfl_append_right hN2))

/-! ### 鎖と梯子 -/

/-- 鎖の目標への崩壊は `t[n]` を越える -/
theorem y_push (H : OIdx π X R pre rest) (n : Nat) {ξ y ζ₀ τ : Tm}
    (h : MChainZ π (pred X) ξ y ζ₀ (pred X) τ) (hyk : Lt (.Psi (H.z n) π (pred X)) (.Psi ζ₀ π (pred X))) :
    WNF τ → ∀ s g, WNF (.Psi s τ g) → Lt (.Psi (H.z n) π (pred X)) (.Psi s τ g) := by
  have hk := h.top_info.2.1
  have hPk := lt_transY H.hPF (H.hyF n) hk (H.hPy n) hyk
  -- `mi π` の加数は閉包に入る
  have hμC : ∀ g d, WNF d → inC π g d = true → Lt d π → inC (mi π) g d = true := fun g d hdF hC hdπ =>
    inC_mi_of H.hπt (Lt.asymmY hdF H.hπF hdπ) hC
  have hP : ∀ κ, MChainZ π (pred X) ξ y ζ₀ (pred X) κ → WNF κ → ∀ s g, WNF (.Psi s κ g) → Lt H.P (.Psi s κ g) :=
    fun κ hch hκF => (chainZ_push2 H.hPF (fun s κ g _ hv hYg hπC hYC hvπ =>
      inC_psi_iff.mpr (Or.inr ⟨hπC, inC_pred_of H.hμF (hμC g _ hv hπC hvπ), hYC, hYg⟩)) hPk hch hκF).2
  intro hτF
  refine (chainZ_push2 (H.hyF n) (fun s κ g hch hv hYg hπC hYC hvπ => ?_) hyk h hτF).2
  have hPv := hP κ hch hv.psi.piF s g hv
  have hgF := hv.psi.aF
  refine inC_psi_iff.mpr (Or.inr ⟨hπC, ?_, hYC, hYg⟩)
  have hμ : ∀ u, u ∈ summands (mi π) → inC u g (.Psi s κ g) = true := fun u hu =>
    inC_of_mem_summands H.hμF (hμC g _ hv hπC hvπ) hu
  refine inC_oadd (H.hxF n) H.hPF (inC_oadd H.hpreF (H.hg n).1 ((inC_ofSummands pre).mpr fun u hu => hμ u ?_) ?_)
    (WFY.inC_of_ltY _ H.hPF hv hPv)
  · rw [H.hsum]
    exact List.mem_append_left _ hu
  · exact (seqI_dom_nat H.hRF H.hdR).1.ub g _ n hgF hv (hμ R H.hRm)

/-- 鎖の目標への極小な崩壊 `w = Ψ^0_ρ(a)` は `t[n] ≤ w[0]` -/
theorem other (H : OIdx π X R pre rest) (n : Nat) {ξ ζ₀ ρ a : Tm}
    (hch : MChainZ π (pred X) ξ (.Psi (H.z n) π (pred X)) ζ₀ (pred X) ρ) (hw : WNF (.Psi .zero ρ a))
    (h1 : Lt (H.z n) ζ₀) (h2 : Le ζ₀ (H.z (n + 1)))
    (hmin : MinOver (.Psi (H.z n) π (pred X)) (.Psi .zero ρ a)) :
    Le (.Psi (H.z n) π (pred X)) (fund (.Psi .zero ρ a) .zero) := by
  have hyF := H.hyF n
  have hρF := hw.psi.piF
  have haF := hw.psi.aF
  have hyk := hch.top_info.2.2.1
  have hf := fund_wnf hw WNF.zero
  have hpush := H.y_push n hch hyk hρF
  have ha0 : a ≠ .zero := by
    obtain ⟨-, hca⟩ := chain_arg hch.toM _ _ hw
    exact ne_zero_of_lt hca
  by_cases hs : isSucc a = true
  · by_cases hv : validR ρ (pred a) = true
    · obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
      exact le_transY hyF hq hf (Or.inr (hpush _ _ hq)) hle
    · have hv' : validR ρ (pred a) = false := by simpa using hv
      cases hch with
      | top h0 _ _ _ _ => exact H.base n hw hs hv' h1 h2 hyk hmin
      | @step ζ κ c h0 _ hch' =>
        obtain ⟨hb, hle⟩ := fund0_ge_floor hw
        exact le_transY hyF hb hf (Or.inr (H.y_push n hch' hyk hρF.psi.piF _ _ hb)) hle
  · have hm := mkApp_plain_ne_none haF ha0 hw.psi (ceil := ρ) (r := lastS (info a).sums)
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp hm
    obtain ⟨hs0F, A', hA'⟩ := plain_first_wnf hw ha0 hs hs0
    have hle := plain_le_first hw ha0 hs hs0
    rw [hA'] at hs0F hle
    exact le_transY hyF hs0F hf (Or.inr (hpush _ _ hs0F)) hle

/-- 梯子の段 -/
theorem step_lbi (H : OIdx π X R pre rest) (n : Nat) :
    LBI (.Psi (H.z n) π (pred X)) (.Psi (H.z (n + 1)) π (pred X)) := by
  have hyF := H.hyF n
  have hy'F := H.hyF (n + 1)
  have hπF := H.hπF
  have hy'π : Lt (.Psi (H.z (n + 1)) π (pred X)) π := lt_psi_targetY hy'F
  have hz'0 : H.z (n + 1) ≠ .zero := by
    intro e
    have h1 := le_oadd_right (H.hxF (n + 1)) H.hPF
    rw [show oadd (H.x (n + 1)) H.P = .zero from e] at h1
    rcases h1 with h1 | h1
    · cases h1
    · exact not_lt_zero _ h1
  have hz'C : ∀ d, WNF d → Lt (.Psi (H.z n) π (pred X)) d → inC (H.z (n + 1)) (pred X) d = true := fun d hdF hy =>
    H.z_inC (n + 1) hdF (lt_transY H.hPF hyF hdF (H.hPy n) hy)
  have hR : RegLB (.Psi (H.z n) π (pred X)) (.Psi (H.z (n + 1)) π (pred X)) := by
    intro w hw hreg h1 h2
    rw [← H.nat_eq n] at h1 ⊢
    rw [← H.nat_eq (n + 1)] at h2
    exact lt_base_of_interval H.ht H.hd n hw hreg h1 h2
  refine lbi_of_min hyF rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy'F hπF h2 hy'π
  rcases min_shape_gen hyF hw hwp h1 hwπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨m, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨m, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2)
  · by_cases hρ : ρ = π
    · rw [hρ] at hw h1 h2 hmin
      exact (idx_same_absurd hyF hy'F hw hz'0 hz'C h1 h2 hmin).elim
    · obtain ⟨ζ₀, hch, h3, h4⟩ := idx_other_data hyF hy'F H.hπO (idxC4_gen hyF) hz'C hw hρ h1 h2 hmin
      exact H.other n hch hw h3 h4 hmin

end OIdx

theorem succIdxRest15_holds : SuccIdxRest15 := by
  intro π X pre rest R ht hs hval hmi hsμ hsum hr hKR hRS hdR hPF he hsub
  have H : OIdx π X R pre rest := ⟨ht, hs, hval, hmi, hsμ, hsum, hr, hKR, hRS, hdR, hPF, he, hsub⟩
  refine ladL_of_nat fun _ n => ?_
  rw [H.nat_eq n, H.nat_eq (n + 1)]
  exact H.step_lbi n

/-- 全体の帰着（後者の引数の Mahlo 添字の塔 `SuccIdxRest` が全て終わった後の葉） -/
theorem ladderLB_of_leaves235 (hI : InnerLadRest5) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hFL : FloorXiLimRest14) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves234 hI hD hS hSA hSD succIdxRest15_holds hFL hFM

end RTKA.Fund
