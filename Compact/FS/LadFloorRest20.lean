import Compact.FS.LadFloorRest19

/-! 添字の条件 `IdxC4` の一般の証明。

* `inC_lift_mi`：`Ω` でない目標 `κ` について、`x ∈ C(m(κ), κ)` で `x < g ≤ K_{lev κ}⁺` なら `x ∈ C(g, κ)`
  （`κ` 以上の節点は `K_{lev κ}` 以上で（閉包の性質）、`Ω` の不動点なら `K_{lev κ}⁺` を超えて矛盾、
  `Ψ^0_{Ω_c}(δ)` なら `δ`・`c` はその節点未満）。
* `idxC4_gen`：`Ψ^ξ_π(A)` の添字の条件 `IdxC4 π ξ (Ψ^ξ_π(A))` は常に成り立つ。
* `FloorBSeedD6` を閉じ、`ladderLB_of_leaves104`。 -/

namespace RTKA.Fund

open Tm W

theorem succK_le_succK {a b : Nat} (h : a ≤ b) : Le (succK a) (succK b) := by
  rcases Nat.lt_or_ge a b with h' | h'
  · exact Or.inr (lt_of_lev_lt' (by show a + 1 < b + 1; omega))
  · have : a = b := by omega
    subst this
    exact Or.inl rfl

/-- `κ` 以上の節点の矛盾：`x ∈ C(m(κ), κ)`、`κ ≤ x`、`x` が `Ω` の不動点なら `x ≥ K_{lev κ}⁺` -/
theorem K_le_of_mi {κ x : Tm} (hκ : WNF κ) (ht : IsTgt κ) (hno : ∀ c, κ ≠ .Om c) (hx : WNF x)
    (hC : inC x (mi κ) κ = true) (hn : ¬ Lt x κ) (hxK : ∀ m, x ≠ .K m) : Lt (.K (lev κ)) x := by
  have hm : 1 ≤ lev κ := lev_posY hκ (by
    intro e; subst e
    rcases ht with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨ζ, κ', b, e, -⟩ <;> cases e)
  have hKF := WNF.K' hm
  have h1 : ¬ Lt x (.K (lev κ)) := fun h =>
    hn (closure_mi _ κ (Nat.le_refl _) hκ ht hno x hx hC h)
  rcases le_of_not_ltY hx hKF h1 with e | h
  · exact absurd e.symm (hxK _)
  · exact h

theorem inC_lift_mi : ∀ (n : Nat) (x : Tm), x.size ≤ n → WNF x →
    ∀ {κ g : Tm}, WNF κ → IsTgt κ → (∀ c, κ ≠ .Om c) → WNF g →
      inC x (mi κ) κ = true → Lt x g → Le g (succK (lev κ)) → inC x g κ = true := by
  intro n
  induction n with
  | zero =>
    intro x h
    have := Tm.size_pos x
    omega
  | succ n ih =>
    intro x hsz hx κ g hκ ht hno hg hC hxg hgS
    have hm : 1 ≤ lev κ := lev_posY hκ (by
      intro e; subst e
      rcases ht with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨ζ, κ', b, e, -⟩ <;> cases e)
    have hSF := WNF.succK hm
    have hOFc : IsOF x → ¬ Lt x κ → False := by
      intro hof hn'
      have hxK : ∀ m, x ≠ .K m := by
        intro m e; subst e
        rcases hof with ⟨n, a, e⟩ | ⟨ξ, π, a, e, -, -⟩ <;> cases e
      have h1 := K_le_of_mi hκ ht hno hx hC hn' hxK
      have h2 := succK_lt_of_OF hm hof hx h1
      have h3 := lt_of_lt_of_leY hSF hg hSF (lt_transY hSF hx hg h2 hxg) hgS
      exact Lt.irrefl _ h3
    cases x with
    | zero => exact inC_zero _ _
    | one => exact inC_one _ _
    | K k => exact inC_K _ _ _
    | plus a b =>
      have hP := hx.plus
      rw [inC_plus, Bool.and_eq_true] at hC ⊢
      simp only [Tm.size] at hsz
      refine ⟨ih a (by omega) hP.1 hκ ht hno hg hC.1
          (lt_transY hP.1 hx hg (lt_plus_leftY hx) hxg) hgS,
        ih b (by omega) hP.2.1 hκ ht hno hg hC.2
          (lt_transY hP.2.1 hx hg (lt_plus_rightY hx) hxg) hgS⟩
    | Om e =>
      have hO := hx.om
      rw [inC_om] at hC ⊢
      simp only [Tm.size] at hsz
      have heO : Lt e (.Om e) := hO.2.2
      exact ih e (by omega) hO.1 hκ ht hno hg hC (lt_transY hO.1 hx hg heO hxg) hgS
    | Xi k a =>
      rw [inC_xi_iff] at hC ⊢
      by_cases hn' : Lt (.Xi k a) κ
      · exact Or.inl hn'
      · exact (hOFc (Or.inl ⟨k, a, rfl⟩) hn').elim
    | Psi s k δ =>
      rw [inC_psi_iff] at hC ⊢
      by_cases hn' : Lt (.Psi s k δ) κ
      · exact Or.inl hn'
      · right
        rcases hC with h | ⟨hkC, hsC, hδC, hδm⟩
        · exact absurd h hn'
        have hP := hx.psi
        by_cases hkO : ∃ c, k = .Om c
        · obtain ⟨c, rfl⟩ := hkO
          simp only [Tm.size] at hsz
          have hs0 : s = .zero := lt_oneY hP.xiF hP.mlt
          subst hs0
          have hxK : ∀ m, Tm.Psi .zero (.Om c) δ ≠ .K m := fun m e => by cases e
          have hKx := K_le_of_mi hκ ht hno hx (by rw [inC_psi_iff]; exact Or.inr ⟨hkC, hsC, hδC, hδm⟩) hn' hxK
          have hOF := hP.piF
          have hcF := hOF.om.1
          have hKO : Lt (.K (lev κ)) (.Om c) :=
            lt_transY (WNF.K' hm) hx hOF hKx (lt_psi_targetY hx)
          have hKc : Lt (.K (lev κ)) c := (lt_K_omY hm hcF).mp hKO
          have hSc : Le (succK (lev κ)) (.Om c) :=
            le_om_of_leY (succT_WNF (WNF.K' hm)) hcF (succT_leY (WNF.K' hm) hcF hKc)
          have hmiF := wnf_mi hκ ht
          have hδF := hP.aF
          have hδO : Lt δ (.Om c) :=
            lt_of_lt_of_leY hδF hSF hOF (lt_of_lt_of_leY hδF hmiF hSF hδm (mi_le_succK κ hκ ht)) hSc
          have hδx : Lt δ (.Psi .zero (.Om c) δ) :=
            coll_psiY hx δ hδF (inC_arg_of_k2 hx (FWOrder.k2 hx)) hδO
          have hδg : Lt δ g := lt_transY hδF hx hg hδx hxg
          have hcx : Lt c (.Psi .zero (.Om c) δ) := FWOrder.cx hx
          rw [inC_om] at hkC ⊢
          refine ⟨ih c (by omega) hcF hκ ht hno hg hkC (lt_transY hcF hx hg hcx hxg) hgS,
            inC_zero _ _, ih δ (by omega) hδF hκ ht hno hg hδC hδg hgS, hδg⟩
        · have hkO' : ∀ c, k ≠ .Om c := fun c e => hkO ⟨c, e⟩
          exact (hOFc (IsOF.psi hx hkO') hn').elim

/-- 添字の条件 `IdxC4 π ξ (Ψ^ξ_π(A))` は常に成り立つ -/
theorem idxC4_gen {ξ π A : Tm} (hy : WNF (.Psi ξ π A)) : IdxC4 π ξ (.Psi ξ π A) := by
  intro ζ κ c hk hπκ hζξ hfs
  have hπF := hy.psi.piF
  have hξF := hy.psi.xiF
  have hζF := hk.psi.xiF
  have hκF := hk.psi.piF
  by_cases hom : ∃ d, κ = .Om d
  · obtain ⟨d, rfl⟩ := hom
    have h0 : ζ = .zero := lt_oneY hζF hk.psi.mlt
    rw [h0]
    exact inC_zero _ _
  · have hno : ∀ d, κ ≠ .Om d := fun d e => hom ⟨d, e⟩
    have hl : lev π ≤ lev κ := by
      rcases hπκ with e | h
      · rw [e]
        exact Nat.le_refl _
      · exact lev_le_of_lt_gen h
    have hm : 1 ≤ lev π := lev_posY hπF (by intro e; subst e; exact absurd hy.psi.tgt (by
      intro h; rcases h with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨ζ, κ', b, e, -⟩ <;> cases e))
    have hmiF := wnf_mi hπF hy.psi.tgt
    have hξS : Le ξ (succK (lev κ)) :=
      Or.inr (lt_of_lt_of_leY hξF hmiF (WNF.succK (by omega)) hy.psi.mlt
        (le_transY hmiF (WNF.succK hm) (WNF.succK (by omega)) (mi_le_succK π hπF hy.psi.tgt)
          (succK_le_succK hl)))
    have hC : inC ζ ξ κ = true :=
      inC_lift_mi _ ζ (Nat.le_refl _) hζF hκF hk.psi.tgt hno hξF hk.psi.mC hζξ hξS
    exact inC_of_fr_lt hζF hκF hy hξF hξF hC
      (Or.inr (lt_of_lt_of_leY hy hπF hκF (lt_psi_targetY hy) hπκ)) (Or.inl rfl) hfs

theorem floorBSeedD6 : FloorBSeedD6 := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    σ κ b hpe hl hκ hfκ hfrR hp0f
  subst hpe
  have hqF := ht.psi.piF.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF (.Psi σ κ b) := hRF.of_mem_subs (fr_spec hpu).1
  exact idxC4_gen hpF

theorem ladderLB_of_leaves104 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBN : FloorBSeedN) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves103 hI hD hS hSA hSD hSI hFL floorBSeedD6 hFBN hFM

end RTKA.Fund
