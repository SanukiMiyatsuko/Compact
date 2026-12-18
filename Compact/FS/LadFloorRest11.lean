import Compact.FS.LadFloorRest10

/-! `FloorXiLimRest10` の場合 B（種 `p` が最後の加数 `R` の前線の奥）では `p < R` なので分割は `R` で行われ、
`R` は ω 型で、隙間により `p < R[0]`。 -/

namespace RTKA.Fund

open Tm W

/-- `K_m` についての前線の元は項以下 -/
theorem fr_K_le {m : Nat} (hm : 1 ≤ m) : ∀ x, WNF x → ∀ f, f ∈ fr (.K m) x → Le f x := by
  have hKF := WNF.K' hm
  intro x
  induction x with
  | zero | one | K _ => intro _ f h; simp [fr] at h
  | plus a b iha ihb =>
    intro hx f h
    obtain ⟨haF, hbF, -, -⟩ := hx.plus
    rw [fr, List.mem_append] at h
    have hfF : WNF f := hx.of_mem_subs (fr_spec (by rw [fr, List.mem_append]; exact h)).1
    rcases h with h | h
    · exact Or.inr (lt_of_le_of_ltY hfF haF hx (iha haF f h) (lt_plus_leftY hx))
    · exact Or.inr (lt_of_le_of_ltY hfF hbF hx (ihb hbF f h) (lt_plus_rightY hx))
  | Om a iha =>
    intro hx f h
    obtain ⟨haF, -, hlt⟩ := hx.om
    rw [fr] at h
    have hfF : WNF f := haF.of_mem_subs (fr_spec h).1
    exact Or.inr (lt_of_le_of_ltY hfF haF hx (iha haF f h) hlt)
  | Xi n a _ =>
    intro hx f h
    by_cases h1 : Lt (.Xi n a) (.K m)
    · rw [fr, if_pos h1, List.mem_singleton] at h
      exact Or.inl h
    · have hfF : WNF f := hx.of_mem_subs (fr_spec h).1
      exact Or.inr (lt_of_lt_of_leY hfF hKF hx (fr_spec h).2 (le_of_not_ltY hx hKF h1))
  | Psi s π a _ _ _ =>
    intro hx f h
    by_cases h1 : Lt (.Psi s π a) (.K m)
    · rw [fr, if_pos h1, List.mem_singleton] at h
      exact Or.inl h
    · have hfF : WNF f := hx.of_mem_subs (fr_spec h).1
      exact Or.inr (lt_of_lt_of_leY hfF hKF hx (fr_spec h).2 (le_of_not_ltY hx hKF h1))

/-- 場合 B の形：分割は最後の加数 `R` で行われ、`R` は ω 型、種は `R[0]` 未満 -/
theorem floor_B_shape {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R])
    (hd : (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega)
    {p : Tm} {pre₂ : List Tm} {R₂ : Tm} {r₂ : SeqD}
    (hsp : splitGtD p (info q).sums = some (pre₂, R₂, r₂))
    (he : (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p)
    (hpR : p ≠ R) (hRK : R ≠ .K m) (hRS : R ≠ succK m) (hsp' : ¬ PSpine (.K m) R) (hpu : p ∈ fr (.K m) R) :
    R₂ = R ∧ pre₂ = pre ∧ r₂ = (info R).seq ∧ dom R = .omega ∧ Lt p (fund R .zero) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRP := summands_WNF _ hqF R hRm
  have hRF := hRP.1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have hpR' : Lt p R := by
    rcases fr_K_le hm R hRF p hpu with e | h
    · exact absurd e hpR
    · exact h
  obtain ⟨hR₂, hpre₂⟩ := floor_split_lt hqF hsum hsp hpF hpR'
  subst hR₂ hpre₂
  have hr₂ : r₂ = (info R₂).seq := by
    obtain ⟨L, rest, hys, -, -, -, -⟩ := splitGtD_spec hsp
    exact coh_sums q (R₂, r₂) (by rw [hys]; simp)
  subst hr₂
  obtain ⟨-, -, -, -, hpR₂, -, -⟩ := splitGtD_spec hsp
  have hv : vTail (.Xi m q) m q p = .app (.Xi m q) (.xi m) pre₂ R₂ (info R₂).seq p .zero := by
    unfold vTail
    rw [hsp]
    dsimp only
    rw [mkApp_xi (Or.inr hpR₂)]
  have hdR : dom R₂ = .omega := by
    cases e : dom R₂ with
    | zero =>
      exfalso
      have h0 := hRP.2
      rw [(dom_eq_zero_iff hRF).mp e] at h0
      simp [isPrincipal] at h0
    | one =>
      exfalso
      have h1 := (dom_eq_one_iff hRF).mp e
      rw [isSucc_principal hRP.2] at h1
      have : R₂ = .one := by simpa using h1
      exact hs (isSucc_of_one_mem hqF (this ▸ hRm))
    | omega => rfl
    | big σ =>
      exfalso
      cases hl : ltB σ (.Xi m q) with
      | true =>
        rw [he, hv, app_dom_big_lt (show (info R₂).seq.dom = .big σ from e) hl] at hd
        cases hd
      | false =>
        exact hsp' (ksp_of_summand hρ hRm hRK hRS e hl).2
  refine ⟨rfl, rfl, rfl, hdR, ?_⟩
  exact gap_first hRF hRP.2 (by rw [hdR]; intro e; cases e) (by rw [hdR]; intro e; cases e)
    (fr_spec hpu).1 hpR hpR'

/-- 底の場合（`q` 極限）の残り：`FloorXiLimRest10` の場合 B に分割の位置、`R` の型、隙間の情報を加えたもの -/
def FloorXiLimRest11 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      ((p = R ∧ summands q = pre₂ ++ [R₂, p] ∧
          (dom R₂ = .omega ∨ R₂ = .K m ∨ R₂ = succK m ∨ PSpine (.K m) R₂) ∧
          ¬ (∃ V, p = .Xi m V ∧ (dom R₂ = .omega ∨ R₂ = .K m ∨ (PSpine (.K m) R₂ ∧ Tm.Xi m V ∉ subs R₂))) ∧
          (p ∈ subs R₂ → ∃ g, g ∈ fr (.K m) R₂ ∧ p ∈ subs g ∧ g ≠ p ∧ Lt g (s0X (.Xi m q) m q).first)) ∨
        (p ≠ R ∧ R₂ = R ∧ pre₂ = pre ∧ r₂ = (info R).seq ∧ dom R = .omega ∧ p ∈ fr (.K m) R ∧
          Lt p (fund R .zero) ∧ ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)))) →
      LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest10_of (h : FloorXiLimRest11) : FloorXiLimRest10 := by
  intro m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he hc
  refine h m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he ?_
  rcases hc with hA | ⟨hpR, hRK, hRS, hsp', hpu, hR⟩
  · exact Or.inl hA
  · obtain ⟨h1, h2, h3, h4, h5⟩ := floor_B_shape ht hs hsum hd hsp he hpR hRK hRS hsp' hpu
    exact Or.inr ⟨hpR, h1, h2, h3, h4, hpu, h5, hR⟩

/-- 全体の帰着（場合 B の形を絞った後の 8 個の葉） -/
theorem ladderLB_of_leaves94 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest11) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves93 hI hD hS hSA hSD hSI (floorXiLimRest10_of hFL) hFM

end RTKA.Fund
