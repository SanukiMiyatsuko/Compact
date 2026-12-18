import Compact.FS.LadFloorRest9

/-! `FloorXiLimRest9` の場合 A（種 `p` が最後の加数）で、`p` が直前の加数 `R₂` の部分項なら、
`p` を覆う `R₂` の前線の元（`Ξ_m(q)` について）は `K_m` についての前線の元でもあり、最初の近似未満。
よって `p` はその元と異なり、その元の中に埋まっている。 -/

namespace RTKA.Fund

open Tm W

/-- 部分項の節 `p < R` は `R` についての前線のある元の中にある -/
theorem fr_coverN {R p : Tm} (hn : (∃ m a, p = .Xi m a) ∨ ∃ s π a, p = .Psi s π a) (hpR : Lt p R) :
    ∀ x, p ∈ subs x → ∃ g, g ∈ fr R x ∧ p ∈ subs g := by
  intro x
  induction x with
  | zero | one | K _ =>
    intro h
    simp [subs] at h
    rcases hn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases h
  | plus a b iha ihb =>
    intro h
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with e | h | h
    · rcases hn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases e
    · obtain ⟨g, hg, hpg⟩ := iha h
      exact ⟨g, by rw [fr, List.mem_append]; exact Or.inl hg, hpg⟩
    · obtain ⟨g, hg, hpg⟩ := ihb h
      exact ⟨g, by rw [fr, List.mem_append]; exact Or.inr hg, hpg⟩
  | Om a iha =>
    intro h
    simp only [subs, List.mem_cons] at h
    rcases h with e | h
    · rcases hn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases e
    · obtain ⟨g, hg, hpg⟩ := iha h
      exact ⟨g, by rw [fr]; exact hg, hpg⟩
  | Xi n a iha =>
    intro h
    by_cases h1 : Lt (.Xi n a) R
    · exact ⟨_, by rw [fr, if_pos h1]; exact List.mem_singleton.mpr rfl, h⟩
    · simp only [subs, List.mem_cons] at h
      rcases h with e | h
      · rw [e] at hpR
        exact absurd hpR h1
      · obtain ⟨g, hg, hpg⟩ := iha h
        exact ⟨g, by rw [fr, if_neg h1]; exact hg, hpg⟩
  | Psi s π a ihs ihp iha =>
    intro h
    by_cases h1 : Lt (.Psi s π a) R
    · exact ⟨_, by rw [fr, if_pos h1]; exact List.mem_singleton.mpr rfl, h⟩
    · simp only [subs, List.mem_cons, List.mem_append] at h
      rcases h with e | (h | h) | h
      · rw [e] at hpR
        exact absurd hpR h1
      · obtain ⟨g, hg, hpg⟩ := ihs h
        exact ⟨g, by rw [fr, if_neg h1]; simp only [List.mem_append]; exact Or.inl (Or.inl hg), hpg⟩
      · obtain ⟨g, hg, hpg⟩ := ihp h
        exact ⟨g, by rw [fr, if_neg h1]; simp only [List.mem_append]; exact Or.inl (Or.inr hg), hpg⟩
      · obtain ⟨g, hg, hpg⟩ := iha h
        exact ⟨g, by rw [fr, if_neg h1]; simp only [List.mem_append]; exact Or.inr hg, hpg⟩

/-- 場合 A で種が直前の加数の部分項なら、それを覆う前線の元は種と異なり最初の近似未満 -/
theorem floor_A_cover {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre₂ : List Tm} {R₂ p : Tm} (hsum : summands q = pre₂ ++ [R₂, p])
    (hp : maxL (frB (.Xi m q) (.Xi m q)) = some p) (hlt : Lt (s0X (.Xi m q) m q).first p)
    (hpR : p ∈ subs R₂) :
    ∃ g, g ∈ fr (.K m) R₂ ∧ p ∈ subs g ∧ g ≠ p ∧ Lt g (s0X (.Xi m q) m q).first := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  obtain ⟨hfirst, hsF1⟩ := s0_first_xi hρ hs
  rw [hfirst] at hlt ⊢
  have hpm : p ∈ fr (.Xi m q) q := by
    have := maxL_mem hp
    rw [frB_eq_fr, fr, if_neg (Lt.irrefl _)] at this
    exact this
  have hpF : WNF p := hqF.of_mem_subs (fr_spec hpm).1
  have hpq : Lt p (.Xi m q) := (fr_spec hpm).2
  have hQ : summands q = (pre₂ ++ [R₂]) ++ [p] := by rw [hsum]; simp
  have hR₂m : R₂ ∈ summands q := by rw [hsum]; simp
  have hR₂s : R₂ ∈ subs q := mem_subs_of_mem_summands hR₂m
  obtain ⟨g, hg, hpg⟩ := fr_coverN (fr_node hpm) hpq R₂ hpR
  obtain ⟨u, hu, hgu⟩ := fr_lift R₂ (fun v hv h => lt_transY (hqF.of_mem_subs (subs_trans hR₂s hv)) hρ hKF h hρK) g hg
  have huq : Lt u (.Xi m q) := FWOrder.k2x hρ u ((mem_fr_iff hqF).mpr ⟨R₂, hR₂m, hu⟩)
  have hgu' : g = u := by
    rcases hgu with e | ⟨h1, -⟩
    · exact e
    · exact absurd huq h1
  subst hgu'
  have hgF : WNF g := hqF.of_mem_subs (subs_trans hR₂s (fr_spec hu).1)
  have hg1 := floor_pre_fr_lt ht hs hQ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) hu
  refine ⟨g, hu, hpg, ?_, hg1⟩
  rintro rfl
  exact Lt.asymmY hsF1 hpF hlt hg1

/-- 底の場合（`q` 極限）の残り：`FloorXiLimRest9` の場合 A に、種が `R₂` の部分項ならそれを覆う前線の元の情報を加えたもの -/
def FloorXiLimRest10 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      ((p = R ∧ summands q = pre₂ ++ [R₂, p] ∧
          (dom R₂ = .omega ∨ R₂ = .K m ∨ R₂ = succK m ∨ PSpine (.K m) R₂) ∧
          ¬ (∃ V, p = .Xi m V ∧ (dom R₂ = .omega ∨ R₂ = .K m ∨ (PSpine (.K m) R₂ ∧ Tm.Xi m V ∉ subs R₂))) ∧
          (p ∈ subs R₂ → ∃ g, g ∈ fr (.K m) R₂ ∧ p ∈ subs g ∧ g ≠ p ∧ Lt g (s0X (.Xi m q) m q).first)) ∨
        (p ≠ R ∧ R ≠ .K m ∧ R ≠ succK m ∧ ¬ PSpine (.K m) R ∧ p ∈ fr (.K m) R ∧
          ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)))) →
      LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest9_of (h : FloorXiLimRest10) : FloorXiLimRest9 := by
  intro m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he hc
  refine h m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he ?_
  rcases hc with ⟨hpR, hsum2, hdR, hx⟩ | hB
  · exact Or.inl ⟨hpR, hsum2, hdR, hx, fun hpR₂ => floor_A_cover ht hs hsum2 hp hlt hpR₂⟩
  · obtain ⟨hpR, hRK, hRS, hsp', u, hu, -, hpu⟩ := hB
    have hpu' : p ∈ fr (.K m) R := by
      rcases hpu with rfl | ⟨h1, -⟩
      · exact hu
      · exfalso
        have hρ := ht.psi.piF
        have hRm : R ∈ summands q := by rw [hsum]; simp
        exact h1 (FWOrder.k2x hρ u ((mem_fr_iff hρ.xi.2.1).mpr ⟨R, hRm, hu⟩))
    refine Or.inr ⟨hpR, hRK, hRS, hsp', hpu', ?_⟩
    cases R with
    | Om c => exact Or.inl ⟨c, rfl⟩
    | zero | one | K _ => simp [fr] at hpu'
    | plus a b =>
      exfalso
      have hRm : Tm.plus a b ∈ summands q := by rw [hsum]; simp
      have := (summands_WNF _ ht.psi.piF.xi.2.1 _ hRm).2
      simp [isPrincipal] at this
    | Xi n a =>
      refine Or.inr fun hlt' => hpR ?_
      rw [fr, if_pos hlt', List.mem_singleton] at hpu'
      exact hpu'
    | Psi s' π a =>
      refine Or.inr fun hlt' => hpR ?_
      rw [fr, if_pos hlt', List.mem_singleton] at hpu'
      exact hpu'

/-- 全体の帰着（場合 A に覆う前線の元の情報を加えた後の 8 個の葉） -/
theorem ladderLB_of_leaves93 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest10) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves92 hI hD hS hSA hSD hSI (floorXiLimRest9_of hFL) hFM

end RTKA.Fund
