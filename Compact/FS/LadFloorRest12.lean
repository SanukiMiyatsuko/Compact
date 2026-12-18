import Compact.FS.LadFloorRest11

/-! `FloorXiLimRest11` の場合 B をさらに絞る：種 `p` は `R[0]` の前線には無く、`R[0]` は `K_m` 未満でない。 -/

namespace RTKA.Fund

open Tm W

/-- 最後の加数の基本列の 0 番目の前線の元は最初の近似未満 -/
theorem floor_R0_fr_lt {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {f : Tm}
    (hf : f ∈ fr (.K m) (fund R .zero)) : Lt f (.Xi m (succT (fund q .zero))) := by
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  obtain ⟨-, hsF1⟩ := s0_first_xi hρ hs
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hR0F : WNF (fund R .zero) := fund_wnf hRF WNF.zero
  have hq0 : fund q .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hqF hsum
  refine FWOrder.k2x hsF1 f ?_
  rw [fr_succT, hq0]
  exact fr_oadd_of_right hpreF hR0F hf

def FloorXiLimRest12 : Prop :=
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
          Lt p (fund R .zero) ∧ ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) ∧
          p ∉ fr (.K m) (fund R .zero) ∧ ¬ Lt (fund R .zero) (.K m))) →
      LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest11_of (h : FloorXiLimRest12) : FloorXiLimRest11 := by
  intro m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he hc
  refine h m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he ?_
  rcases hc with hA | ⟨hpR, h1, h2, h3, h4, hpu, h5, hR⟩
  · exact Or.inl hA
  · have hρ := ht.psi.piF
    have hqF := hρ.xi.2.1
    obtain ⟨hfe, hsF1⟩ := s0_first_xi hρ hs
    rw [hfe] at hlt
    have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
    have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
    have hR0F : WNF (fund R .zero) := fund_wnf hRF WNF.zero
    refine Or.inr ⟨hpR, h1, h2, h3, h4, hpu, h5, hR, fun hm => ?_, fun hK => ?_⟩
    · exact Lt.asymmY hsF1 hpF hlt (floor_R0_fr_lt ht hs hsum hm)
    · obtain ⟨f, hf, hle⟩ := front_ge_xi hsF1 hR0F (Or.inr (lt_transY hsF1 hpF hR0F hlt h5)) hK
      have hff : WNF f := hR0F.of_mem_subs (fr_spec hf).1
      have := floor_R0_fr_lt ht hs hsum hf
      rcases hle with e | hl
      · rw [e] at this; exact Lt.irrefl _ this
      · exact Lt.asymmY hsF1 hff hl this

/-- 全体の帰着（場合 B の `R[0]` を絞った後の 8 個の葉） -/
theorem ladderLB_of_leaves95 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest12) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves94 hI hD hS hSA hSD hSI (floorXiLimRest11_of hFL) hFM

end RTKA.Fund
