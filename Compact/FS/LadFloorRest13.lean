import Compact.FS.LadFloorRest12

/-! `FloorXiLimRest12` の場合 B をさらに絞る：種 `p` は階 `m` の節点で、`Ψ` 型なら目標 `κ` が最初の近似より大きい。 -/

namespace RTKA.Fund

open Tm W

def FloorXiLimRest13 : Prop :=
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
          p ∉ fr (.K m) (fund R .zero) ∧ ¬ Lt (fund R .zero) (.K m) ∧
          ((∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ Lt (s0X (.Xi m q) m q).first κ) ∨ ∃ V, p = .Xi m V))) →
      LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest12_of (h : FloorXiLimRest13) : FloorXiLimRest12 := by
  intro m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he hc
  refine h m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he ?_
  rcases hc with hA | ⟨hpR, h1, h2, h3, h4, hpu, h5, hR, h6, h7⟩
  · exact Or.inl hA
  · have hρ := ht.psi.piF
    have hqF := hρ.xi.2.1
    obtain ⟨hfe, hsF1⟩ := s0_first_xi hρ hs
    have hm : 1 ≤ m := hsF1.xi.1
    have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
    have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
    have hpK : lev p ≤ m := (lt_K_iffY hpF hm).mp (fr_spec hpu).2
    have hlt' := hlt
    rw [hfe] at hlt'
    refine Or.inr ⟨hpR, h1, h2, h3, h4, hpu, h5, hR, h6, h7, ?_⟩
    have hlev : ¬ lev p < m := fun hl =>
      Lt.asymmY hsF1 hpF hlt' (lt_of_lev_lt' (by simp only [lev]; exact hl))
    rcases fr_node hpu with ⟨k, a, rfl⟩ | ⟨σ, κ, b, rfl⟩
    · simp only [lev] at hpK hlev
      have : k = m := by omega
      subst this
      exact Or.inr ⟨a, rfl⟩
    · simp only [lev] at hpK hlev
      have hl : lev κ = m := by omega
      refine Or.inl ⟨σ, κ, b, rfl, hl, ?_⟩
      rw [hfe]
      refine Classical.byContradiction fun hn => ?_
      have hκF : WNF κ := hpF.psi.piF
      have hle := le_of_not_ltY hsF1 hκF hn
      exact Lt.asymmY hsF1 hpF hlt' ((lt_psi_xiY hl).mpr (Or.inl (cmp_ne_gt_of_le hle)))

/-- 全体の帰着（場合 B の種の階を絞った後の 8 個の葉） -/
theorem ladderLB_of_leaves96 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest13) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves95 hI hD hS hSA hSD hSI (floorXiLimRest12_of hFL) hFM

end RTKA.Fund
