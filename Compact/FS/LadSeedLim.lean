import Compact.FS.LadInner

/-! 極限の引数への種の挿入（`SeedLimCaseGen`、種 `p` は引数の最大の前線）。

* 列が種の倍数 `.mul p 2` になる場合（目標が `Ω_c` で種より大きい加数がない族の閉包、塞がる挿入）は `ladL_mul`、
  不動点から始まる `Ω` の塔 `.tower G`（`Ξ_m(1)` の族の閉包など）は `ladL_tower`。残りを葉 `SeedLimRest` に。 -/

namespace RTKA.Fund

open Tm W

/-- 前線は `Ξ` か `Ψ` の節点 -/
theorem fr_shape {R : Tm} : ∀ {x w : Tm}, w ∈ fr R x → (∃ m a, w = .Xi m a) ∨ ∃ s p a, w = .Psi s p a
  | .zero, _, h | .one, _, h | .K _, _, h => by simp [fr] at h
  | .plus a b, w, h => by
    rw [fr, List.mem_append] at h
    rcases h with h | h
    · exact fr_shape h
    · exact fr_shape h
  | .Om a, w, h => by
    rw [fr] at h
    exact fr_shape h
  | .Xi m a, w, h => by
    rw [fr] at h
    split at h
    · rw [List.mem_singleton.mp h]
      exact Or.inl ⟨m, a, rfl⟩
    · exact fr_shape h
  | .Psi s p a, w, h => by
    rw [fr] at h
    split at h
    · rw [List.mem_singleton.mp h]
      exact Or.inr ⟨s, p, a, rfl⟩
    · rw [List.mem_append, List.mem_append] at h
      rcases h with (h | h) | h
      · exact fr_shape h
      · exact fr_shape h
      · exact fr_shape h

theorem fr_principal {R x w : Tm} (h : w ∈ fr R x) : isPrincipal w = true := by
  rcases fr_shape h with ⟨m, a, rfl⟩ | ⟨s, p, a, rfl⟩ <;> rfl

/-- 極限の引数への種の挿入の残り（列が種の倍数になる場合を除く） -/
def SeedLimRest : Prop :=
  ∀ π X p, WNF (.Psi .zero π X) → X ≠ .zero → ¬ isSucc X = true → maxL (frB π X) = some p →
    (info (.Psi .zero π X)).seq = insertAtL π (info π).fam π p (info X).sums →
    (info (.Psi .zero π X)).seq ≠ .mul p 2 →
    ¬ (∃ G, (info (.Psi .zero π X)).seq = .tower G ∧ WNF G ∧ (G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G)) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem seedLimCaseGen_of (h : SeedLimRest) : SeedLimCaseGen := by
  intro π X p ht hX0 hs hp he hIH
  by_cases hT : ∃ G, (info (.Psi .zero π X)).seq = .tower G ∧ WNF G ∧ (G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G)
  · obtain ⟨G, hG, hGF, hfx⟩ := hT
    rw [hG]
    exact ladL_tower hGF hfx
  by_cases hm : (info (.Psi .zero π X)).seq = .mul p 2
  · have hpm : p ∈ fr π X := by
      have := maxL_mem hp
      rwa [frB_eq_fr] at this
    have hpF : WNF p := ht.psi.aF.of_mem_subs (fr_spec hpm).1
    rw [hm]
    exact ladL_mul hpF (fr_principal hpm) 2
  · exact h π X p ht hX0 hs hp he hm hT hIH

/-- 全体の帰着（種つきの極限は列が種の倍数でない場合に帰着） -/
theorem ladderLB_of_leaves14 (hI : InnerLadRest) (hD : DiagRestGen4) (hS : SeedLimRest)
    (hSA : SuccAppRest4) (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves13 hI hD (seedLimCaseGen_of hS) hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
