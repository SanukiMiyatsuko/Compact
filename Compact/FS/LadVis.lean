import Compact.FS.LadDeadSeed

/-! 見える元だけの下界。

崩壊の区間の下界 `LBI Ψ^0_π(A) Ψ^0_π(A')` を、引数の区間 `(A, A']` の全ての元ではなく、
`π` で崩壊したときに `Ψ^0_π(A)` より上に見える元（`WNF (Ψ^ζ_π c)`、前線が `Ψ^0_π(A)` 未満）
についての降下列の性質だけから導く。 -/

namespace RTKA.Fund

open Tm W

/-- 鎖の不等式に、目標が鎖の頂点以下であることを添えたもの -/
theorem chain_canon_top {π A y τ c₀ : Tm} (h : MChain π A y τ c₀) :
    ∃ ζ, ζ ≠ .zero ∧ (WNF τ → WNF (.Psi ζ π c₀) ∧ Le τ (.Psi ζ π c₀)) ∧ ∀ a, WNF (.Psi .zero τ a) →
      WNF (.Psi ζ π c₀) ∧ WNF (mcanon (.Psi ζ π c₀) π c₀ ζ) ∧
        Le (mcanon (.Psi ζ π c₀) π c₀ ζ) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | @top ζ c hζ hAc hfr =>
    exact ⟨ζ, hζ, fun hτ => ⟨hτ, Or.inl rfl⟩,
      fun a hw => ⟨hw.psi.piF, (mcanon_le_fund0 hw).1, (mcanon_le_fund0 hw).2⟩⟩
  | step hζ _ _ ih =>
    obtain ⟨ζ, hζ', itop, ih⟩ := ih
    refine ⟨ζ, hζ', fun hτ => ?_, fun a hw => ?_⟩
    · have hκF := hτ.psi.piF
      obtain ⟨htF, hle⟩ := itop hκF
      exact ⟨htF, le_transY hτ hκF htF (Or.inr (lt_psi_targetY hτ)) hle⟩
    · obtain ⟨h0, hle⟩ := fund0_ge_floor hw
      obtain ⟨hk, hcanF, hle'⟩ := ih _ h0
      refine ⟨hk, hcanF, ?_⟩
      have hf0 := fund_wnf h0 WNF.zero
      have hf := fund_wnf hw WNF.zero
      exact le_transY hcanF hf0 hf hle' (le_transY hf0 h0 hf (fund_zero_le h0) hle)

/-- `other_lb2` の見える版：`hM` は `Ψ^0_π(A) < Ψ^ζ_π(c)` の節点だけでよい -/
theorem other_lb2_vis {π A ρ a X z : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi .zero π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi .zero π A) (.Psi .zero ρ a))
    (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π) (hwz : Le (.Psi .zero ρ a) z)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X))
    (hM : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Lt (.Psi .zero π A) (.Psi ζ π c) →
      Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ)) :
    Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hρF := hw.psi.piF
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt hy hw hρπ h1 h2 hmin
  obtain ⟨c₀, hch⟩ := chain_of_min hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨hAc, hfr, -⟩ := chain_ineq hch
  obtain ⟨ζ, hζ, htopc, hcan⟩ := chain_canon_top hch
  obtain ⟨hk, hcanF, hle⟩ := hcan a hw
  obtain ⟨hc0F, hc0a⟩ := chain_arg hch _ _ hw
  have hf := fund_wnf hw WNF.zero
  have hc0X : Lt c₀ X := by
    refine Classical.byContradiction fun hn => ?_
    have hXc : Le X c₀ := le_of_not_ltY hc0F hXF hn
    have hzρ := chain_push hy hXF hzF hzπ hz htop hch hρF hyρ hρπ' hXc
    have hXa : Lt X a := lt_of_le_of_ltY hXF hc0F hw.psi.aF hXc hc0a
    have hzw : Lt z (.Psi .zero ρ a) := coll_psiY hw z hzF (hz .zero ρ a hw hXa h1 h2) hzρ
    exact not_lt_of_leY hw hzF hwz hzw
  have hvis : Lt (.Psi .zero π A) (.Psi ζ π c₀) :=
    lt_of_lt_of_leY hy hρF hk hyρ (htopc hρF).2
  exact le_transY hy hcanF hf (hM ζ c₀ hk hζ hAc hc0X hfr hvis) hle

end RTKA.Fund
