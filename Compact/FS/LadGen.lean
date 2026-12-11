import Compact.FS.LadZSucc

/-! 一般の目標の崩壊の区間の下界の主定理。

* `le_psi_of_descT_gen`：`A ∈ D(V)` なら `Ψ^0_π(A) ≤ Ψ^0_π(V)`（`V` の後者を一つずつ外し、極限では閉包の移し替え）。
  後者を外した引数も `A` 以上なので有効。
* `le_fund_of_desc_gen`：`A ∈ D(W[0])` なら `Ψ^0_π(A) ≤ w[0]`（z 側 `zside_gen`）。
* `lbi_psi_of_desc`：`t[n] = Ψ^0_π(A)`、`t[n+1] < π`。区間の極小な同じ目標の崩壊 `w = Ψ^0_π(W)` に `A ∈ D(W[0])` があり、
  別の目標の極小な崩壊の 0 番目が `t[n]` 以上なら、`LBI t[n] t[n+1]`。 -/

namespace RTKA.Fund

open Tm W

/-- `A ∈ D(V)` なら `Ψ^0_π(A) ≤ Ψ^0_π(V)` -/
theorem le_psi_of_descT_gen {π A : Tm} (hy : WNF (.Psi .zero π A)) (V : NF) :
    WNF (.Psi .zero π V.1) → DescT A V.1 → Le (.Psi .zero π A) (.Psi .zero π V.1) := by
  refine WellFounded.induction (C := fun V : NF => WNF (.Psi .zero π V.1) → DescT A V.1 →
    Le (.Psi .zero π A) (.Psi .zero π V.1)) wellFounded_isNF V ?_
  intro V ih hq hD
  by_cases hAV : A = V.1
  · rw [hAV]
    exact Or.inl rfl
  by_cases hs : isSucc V.1 = true
  · have hpF := wnf_pred V.2
    have hD' : DescT A (pred V.1) := by
      have := hD.of_ne hAV
      rwa [fund_eq, (dom_eq_one_iff V.2).mpr hs] at this
    have hv : validR π (pred V.1) = true := by
      unfold validR
      cases hr : argR? π with
      | none => rfl
      | some r =>
        simp only
        have hAle := DescT.le hy.psi.aF hpF hD'
        exact ltB_iff.mpr (lt_of_lt_of_leY (wnf_of_argR hy.psi.piF hr) hy.psi.aF hpF (arg_lt_of_psi hy hr) hAle)
    have hq' := (zside_succ_gen hq hs hv).1
    have h1 := ih ⟨pred V.1, hpF⟩ (pred_lt V.2 hs) hq' hD'
    exact le_transY hy hq' hq h1 (Or.inr (psi_pred_lt hq' hq hs))
  · exact le_psi_of_descT_ns hy hq V.2 hD (Or.inl rfl) (inC_arg_psi hq) hs

/-- z 側の閉包の下界：`A ∈ D(W[0])` なら `Ψ^0_π(A) ≤ w[0]`（`w = Ψ^0_π(W)`、`W ≠ 0`） -/
theorem le_fund_of_desc_gen {π A W : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF (.Psi .zero π W))
    (hW0 : W ≠ .zero) (hD : DescT A (fund W .zero)) :
    Le (.Psi .zero π A) (fund (.Psi .zero π W) .zero) := by
  have hAF := hy.psi.aF
  have hW0F := fund_wnf hw.psi.aF WNF.zero
  have hval : ∀ r, argR? π = some r → Lt r (fund W .zero) := fun r hr =>
    lt_of_lt_of_leY (wnf_of_argR hy.psi.piF hr) hAF hW0F (arg_lt_of_psi hy hr) (DescT.le hAF hW0F hD)
  obtain ⟨V, hqF, hqw, hle, hC, hVd⟩ := zside_gen hw hW0 hval
  have hw0F := fund_wnf hw WNF.zero
  have hyq : Le (.Psi .zero π A) (.Psi .zero π V) := by
    rcases hVd with e | hVs
    · subst e
      exact le_psi_of_descT_gen hy ⟨_, hW0F⟩ hqF hD
    · exact le_psi_of_descT_ns hy hqF hW0F hD hle hC hVs
  exact le_transY hy hqF hw0F hyq hqw

/-- 一般の目標の崩壊の区間の下界の主定理 -/
theorem lbi_psi_of_desc {t π A : Tm} (ht : WNF t) (hd : dom t = .omega) (n : Nat)
    (hy : (info t).seq.nat n = .Psi .zero π A) (hy'π : Lt ((info t).seq.nat (n + 1)) π)
    (hD : ∀ W, WNF (.Psi .zero π W) → Lt (.Psi .zero π A) (.Psi .zero π W) →
      Le (.Psi .zero π W) ((info t).seq.nat (n + 1)) →
      (∀ u, u ∈ subs (.Psi .zero π W) → u ≠ .Psi .zero π W → Lt u (.Psi .zero π W) →
        Lt u (.Psi .zero π A)) →
      DescT A (fund W .zero))
    (hOther : ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ π → Lt (.Psi .zero π A) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) ((info t).seq.nat (n + 1)) →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero π A)) →
      Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero)) :
    LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hI := seqI_dom_nat ht hd
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hI.1.good n).1
  refine lbi_psi_reduce ht hd n hy hy'π hOther fun W hw h1 h2 hmin => ?_
  have hW0 : W ≠ .zero := by
    rintro rfl
    exact not_lt_of_leY hw hyF (le_psi_of_inC hw hyF (zero_le A) (inC_zero _ _)) h1
  exact le_fund_of_desc_gen hyF hw hW0 (hD W hw h1 h2 hmin)

end RTKA.Fund
