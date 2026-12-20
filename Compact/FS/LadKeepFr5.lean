import Compact.FS.LadKeepFr4

/-! 後者の引数で `X - 1` が無効（`X = r + 1`、`r` は目標の引数）なら、列は目標の族の閉包（種は目標の前線の最大）。
目標が `Ξ_j(q)` で `q = 1` か後者の場合を証明する。 -/

namespace RTKA.Fund

open Tm W

/-- 後者の引数で `W - 1` が無効なら、列は目標の族の閉包 -/
theorem cs_fam {π W : Tm} (hw : WNF (.Psi .zero π W)) (hs : isSucc W = true)
    (hval : validR π (pred W) = false) :
    cs π W = famSeq (info π).fam π (maxL (frB π π)) := by
  have hX := hw.psi.aF
  have hW0 : W ≠ .zero := fun e => by rw [e] at hs; simp [isSucc, summands] at hs
  unfold cs cseq
  rw [ite_eq_right hW0]
  have hd1 : (lastS (info W).sums).dom = .one := by
    rw [lastS_dom hX hW0]
    exact (dom_eq_one_iff hX).mpr hs
  rw [hd1]
  dsimp only
  rw [if_pos hval]

/-- 後者の引数で `W - 1` が無効なら `W - 1` は目標の引数 -/
theorem pred_eq_arg {π W r : Tm} (hw : WNF (.Psi .zero π W)) (hs : isSucc W = true)
    (hval : validR π (pred W) = false) (hr : argR? π = some r) : pred W = r := by
  have hX := hw.psi.aF
  have hrF : WNF r := wnf_argR hw.psi.piF hr
  have hpF := wnf_pred hX
  have h1 : Lt r W := lt_argR hw.psi hr
  have h2 : ¬ Lt r (pred W) := fun h => by
    have := validR_of (σ := π) (δ := pred W) fun q hq => by rw [hr] at hq; cases hq; exact h
    rw [this] at hval; cases hval
  refine le_antisymmY hpF hrF (le_of_not_ltY hrF hpF h2) ?_
  exact le_of_lt_succT hrF hpF (by rw [succT_pred hX hs]; exact h1)

/-- 目標 `Ξ_j(q)`（`q` は後者、`1` でない）の前線の最大は `Ξ_j(q - 1)` に負ける -/
theorem maxO_fr_xi_pred {X : Tm} {j : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi j q) X))
    (hs : isSucc q = true) (h1 : q ≠ .one) :
    maxO (maxL (frB (.Xi j q) (.Xi j q))) (.Xi j (pred q)) = .Xi j (pred q) := by
  have hρ := ht.psi.piF
  have hqF : WNF q := hρ.xi.2.1
  cases hm : maxL (frB (.Xi j q) (.Xi j q)) with
  | none => rfl
  | some p =>
    obtain ⟨-, hpm, -⟩ := maxL_frt ht hm
    have hpq := fr_cover_xi hρ hpm
    have e := fr_succT (.K j) (pred q)
    rw [succT_pred hqF hs] at e
    rw [e] at hpq
    have hlt := FWOrder.k2x (wnf_xi_pred_of hρ hs h1) p hpq
    simp [maxO, ltB_iff.mpr hlt]

/-- 目標 `Ξ_j(q)`・引数 `q + 1` の前線は `q` の前線 -/
theorem fr_R_xi {m j : Nat} {q f : Tm} (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hπK : ¬ Lt (.Xi j q) (.K m)) (hf : f ∈ fr (.K m) (.Psi .zero (.Xi j q) (succT q))) :
    f ∈ fr (.K m) q := by
  rcases (mem_fr_psi0_K hRK).mp hf with h | h
  · exact (mem_fr_xi_K hπK).mp h
  · rw [fr_succT] at h; exact h

/-- 葉：`LostFrPsiRest14` で、後者の引数・`X - 1` 無効では、目標が `Ξ_j(q)` なら `q` は極限か対角化 -/
def LostFrPsiRest15 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagSeed π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagSeed π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    KeptOr m π X

theorem rest14_of_rest15 (h : LostFrPsiRest15) : LostFrPsiRest14 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4
  by_cases hC : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j q, π = .Xi j q ∧ (q = .one ∨ isSucc q = true)
  · obtain ⟨hs, hv, j, q, rfl, hq⟩ := hC
    have hπF := hRF.psi.piF
    have hqF : WNF q := hπF.xi.2.1
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
    by_cases hq1 : q = .one
    · subst hq1
      refine Or.inl fun f hf => ?_
      have := fr_R_xi hRK hπK hf
      simp [fr] at this
    have hqs : isSucc q = true := hq.resolve_left hq1
    have e : (info (.Psi .zero (.Xi j q) (succT q))).seq =
        mahloVK j q (info q).sums (.Xi j q) (maxL (frB (.Xi j q) (.Xi j q))) := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_xi]; unfold famSeq; rfl
    have hxF := wnf_xi_pred_of hπF hqs hq1
    have hxK : ¬ Lt (.Xi j (pred q)) (.K m) := not_lt_K_of_lev hm hxF (by simpa [lev] using hlR)
    have hsub : ∀ f, f ∈ fr (.K m) (.Psi .zero (.Xi j q) (succT q)) → f ∈ fr (.K m) (.Xi j (pred q)) := by
      intro f hf
      have hfq := fr_R_xi hRK hπK hf
      rw [← succT_pred hqF hqs, fr_succT] at hfq
      exact (mem_fr_xi_K hxK).mpr hfq
    have hmo := maxO_fr_xi_pred hRF hqs hq1
    have hcar : Carries m (.Xi j (pred q)) (info (.Psi .zero (.Xi j q) (succT q))).seq ∨
        DiagSeed (.Xi j q) (.Xi j (pred q)) (info (.Psi .zero (.Xi j q) (succT q))).seq := by
      rw [e]
      unfold mahloVK
      rw [if_neg hq1, if_pos hqs, hmo]
      split
      · rename_i pre R r eS
        split
        · rename_i s hmk
          exact mkApp_carries_or hmk (dlok_splitPosD (dlok_dropLast (dlok_info q hqF)) eS)
            (fun _ => dllt_sums (ceil := .Xi j q) (T := q) (by simp only [Tm.size]; omega) _
              (List.dropLast_subset _ (mem_splitPosD eS))) (fun τ h => by simp [Gen.tgt?] at h)
        · exact Or.inl carries_tower
      · exact Or.inl carries_tower
    rcases hcar with hc | hc
    · exact Or.inl <| keptFr_of_carries hd hR0 hc hsub
    · exact h m _ _ hm hRF hd hX hRK hR0 h1 h2 h3 h4 fun _ _ j' q' e' => by
        cases e'; exact Or.inr hc
  · refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 fun hs hv j q e => Or.inl ?_
    have : ¬ (q = .one ∨ isSucc q = true) := fun hq => hC ⟨hs, hv, j, q, e, hq⟩
    exact ⟨fun e' => this (Or.inl e'), fun e' => this (Or.inr e')⟩

theorem ladderLB_of_leaves126 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest15) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves125 hI hD hS hSA hSD hSI hFL (rest14_of_rest15 hLP) hFM

end RTKA.Fund
