import Compact.FS.LadKeepFr28

/-! 共終数が正則項の崩壊のうち、塞がった挿入の Mahlo 型の素の近似 `Ψ^p_π(pre ⊕ L[ξ])`
（`L` は `X` か `X - 1` の最後の加数）では、`L` の前線は `L[ξ]` に運ばれる。 -/

namespace RTKA.Fund

open Tm W

theorem bigKeepK_mahlo {π X Y p : Tm} (hIH : BigKeepKAt (lastT (info Y).sums)) (hYF : WNF Y)
    (hXY : ∀ m f, f ∈ fr (.K m) X → f ∈ fr (.K m) Y)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) :
    BigKeepKAt (.Psi .zero π X) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hπF := hLF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hKnF : WNF (.K n) := dom_big_wnf hLF hd
  have hrd := app_big_dom he hd
  have hq : Y ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info Y).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info Y).sums := ⟨_, rfl⟩
  have hrs : lastS (info Y).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums Y)
  have hsum : summands Y = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH
  rw [hrs] at hrd
  have hLm : L ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hL'F, -⟩ := summands_WNF _ hYF L hLm
  have hdL : dom L = .big (.K n) := hrd.1
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 ξ hξF hξ
  have hσπ : Lt (.K n) π := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) π := lt_transY hKF hKnF hπF hKn hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hBe : (info (.Psi .zero π X)).seq.big ξ = .Psi p π (oadd (ofSummands pre) ((info L).seq.big ξ)) := by
    rw [he]
    show Tm.Psi p π (oadd (ofSummands pre) (nsum (oadd .zero ((info L).seq.big ξ)) .zero)) = _
    rw [zero_oadd hbF, nsum_zero _ hbF]
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Psi p π (oadd (ofSummands pre) ((info L).seq.big ξ))) (.K m) :=
    not_lt_of_leY hKF hBF (Or.inr (K_lt_psi hBF hKπ))
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hYF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  refine (mem_fr_psi_K hBK).mpr ?_
  rcases hf with hf | hf
  · rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr (fr_keep_core2 hYF hsum hL'F hbF hbL
        (fun f hf => hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inl hf)) (hXY m f hf)))
  · exact Or.inr (Or.inr (fr_oadd_of_right hpreF hbF (hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inr hf))))

theorem bigKeep_mahlo {π X Y p : Tm} (hIH : BigKeepAt (lastT (info Y).sums)) (hYF : WNF Y)
    (hXY : ∀ m f, f ∈ fr (.K m) X → f ∈ fr (.K m) Y)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) :
    BigKeepAt (.Psi .zero π X) := by
  intro m σ hm hLF hd hKσ f hf
  have hπF := hLF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom he hd
  have hq : Y ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info Y).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info Y).sums := ⟨_, rfl⟩
  have hrs : lastS (info Y).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums Y)
  have hsum : summands Y = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH
  rw [hrs] at hrd
  have hLm : L ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hL'F, -⟩ := summands_WNF _ hYF L hLm
  have hdL : dom L = .big σ := hrd.1
  have hσF := dom_big_wnf hL'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hσπ : Lt σ π := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) π := lt_transY hKF hσF hπF hKσ hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hBe : (info (.Psi .zero π X)).seq.big .zero = .Psi p π (oadd (ofSummands pre) ((info L).seq.big .zero)) := by
    rw [he]
    show Tm.Psi p π (oadd (ofSummands pre) (nsum (oadd .zero ((info L).seq.big .zero)) .zero)) = _
    rw [zero_oadd hbF, nsum_zero _ hbF]
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Psi p π (oadd (ofSummands pre) ((info L).seq.big .zero))) (.K m) :=
    not_lt_of_leY hKF hBF (Or.inr (K_lt_psi hBF hKπ))
  refine (mem_fr_psi_K hBK).mpr ?_
  rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr (fr_keep_core2 hYF hsum hL'F hbF hbL
      (fun f hf => hIH m σ hm hL'F hdL hKσ f hf) (hXY m f hf)))

/-- `X - 1` の最後の加数は `X` の加数 -/
theorem lastT_pred_size {X : Tm} (hX : WNF X) : (lastT (info (pred X)).sums).size ≤ X.size := by
  by_cases hq : pred X = .zero
  · rw [hq]; exact Tm.size_pos X
  · have h := summands_pre_last hq
    have hm : lastT (info (pred X)).sums ∈ summands (pred X) := by rw [h]; simp
    rw [summands_pred_sums hX] at hm
    have hm' : lastT (info (pred X)).sums ∈ summands X := by
      rw [← info_sums_fst]
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨y, List.dropLast_subset _ hy, e⟩
    exact size_le_of_mem_summands X _ hm'

/-- 葉：`BigKeepRest4` から、目標そのものの Mahlo 型の素の近似（`X` か `X - 1` の最後の加数）を除いたもの -/
def BigKeepRest5 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest2` から、目標そのものの Mahlo 型の素の近似を除いたもの -/
def BigKeepKRest3 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest4_of_5 (h : BigKeepRest5) : BigKeepRest4 := by
  intro π X hIH h1 h2 h3
  by_cases hm : ∃ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) ∧ (info (.Psi .zero π X)).seq =
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero
  · obtain ⟨p, Y, hY, he⟩ := hm
    intro m σ hm' hLF
    have hXF := hLF.psi.aF
    rcases hY with rfl | ⟨hs, rfl⟩
    · exact bigKeep_mahlo (hIH _ (by have := lastT_size Y; simp only [Tm.size]; omega)) hXF
        (fun _ _ hf => hf) he m σ hm' hLF
    · refine bigKeep_mahlo (hIH _ (by have := lastT_pred_size hXF; simp only [Tm.size]; omega))
        (wnf_pred hXF) (fun _ _ hf => ?_) he m σ hm' hLF
      rw [← succT_pred hXF hs, fr_succT] at hf; exact hf
  exact h π X hIH h1 h2 h3 fun p Y hY he => hm ⟨p, Y, hY, he⟩

theorem bigKeepKRest2_of_3 (h : BigKeepKRest3) : BigKeepKRest2 := by
  intro π X hIH h1 h2 h3
  by_cases hm : ∃ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) ∧ (info (.Psi .zero π X)).seq =
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero
  · obtain ⟨p, Y, hY, he⟩ := hm
    intro m n ξ hm' hLF
    have hXF := hLF.psi.aF
    rcases hY with rfl | ⟨hs, rfl⟩
    · exact bigKeepK_mahlo (hIH _ (by have := lastT_size Y; simp only [Tm.size]; omega)) hXF
        (fun _ _ hf => hf) he m n ξ hm' hLF
    · refine bigKeepK_mahlo (hIH _ (by have := lastT_pred_size hXF; simp only [Tm.size]; omega))
        (wnf_pred hXF) (fun _ _ hf => ?_) he m n ξ hm' hLF
      rw [← succT_pred hXF hs, fr_succT] at hf; exact hf
  exact h π X hIH h1 h2 h3 fun p Y hY he => hm ⟨p, Y, hY, he⟩

theorem ladderLB_of_leaves149 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest5) (hBK : BigKeepKRest3)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves148 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest4_of_5 hB) (bigKeepKRest2_of_3 hBK) hFM

end RTKA.Fund
