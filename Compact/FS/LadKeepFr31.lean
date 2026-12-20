import Compact.FS.LadKeepFr30

/-! 共終数が正則項の崩壊のうち、Mahlo 添字の閉包 `Ψ^{…}_π(X - 1)`（生成 `idx π (X - 1)`）は
目標 `π` と引数 `X - 1` をそのまま持つので、前線は運ばれる。 -/

namespace RTKA.Fund

open Tm W

theorem bigKeep_idx_self_gen {π X ceil P c R : Tm} {pre : List Tm} {r : SeqD} (hs : isSucc X = true)
    (he : (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) (m : Nat) (ξ : Tm)
    (hm : 1 ≤ m) (hLF : WNF (.Psi .zero π X)) (hLK : ¬ Lt (.Psi .zero π X) (.K m))
    (hBF : WNF ((info (.Psi .zero π X)).seq.big ξ)) :
    ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.big ξ) := by
  have hXF := hLF.psi.aF
  have hBe : (info (.Psi .zero π X)).seq.big ξ = .Psi (combine (.idx π (pred X)) pre c P (r.big ξ)) π (pred X) := by
    rw [he]; rfl
  rw [hBe] at hBF ⊢
  have hlev : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY hLF hm).mpr (by omega))
  have hBK : ¬ Lt (.Psi (combine (.idx π (pred X)) pre c P (r.big ξ)) π (pred X)) (.K m) :=
    not_lt_K_of_lev hm hBF (by simpa [lev] using hlev)
  intro f hf
  refine (mem_fr_psi_K hBK).mpr ?_
  rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
  · exact Or.inr (Or.inl hf)
  · rw [← succT_pred hXF hs, fr_succT] at hf; exact Or.inr (Or.inr hf)

theorem bigKeep_idx_self {π X ceil P c R : Tm} {pre : List Tm} {r : SeqD} (hs : isSucc X = true)
    (he : (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) :
    BigKeepAt (.Psi .zero π X) := by
  intro m σ hm hLF hd hKσ f hf
  have hUB := (seqI_dom_big hLF hd).1
  have hσF := hUB.hσF
  have hKF : WNF (.K m) := WNF.K' hm
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  exact bigKeep_idx_self_gen hs he m .zero hm hLF hLK (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1 f hf

theorem bigKeepK_idx_self {π X ceil P c R : Tm} {pre : List Tm} (hs : isSucc X = true)
    (hIH : BigKeepKAt R) (hRF : WNF R)
    (he : (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R (info R).seq P c) :
    BigKeepKAt (.Psi .zero π X) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hUB := (seqI_dom_big hLF hd).1
  have hKnF := hUB.hσF
  have hKF : WNF (.K m) := WNF.K' hm
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rcases hf with hf | hf
  · exact bigKeep_idx_self_gen hs he m ξ hm hLF hLK hBF f hf
  · have hd' : (info (.Psi .zero π X)).seq.dom = .big (.K n) := hd
    have hrd := app_big_dom' he hd'
    have h1 := hIH m n ξ hm hRF hrd.1 hKn hξF hξ f (Or.inr hf)
    have hBe : (info (.Psi .zero π X)).seq.big ξ =
        .Psi (combine (.idx π (pred X)) pre c P ((info R).seq.big ξ)) π (pred X) := by
      rw [he]; rfl
    rw [hBe] at hBF ⊢
    have hlev : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hLK ((lt_K_iffY hLF hm).mpr (by omega))
    have hBK : ¬ Lt (.Psi (combine (.idx π (pred X)) pre c P ((info R).seq.big ξ)) π (pred X)) (.K m) :=
      not_lt_K_of_lev hm hBF (by simpa [lev] using hlev)
    exact (mem_fr_psi_K hBK).mpr (Or.inl (fr_combine_x _ pre c P h1))

/-- 葉：`BigKeepRest6` から Mahlo 添字の閉包（生成 `idx π (X - 1)`）を除いたもの -/
def BigKeepRest7 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R r P c, (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R r P c) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest4` から Mahlo 添字の閉包を除いたもの -/
def BigKeepKRest5 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R P c, WNF R → R.size < (Tm.Psi .zero π X).size →
      (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R (info R).seq P c) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest6_of_7 (h : BigKeepRest7) : BigKeepRest6 := by
  intro π X hIH h1 h2 h3 h4 h5
  by_cases hi : isSucc X = true ∧ ∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c
  · obtain ⟨hs, ceil, pre, R, r, P, c, he⟩ := hi
    exact bigKeep_idx_self hs he
  exact h π X hIH h1 h2 h3 h4 h5 fun hs ceil pre R r P c he => hi ⟨hs, ceil, pre, R, r, P, c, he⟩

theorem bigKeepKRest4_of_5 (h : BigKeepKRest5) : BigKeepKRest4 := by
  intro π X hIH h1 h2 h3 h4 h5
  by_cases hi : isSucc X = true ∧ ∃ ceil pre R P c, WNF R ∧ R.size < (Tm.Psi .zero π X).size ∧
      (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R (info R).seq P c
  · obtain ⟨hs, ceil, pre, R, P, c, hRF, hsz, he⟩ := hi
    exact bigKeepK_idx_self hs (hIH R hsz) hRF he
  exact h π X hIH h1 h2 h3 h4 h5 fun hs ceil pre R P c hRF hsz he => hi ⟨hs, ceil, pre, R, P, c, hRF, hsz, he⟩

theorem ladderLB_of_leaves151 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest7) (hBK : BigKeepKRest5)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves150 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest6_of_7 hB) (bigKeepKRest4_of_5 hBK) hFM

end RTKA.Fund
