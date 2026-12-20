import Compact.FS.LadKeepFr29

/-! 共終数が正則項の崩壊のうち、種 `P` つきの近似 `Ψ^0_π(pre ⊕ ((c ⊕ R'[ξ]) # P))`
（`R'` は `Y`（`X` か `X - 1`）の加数で、その後ろの加数の前線は `P` の前線に入る）でも前線は運ばれる。 -/

namespace RTKA.Fund

open Tm W

theorem app_big_dom' {τ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c σ : Tm} {s : SeqD}
    (he : s = .app τ g pre R r P c) (hd : s.dom = .big σ) :
    r.dom = .big σ ∧ ltB σ τ = true := by
  subst he
  revert hd
  simp only [SeqD.dom]
  cases r.dom with
  | big σ' =>
    cases h : ltB σ' τ with
    | true => intro e; dsimp only at e; rw [h] at e; simp only [↓reduceIte] at e; cases e; exact ⟨rfl, h⟩
    | false => intro e; dsimp only at e; rw [h] at e; simp at e
  | _ => intro e; cases e

/-- 種つきの近似の前線の核：`Y = pre ⊕ R' ⊕ rest` の前線は `pre ⊕ ((c ⊕ x) # P)` に入る -/
theorem fr_seeded_core {m : Nat} {Y R' x c P f : Tm} {pre rest : List Tm} (hYF : WNF Y)
    (hsum : summands Y = pre ++ R' :: rest) (hxF : WNF x) (hcF : WNF c) (hPF : WNF P)
    (hyL : Lt (nsum (oadd c x) P) R')
    (hR : ∀ f, f ∈ fr (.K m) R' → f ∈ fr (.K m) x)
    (hrest : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) (hf : f ∈ fr (.K m) Y) :
    f ∈ fr (.K m) (oadd (ofSummands pre) (nsum (oadd c x) P)) := by
  have hXN : NFL (pre ++ R' :: rest) := by rw [← hsum]; exact nfl_summands hYF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hyF : WNF (nsum (oadd c x) P) := wnf_nsum (wnf_oadd hcF hxF) hPF
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hYF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) → summands (nsum (oadd c x) P) = hd :: r →
        leB hd s = true := by
      intro s hd r hs e
      rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs
      exact head_le_pre hXN hyF hyL s hd r hs e
    exact fr_oadd_of_left hpreF hyF hkeep hpre'
  rcases List.mem_cons.mp hs' with rfl | hs'
  · exact fr_oadd_right' (fr_nsum_left' (fr_oadd_right' (hR f hfs)))
  · exact fr_oadd_right' (fr_nsum_right' (hrest s hs' f hfs))

theorem bigKeep_seeded {π X Y R' P c : Tm} {pre rest : List Tm} (hIH : BigKeepAt R') (hYF : WNF Y)
    (hXY : ∀ m f, f ∈ fr (.K m) X → f ∈ fr (.K m) Y) (hsum : summands Y = pre ++ R' :: rest)
    (hrest : ∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P)
    (hcF : WNF c) (hcR : Lt c R') (hPF : WNF P) (hPR : Lt P R')
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R' (info R').seq P c) :
    BigKeepAt (.Psi .zero π X) := by
  intro m σ hm hLF hd hKσ f hf
  have hπF := hLF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom' he hd
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hYF R' hR'm
  have hdL : dom R' = .big σ := hrd.1
  have hσF := dom_big_wnf hR'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hσπ : Lt σ π := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) π := lt_transY hKF hσF hπF hKσ hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hBe : (info (.Psi .zero π X)).seq.big .zero =
      .Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info R').seq.big .zero)) P)) := by
    rw [he]; rfl
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK := not_lt_of_leY hKF hBF (Or.inr (K_lt_psi hBF hKπ))
  have hyL : Lt (nsum (oadd c ((info R').seq.big .zero)) P) R' :=
    nsum_lt_prin (wnf_oadd hcF hbF) hPF hR'p (oadd_lt_prin hcF hbF hR'p hcR hbL) hPR
  refine (mem_fr_psi0_K hBK).mpr ?_
  rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (fr_seeded_core hYF hsum hbF hcF hPF hyL (fun f hf => hIH m σ hm hR'F hdL hKσ f hf)
      (hrest m) (hXY m f hf))

theorem bigKeepK_seeded {π X Y R' P c : Tm} {pre rest : List Tm} (hIH : BigKeepKAt R') (hYF : WNF Y)
    (hXY : ∀ m f, f ∈ fr (.K m) X → f ∈ fr (.K m) Y) (hsum : summands Y = pre ++ R' :: rest)
    (hrest : ∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P)
    (hcF : WNF c) (hcR : Lt c R') (hPF : WNF P) (hPR : Lt P R')
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R' (info R').seq P c) :
    BigKeepKAt (.Psi .zero π X) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hπF := hLF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hKnF : WNF (.K n) := dom_big_wnf hLF hd
  have hrd := app_big_dom' he hd
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hYF R' hR'm
  have hdL : dom R' = .big (.K n) := hrd.1
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdL).1.good.1 ξ hξF hξ
  have hσπ : Lt (.K n) π := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) π := lt_transY hKF hKnF hπF hKn hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hBe : (info (.Psi .zero π X)).seq.big ξ =
      .Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info R').seq.big ξ)) P)) := by
    rw [he]; rfl
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rw [hBe] at hBF ⊢
  have hBK := not_lt_of_leY hKF hBF (Or.inr (K_lt_psi hBF hKπ))
  have hyL : Lt (nsum (oadd c ((info R').seq.big ξ)) P) R' :=
    nsum_lt_prin (wnf_oadd hcF hbF) hPF hR'p (oadd_lt_prin hcF hbF hR'p hcR hbL) hPR
  refine (mem_fr_psi0_K hBK).mpr ?_
  rcases hf with hf | hf
  · rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
    · exact Or.inl hf
    · exact Or.inr (fr_seeded_core hYF hsum hbF hcF hPF hyL
        (fun f hf => hIH m n ξ hm hR'F hdL hKn hξF hξ f (Or.inl hf)) (hrest m) (hXY m f hf))
  · exact Or.inr (fr_oadd_right' (fr_nsum_left' (fr_oadd_right' (hIH m n ξ hm hR'F hdL hKn hξF hξ f (Or.inr hf)))))

/-- 種つきの近似の形（`Y` は `X` か `X - 1`、後ろの加数の前線は種に入る） -/
def SeededForm (π X : Tm) (s : SeqD) : Prop :=
  ∃ Y pre R' rest P c, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) ∧ summands Y = pre ++ R' :: rest ∧
    (∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) ∧ WNF c ∧ Lt c R' ∧ WNF P ∧ Lt P R' ∧
    s = .app π (.psi0 π) pre R' (info R').seq P c

/-- 葉：`BigKeepRest5` から種つきの近似を除いたもの -/
def BigKeepRest6 : Prop :=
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
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest3` から種つきの近似を除いたもの -/
def BigKeepKRest4 : Prop :=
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
    BigKeepKAt (.Psi .zero π X)

theorem seeded_facts {π X Y R' : Tm} {pre rest : List Tm} (hXF : WNF X) (hY : Y = X ∨ (isSucc X = true ∧ Y = pred X))
    (hsum : summands Y = pre ++ R' :: rest) :
    WNF Y ∧ (∀ m f, f ∈ fr (.K m) X → f ∈ fr (.K m) Y) ∧ R'.size < (Tm.Psi .zero π X).size := by
  have hYF : WNF Y := by rcases hY with rfl | ⟨-, rfl⟩; exact hXF; exact wnf_pred hXF
  have hR'Y : R' ∈ summands Y := by rw [hsum]; simp
  have hR'X : R' ∈ summands X := by
    rcases hY with rfl | ⟨-, rfl⟩
    · exact hR'Y
    · exact mem_summands_of_pred hXF hR'Y
  have := size_le_of_mem_summands X R' hR'X
  refine ⟨hYF, fun m f hf => ?_, by simp only [Tm.size]; omega⟩
  rcases hY with rfl | ⟨hs, rfl⟩
  · exact hf
  · rw [← succT_pred hXF hs, fr_succT] at hf; exact hf

theorem bigKeepRest5_of_6 (h : BigKeepRest6) : BigKeepRest5 := by
  intro π X hIH h1 h2 h3 h4
  by_cases hs : SeededForm π X (info (.Psi .zero π X)).seq
  · obtain ⟨Y, pre, R', rest, P, c, hY, hsum, hrest, hcF, hcR, hPF, hPR, he⟩ := hs
    intro m σ hm hLF
    obtain ⟨hYF, hXY, hsz⟩ := seeded_facts hLF.psi.aF hY hsum
    exact bigKeep_seeded (hIH R' hsz) hYF hXY hsum hrest hcF hcR hPF hPR he m σ hm hLF
  exact h π X hIH h1 h2 h3 h4 hs

theorem bigKeepKRest3_of_4 (h : BigKeepKRest4) : BigKeepKRest3 := by
  intro π X hIH h1 h2 h3 h4
  by_cases hs : SeededForm π X (info (.Psi .zero π X)).seq
  · obtain ⟨Y, pre, R', rest, P, c, hY, hsum, hrest, hcF, hcR, hPF, hPR, he⟩ := hs
    intro m n ξ hm hLF
    obtain ⟨hYF, hXY, hsz⟩ := seeded_facts hLF.psi.aF hY hsum
    exact bigKeepK_seeded (hIH R' hsz) hYF hXY hsum hrest hcF hcR hPF hPR he m n ξ hm hLF
  exact h π X hIH h1 h2 h3 h4 hs

theorem ladderLB_of_leaves150 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest6) (hBK : BigKeepKRest4)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves149 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest5_of_6 hB) (bigKeepKRest3_of_4 hBK) hFM

end RTKA.Fund
