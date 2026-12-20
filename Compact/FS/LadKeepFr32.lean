import Compact.FS.LadKeepFr31

/-! 共終数が正則項の崩壊の近似 `g.ap (pre ⊕ (c, P, R'[ξ]))` の一般形：`Y = pre ⊕ R' ⊕ rest`
（後ろの加数の前線は種 `P` に入る）で、`Ψ^0_π(X)` の前線が `Y`・`P`・生成の母数のどれかに入るなら、前線は運ばれる。 -/

namespace RTKA.Fund

open Tm W

/-- 近似の引数は `pre ⊕ y`（`y < R'`） -/
theorem combine_split {g : Gen} {pre : List Tm} {c P x R' : Tm} (hcF : WNF c) (hPF : WNF P) (hxF : WNF x)
    (hRp : isPrincipal R' = true) (hcR : Lt c R') (hPR : Lt P R') (hxR : Lt x R') :
    ∃ y, combine g pre c P x = oadd (ofSummands pre) y ∧ WNF y ∧ Lt y R' := by
  cases g with
  | psi0 _ =>
    exact ⟨_, rfl, wnf_nsum (wnf_oadd hcF hxF) hPF,
      nsum_lt_prin (wnf_oadd hcF hxF) hPF hRp (oadd_lt_prin hcF hxF hRp hcR hxR) hPR⟩
  | mahlo _ _ =>
    exact ⟨_, rfl, wnf_nsum (wnf_oadd hcF hxF) hPF,
      nsum_lt_prin (wnf_oadd hcF hxF) hPF hRp (oadd_lt_prin hcF hxF hRp hcR hxR) hPR⟩
  | xi _ =>
    exact ⟨_, rfl, wnf_nsum hcF (wnf_nsum hPF hxF),
      nsum_lt_prin hcF (wnf_nsum hPF hxF) hRp hcR (nsum_lt_prin hPF hxF hRp hPR hxR)⟩
  | idx _ _ =>
    exact ⟨_, rfl, wnf_nsum hcF (wnf_nsum hPF hxF),
      nsum_lt_prin hcF (wnf_nsum hPF hxF) hRp hcR (nsum_lt_prin hPF hxF hRp hPR hxR)⟩

/-- 近似の引数の前線の核：`Y = pre ⊕ R' ⊕ rest` の前線は `pre ⊕ (c, P, x)` に入る -/
theorem fr_combine_core {m : Nat} {g : Gen} {Y R' x c P f : Tm} {pre rest : List Tm} (hYF : WNF Y)
    (hsum : summands Y = pre ++ R' :: rest) (hxF : WNF x) (hcF : WNF c) (hPF : WNF P)
    (hcR : Lt c R') (hPR : Lt P R') (hxR : Lt x R')
    (hR : ∀ f, f ∈ fr (.K m) R' → f ∈ fr (.K m) x)
    (hrest : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) (hf : f ∈ fr (.K m) Y) :
    f ∈ fr (.K m) (combine g pre c P x) := by
  have hXN : NFL (pre ++ R' :: rest) := by rw [← hsum]; exact nfl_summands hYF
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  have hRp := (summands_WNF _ hYF R' hR'm).2
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  obtain ⟨y, ey, hyF, hyL⟩ := combine_split (g := g) (pre := pre) hcF hPF hxF hRp hcR hPR hxR
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hYF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) → summands y = hd :: r → leB hd s = true := by
      intro s hd r hs e
      rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs
      exact head_le_pre hXN hyF hyL s hd r hs e
    rw [ey]
    exact fr_oadd_of_left hpreF hyF hkeep hpre'
  rcases List.mem_cons.mp hs' with rfl | hs'
  · exact fr_combine_x g pre c P (hR f hfs)
  · exact fr_combine_P g pre c x (hrest s hs' f hfs)

/-- 一般形の近似 -/
def GenForm (π X : Tm) (s : SeqD) : Prop :=
  ∃ Y pre R' r rest P c τ g, (r.dom = dom R' ∧ ∀ ξ, r.big ξ = (info R').seq.big ξ) ∧ WNF Y ∧ R'.size < (Tm.Psi .zero π X).size ∧ summands Y = pre ++ R' :: rest ∧
    (∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) ∧
    WNF c ∧ Lt c R' ∧ WNF P ∧ Lt P R' ∧
    (∀ Z, lev (Gen.ap g Z) = lev π) ∧
    (∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) →
      f ∈ fr (.K m) Y ∨ f ∈ fr (.K m) P ∨ ∀ Z, ¬ Lt (Gen.ap g Z) (.K m) → f ∈ fr (.K m) (Gen.ap g Z)) ∧
    s = .app τ g pre R' r P c

theorem bigKeep_gen {π X : Tm} (hIH : ∀ L', L'.size < (Tm.Psi .zero π X).size → BigKeepAt L')
    (h : GenForm π X (info (.Psi .zero π X)).seq) : BigKeepAt (.Psi .zero π X) := by
  obtain ⟨Y, pre, R', r, rest, P, c, τ, g, ⟨hrd0, hrb⟩, hYF, hsz, hsum, hrest, hcF, hcR, hPF, hPR, hlev, hcov, he⟩ := h
  intro m σ hm hLF hd hKσ f hf
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom' he hd
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hR'F, -⟩ := summands_WNF _ hYF R' hR'm
  have hdL : dom R' = .big σ := hrd0 ▸ hrd.1
  have hσF := dom_big_wnf hR'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY hLF hm).mpr (by omega))
  have hBe : (info (.Psi .zero π X)).seq.big .zero = g.ap (combine g pre c P ((info R').seq.big .zero)) := by
    rw [he, ← hrb]; rfl
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (g.ap (combine g pre c P ((info R').seq.big .zero))) (.K m) :=
    not_lt_K_of_lev hm hBF (by rw [hlev]; simpa [lev] using hlR)
  rcases hcov m f hm hLK hf with h1 | h1 | h1
  · exact fr_ap g hBK (fr_combine_core hYF hsum hbF hcF hPF hcR hPR hbL
      (fun f hf => hIH R' hsz m σ hm hR'F hdL hKσ f hf) (hrest m hm hLK) h1)
  · exact fr_ap g hBK (fr_combine_P g pre c _ h1)
  · exact h1 _ hBK

theorem bigKeepK_gen {π X : Tm} (hIH : ∀ L', L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L')
    (h : GenForm π X (info (.Psi .zero π X)).seq) : BigKeepKAt (.Psi .zero π X) := by
  obtain ⟨Y, pre, R', r, rest, P, c, τ, g, ⟨hrd0, hrb⟩, hYF, hsz, hsum, hrest, hcF, hcR, hPF, hPR, hlev, hcov, he⟩ := h
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom' he hd
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hR'F, -⟩ := summands_WNF _ hYF R' hR'm
  have hdL : dom R' = .big (.K n) := hrd0 ▸ hrd.1
  have hKnF := dom_big_wnf hR'F hdL
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdL).1.good.1 ξ hξF hξ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY hLF hm).mpr (by omega))
  have hBe : (info (.Psi .zero π X)).seq.big ξ = g.ap (combine g pre c P ((info R').seq.big ξ)) := by
    rw [he, ← hrb]; rfl
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (g.ap (combine g pre c P ((info R').seq.big ξ))) (.K m) :=
    not_lt_K_of_lev hm hBF (by rw [hlev]; simpa [lev] using hlR)
  rcases hf with hf | hf
  · rcases hcov m f hm hLK hf with h1 | h1 | h1
    · exact fr_ap g hBK (fr_combine_core hYF hsum hbF hcF hPF hcR hPR hbL
        (fun f hf => hIH R' hsz m n ξ hm hR'F hdL hKn hξF hξ f (Or.inl hf)) (hrest m hm hLK) h1)
    · exact fr_ap g hBK (fr_combine_P g pre c _ h1)
    · exact h1 _ hBK
  · exact fr_ap g hBK (fr_combine_x g pre c P (hIH R' hsz m n ξ hm hR'F hdL hKn hξF hξ f (Or.inr hf)))

/-- 葉：`BigKeepRest7` から一般形の近似を除いたもの -/
def BigKeepRest8 : Prop :=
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
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest5` から一般形の近似を除いたもの -/
def BigKeepKRest6 : Prop :=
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
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest7_of_8 (h : BigKeepRest8) : BigKeepRest7 := by
  intro π X hIH h1 h2 h3 h4 h5 h6
  by_cases hg : GenForm π X (info (.Psi .zero π X)).seq
  · exact bigKeep_gen hIH hg
  exact h π X hIH h1 h2 h3 h4 h5 h6 hg

theorem bigKeepKRest5_of_6 (h : BigKeepKRest6) : BigKeepKRest5 := by
  intro π X hIH h1 h2 h3 h4 h5 h6
  by_cases hg : GenForm π X (info (.Psi .zero π X)).seq
  · exact bigKeepK_gen hIH hg
  exact h π X hIH h1 h2 h3 h4 h5 h6 hg

theorem ladderLB_of_leaves152 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest8) (hBK : BigKeepKRest6)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves151 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest7_of_8 hB) (bigKeepKRest5_of_6 hBK) hFM

end RTKA.Fund
