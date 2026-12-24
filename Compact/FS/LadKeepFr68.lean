import Compact.FS.LadKeepFr67

/-!
# 前線の保存（68）：後者の引数の葉を族の列の分岐で場合分けする
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 後者の引数の葉の残りの形 -/
def SuccResid7 (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：後者の引数で `SuccResid7` の形では、前線が保たれるか落ちる種の性質が成り立つ -/
def SuccResid7Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → SuccResid7 m π X → KeptOr m π X

theorem succResid6Or_of (h : SuccResid7Or) : SuccResid6Or := by
  intro m π X hm hRF hd hs hRK hR0 h2 hE hI hr hnd
  have hv : validR π (pred X) = false := by
    cases e : validR π (pred X) with
    | false => rfl
    | true => obtain ⟨_, _, hf⟩ := hI.1 hs e; exact hf.elim
  rcases hr with ⟨p, hP, he, hcar, hnc⟩ | hins
  · rcases h2 with ⟨j, q, p', rfl, hq1, hqs, hP', hl, -, -⟩ | ⟨ζ, κ, γ, p', rfl, hz1, hzs, hP', hl, -, -⟩
    · rw [hP] at hP'; cases hP'
      rcases hI.2.1 hs hv j q rfl hq1 hqs with ⟨hbig, -⟩ | ⟨p'', hp'', -, -, -, hfe⟩
      · exact h m _ X hm hRF hd hs hRK hR0 hE hv (Or.inl ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbig, he, hcar, hnc⟩)
      · rw [hP] at hp''; cases hp''
        exact (sx1_false hRF.psi.piF hqs hP hfe).elim
    · rw [hP] at hP'; cases hP'
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      rcases hI.2.2 hs hv ζ κ γ rfl hz1 hzs with ⟨hbig, -⟩ | ⟨p'', hp'', -, -, hpL, hfe | hsn⟩
      · exact h m _ X hm hRF hd hs hRK hR0 hE hv (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, he, hcar, hnc⟩))
      · rw [hP] at hp''; cases hp''
        exact (sp1_false hRF.psi.piF hζ0 hzs hP hfe).elim
      · rw [hP] at hp''; cases hp''
        refine h m _ X hm hRF hd hs hRK hR0 hE hv (Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL,
          ?_, he, hcar, hnc⟩)))
        intro t hsg hlt hok hLd hm'
        exact hnd (deadMahlo_of_branch hRF hs hv hzs hz1 hP he hl hsn hpL hsg hlt hok hLd hm')
  · rcases hins with ⟨ζ, κ, γ, p, e, hIP, hP, he, hnc⟩
    exact h m π X hm hRF hd hs hRK hR0 hE hv (Or.inr (Or.inr (Or.inr ⟨ζ, κ, γ, p, e, hIP, hP, he, hnc⟩)))

theorem ladderLB_of_leaves187 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid7Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves186 hI hD hS hSA hSD hSI hFL (succResid6Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
