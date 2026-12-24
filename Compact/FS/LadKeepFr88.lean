import Compact.FS.LadKeepFr87

/-!
# 塞がった挿入で最後の加数が後者でない枝は起きない

後者の引数の葉の第 3 形で、γ への挿入が塞がり（`p ≥ L`・添字に `p` を持てる）、γ の最後の加数 `L` が後者でないとき、
`L` の共終数は `ω` か大きいかで、大きい場合は既に除いた。`ω` の場合、`mkApp` のずらしは共終数 `K_n` に限るので、
Mahlo の生成の結果は調整つきの `app` で、これも既に除いた。
-/

namespace RTKA.Fund
open RTKA RTKA.W Tm

/-- 後者の引数の残りの形（`SuccResid7k` の第 3 形から、塞がった挿入で最後の加数が後者でない枝を除いたもの） -/
def SuccResid7l (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      ¬ lev p < j ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ lev p < lev κ ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
        mkApp π (.psi0 κ) pre R r p .zero ≠ none) ∧
      (¬ ltB p (lastT (info γ).sums) = true → (lastS (info γ).sums).dom ≠ .one →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠ none) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega → ∀ c,
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero c)) ∧
      ¬ (isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom = .one → (leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = true → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        ∀ σ, dom (lastT (info γ).sums) = .big σ → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom ≠ .one → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid23Or` で、残りの形を `SuccResid7l` に狭めたもの -/
def SuccResid24Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7l m π X → KeptOr m π X

theorem succResid23Or_of (h : SuccResid24Or) : SuccResid23Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hmk, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · apply h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
    refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, ?_, hmk, he, hcar, hnc⟩))
    intro t hsg hlt hok hd1
    have hγF : WNF γ := hRF.psi.piF.psi.aF
    have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
    have hLm : lastT (info γ).sums ∈ summands γ := by rw [summands_pre_last hγ0]; simp
    obtain ⟨hLF, hLp⟩ := summands_WNF _ hγF _ hLm
    have hL0 : lastT (info γ).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
    have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
    have hdL : dom (lastT (info γ).sums) ≠ .one := by rw [hlast] at hd1; exact hd1
    cases hD : dom (lastT (info γ).sums) with
    | zero => exact hL0 ((dom_eq_zero_iff hLF).mp hD)
    | one => exact hdL hD
    | big σ => exact hBg t hsg hlt hok σ hD
    | omega =>
      obtain ⟨s, hm'⟩ := Option.ne_none_iff_exists'.mp (hdm hlt hd1)
      have hrd : (lastS (info γ).sums).dom = .omega := by rw [hlast]; exact hD
      obtain ⟨c', e | ⟨-, n, hK, -⟩⟩ := mkApp_form2 hm'
      · subst e; exact hC t hsg hlt hok hD c' hm'
      · rw [hrd] at hK; cases hK
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr (Or.inr h4)))

theorem ladderLB_of_leaves204 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid24Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves203 hI hD hS hSA hSD hSI hFL (succResid23Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
