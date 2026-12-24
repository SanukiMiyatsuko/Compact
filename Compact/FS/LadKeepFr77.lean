import Compact.FS.LadKeepFr76

/-!
# 前線の保存（77）：後者の引数の第 2 形（最後の加数の共終数が大きい）で、ζ の加数が全て種なら第 3 形の扱いに回す
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 後者の引数の残りの形（`SuccResid7b` の第 2 形から、`ζ` の分割なしで種が最後の加数の前線にある場合を除いたもの） -/
def SuccResid7c (m : Nat) (π X : Tm) : Prop :=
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
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ (isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a) ∧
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

/-- 葉：`SuccResid12Or` で、残りの形を `SuccResid7c` に狭めたもの -/
def SuccResid13Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → SuccResid7c m π X → KeptOr m π X

theorem succResid12Or_of (h : SuccResid13Or) : SuccResid12Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hr
  rcases hr with h1 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, he, hcar, hnc⟩ | h3 | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hib (Or.inl h1)
  · by_cases hsp : splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)
    · obtain ⟨hsn, hpL⟩ := hsp
      have hρ := hRF.psi.piF
      have hPρ := hρ.psi
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have hζF := hPρ.xiF
      have hκF := hPρ.piF
      have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
      have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
      have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
      by_cases hT : isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a
      · exfalso
        obtain ⟨hγs, hvκ, s, a, hpe⟩ := hT
        apply hnc
        have hX := floor_eq_succ_psi hRF hs hv
        subst hX
        exact fr_floor_sub_seed hm hRF hRK hζ0 hall hγs hvκ hpe hpF
      by_cases hM : ∃ t, splitGtD p (info γ).sums = some t ∧ ¬ ltB p (lastT (info γ).sums) = true ∧
          idxOK κ p = true ∧ dom (lastT (info γ).sums) = .omega ∧
          mkApp (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero =
            some (.app (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)
      · obtain ⟨t, hsg, hlt, hok, hLd, hmk⟩ := hM
        obtain ⟨ζ', κ', γ', p', e1, rfl, hγ0, hLd', hiff, he'⟩ :=
          deadMahlo_of_branch (m := m) hRF hs hv hzs hz1 hP he hl hsn hpL hsg hlt hok hLd hmk
        cases e1
        exact Or.inr (lostOK_deadMahlo hm hRF hd hRK hγ0 hLd' (fun f h => (hiff f).mp h) (fun f h => (hiff f).mpr h) he')
      · apply h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hib
        refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hT, ?_, he, hcar, hnc⟩))
        intro t hsg hlt hok hLd hmk
        exact hM ⟨t, hsg, hlt, hok, hLd, hmk⟩
    · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hib
        (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, hsp, he, hcar, hnc⟩))
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib (Or.inr (Or.inr (Or.inl h3)))
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib (Or.inr (Or.inr (Or.inr h4)))

theorem ladderLB_of_leaves193 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid13Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves192 hI hD hS hSA hSD hSI hFL (succResid12Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
