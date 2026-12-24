import Compact.FS.LadKeepFr85

/-!
# 添字の生成の分割は必ずある

目標 `κ` の Mahlo 添字の上限 `m(κ)` が `κ` 以上なら、その先頭の加数は `κ` 以上なので、`κ` 未満の種 `p` で
分割すると必ず分割がある（`splitGtD p (m(κ) の加数) ≠ none`）。したがって、後者の引数の葉の第 3 形で、
γ の最後の加数が後者で添字の生成の条件が成り立つ枝は、`DeadOneNot` により起きない。
-/

namespace RTKA.Fund
open RTKA RTKA.W Tm

/-- `κ` 以上の `T` の加数を、`κ` 未満の `p` で分けると分割がある -/
theorem splitGtD_some_of_le {κ T p : Tm} (hκF : WNF κ) (hκp : isPrincipal κ = true) (hTF : WNF T)
    (hpF : WNF p) (hle : Le κ T) (hp : Lt p κ) : ∃ t, splitGtD p (info T).sums = some t := by
  have hT0 : T ≠ .zero := by
    rintro rfl
    rcases hle with e | h
    · subst e; cases hκp
    · exact absurd h (not_lt_zero _)
  obtain ⟨h, r, hs⟩ : ∃ h r, summands T = h :: r := by
    cases e : summands T with
    | nil => exact absurd e (summands_ne_nil hT0)
    | cons h r => exact ⟨h, r, rfl⟩
  have hhm : h ∈ summands T := by rw [hs]; exact List.mem_cons_self
  have hhF : WNF h := (summands_WNF _ hTF _ hhm).1
  have hκh : Le κ h := by
    rcases hle with e | hlt
    · subst e; rw [summands_principal hκp] at hs; cases hs; exact Or.inl rfl
    · exact le_head_of_prin_lt hκF hκp hTF hs hlt
  have hph : ltB p h = true := ltB_iff.mpr (lt_of_lt_of_leY hpF hκF hhF hp hκh)
  rw [sums_eq, hs]
  unfold splitGtD
  simp only [List.map_cons, List.takeWhile_cons, hph]
  exact ⟨_, rfl⟩

/-- 添字の生成の条件が成り立つなら、`κ` 未満の種での `m(κ)` の分割はある -/
theorem split_mdl_some {κ p : Tm} (hκF : WNF κ) (hκt : IsTgt κ) (hpF : WNF p) (hp : Lt p κ)
    (hle : leB κ (mOfT κ) = true) : ∃ t, splitGtD p (info κ).fam.mdl = some t := by
  rw [fam_mdl hκt]
  rw [mOfT_tgt hκt] at hle
  have hκp : isPrincipal κ = true := by
    rcases hκt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ', b, rfl, -⟩ <;> rfl
  have hmF : WNF (mi κ) := by
    rcases hκt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ', b, rfl, -⟩
    · exact WNF.one
    · exact hκF.xi.2.1
    · exact hκF.psi.xiF
  exact splitGtD_some_of_le hκF hκp hmF hpF (le_of_ne_gtY hκF hmF (leB_iff.mp hle)) hp

/-- 後者の引数の残りの形（`SuccResid7i` の第 3 形に、添字の生成の条件が成り立つ枝を除いたもの） -/
def SuccResid7j (m : Nat) (π X : Tm) : Prop :=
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

/-- 葉：`SuccResid21Or` で、残りの形を `SuccResid7j` に狭めたもの -/
def SuccResid22Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7j m π X → KeptOr m π X

theorem succResid21Or_of (h : SuccResid22Or) : SuccResid21Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hmk, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · apply h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
    refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, ?_, hmk, he, hcar, hnc⟩))
    intro t hsg hlt hok hd1 hcond
    have hPρ := hRF.psi.piF.psi
    have hκF := hPρ.piF
    have hζF := hPρ.xiF
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
    have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
    have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
    have hle : leB κ (mOfT κ) = true := by
      simp only [Bool.and_eq_true] at hcond; exact hcond.1.1
    obtain ⟨⟨pre, R, r⟩, hsp⟩ := split_mdl_some hκF hPρ.tgt hpF (fr_spec hpL).2 hle
    exact hdo ζ κ γ p rfl hz1 hzs hP hl hsn hpL he hcar t hsg hlt hok hd1 hcond pre R r hsp
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr (Or.inr h4)))

theorem ladderLB_of_leaves202 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid22Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves201 hI hD hS hSA hSD hSI hFL (succResid21Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
