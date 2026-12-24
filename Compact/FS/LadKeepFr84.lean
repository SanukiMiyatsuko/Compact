import Compact.FS.LadKeepFr83

/-!
# 前線の保存（84）：後者の引数の第 2・3 形で、γ の分割なしと塞がった挿入（mkApp が none）は起きない
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 生成の `mkApp`（種 `P < R`）が作れなければ、`pre ⊕ R` は目標の引数以下 -/
theorem mkApp_none_le_arg' {τ Y P R ceil : Tm} {g : Gen} {pre : List Tm} {r : SeqD} (hτF : WNF τ) (hYF : WNF Y)
    (hsum : summands Y = pre ++ [R]) (hRF : WNF R) (hRp : isPrincipal R = true) (hPR : Lt P R)
    (hg : g.tgt? = some τ) (h : mkApp ceil g pre R r P .zero = none) :
    ∃ a, argR? τ = some a ∧ Le Y a := by
  obtain ⟨a, rt, ha, hsa, hrtF, hLrt⟩ := mkApp_none_arg hτF hg hPR hRF h
  have haF : WNF a := by
    cases τ with
    | Xi n b => simp [argR?] at ha; subst ha; exact hτF.xi.2.1
    | Psi z κ b => simp [argR?] at ha; subst ha; exact hτF.psi.aF
    | _ => simp [argR?] at ha
  refine ⟨a, ha, le_of_ne_gtY hYF haF ?_⟩
  rw [cmp_eq, hsum, hsa, cmpList_prefix]
  have := ne_gt_of_le hLrt
  rwa [cmp_eq, summands_principal hRp] at this

theorem s0Of_eq_app {ζ κ γ : Tm} : s0Of (.Psi ζ κ γ) κ γ ζ =
    SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero := by
  unfold s0Of; rw [mkApp_idx_zero]; rfl

/-- 後者の引数の残りの形（`SuccResid7g` の第 2・3 形から、起きない分岐を除いたもの） -/
def SuccResid7h (m : Nat) (π X : Tm) : Prop :=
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
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid19Or` で、残りの形を `SuccResid7h` に狭めたもの -/
def SuccResid20Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7h m π X → KeptOr m π X

theorem succResid19Or_of (h : SuccResid20Or) : SuccResid19Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  apply h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
  have hζ0of : ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .zero := by
    intro ζ κ γ e; subst e
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  rcases hr with h1 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, hsp, hpL, hlv, he, hcar, hnc⟩ |
    ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hT, hmk, he, hcar, hnc⟩ | h4
  · exact Or.inl h1
  · have hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by rw [s0Of_eq_app]; exact hl
    have hsome : ∃ t, splitGtD p (info γ).sums = some t := by
      cases hsg : splitGtD p (info γ).sums with
      | none => exact absurd (psi_none_false hRF (hζ0of ζ κ γ rfl) hzs hP hge hsg) id
      | some t => exact ⟨t, rfl⟩
    exact Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, hsp, hpL, hlv, hsome, he, hcar, hnc⟩)
  · have hζ0 := hζ0of ζ κ γ rfl
    have hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by rw [s0Of_eq_app]; exact hl
    have hρ := hRF.psi.piF
    have hPρ := hρ.psi
    have hγF := hPρ.aF
    have hκF := hPρ.piF
    have hζF := hPρ.xiF
    have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
    have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
    have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
    have hsome : ∃ t, splitGtD p (info γ).sums = some t := by
      cases hsg : splitGtD p (info γ).sums with
      | none => exact absurd (psi_none_false hRF hζ0 hzs hP hge hsg) id
      | some t => exact ⟨t, rfl⟩
    have hγ0 : γ ≠ .zero := by
      rintro rfl; obtain ⟨t, ht⟩ := hsome; simp [info, splitGtD] at ht
    have hins : ∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
        mkApp (.Psi ζ κ γ) (.psi0 κ) pre R r p .zero ≠ none := by
      intro pre R r hsg hlt hnone
      obtain ⟨hsγ, -⟩ := split_last_of_lt hγF hγ0 hpF hsg (ltB_iff.mp hlt)
      obtain ⟨-, -, -, -, hpR, -, -⟩ := splitGtD_spec hsg
      have hRm : R ∈ summands γ := by rw [hsγ]; simp
      obtain ⟨hRF', hRp⟩ := summands_WNF _ hγF R hRm
      obtain ⟨a, ha, hle⟩ := mkApp_none_le_arg' hκF hγF hsγ hRF' hRp (ltB_iff.mp hpR) rfl hnone
      exact not_lt_of_leY hγF (wnf_of_argR hκF ha) hle (arg_tgt_lt hρ a ha)
    have hdm : ¬ ltB p (lastT (info γ).sums) = true → (lastS (info γ).sums).dom ≠ .one →
        mkApp (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          none := by
      intro _ _ hnone
      obtain ⟨a, ha, hle⟩ := mkApp_none_le_arg (g := .mahlo p κ) hκF hγF hγ0 rfl hnone
      exact not_lt_of_leY hγF (wnf_of_argR hκF ha) hle (arg_tgt_lt hρ a ha)
    exact Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hT, hmk, he, hcar, hnc⟩))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves200 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid20Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves199 hI hD hS hSA hSD hSI hFL (succResid19Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
