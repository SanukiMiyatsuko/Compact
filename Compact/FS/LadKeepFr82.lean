import Compact.FS.LadKeepFr81

/-!
# 前線の保存（82）：後者の引数の第 4 形（目標 Ψ の insertAtM）で、ζ 極限・種が 0 番目以上・ζ の分割なし・種を運ぶ場合を第 3 形の扱いに回す
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem famSeq_psi_insM {ζ κ γ p : Tm} (hz1 : ζ ≠ .one) (hzs : ¬ isSucc ζ = true)
    (hge : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true)
    (hne : ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first ≠ p)
    (hsz : splitGtD p (info ζ).sums = none) :
    famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p) = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums := by
  have e : (info (.Psi ζ κ γ)).fam = .psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums := rfl
  rw [e, famSeq, mahloSeq, if_neg hz1, if_neg hzs]
  simp only []
  rw [if_neg hge, if_neg hne, hsz]

/-- 後者の引数の残りの形（`SuccResid7f` の第 4 形から、第 3 形の扱いに回るものを除いたもの） -/
def SuccResid7g (m : Nat) (π X : Tm) : Prop :=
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
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid17Or` で、残りの形を `SuccResid7g` に狭めたもの -/
def SuccResid18Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → InsBigKNot π X → SuccResid7g m π X →
    KeptOr m π X

theorem succResid17Or_of (h : SuccResid18Or) : SuccResid17Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik hr
  rcases hr with h1 | h2 | h3 | ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hnc⟩
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik (Or.inr (Or.inl h2))
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik (Or.inr (Or.inr (Or.inl h3)))
  by_cases hF : ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
      ¬ ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
        .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero (.Psi ζ κ γ) X)).seq
  · obtain ⟨hz1, hzs, hl, hsn, hcar⟩ := hF
    have hnsub : ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) → f ∈ fr (.K m) p :=
      fun hsub => hnc ⟨hcar, hsub⟩
    have hρ := hRF.psi.piF
    have hPρ := hρ.psi
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hX := floor_eq_succ_psi hRF hs hv
    subst hX
    have hp := (maxL_frt hRF hP).2.1
    have hpL : p ∈ fr κ (lastT (info ζ).sums) := by
      apply Classical.byContradiction; intro hpL
      have hlt := psi_pre_lt_first hRF hζ0 hzs hp hpL
      unfold s0Of at hlt
      rw [mkApp_idx_zero] at hlt
      exact hl (ltB_iff.mpr hlt)
    have ht := wnf_base_psi hρ hζ0
    have hne : (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p :=
      floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hzs p (maxL_frt ht hP).2.1
    have hge' : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
        (lastS (info ζ).sums) .zero .zero).getD .none).first = true := by
      rw [mkApp_idx_zero]; exact hl
    have he := hins.trans (famSeq_psi_insM hz1 hzs hge' hne hsn).symm
    have hζF := hPρ.xiF
    have hκF := hPρ.piF
    have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
    have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
    have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
    have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
    by_cases hT : isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a
    · exfalso
      obtain ⟨hγs, hvκ, s, a, hpe⟩ := hT
      exact hnsub (fr_floor_sub_seed hm hRF hRK hζ0 hall hγs hvκ hpe hpF)
    by_cases hM : ∃ t, splitGtD p (info γ).sums = some t ∧ ¬ ltB p (lastT (info γ).sums) = true ∧
        idxOK κ p = true ∧ dom (lastT (info γ).sums) = .omega ∧
        mkApp (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero =
          some (.app (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)
    · obtain ⟨t, hsg, hlt, hok, hLd, hmk⟩ := hM
      obtain ⟨ζ', κ', γ', p', e1, e2, hγ0, hLd', hiff, he'⟩ :=
        deadMahlo_of_branch (m := m) hRF hs hv hzs hz1 hP he hl hsn hpL hsg hlt hok hLd hmk
      cases e1
      exact Or.inr (lostOK_deadMahlo hm hRF hd hRK hγ0 hLd' (fun f h => (hiff f).mp h) (fun f h => (hiff f).mpr h) he')
    · apply h m _ _ hm hRF hd hs hRK hR0 hE hv hdo hin hib hik
      refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hT, ?_, he, hcar, hnsub⟩))
      intro t hsg hlt hok hLd hmk
      exact hM ⟨t, hsg, hlt, hok, hLd, hmk⟩
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik (Or.inr (Or.inr (Or.inr ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hF, hnc⟩)))

theorem ladderLB_of_leaves198 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid18Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves197 hI hD hS hSA hSD hSI hFL (succResid17Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
