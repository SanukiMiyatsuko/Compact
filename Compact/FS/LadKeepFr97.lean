import Compact.FS.LadKeepFr96

/-!
# 前線の保存（97）：第 1 形・第 2 形で分割がある場合は全て片づく
分割の加数 `R'` の共終数が大きい `σ` なら、`σ` は `R'` の部分項なので目標 `π` とは異なり、
`σ = K_n` なら `π ≤ K_n` から `p < K_n`。共終数が 0・1 は `R'` が主項で `p < R'` なので起きない
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 分割の加数の共終数 `σ`（大きい）は目標と異なり、`K_n` なら種はそれ未満 -/
theorem big_split_ok {π R' σ p : Tm} (hπF : WNF π) (hR'F : WNF R') (hdR : dom R' = .big σ)
    (hsz : R'.size < π.size) (hl : ltB σ π = false) (hpF : WNF p) (hpπ : Lt p π) :
    σ ≠ π ∧ ∀ n, σ = .K n → Lt p (.K n) := by
  have hσs : σ ∈ subs R' := (seqI_dom_big hR'F hdR).1.hσs
  have hσsz := size_le_of_mem_subs hσs
  have hne : σ ≠ π := fun e => by rw [e] at hσsz; omega
  refine ⟨hne, fun n e => ?_⟩
  subst e
  have hKF : WNF (.K n) := dom_big_wnf hR'F hdR
  have hn : 1 ≤ n := by
    have : isNF (.K n) = true := hKF
    simpa [isNF] using this
  have hle : Le π (.K n) := le_of_not_ltY hKF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl
  have hlt : Lt π (.K n) := by
    rcases hle with e | e
    · exact absurd e.symm hne
    · exact e
  have hlπ := (lt_K_iffY hπF hn).mp hlt
  exact (lt_K_iffY hpF hn).mpr (Nat.le_trans (lev_le_of_lt_gen hpπ) hlπ)

def SuccResid7u (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      ¬ lev p < j ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∧
      ¬ (¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∧
        ∃ pre' R' r' s, splitGtD p (info q).sums = some (pre', R', r') ∧
          (dom R' = .omega ∨ ∃ σ, dom R' = .big σ ∧ σ ≠ π ∧ (∀ n, σ = .K n → Lt p (.K n))) ∧
          mkApp π (.xi j) pre' R' r' p .zero = some s) ∧
      ¬ (¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∧
        ∃ t, splitGtD p (info q).sums = some t)) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ lev p < lev κ ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∧
      ¬ (¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ pre' R' r' s, splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .omega ∧
          mkApp π (.idx κ γ) pre' R' r' p .zero = some s) ∧
      ¬ (¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ pre' R' r' s σ, splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .big σ ∧ σ ≠ π ∧
          (∀ n, σ = .K n → Lt p (.K n)) ∧ mkApp π (.idx κ γ) pre' R' r' p .zero = some s) ∧
      ¬ (¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ t, splitGtD p (info ζ).sums = some t)) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid32Or` で、残りの形を `SuccResid7u` に狭めたもの -/
def SuccResid33Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7u m π X → KeptOr m π X

theorem succResid32Or_of (h : SuccResid33Or) : SuccResid32Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbg, hpL, hlev, he, hcar, hnc, hc⟩ |
    ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbg, hsn, hpL, hlev, hsg, he, hcar, hnc, hc1, hc2⟩ | h4
  · by_cases hcs : ¬ (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
        (lastS (info q).sums) .zero .one).first = p ∧ ∃ t, splitGtD p (info q).sums = some t
    · exfalso
      obtain ⟨hfe, ⟨pre', R', r'⟩, hsplit⟩ := hcs
      have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
      have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
      subst hXe
      have hπF := hRF.psi.piF
      have hqF : WNF q := hπF.xi.2.1
      have hq0 : q ≠ .zero := hπF.xi.2.2.1
      have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
        apply Classical.byContradiction; intro hc'
        exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
      have hmj : m < j := by simp only [lev] at hlR; exact hlR
      have hKjF : WNF (.K j) := WNF.K' (by omega)
      have hLm : lastT (info q).sums ∈ summands q := by rw [summands_pre_last hq0]; simp
      have hLF := (summands_WNF _ hqF _ hLm).1
      have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
      have hpF : WNF p := WNF.of_mem_subs hqF (fr_spec hpq).1
      obtain ⟨restL, hsumR, -, hpR', hr'⟩ := split_rest_p hqF hq0 hpF (le_last_of_fr hKjF hLF hpF hpL) hsplit
      have hmk := mkApp_notgt_some (ceil := .Xi j q) (pre := pre') (r := r') (c := .zero) (g := .xi j) rfl
        (ltB_iff.mpr hpR')
      obtain ⟨-, -, -, -, -, -, e⟩ := xiSplit_seq hm hRF hRK hq1 hqs hl hfe hpL hsplit hmk he
      have hRm : R' ∈ summands q := by rw [hsumR]; simp
      obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hqF R' hRm
      have hp0 : p ≠ .zero := by
        intro e'; rw [e'] at hpq; rcases fr_shape hpq with ⟨a, b, h'⟩ | ⟨a, b, c', h'⟩ <;> cases h'
      have hR'1 : R' ≠ .one := fun e' => by rw [e'] at hpR'; exact hp0 (lt_oneY hpF hpR')
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hR'F hR'p hR'1
      have hpπ : Lt p (.Xi j q) := by
        have := maxL_mem hP; rw [frB_eq_fr] at this; exact (fr_spec this).2
      apply hc
      refine ⟨hfe, pre', R', r', _, hsplit, ?_, hmk⟩
      cases hdR : dom R' with
      | zero => exact absurd hdR hd0
      | one => exact absurd hdR hd1
      | omega => exact Or.inl rfl
      | big σ =>
        right
        have hdr : (info R').seq.dom = .big σ := hdR
        have hd' : (info (.Psi .zero (.Xi j q) (succT q))).seq.dom = .omega := hd
        have hlσ : ltB σ (.Xi j q) = false := by
          cases h' : ltB σ (.Xi j q) with
          | false => rfl
          | true => rw [e] at hd'; simp [SeqD.dom, hdr, h'] at hd'
        have hsz : R'.size < (Tm.Xi j q).size := by
          have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
          simp only [Tm.size]; omega
        obtain ⟨hne, hK⟩ := big_split_ok hπF hR'F hdR hsz hlσ hpF hpπ
        exact ⟨σ, rfl, hne, hK⟩
    · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
        (Or.inl ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbg, hpL, hlev, he, hcar, hnc, hc, hcs⟩)
  · by_cases hcs : ¬ (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
        (lastS (info ζ).sums) .zero .zero).first = p ∧ ∃ t, splitGtD p (info ζ).sums = some t
    · exfalso
      obtain ⟨hfe, ⟨pre', R', r'⟩, hsplit⟩ := hcs
      have hXe := floor_eq_succ_psi hRF hs hv
      subst hXe
      have hπF := hRF.psi.piF
      have hζF : WNF ζ := hπF.psi.xiF
      have hκF : WNF κ := hπF.psi.piF
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hLF := (summands_WNF _ hζF _ hLm).1
      have hpζ : p ∈ fr κ ζ := (mem_fr_iff hζF).mpr ⟨_, hLm, hpL⟩
      have hpF : WNF p := WNF.of_mem_subs hζF (fr_spec hpζ).1
      obtain ⟨restL, hsumR, -, hpR', hr'⟩ := split_rest_p hζF hζ0 hpF (le_last_of_fr hκF hLF hpF hpL) hsplit
      have hmk := mkApp_notgt_some (ceil := .Psi ζ κ γ) (pre := pre') (r := r') (c := .zero) (g := .idx κ γ) rfl
        (ltB_iff.mpr hpR')
      obtain ⟨-, -, -, -, -, e⟩ := idxSplit_seq hRF hz1 hzs hl hfe hpL hsplit hmk he
      have hRm : R' ∈ summands ζ := by rw [hsumR]; simp
      obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hζF R' hRm
      have hp0 : p ≠ .zero := by
        intro e'; rw [e'] at hpζ; rcases fr_shape hpζ with ⟨a, b, h'⟩ | ⟨a, b, c', h'⟩ <;> cases h'
      have hR'1 : R' ≠ .one := fun e' => by rw [e'] at hpR'; exact hp0 (lt_oneY hpF hpR')
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hR'F hR'p hR'1
      have hpπ : Lt p (.Psi ζ κ γ) := by
        have := maxL_mem hP; rw [frB_eq_fr] at this; exact (fr_spec this).2
      cases hdR : dom R' with
      | zero => exact absurd hdR hd0
      | one => exact absurd hdR hd1
      | omega => exact hc1 ⟨hfe, pre', R', r', _, hsplit, hdR, hmk⟩
      | big σ =>
        have hdr : (info R').seq.dom = .big σ := hdR
        have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
        have hlσ : ltB σ (.Psi ζ κ γ) = false := by
          cases h' : ltB σ (.Psi ζ κ γ) with
          | false => rfl
          | true => rw [e] at hd'; simp [SeqD.dom, hdr, h'] at hd'
        have hsz : R'.size < (Tm.Psi ζ κ γ).size := by
          have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
          simp only [Tm.size]; omega
        obtain ⟨hne, hK⟩ := big_split_ok hπF hR'F hdR hsz hlσ hpF hpπ
        exact hc2 ⟨hfe, pre', R', r', _, σ, hsplit, hdR, hne, hK, hmk⟩
    · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
        (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbg, hsn, hpL, hlev, hsg, he, hcar, hnc, hc1, hc2, hcs⟩))
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves213 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid33Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves212 hI hD hS hSA hSD hSI hFL (succResid32Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
