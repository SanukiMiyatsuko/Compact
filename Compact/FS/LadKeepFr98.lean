import Compact.FS.LadKeepFr97

/-!
# 前線の保存（98）：第 1 形（目標 Ξ）で `q` の分割がないなら `q` の加数は全て種 `p` なので、前線は種に入る
-/

namespace RTKA.Fund
open RTKA.W Tm

def SuccResid7v (m : Nat) (π X : Tm) : Prop :=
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
        ∃ t, splitGtD p (info q).sums = some t) ∧
      splitGtD p (info q).sums ≠ none) ∨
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

/-- 葉：`SuccResid33Or` で、残りの形を `SuccResid7v` に狭めたもの -/
def SuccResid34Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7v m π X → KeptOr m π X

theorem succResid33Or_of (h : SuccResid34Or) : SuccResid33Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbg, hpL, hlev, he, hcar, hnc, hc, hcs⟩ | h2 | h4
  · by_cases hsn : splitGtD p (info q).sums = none
    · exfalso
      have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
      have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
      subst hXe
      have hπF := hRF.psi.piF
      have hqF : WNF q := hπF.xi.2.1
      have hq0 : q ≠ .zero := hπF.xi.2.2.1
      have hKF : WNF (.K m) := WNF.K' hm
      have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
        apply Classical.byContradiction; intro hc'
        exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
      have hmj : m < j := by simp only [lev] at hlR; exact hlR
      have hKjF : WNF (.K j) := WNF.K' (by omega)
      have hLm : lastT (info q).sums ∈ summands q := by rw [summands_pre_last hq0]; simp
      have hLF := (summands_WNF _ hqF _ hLm).1
      have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
      have hpF : WNF p := WNF.of_mem_subs hqF (fr_spec hpq).1
      have hall := split_none_all_p hqF hq0 hpF (le_last_of_fr hKjF hLF hpF hpL) hsn
      have hπK : ¬ Lt (.Xi j q) (.K m) := fun h' => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h')
      apply hnc
      intro f hf
      have hfq := fr_R_xi hRK hπK hf
      obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hqF).mp hfq
      rw [hall s hs'] at hfs
      exact hfs
    · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
        (Or.inl ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbg, hpL, hlev, he, hcar, hnc, hc, hcs, hsn⟩)
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves214 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid34Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves213 hI hD hS hSA hSD hSI hFL (succResid33Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
