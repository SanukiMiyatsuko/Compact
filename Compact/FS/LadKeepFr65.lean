import Compact.FS.LadKeepFr64

/-!
# 前線の保存（65）：後者の引数の葉の結論を「前線が保たれるか、落ちる種について前線の性質」に戻す

広げた項の族（`Ψ^0_{Ξ_3(K_2+ε_0+ω)}(K_2+ε_0+ω+1)` など）では、族の列で前線が保たれない
（`KeptFr` が偽）が、落ちる種については `FrConcl` が成り立つ。そこで葉を `KeptOr` にする。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 後者の引数で、上流の仮定（目標の加数の最後の共終数と種）-/
def SuccInfo (π X : Tm) : Prop :=
  (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧ False) ∧
  (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
    ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
        (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
      (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p) ∧
  (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
    ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
        (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
        splitGtD p (info ζ).sums = none))

/-- 後者の引数で、目標の基本列そのもの（`X = q + 1` の場合）を除く仮定 -/
def SuccExcl (π X : Tm) : Prop :=
  (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) ∧
  (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero)

def SuccResid5Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid2 m π X → SuccExcl π X → SuccInfo π X →
    SuccResid5 m π X →
    KeptOr m π X

def SuccResid4Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid2 m π X → SuccExcl π X → SuccInfo π X →
    SuccResid4 m π X →
    KeptOr m π X

def SuccResid3Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid2 m π X → SuccExcl π X → SuccInfo π X →
    SuccResid3 m π X →
    KeptOr m π X

def SuccResid2Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X → SuccInfo π X →
    SuccResid2 m π X →
    KeptOr m π X

def SuccResidOr : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X → SuccInfo π X →
    SuccResid m π X →
    KeptOr m π X

theorem succResid4Or_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid5Or) : SuccResid4Or := by
  intro m π X hm hRF hd hs hRK hR0 h2 hE hI hr
  rcases hr with ⟨p, hP, -, hdr, hnc⟩ | hr | hr
  · have hπF := hRF.psi.piF
    have hKF : WNF (.K m) := WNF.K' hm
    have hpm := (maxL_frt hRF hP).2.1
    have hpF : WNF p := hπF.of_mem_subs (fr_spec hpm).1
    have hKπ : Lt (.K m) π :=
      lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
    exact absurd (diagResB_carries hm hBK hπF hKπ hpF (fr_spec hpm).2 hdr) hnc
  · exact h m π X hm hRF hd hs hRK hR0 h2 hE hI (Or.inl hr)
  · exact h m π X hm hRF hd hs hRK hR0 h2 hE hI (Or.inr hr)

theorem succResid3Or_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid4Or) : SuccResid3Or := by
  intro m π X hm hRF hd hs hRK hR0 h2 hE hI hr
  rcases hr with ⟨j, q, p, -, hP, he, hdr, hnc⟩ | ⟨j, q, p, -, hP, he, hc, hsub⟩ |
    ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, he, hnc⟩
  · exact h m π X hm hRF hd hs hRK hR0 h2 hE hI (Or.inl ⟨p, hP, he, hdr, hnc⟩)
  · exact h m π X hm hRF hd hs hRK hR0 h2 hE hI (Or.inr (Or.inl ⟨p, hP, he, hc, hsub⟩))
  · by_cases hc : Carries m p (info (.Psi .zero (.Psi ζ κ γ) X)).seq
    · exact h m _ X hm hRF hd hs hRK hR0 h2 hE hI (Or.inr (Or.inl ⟨p, hP, he, hc, fun hsub => hnc ⟨hc, hsub⟩⟩))
    have hρ := hRF.psi.piF
    have hKF : WNF (.K m) := WNF.K' hm
    have hpm := (maxL_frt hRF hP).2.1
    have hpF : WNF p := hρ.of_mem_subs (fr_spec hpm).1
    have hKπ : Lt (.K m) (.Psi ζ κ γ) :=
      lt_of_le_of_ltY hKF hRF hρ (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hne := fun e => sp1_false hρ hζ0 hzs hP e
    rcases psi_fam_carries_or m hρ hz1 hzs hl hne with hc' | hdg | hins
    · rw [← he] at hc'; exact absurd hc' hc
    · rw [← he] at hdg
      rcases diag_carries_or (m := m) hdg with hc' | hdr
      · exact absurd hc' hc
      rcases diagResB_of hm hBK hρ hpF (fr_spec hpm).2 hKπ hdr with hc' | hdr
      · exact absurd hc' hc
      · exact h m _ X hm hRF hd hs hRK hR0 h2 hE hI (Or.inl ⟨p, hP, he, hdr, hc⟩)
    · exact h m _ X hm hRF hd hs hRK hR0 h2 hE hI (Or.inr (Or.inr ⟨ζ, κ, γ, p, rfl, ⟨hz1, hzs, hl, hins.1⟩, hP, by rw [he, hins.2], hnc⟩))

theorem succResid2Or_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid3Or) : SuccResid2Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hI hr
  have h2 := hr
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, he, hnc⟩ | hr
  · by_cases hc : Carries m p (info (.Psi .zero (.Xi j q) X)).seq
    · exact h m _ X hm hRF hd hs hRK hR0 h2 hE hI (Or.inr (Or.inl ⟨j, q, p, rfl, hP, he, hc, fun hsub => hnc ⟨hc, hsub⟩⟩))
    · have hρ := hRF.psi.piF
      have hKF : WNF (.K m) := WNF.K' hm
      have hpm := (maxL_frt hRF hP).2.1
      have hpF : WNF p := hρ.of_mem_subs (fr_spec hpm).1
      have hKπ : Lt (.K m) (.Xi j q) :=
        lt_of_le_of_ltY hKF hRF hρ (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
      have hne := fun e => sx1_false hρ hqs hP e
      rcases xi_fam_carries_or m hρ hq1 hqs hl hne with hc' | hdg
      · rw [← he] at hc'; exact absurd hc' hc
      rw [← he] at hdg
      rcases diag_carries_or (m := m) hdg with hc' | hdr
      · exact absurd hc' hc
      rcases diagResB_of hm hBK hρ hpF (fr_spec hpm).2 hKπ hdr with hc' | hdr
      · exact absurd hc' hc
      · exact h m _ X hm hRF hd hs hRK hR0 h2 hE hI (Or.inl ⟨j, q, p, rfl, hP, he, hdr, hc⟩)
  · exact h m π X hm hRF hd hs hRK hR0 h2 hE hI (Or.inr (Or.inr hr))

theorem succResidOr_of (h : SuccResid2Or) : SuccResidOr := by
  intro m π X hm hRF hd hs hRK hR0 hE hI hr
  exact h m π X hm hRF hd hs hRK hR0 hE hI (succResid2_of hRF hr)

theorem lostFrPsiSucc_of' (h : SuccResidOr) : LostFrPsiSucc := by
  intro m π X hm hRF hd _ hs hRK hR0 _ hx hi h4 h5 h6 h7 h8 _ _ _ _ _ _ h15
  exact h m π X hm hRF hd hs hRK hR0 ⟨hx, hi⟩ ⟨h4, h7, h8⟩ (lostFr_succ hRF hs h4 h5 h6 h7 h8 h15)

theorem ladderLB_of_leaves185 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid5Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves173 hI hD hS hSA hSD hSI hFL
    (lostFrPsiSucc_of' (succResidOr_of (succResid2Or_of (bigKeepK_of_21 hBK) (succResid3Or_of (bigKeepK_of_21 hBK)
      (succResid4Or_of (bigKeepK_of_21 hBK) hLS)))))
    (limResidKept_of (bigKeep_of_23 hB) (limResid2Kept_of (limResid3Kept_of (bigKeepK_of_21 hBK)
      (limResid4Kept_of (bigKeepK_of_21 hBK) (limResid5Kept_of (bigKeepK_of_21 hBK) (limResid6Kept_of
        (limResid7Kept_of (bigKeepK_of_21 hBK) (limResid8Kept_of hLR))))))))
    hB hBK hFM

end RTKA.Fund
