import Compact.FS.LadKeepFr80

/-!
# 前線の保存（81）：基本列の 0 番目は目標と同じ階なので、階の低い種はそれより小さい（後者の引数の第 1・2 形を狭める）
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem s0X_first_xi {j : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi j q) (sc q))) (hs : ¬ isSucc q = true) :
    ∃ y, (s0X (.Xi j q) j q).first = .Xi j y := by
  have hρ := ht.psi.piF
  have hq0 := hρ.xi.2.2.1
  have hc : Chain (.Xi j q) (.Xi j q) := .refl _
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi j q) (sc q)) → u ≠ .Psi .zero (.Xi j q) (sc q) → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
  obtain ⟨pre, R, -, -, -, -, -, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
  obtain ⟨P₀, x₀, -, hz₀, -⟩ := o0.form _ o0.mem
  exact ⟨_, hz₀⟩

theorem s0Of_first_psi {ζ κ γ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) (sc γ))) (hζ0 : ζ ≠ .zero)
    (hs : ¬ isSucc ζ = true) : ∃ a, (s0Of (.Psi ζ κ γ) κ γ ζ).first = .Psi a κ γ := by
  have hc : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain (X := sc γ) ht hc
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) (sc γ)) → u ≠ .Psi .zero (.Psi ζ κ γ) (sc γ) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, -, -, -, -, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, -, hz₀, -⟩ := o0.form _ o0.mem
  exact ⟨_, hz₀⟩

/-- 後者の引数の残りの形（`SuccResid7e` の第 1・2 形で、種の階が目標の階と同じもの） -/
def SuccResid7f (m : Nat) (π X : Tm) : Prop :=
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
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid16Or` で、残りの形を `SuccResid7f` に狭めたもの -/
def SuccResid17Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → InsBigKNot π X → SuccResid7f m π X →
    KeptOr m π X

theorem succResid16Or_of (h : SuccResid17Or) : SuccResid16Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik hr
  apply h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbig, hpL, he, hcar, hnc⟩ |
    ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, hsp, hpL, he, hcar, hnc⟩ | h3 | h4
  · by_cases hlv : lev p < j
    · exfalso
      have hX := floor_eq_succ_xi hRF hs hv
      subst hX
      obtain ⟨y, hy⟩ := s0X_first_xi hRF hqs
      apply hl
      apply ltB_iff.mpr
      show Lt p (s0X (.Xi j q) j q).first
      rw [hy]
      exact lt_of_lev_lt' (by simpa only [lev] using hlv)
    · exact Or.inl ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbig, hpL, hlv, he, hcar, hnc⟩
  · by_cases hlv : lev p < lev κ
    · exfalso
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have hX := floor_eq_succ_psi hRF hs hv
      subst hX
      obtain ⟨a, ha⟩ := s0Of_first_psi hRF hζ0 hzs
      unfold s0Of at ha
      rw [mkApp_idx_zero] at ha
      apply hl
      apply ltB_iff.mpr
      simp only [Option.getD_some] at ha
      rw [ha]
      exact lt_of_lev_lt' (by simpa only [lev] using hlv)
    · exact Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, hsp, hpL, hlv, he, hcar, hnc⟩)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves197 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid17Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves196 hI hD hS hSA hSD hSI hFL (succResid16Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
