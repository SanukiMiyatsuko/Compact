import Compact.FS.LadKeepFr79

/-!
# 前線の保存（80）：目標 Ψ の床で、種が ζ の最後の加数の前線になければ基本列の 0 番目より小さい（後者の引数の第 2 形を狭める）
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- `π` 未満の前線の元はそれ自身だけを前線に持つ -/
theorem fr_self_of_lt {π w p : Tm} (hw : (∃ m a, w = .Xi m a) ∨ ∃ s τ a, w = .Psi s τ a) (hwπ : Lt w π)
    (hp : p ∈ fr π w) : p = w := by
  rcases hw with ⟨m, a, rfl⟩ | ⟨s, τ, a, rfl⟩
  · rw [fr, if_pos hwπ] at hp; simpa using hp
  · rw [fr, if_pos hwπ] at hp; simpa using hp

/-- 床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ+1)`（`ζ` 極限）で、`π = Ψ^ζ_κ(γ)` の前線の元が `ζ` の最後の加数の `κ` についての前線に
    なければ、基本列の 0 番目より小さい -/
theorem psi_pre_lt_first {ζ κ γ p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) (sc γ))) (hζ0 : ζ ≠ .zero)
    (hs : ¬ isSucc ζ = true) (hp : p ∈ fr (.Psi ζ κ γ) (.Psi ζ κ γ))
    (hpL : p ∉ fr κ (lastT (info ζ).sums)) :
    Lt p (s0Of (.Psi ζ κ γ) κ γ ζ).first := by
  have hρ := ht.psi.piF
  have hP := hρ.psi
  have hζF := hP.xiF
  have hκF := hP.piF
  have hc : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain (X := sc γ) ht hc
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) (sc γ)) → u ≠ .Psi .zero (.Psi ζ κ γ) (sc γ) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, hsum, hR1, -, hRe, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, -, -, -, -, -⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by
    rcases hP₀ with h | h <;> exact h
  subst e0
  rw [hz₀]
  rw [hz₀] at hfF
  have hπκ : Lt (.Psi ζ κ γ) κ := lt_psi_targetY hρ
  rw [fr, if_neg (Lt.irrefl _), List.mem_append, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨w, hw, hpw⟩ := fr_split hρ hκF (Or.inr hπκ) hζF hp
    have hwπ : Lt w (.Psi ζ κ γ) := FWOrder.k2s hρ w hw
    rw [fr_self_of_lt (fr_shape hw) hwπ hpw] at hpL ⊢
    obtain ⟨s, hs', hws⟩ := (mem_fr_iff hζF).mp hw
    rw [hsum] at hs'
    have hRm : R ∈ summands ζ := by rw [hsum]; simp
    obtain ⟨hRF, -⟩ := summands_WNF _ hζF R hRm
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hXN : NFL (pre ++ [R]) := by rw [← hsum]; exact nfl_summands hζF
      have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
      have hyF : WNF (nsum x₀ .zero) := wnf_nsum hx₀F WNF.zero
      have hkeep := keep_of_lt hζF hsum hRF hyF hyR
      have hpre' : w ∈ fr κ (ofSummands pre) := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hws⟩
      exact FWOrder.k2s hfF w (fr_oadd_of_left hpreF hyF hkeep hpre')
    · rw [List.mem_singleton] at hs'
      subst hs'
      exact absurd (hRe ▸ hws) hpL
  · obtain ⟨w, hw, hpw⟩ := fr_split hρ hκF (Or.inr hπκ) hκF hp
    have hwπ : Lt w (.Psi ζ κ γ) := FWOrder.k2t hρ w hw
    rw [fr_self_of_lt (fr_shape hw) hwπ hpw]
    exact FWOrder.k2t hfF w hw
  · obtain ⟨w, hw, hpw⟩ := fr_split hρ hκF (Or.inr hπκ) hP.aF hp
    have hwπ : Lt w (.Psi ζ κ γ) := FWOrder.k2 hρ w hw
    rw [fr_self_of_lt (fr_shape hw) hwπ hpw]
    exact FWOrder.k2 hfF w hw

/-- 後者の引数の残りの形（`SuccResid7d` の第 2 形で、種が `ζ` の最後の加数の `κ` についての前線にあるもの） -/
def SuccResid7e (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧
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

/-- 葉：`SuccResid15Or` で、残りの形を `SuccResid7e` に狭めたもの -/
def SuccResid16Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → InsBigKNot π X → SuccResid7e m π X →
    KeptOr m π X

theorem succResid15Or_of (h : SuccResid16Or) : SuccResid15Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik hr
  apply h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik
  rcases hr with h1 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, hsp, he, hcar, hnc⟩ | h3 | h4
  · exact Or.inl h1
  · by_cases hpL : p ∈ fr κ (lastT (info ζ).sums)
    · exact Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbig, hsp, hpL, he, hcar, hnc⟩)
    · exfalso
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have hX := floor_eq_succ_psi hRF hs hv
      subst hX
      have hp := (maxL_frt hRF hP).2.1
      have hlt := psi_pre_lt_first hRF hζ0 hzs hp hpL
      unfold s0Of at hlt
      rw [mkApp_idx_zero] at hlt
      exact hl (ltB_iff.mpr hlt)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves196 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid16Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves195 hI hD hS hSA hSD hSI hFL (succResid15Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
