import Compact.FS.LadKeepFr14

/-! `BigKeepAt` の和と極限の `Ω`：残りは素の対角化でない崩壊 `Ψ^0_π(X)` だけ。 -/

namespace RTKA.Fund

open Tm W

/-- 和 `a + b`：`b` で成り立てば和でも成り立つ -/
theorem bigKeep_plus {a b : Tm} (hIH : BigKeepAt b) : BigKeepAt (.plus a b) := by
  intro m σ hm hLF hd hKσ f hf
  obtain ⟨ha, hb, hap, hb0⟩ := hLF.plus
  have hdb : dom b = .big σ := hd
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hyF, hyb⟩ := (seqI_dom_big hb hdb).1.good.1 .zero WNF.zero (zero_lt hσ0)
  show f ∈ fr (.K m) (oadd a ((info b).seq.big .zero))
  rw [fr, List.mem_append] at hf
  rcases hf with hf | hf
  · refine fr_oadd_of_left ha hyF ?_ hf
    intro s h' r hs e
    rw [summands_principal hap, List.mem_singleton] at hs
    subst hs
    have hhm := (nfl_summands hyF).1 h' (by rw [e]; exact List.mem_cons_self)
    have hhb : Lt h' b := lt_of_le_of_ltY hhm.1 hyF hb (summand_le hyF (by rw [e]; exact List.mem_cons_self)) hyb
    apply le_leB
    cases b with
    | zero => exact absurd rfl hb0
    | plus b1 b2 =>
      have h1 : Le h' b1 := (lt_prin_plus_iffY hhm.1 hhm.2 hb).mp hhb
      have h2 : Le b1 s := le_of_ne_gtY hb.plus.1 ha (WNF.plus_head hLF (by rw [summands_plus]))
      exact le_transY hhm.1 hb.plus.1 ha h1 h2
    | _ =>
      have h2 : Le _ s := le_of_ne_gtY hb ha (WNF.plus_head hLF (rest := []) rfl)
      exact Or.inr (lt_of_lt_of_leY hhm.1 hb ha hhb h2)
  · exact fr_oadd_of_right ha hyF (hIH m σ hm hb hdb hKσ f hf)

/-- 極限の `Ω_c`：`c` で成り立てば `Ω_c` でも成り立つ -/
theorem bigKeep_om {c : Tm} (hs : ¬ isSucc c = true) (hIH : BigKeepAt c) : BigKeepAt (.Om c) := by
  intro m σ hm hLF hd hKσ f hf
  have hcF := hLF.om.1
  have he : (info (.Om c)).seq = .om (info c).seq := by simp [info, hs]
  have hdc : dom c = .big σ := by
    have hd' : (info (.Om c)).seq.dom = .big σ := hd
    rw [he] at hd'; exact hd'
  rw [he]
  show f ∈ fr (.K m) (.Om (sc ((info c).seq.big .zero)))
  rw [fr, sc, fr_succT]
  rw [fr] at hf
  exact hIH m σ hm hcF hdc hKσ f hf

/-- 葉：素の対角化でない崩壊 `Ψ^0_π(X)`（小さい項では成り立つと仮定） -/
def BigKeepRest2 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero →
    BigKeepAt (.Psi .zero π X)

theorem bigKeepRest_of_2 (h : BigKeepRest2) : BigKeepRest := by
  intro L hIH hr hp
  cases L with
  | zero => intro m σ _ _ hd; cases hd
  | one => intro m σ _ _ hd; cases hd
  | K n => exact absurd (Or.inl ⟨n, rfl⟩) hr
  | plus a b => exact bigKeep_plus (hIH b (by simp only [Tm.size]; omega))
  | Om c =>
    by_cases hs : isSucc c = true
    · exact absurd (Or.inr (Or.inl ⟨c, rfl, hs⟩)) hr
    · exact bigKeep_om hs (hIH c (by simp only [Tm.size]; omega))
  | Xi j q => exact absurd (Or.inr (Or.inr (Or.inl ⟨j, q, rfl⟩))) hr
  | Psi ζ π X =>
    by_cases hζ : ζ = .zero
    · subst hζ
      exact h π X hIH fun he => hp ⟨π, X, rfl, he⟩
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨ζ, π, X, rfl, hζ⟩))) hr

theorem ladderLB_of_leaves136 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest24) (hB : BigKeepRest2) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves135 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest_of_2 hB) hFM

end RTKA.Fund
