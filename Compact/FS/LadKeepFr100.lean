import Compact.FS.LadKeepFr99

/-!
# 前線の保存（100）：第 4 形（目標 Ψ の insertAtM）は、出どころ（`ζ` 極限・分割なし）から種を運ばない場合だけ。
`insertAtM` は種を運ぶか、`κ` の族の閉包か、対角化（対角化も種を運ぶ）なので、残りは `κ` の族の閉包だけ
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 対角化の列は種を運ぶ -/
theorem carries_of_diagSeed {m : Nat} {ceil p : Tm} {s : SeqD} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hcF : WNF ceil) (hpF : WNF p) (hpc : Lt p ceil) (hKc : Lt (.K m) ceil) (h : DiagSeed ceil p s) :
    Carries m p s := by
  rcases diag_carries_or (m := m) h with hc | hdr
  · exact hc
  rcases diagResB_of hm hBK hcF hpF hpc hKc hdr with hc | hdr
  · exact hc
  · exact diagResB_carries hm hBK hcF hKc hpF hpc hdr

/-- 目標 `Ψ^ζ_κ(γ)` の床で、`γ` への種 `p` の挿入は種を運ぶか、`κ` の族の閉包 -/
theorem insertAtM_carries_or_fam {m : Nat} {ζ κ γ p : Tm} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hρ : WNF (.Psi ζ κ γ)) (hpF : WNF p) (hpπ : Lt p (.Psi ζ κ γ)) (hKπ : Lt (.K m) (.Psi ζ κ γ)) :
    Carries m p (insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums) ∨
      insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums = famSeq (info κ).fam (.Psi ζ κ γ) (some p) := by
  have hP := hρ.psi
  have hκF := hP.piF
  have hγF := hP.aF
  have hsz : κ.size ≤ (Tm.Psi ζ κ γ).size := by simp only [Tm.size]; omega
  rcases insertAtM_cases m κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums (dlok_info γ hγF)
      (dlok_mdl (famDL_info κ hκF)) (dllt_mdl hsz) hκF (Chain.step (Chain.refl κ)) hγF hP.Ca rfl with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl (carries_of_diagSeed hm hBK hρ hpF hpπ hKπ h)

/-- 後者の引数の残りの形：目標 Ψ の insertAtM で、列が `κ` の族の閉包、種を運ばない -/
def SuccResid7x (m : Nat) (π X : Tm) : Prop :=
  ∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
    (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
    (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∧
    ¬ Carries m p (info (.Psi .zero π X)).seq

/-- 葉：`SuccResid35Or` で、残りの形を `SuccResid7x` に狭めたもの -/
def SuccResid36Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7x m π X → KeptOr m π X

theorem succResid35Or_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid36Or) : SuccResid35Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  obtain ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hF, -⟩ := hr
  have hc : ¬ Carries m p (info (.Psi .zero (.Psi ζ κ γ) X)).seq := fun hc =>
    hF ⟨hIP.1, hIP.2.1, hIP.2.2.1, hIP.2.2.2, hc⟩
  have hρ := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hpm := (maxL_frt hRF hP).2.1
  have hpF : WNF p := hρ.of_mem_subs (fr_spec hpm).1
  have hKπ : Lt (.K m) (.Psi ζ κ γ) :=
    lt_of_le_of_ltY hKF hRF hρ (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
  rcases insertAtM_carries_or_fam hm hBK hρ hpF (fr_spec hpm).2 hKπ with hc' | he
  · rw [← hins] at hc'; exact absurd hc' hc
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hins.trans he, hc⟩

theorem ladderLB_of_leaves216 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid36Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves215 hI hD hS hSA hSD hSI hFL (succResid35Or_of (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
