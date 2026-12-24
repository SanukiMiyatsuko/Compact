import Compact.FS.LadKeepFr62

/-!
# 前線の保存（63）：対角化は種を運ぶ（既存の `diag_carries_or2`・`diagRes2_carries` による）

`DiagResB` は `DiagRes` の一部で、`DiagRes` は全て種を運ぶ（共終数が K でない素の近似の型は大きさで起きず、
塔の始点が種のずらしは `shift_start_carries`）。よって残りの形の「対角化 ∧ 種を運ばない」は起きない。
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem diagResB_carries {m : Nat} {ceil p : Tm} {s : SeqD} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hceilF : WNF ceil) (hKc : Lt (.K m) ceil) (hpF : WNF p) (hpc : Lt p ceil) (h : DiagResB ceil p s) :
    Carries m p s := by
  have hpK : ∀ n, 1 ≤ n → Le ceil (.K n) → Lt p (.K n) := fun n hn hle =>
    lt_of_lt_of_leY hpF hceilF (WNF.K' hn) hpc hle
  have hD : DiagRes ceil p s := by
    obtain ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, e⟩ := h
    rcases e with ⟨e, hsc, hk, ho, hso, -⟩ | e
    · exact ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, Or.inl ⟨e, hsc, hk, ho, Or.inr hso⟩⟩
    · exact ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, Or.inr e⟩
  rcases diag_carries_or2 hm hBK hceilF hKc hpF hpK hD with hc | hd
  · exact hc
  · exact diagRes2_carries hm hBK hceilF hKc hpF hpK hd

/-- 極限の引数の残り：族の列で種を運ぶが、前線が種に入らない -/
def LimResid8 (m : Nat) (π X : Tm) : Prop :=
  ∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
    Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)

/-- 葉：極限の引数で `LimResid8` の形では前線が保たれる -/
def LimResid8Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid8 m π X → KeptFr m (.Psi .zero π X)

theorem limResid7Kept_of (hBK : ∀ L, BigKeepKAt L) (h : LimResid8Kept) : LimResid7Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  rcases hr with ⟨p, hp, -, -, hdr, hnc⟩ | hr
  · have hXF := hRF.psi.aF
    have hπF := hRF.psi.piF
    have hKF : WNF (.K m) := WNF.K' hm
    have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
    have hpF : WNF p := WNF.of_mem_subs hXF (fr_spec hpX).1
    have hKπ : Lt (.K m) π :=
      lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
    exact absurd (diagResB_carries hm hBK hπF hKπ hpF (fr_spec hpX).2 hdr) hnc
  · exact h m π X hm hRF hd hX hs hRK hR0 hr

/-- 後者の引数の残り：族の列で種を運ぶが前線が種に入らない、目標 Ψ の `insertAtM` -/
def SuccResid5 (m : Nat) (π X : Tm) : Prop :=
  (∃ p, maxL (frB π π) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：後者の引数で `SuccResid5` の形では前線が保たれる -/
def SuccResid5Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid5 m π X →
    KeptFr m (.Psi .zero π X)

theorem succResid4Kept_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid5Kept) : SuccResid4Kept := by
  intro m π X hm hRF hd hs hRK hR0 hr
  rcases hr with ⟨p, hP, -, hdr, hnc⟩ | hr | hr
  · have hπF := hRF.psi.piF
    have hKF : WNF (.K m) := WNF.K' hm
    have hpm := (maxL_frt hRF hP).2.1
    have hpF : WNF p := hπF.of_mem_subs (fr_spec hpm).1
    have hKπ : Lt (.K m) π :=
      lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
    exact absurd (diagResB_carries hm hBK hπF hKπ hpF (fr_spec hpm).2 hdr) hnc
  · exact h m π X hm hRF hd hs hRK hR0 (Or.inl hr)
  · exact h m π X hm hRF hd hs hRK hR0 (Or.inr hr)

theorem ladderLB_of_leaves183 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid5Kept) (hLR : LimResid8Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves182 hI hD hS hSA hSD hSI hFL (succResid4Kept_of (bigKeepK_of_21 hBK) hLS)
    (limResid7Kept_of (bigKeepK_of_21 hBK) hLR) hB hBK hFM

end RTKA.Fund
