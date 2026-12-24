import Compact.FS.LadKeepFr59

/-!
# 前線の保存（60）：目標 Ψ の後者の引数の族の列

目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）の族の列 `mahloSeq` に種 `p` を入れたものは、種を運ぶか、対角化か、`insertAtM` に回る。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 Ψ の insertAtM の出どころ：`ζ` 極限・種が素の近似の 0 番目以上・`ζ` の分割なし -/
def InsProv (π ζ κ γ p : Tm) : Prop :=
  ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
    ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
    splitGtD p (info ζ).sums = none

/-- 目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）の族の列は種を運ぶか、対角化か、`insertAtM` -/
theorem psi_fam_carries_or (m : Nat) {ζ κ γ p : Tm} (hρ : WNF (.Psi ζ κ γ)) (hz1 : ζ ≠ .one) (hzs : ¬ isSucc ζ = true)
    (hl : ¬ ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
      .zero .zero).first = true)
    (hne : ¬ (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
      .zero .zero).first = p) :
    Carries m p (famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p)) ∨
      DiagSeed (.Psi ζ κ γ) p (famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p)) ∨
      (splitGtD p (info ζ).sums = none ∧ famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p) =
        insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums) := by
  have hζF : WNF ζ := hρ.psi.xiF
  rw [info_fam_psi]
  have e1 : ∀ P, famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) (.Psi ζ κ γ) P =
      mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums P := fun P => by unfold famSeq; rfl
  rw [e1]
  unfold mahloSeq
  rw [if_neg hz1, if_neg hzs]
  dsimp only
  rw [mkApp_idx_zero]
  simp only [Option.getD_some]
  rw [if_neg hl, if_neg hne]
  cases hsp : splitGtD p (info ζ).sums with
  | none => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    dsimp only
    obtain ⟨hr, ⟨rest, hsum⟩, -⟩ := splitGtD_sums hζF ⟨[], by simp⟩ hsp
    have hRm : R ∈ summands ζ := by rw [hsum]; simp
    have hRF := (summands_WNF _ hζF R hRm).1
    cases hmk : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero with
    | none =>
      exfalso
      obtain ⟨-, -, hpR⟩ := splitGtD_sums hζF ⟨[], by simp⟩ hsp
      rw [mkApp_notgt_some rfl (ltB_iff.mpr hpR)] at hmk
      cases hmk
    | some s =>
      dsimp only
      have hsz : R.size < (Tm.Psi ζ κ γ).size := by
        have h1 := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
        simp only [Tm.size]
        omega
      rcases mkApp_carries_or (m := m) hmk ⟨hr, hRF⟩ (fun _ => Or.inr hsz) (fun τ h => by cases h) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)


/-- 後者の引数の残りの形：族の列の対角化（`DiagResB`）、種を運ぶが前線が種に入らない、目標 Ψ の `insertAtM` -/
def SuccResid4 (m : Nat) (π X : Tm) : Prop :=
  (∃ p, maxL (frB π π) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagResB π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π π) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：後者の引数で `SuccResid4` の形では前線が保たれる -/
def SuccResid4Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid4 m π X →
    KeptFr m (.Psi .zero π X)

theorem succResid3Kept_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid4Kept) : SuccResid3Kept := by
  intro m π X hm hRF hd hs hRK hR0 hr
  rcases hr with ⟨j, q, p, -, hP, he, hdr, hnc⟩ | ⟨j, q, p, -, hP, he, hc, hsub⟩ |
    ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, he, hnc⟩
  · exact h m π X hm hRF hd hs hRK hR0 (Or.inl ⟨p, hP, he, hdr, hnc⟩)
  · exact h m π X hm hRF hd hs hRK hR0 (Or.inr (Or.inl ⟨p, hP, he, hc, hsub⟩))
  · by_cases hc : Carries m p (info (.Psi .zero (.Psi ζ κ γ) X)).seq
    · exact h m _ X hm hRF hd hs hRK hR0 (Or.inr (Or.inl ⟨p, hP, he, hc, fun hsub => hnc ⟨hc, hsub⟩⟩))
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
      · exact h m _ X hm hRF hd hs hRK hR0 (Or.inl ⟨p, hP, he, hdr, hc⟩)
    · exact h m _ X hm hRF hd hs hRK hR0 (Or.inr (Or.inr ⟨ζ, κ, γ, p, rfl, ⟨hz1, hzs, hl, hins.1⟩, hP, by rw [he, hins.2], hnc⟩))

theorem ladderLB_of_leaves181 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid4Kept) (hLR : LimResid6Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves180 hI hD hS hSA hSD hSI hFL (succResid3Kept_of (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
