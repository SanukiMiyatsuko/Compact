import Compact.FS.LadKeepFr53

/-!
# 前線の保存（54）：後者の引数の場合分け

`Ψ^0_π(X)`（`X` 後者）の列は、`X - 1` が有効なら仮定 h4 で除かれ、無効なら `X = 目標の引数 + 1` で
列は族の閉包 `famSeq (info π).fam π (maxL (frB π π))`。目標 `Ξ_j(q)`・`Ψ^ζ_κ(γ)`（`q`・`ζ` 極限）で
素の近似の 0 番目 `first` と種 `p` の比べ方で分ける。残るのは `SuccResid` の形だけ。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 後者の引数で、`LostFrPsiSucc` の仮定では除けない列の形 -/
def SuccResid (m : Nat) (π X : Tm) : Prop :=
  (∃ j q p, π = .Xi j q ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p) ∨
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p) ∨
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

theorem lostFr_succ {m : Nat} {π X : Tm} (hRF : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (h4 : isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧ False)
    (h5 : isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ False)
    (h6 : isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        False)
    (h7 : isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p)
    (h8 : isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          splitGtD p (info ζ).sums = none))
    (h15 : ∀ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
      (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) → False) :
    SuccResid m π X := by
  by_cases hv : validR π (pred X) = true
  · obtain ⟨z, -, h⟩ := h4 hs hv
    exact h.elim
  have hv' : validR π (pred X) = false := by simpa using hv
  have he : (info (.Psi .zero π X)).seq = famSeq (info π).fam π (maxL (frB π π)) := by
    rw [info_seq_psi0, cs_fam hRF hs hv']
  -- 種があって `Carries` と前線の包含がそろえば h15 に反する
  have famP : ∀ p, maxL (frB π π) = some p →
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) := by
    intro p hp hc
    exact h15 p (by rw [he, hp]) hc.1 hc.2
  rcases hRF.psi.tgt with ⟨c, rfl, -⟩ | ⟨j, q, rfl⟩ | ⟨ζ, κ, γ, rfl, hζ⟩
  · exfalso
    exact absurd (show validR (.Om c) (pred X) = true from rfl) hv
  · rcases h5 hs hv' j q rfl with ⟨hq1, hqs⟩ | h
    · have he' := he
      rw [info_fam_xi] at he'
      have e1 : ∀ P, famSeq (.xi j q (info q).sums) (.Xi j q) P = mahloVK j q (info q).sums (.Xi j q) P :=
        fun P => by unfold famSeq; rfl
      rw [e1] at he'
      unfold mahloVK at he'
      rw [if_neg hq1, if_neg hqs] at he'
      dsimp only at he'
      cases hP : maxL (frB (.Xi j q) (.Xi j q)) with
      | none =>
        rw [hP] at he'
        exfalso
        rcases h7 hs hv' j q rfl hq1 hqs with ⟨-, hne⟩ | ⟨p, hp, -⟩
        · exact hne he'
        · rw [hP] at hp; cases hp
      | some p =>
        rw [hP] at he'
        dsimp only at he'
        by_cases hl : ltB p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
            .zero .one).first = true
        · rw [if_pos hl] at he'
          exfalso
          rcases h7 hs hv' j q rfl hq1 hqs with ⟨-, hne⟩ | ⟨p', hp', hge, -⟩
          · exact hne he'
          · rw [hP] at hp'; cases hp'; exact hge hl
        by_cases hfe : (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
            .zero .one).first = p
        · exact Or.inl ⟨j, q, p, rfl, hqs, hP, hfe⟩
        · exact Or.inr (Or.inr (Or.inl ⟨j, q, p, rfl, hq1, hqs, hP, hl, by rw [he, hP], famP p hP⟩))
    · exact h.elim
  · rcases h6 hs hv' ζ κ γ rfl with ⟨hz1, hzs⟩ | ⟨x, -, -, h⟩
    · have he' := he
      rw [info_fam_psi] at he'
      have e1 : ∀ P, famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) (.Psi ζ κ γ) P =
          mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums P := fun P => by unfold famSeq; rfl
      rw [e1] at he'
      unfold mahloSeq at he'
      rw [if_neg hz1, if_neg hzs] at he'
      dsimp only at he'
      rw [mkApp_idx_zero] at he'
      simp only [Option.getD_some] at he'
      cases hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
      | none =>
        rw [hP] at he'
        exfalso
        rcases h8 hs hv' ζ κ γ rfl hz1 hzs with ⟨-, hne⟩ | ⟨p, hp, -⟩
        · exact hne he'
        · rw [hP] at hp; cases hp
      | some p =>
        rw [hP] at he'
        dsimp only at he'
        by_cases hl : ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
            (lastS (info ζ).sums) .zero .zero).first = true
        · rw [if_pos hl] at he'
          exfalso
          rcases h8 hs hv' ζ κ γ rfl hz1 hzs with ⟨-, hne⟩ | ⟨p', hp', hge, -⟩
          · exact hne he'
          · rw [hP] at hp'; cases hp'; exact hge hl
        by_cases hfe : (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
            (lastS (info ζ).sums) .zero .zero).first = p
        · exact Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hzs, hP, hfe⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, by rw [he, hP], famP p hP⟩))
    · exact h.elim

/-- 葉：後者の引数で `SuccResid` の形では前線が保たれる -/
def SuccResidKept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid m π X →
    KeptFr m (.Psi .zero π X)

theorem lostFrPsiSucc_of (h : SuccResidKept) : LostFrPsiSucc := by
  intro m π X hm hRF hd _ hs hRK hR0 _ _ _ h4 h5 h6 h7 h8 _ _ _ _ _ _ h15
  exact Or.inl (h m π X hm hRF hd hs hRK hR0 (lostFr_succ hRF hs h4 h5 h6 h7 h8 h15))

theorem ladderLB_of_leaves174 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResidKept) (hLR : LimResidKept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves173 hI hD hS hSA hSD hSI hFL (lostFrPsiSucc_of hLS) hLR hB hBK hFM

end RTKA.Fund
