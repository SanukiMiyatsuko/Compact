import Compact.FS.LadKeepFr8

/-! 後者の引数で `X - 1` が無効、目標 `Ξ_j(q)`（`q` 極限）・`Ψ^ζ_κ(γ)`（`ζ` 極限）のとき、列が素の近似 `s0` で
最後の加数の共終数が ω なら既に証明済み。残りは最後の加数が対角化型か、種が `s0` の 0 番目以上の場合。 -/

namespace RTKA.Fund

open Tm W

/-- 葉：`LostFrPsiRest18` に、目標の引数・添字が極限の場合の形の条件を加えたもの -/
def LostFrPsiRest19 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagRes π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagRes π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        DiagRes π x (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true) →
    KeptOr m π X

theorem dom_last_omega {q : Tm} (hqF : WNF q) (hq0 : q ≠ .zero) (hs : ¬ isSucc q = true)
    (hb : ¬ ∃ σ, dom (lastT (info q).sums) = .big σ) : dom (lastT (info q).sums) = .omega := by
  have hsum := summands_pre_last hq0
  have e := dom_of_summands_last _ hqF hsum
  rw [← e]
  cases hd : dom q with
  | zero => exact absurd ((dom_eq_zero_iff hqF).mp hd) hq0
  | one => exact absurd ((dom_eq_one_iff hqF).mp hd) hs
  | omega => rfl
  | big σ => exact absurd ⟨σ, by rw [← e]; exact hd⟩ hb

theorem rest18_of_rest19 (h : LostFrPsiRest19) : LostFrPsiRest18 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 ?_ ?_
  · intro hs hv j q e hq1 hqs
    subst e
    apply Classical.byContradiction
    intro hn
    have hb : ¬ ∃ σ, dom (lastT (info q).sums) = .big σ := fun hb => hn (Or.inl hb)
    have hπF := hRF.psi.piF
    have hqF : WNF q := hπF.xi.2.1
    have hq0 : q ≠ .zero := hπF.xi.2.2.1
    have hdω := dom_last_omega hqF hq0 hqs hb
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    have hlast : lastS (info q).sums = (info (lastT (info q).sums)).seq := lastS_coh (coh_sums q)
    have e : (info (.Psi .zero (.Xi j q) X)).seq =
        SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_xi]
      unfold famSeq
      unfold mahloVK
      rw [if_neg hq1, if_neg hqs]
      dsimp only
      cases hP : maxL (frB (.Xi j q) (.Xi j q)) with
      | none => rfl
      | some p =>
        dsimp only
        have hl : ltB p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
            (lastS (info q).sums) .zero .one).first = true :=
          Classical.byContradiction fun hl => hn (Or.inr ⟨p, hP, hl⟩)
        rw [if_pos hl]
    rw [hlast] at e
    exact h2 j q (preT (info q).sums) (lastT (info q).sums) rfl hXe (summands_pre_last hq0) hdω e
  · intro hs hv ζ κ γ e hz1 hzs
    subst e
    apply Classical.byContradiction
    intro hn
    have hb : ¬ ∃ σ, dom (lastT (info ζ).sums) = .big σ := fun hb => hn (Or.inl hb)
    have hπF := hRF.psi.piF
    have hζF : WNF ζ := hπF.psi.xiF
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hdω := dom_last_omega hζF hζ0 hzs hb
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    have hlast : lastS (info ζ).sums = (info (lastT (info ζ).sums)).seq := lastS_coh (coh_sums ζ)
    have e : (info (.Psi .zero (.Psi ζ κ γ) X)).seq =
        SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_psi]
      unfold famSeq
      unfold mahloSeq
      rw [if_neg hz1, if_neg hzs]
      dsimp only
      rw [mkApp_idx_zero]
      simp only [Option.getD_some]
      cases hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
      | none => rfl
      | some p =>
        dsimp only
        have hl : ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
            (lastS (info ζ).sums) .zero .zero).first = true :=
          Classical.byContradiction fun hl => hn (Or.inr ⟨p, hP, hl⟩)
        rw [if_pos hl]
    rw [hlast] at e
    exact h3 ζ κ γ (preT (info ζ).sums) (lastT (info ζ).sums) rfl hXe (summands_pre_last hζ0) hdω e

theorem ladderLB_of_leaves130 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest19) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves129 hI hD hS hSA hSD hSI hFL (rest18_of_rest19 hLP) hFM

end RTKA.Fund
