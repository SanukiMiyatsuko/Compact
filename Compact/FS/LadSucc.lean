import Compact.FS.LadFam

/-! 後者の引数（`X - 1` が有効）の崩壊 `Ψ^0_π(X)` の列の振り分け（`SuccCaseGen`）。

`cs π X = mahloSeq π πf π (X - 1) … (mi π) …`（`mi(Ω_c) = 1`、`mi(Ξ_m(q)) = q`、`mi(Ψ^ζ_κ(γ)) = ζ`）。
* `μ = mi π = 1`：種 `Ψ^0_π(X - 1)` の挿入（`insertAtM`）。
* `μ` が後者：Mahlo 添字の生成（仮定 `SuccIdxCase`）か、種 `Ψ^{μ-1}_π(X - 1)` の挿入。
* `μ` が極限：Mahlo 添字の生成（仮定 `SuccIdxCase`）。
挿入は、種より大きい加数での近似（仮定 `SuccAppCase`）、塞がる場合（仮定 `SuccDeadCase`）、族の閉包。
族の閉包は、`Ω` なら種の倍数（`ladL_mul`）、Ξ なら `Ω` の塔（`ladL_tower`。種は不動点）か Ξ の生成の近似
（仮定 `SuccXiCase`）、Mahlo 型なら下の目標の族（仮定 `SuccMahloFamCase`）。 -/

namespace RTKA.Fund

open Tm W

/-- `0` か `Ω` の不動点 -/
def FixZ (G : Tm) : Prop := G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G

theorem fixZ_maxO {p x : Tm} (hp : FixZ p) (hx : FixZ x) : FixZ (maxO (some p) x) := by
  show FixZ (if ltB p x then x else p)
  split
  · exact hx
  · exact hp

theorem wnf_maxO {p x : Tm} (hp : WNF p) (hx : WNF x) : WNF (maxO (some p) x) := by
  show WNF (if ltB p x then x else p)
  split
  · exact hx
  · exact hp

theorem fixZ_floorLev (m : Nat) : FixZ (floorLev m) := by
  unfold floorLev
  split
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem wnf_floorLev (m : Nat) : WNF (floorLev m) := by
  unfold floorLev
  split
  · exact WNF.zero
  · exact WNF.K' (by omega)

theorem wnf_xi_pred_of {m : Nat} {q : Tm} (hρ : WNF (.Xi m q)) (hs : isSucc q = true) (h1 : q ≠ .one) :
    WNF (.Xi m (pred q)) := by
  obtain ⟨hm, hqF, -, hle, hqC⟩ := hρ.xi
  have hpq := pred_lt hqF hs
  have hpF := wnf_pred hqF
  have hpne : pred q ≠ .zero := by
    intro e
    apply h1
    rw [← succT_pred hqF hs, e]
    rfl
  exact wnf_xi_mk hm hpF hpne
    (ne_gt_of_le (le_transY hpF hqF (WNF.succK hm) (Or.inr hpq) (le_of_ne_gtY hqF (WNF.succK hm) hle)))
    (inC_pred_self hqF hs hqC)

/-- 挿入の種の形：`μ = 1` なら `Ψ^0_π(X-1)`、`μ` が後者なら `Ψ^{μ-1}_π(X-1)` -/
def SeedIdx (π ξ : Tm) : Prop :=
  (mi π = .one ∧ ξ = .zero) ∨ (mi π ≠ .one ∧ isSucc (mi π) = true ∧ ξ = pred (mi π))

/-- 後者の引数の種の挿入：種より大きい加数での近似（`mkApp`）の出力の場合の仮定 -/
def SuccAppCase : Prop :=
  ∀ π X ξ (pre : List Tm) R r s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = false →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = some s →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

/-- 種の挿入に来る Mahlo 添字の経路（`mi π = 1`、後者で添字の生成が起きない） -/
def SeedRoute (π X : Tm) : Prop :=
  mi π = .one ∨ (isSucc (mi π) = true ∧ (splitPosD π (info (mi π)).sums.dropLast = none ∨
    ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
      mkApp π (.idx π (pred X)) pre R r (maxO none (.Psi (pred (mi π)) π (pred X))) .zero = none))

/-- 挿入が塞がる経路：種より大きい加数があり、Mahlo 添字に種を持てるか、近似が作れない -/
def DeadRoute (π X ξ : Tm) : Prop :=
  ∃ pre R r, splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) ∧
    ((!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = true ∨
      mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = none)

/-- 後者の引数の種の挿入が塞がる（`deadSeqM`）場合の仮定 -/
def SuccDeadCase : Prop :=
  ∀ π X ξ, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → SeedIdx π ξ →
    SeedRoute π X → DeadRoute π X ξ →
    (info (.Psi .zero π X)).seq = deadSeqM π (info π).fam π (.Psi ξ π (pred X)) (pred X) (info (pred X)).sums →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

/-- 後者の引数の Mahlo 添字の生成の場合の仮定 -/
def SuccIdxCase : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

/-- 後者の引数（目標 `Ξ_m(q)`、`q` は後者）の Ξ の族の閉包で、Ξ の生成の近似の場合の仮定 -/
def SuccXiCase : Prop :=
  ∀ (m : Nat) q X (pre : List Tm) R r s, WNF (.Psi .zero (.Xi m q) X) → isSucc X = true →
    validR (.Xi m q) (pred X) = true → q ≠ .one → isSucc q = true →
    splitPosD (.Xi m q) (info q).sums.dropLast = some (pre, R, r) →
    mkApp (.Xi m q) (.xi m) pre R r (maxO (some (.Psi (pred q) (.Xi m q) (pred X))) (.Xi m (pred q))) .zero =
      some s →
    (info (.Psi .zero (.Xi m q) X)).seq = s → SubLad (.Psi .zero (.Xi m q) X) → LadL s

/-- 後者の引数（Mahlo 型の目標 `Ψ^ζ_κ(γ)`）の族の閉包の場合の仮定 -/
def SuccMahloFamCase : Prop :=
  ∀ ζ κ γ X ξ, WNF (.Psi .zero (.Psi ζ κ γ) X) → isSucc X = true → validR (.Psi ζ κ γ) (pred X) = true →
    SeedIdx (.Psi ζ κ γ) ξ → WNF (.Psi ξ (.Psi ζ κ γ) (pred X)) →
    splitGtD (.Psi ξ (.Psi ζ κ γ) (pred X)) (info (pred X)).sums = none →
    (info (.Psi .zero (.Psi ζ κ γ) X)).seq =
      mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums
        (some (.Psi ξ (.Psi ζ κ γ) (pred X))) →
    SubLad (.Psi .zero (.Psi ζ κ γ) X) → LadL (info (.Psi .zero (.Psi ζ κ γ) X)).seq

/-- 種 `Ψ^ξ_π(X - 1)` の挿入の列の振り分け -/
theorem ladL_succ_ins (hA : SuccAppCase) (hD : SuccDeadCase) (hX : SuccXiCase) (hM : SuccMahloFamCase)
    {π X ξ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true) (hval : validR π (pred X) = true)
    (hξ : SeedIdx π ξ) (hroute : SeedRoute π X) (hpF : WNF (.Psi ξ π (pred X)))
    (he : (info (.Psi .zero π X)).seq =
      insertAtM π (info π).fam π (.Psi ξ π (pred X)) (pred X) (info (pred X)).sums)
    (hIH : SubLad (.Psi .zero π X)) : LadL (info (.Psi .zero π X)).seq := by
  have he' := he
  unfold insertAtM at he'
  cases hsp : splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums with
  | some q =>
    obtain ⟨pre, R, r⟩ := q
    rw [hsp] at he'
    dsimp only at he'
    by_cases hC : (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = true
    · rw [ite_eq_left hC] at he'
      exact hD π X ξ ht hs hval hξ hroute ⟨pre, R, r, hsp, Or.inl hC⟩ he' hIH
    · rw [ite_eq_right hC] at he'
      cases hm : mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero with
      | some s =>
        rw [hm] at he'
        rw [he']
        exact hA π X ξ pre R r s ht hs hval hξ hsp (by simpa using hC) hm he' hIH
      | none =>
        rw [hm] at he'
        exact hD π X ξ ht hs hval hξ hroute ⟨pre, R, r, hsp, Or.inr hm⟩ he' hIH
  | none =>
    rw [hsp] at he'
    dsimp only at he'
    rcases ht.psi.tgt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, γ, rfl, -⟩
    · -- `Ω`：種の倍数
      rw [he']
      show LadL (famSeq .om _ _)
      rw [famSeq]
      exact ladL_mul hpF rfl 2
    · -- Ξ：`Ω` の塔か Ξ の生成の近似
      have hρ : WNF (.Xi m q) := ht.psi.piF
      have hfp : FixZ (.Psi ξ (.Xi m q) (pred X)) :=
        Or.inr (Or.inr (Or.inr ⟨ξ, .Xi m q, pred X, rfl, hpF, fun c e => by cases e⟩))
      have e1 : famSeq (info (.Xi m q)).fam (.Xi m q) (some (.Psi ξ (.Xi m q) (pred X))) =
          mahloVK m q (info q).sums (.Xi m q) (some (.Psi ξ (.Xi m q) (pred X))) := by
        show famSeq (.xi m q (info q).sums) _ _ = _
        unfold famSeq
        rfl
      rw [e1] at he'
      unfold mahloVK at he'
      by_cases hq1 : q = .one
      · rw [ite_eq_left hq1] at he'
        rw [he']
        exact ladL_tower (wnf_maxO hpF (wnf_floorLev m)) (fixZ_maxO hfp (fixZ_floorLev m))
      · rw [ite_eq_right hq1] at he'
        have hqs : isSucc q = true := by
          rcases hξ with ⟨h, -⟩ | ⟨-, h, -⟩
          · exact absurd h hq1
          · exact h
        have hξe : ξ = pred q := by
          rcases hξ with ⟨h, -⟩ | ⟨-, -, h⟩
          · exact absurd h hq1
          · exact h
        subst hξe
        rw [ite_eq_left hqs] at he'
        have hxF := wnf_xi_pred_of hρ hqs hq1
        have hfx : FixZ (.Xi m (pred q)) := Or.inr (Or.inr (Or.inl ⟨m, pred q, rfl⟩))
        cases hsp2 : splitPosD (.Xi m q) (info q).sums.dropLast with
        | some q2 =>
          obtain ⟨pre, R, r⟩ := q2
          rw [hsp2] at he'
          dsimp only at he'
          cases hm : mkApp (.Xi m q) (.xi m) pre R r
              (maxO (some (.Psi (pred q) (.Xi m q) (pred X))) (.Xi m (pred q))) .zero with
          | some s =>
            rw [hm] at he'
            rw [he']
            exact hX m q X pre R r s ht hs hval hq1 hqs hsp2 hm he' hIH
          | none =>
            rw [hm] at he'
            rw [he']
            exact ladL_tower (wnf_maxO hpF hxF) (fixZ_maxO hfp hfx)
        | none =>
          rw [hsp2] at he'
          dsimp only at he'
          rw [he']
          exact ladL_tower (wnf_maxO hpF hxF) (fixZ_maxO hfp hfx)
    · -- Mahlo 型：下の目標の族
      have e1 : famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some (.Psi ξ (.Psi ζ κ γ) (pred X))) =
          mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums
            (some (.Psi ξ (.Psi ζ κ γ) (pred X))) := by
        show famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) _ _ = _
        unfold famSeq
        rfl
      rw [e1] at he'
      exact hM ζ κ γ X ξ ht hs hval hξ hpF hsp he' hIH

/-- 後者の引数の場合（`SuccCaseGen`）を、葉の仮定から -/
theorem succCaseGen_of (hA : SuccAppCase) (hD : SuccDeadCase) (hI : SuccIdxCase) (hX : SuccXiCase)
    (hM : SuccMahloFamCase) : SuccCaseGen := by
  intro π X ht hs hval hIH
  have C := mctx_succ ht hs hval
  have hμF := C.hμF
  have he : (info (.Psi .zero π X)).seq =
      mahloSeq π (info π).fam π (pred X) (info (pred X)).sums (mi π) (info (mi π)).sums none := by
    rw [info_seq_psi0]
    exact cs_succ ht hs hval
  have he' := he
  unfold mahloSeq at he'
  by_cases h1 : mi π = .one
  · rw [ite_eq_left h1] at he'
    exact ladL_succ_ins hA hD hX hM ht hs hval (Or.inl ⟨h1, rfl⟩) (Or.inl h1) C.hw0 he' hIH
  · rw [ite_eq_right h1] at he'
    by_cases hμs : isSucc (mi π) = true
    · rw [ite_eq_left hμs] at he'
      have hpμ : Lt (pred (mi π)) (mi π) := pred_lt hμF hμs
      have hpF := wnf_pred hμF
      have hy₁ : WNF (.Psi (pred (mi π)) π (pred X)) :=
        C.nfI hpF hpμ h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
      cases hsp : splitPosD π (info (mi π)).sums.dropLast with
      | some q =>
        obtain ⟨pre, R, r⟩ := q
        rw [hsp] at he'
        dsimp only at he'
        cases hm : mkApp π (.idx π (pred X)) pre R r (maxO none (.Psi (pred (mi π)) π (pred X))) .zero with
        | some s =>
          rw [hm] at he'
          rw [he']
          exact hI π X s ht hs hval h1 (Or.inl ⟨hμs, pre, R, r, hsp, hm⟩) he' hIH
        | none =>
          rw [hm] at he'
          exact ladL_succ_ins hA hD hX hM ht hs hval (Or.inr ⟨h1, hμs, rfl⟩)
            (Or.inr ⟨hμs, Or.inr ⟨pre, R, r, hsp, hm⟩⟩) hy₁ he' hIH
      | none =>
        rw [hsp] at he'
        dsimp only at he'
        exact ladL_succ_ins hA hD hX hM ht hs hval (Or.inr ⟨h1, hμs, rfl⟩) (Or.inr ⟨hμs, Or.inl hsp⟩) hy₁ he' hIH
    · rw [ite_eq_right hμs] at he'
      dsimp only at he'
      rw [he']
      exact hI π X _ ht hs hval h1 (Or.inr ⟨hμs, rfl⟩) he' hIH

end RTKA.Fund
