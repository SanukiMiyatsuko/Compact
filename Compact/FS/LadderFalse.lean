import Compact.FS.LadLB

/-! 旧 FS の梯子 `LadderLB` と Bachmann 性は成り立たない（反例）。

`λ = Ξ_1(2)`、`κ = Ψ^1_λ(Ω_{λ+4}·3)`、`P = Ψ^0_κ(Ω_{λ+ω})` として
* `t = Ψ^0_κ(Ω_{λ+ω} + 1)`：`t[1] = Ψ^0_κ(Ω_{λ+4}·4 + P)`、`t[2] = Ψ^0_κ(Ω_{λ+5} + P)`
* `w = Ψ^0_κ(Ω_{λ+4}·ω + P)`：`w[0] = Ψ^0_κ(Ω_{λ+4}·3 + P)`

で `t[1] < w < t[2]` なのに `w[0] < t[1]`。`t` の列では有効性の調整（`adjC`）が `Ω_{λ+4}·3` 全部になるのに、
`w` の列では種 `P` を足した近似 `Ω_{λ+4}·3 + P` がそれだけで有効になり、調整が短くて済んでしまうため。 -/

namespace RTKA.Fund.CEx

open Tm W

def lam : Tm := .Xi 1 (.plus .one .one)
def omL (e : Tm) : Tm := .Om (.plus lam e)
def n4 : Tm := .plus .one (.plus .one (.plus .one .one))
def n5 : Tm := .plus .one n4
def o4 : Tm := omL n4
def kap : Tm := .Psi .one lam (.plus o4 (.plus o4 o4))
def Y : Tm := omL (.Psi .zero (.Om .one) .zero)
def t : Tm := .Psi .zero kap (.plus Y .one)
def P : Tm := .Psi .zero kap Y
def w : Tm := .Psi .zero kap (.plus (.Psi .zero (omL n5) .zero) P)
theorem tF : WNF t := by unfold WNF; decide +kernel
theorem wF : WNF w := by unfold WNF; decide +kernel
theorem e1 : (info t).seq = mahloSeq kap (info kap).fam kap Y (info Y).sums .one [(.one, .one)] none := by
  have h : validR kap (pred (.plus Y .one)) = true := by decide +kernel
  have h2 : pred (.plus Y .one) = Y := by decide +kernel
  show cseq kap (info kap).fam (.plus Y .one) (info (.plus Y .one)).sums = _
  unfold cseq
  rw [ite_eq_right (by decide)]
  show (if validR kap (pred (.plus Y .one)) = false then _ else _) = _
  rw [h, ite_eq_right (by decide), h2]
  rfl
theorem e2 : (info t).seq = insertAtM kap (info kap).fam kap P Y (info Y).sums := by
  rw [e1, mahloSeq, ite_eq_left rfl]; rfl
theorem e3 : (info t).seq = .app kap (.psi0 kap) [] Y (info Y).seq P (.plus o4 (.plus o4 o4)) := by
  have hs : splitGtD P (info Y).sums = some ([], Y, (info Y).seq) := by
    have h : ltB P Y = true := by decide +kernel
    have hY : (info Y).sums = [(Y, (info Y).seq)] := rfl
    rw [hY]
    simp [splitGtD, List.takeWhile, h]
  rw [e2, insertAtM, hs]
  dsimp only
  have h : (!ltB P (lastT (info Y).sums) && idxOK kap P) = false := by decide +kernel
  rw [h, ite_eq_right (by decide)]
  have hm : mkApp kap (.psi0 kap) [] Y (info Y).seq P .zero =
      some (.app kap (.psi0 kap) [] Y (info Y).seq P (.plus o4 (.plus o4 o4))) := by
    with_unfolding_all rfl
  rw [hm]
theorem td : dom t = .omega := by
  show (info t).seq.dom = _
  rw [e3]
  rfl
theorem h1 : Lt ((info t).seq.nat 1) w := by rw [e3]; unfold Lt; decide +kernel
theorem h2 : Lt w ((info t).seq.nat 2) := by rw [e3]; unfold Lt; decide +kernel
def nu : Tm := .Psi .zero (omL n5) .zero
def W : Tm := .plus nu P
def v : Tm := .Psi .zero kap (.plus o4 (.plus o4 (.plus o4 P)))
theorem e4 : (info w).seq = .app kap (.psi0 kap) [] nu (info nu).seq P o4 := by
  have hd : (lastS (info W).sums).dom = .omega := by with_unfolding_all rfl
  have hW : (info W).sums = [(nu, (info nu).seq), (P, (info P).seq)] := rfl
  have h1 : (info w).seq = limitSeq kap (info kap).fam kap W (info W).sums none := by
    show cseq kap (info kap).fam W (info W).sums = _
    unfold cseq
    rw [ite_eq_right (by decide), hd]
  have hm : maxOpt none (maxL (frB kap W)) = some P := by decide +kernel
  have hp : ((mkApp kap (.psi0 kap) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
      .zero).getD .none).first = .Psi .zero kap (.plus nu (fund P .zero)) := by with_unfolding_all rfl
  have hb : ltB P (.Psi .zero kap (.plus nu (fund P .zero))) = false := by with_unfolding_all decide +kernel
  have hb2 : Tm.Psi .zero kap (.plus nu (fund P .zero)) ≠ P := by intro e; cases e
  rw [h1, limitSeq, hm]
  dsimp only
  rw [hp, hb, ite_eq_right (by decide), ite_eq_right hb2]
  have hs : splitGtD P (info W).sums = some ([], nu, (info nu).seq) := by
    have h : ltB P nu = true := by decide +kernel
    have h' : ltB P P = false := by decide +kernel
    rw [hW]
    simp [splitGtD, List.takeWhile, h, h']
  rw [insertAtL, hs]
  dsimp only
  have h : (!ltB P (lastT (info W).sums) && idxOK kap P) = false := by decide +kernel
  rw [h, ite_eq_right (by decide)]
  have hm' : mkApp kap (.psi0 kap) [] nu (info nu).seq P .zero =
      some (.app kap (.psi0 kap) [] nu (info nu).seq P o4) := by with_unfolding_all rfl
  rw [hm']
theorem e5 : fund w .zero = v := by
  have hn : (SeqD.app kap (.psi0 kap) [] nu (info nu).seq P o4).nat 0 = v := by decide +kernel
  have hd : (info w).seq.dom = .omega := by rw [e4]; with_unfolding_all rfl
  rw [← hn, ← e4]
  simp only [fund, hd]
  rfl
theorem h3 : Lt (fund w .zero) ((info t).seq.nat 1) := by rw [e5, e3]; unfold Lt; decide +kernel
/-- 旧 FS の梯子の性質は成り立たない：`t[1] < w < t[2]` で `w[0] < t[1]` -/
theorem not_ladderLB : ¬ LadderLB := by
  intro h
  have hy := ((seqI_dom_nat tF td).1.good 1).1
  exact not_lt_of_leY hy (fund_wnf wF WNF.zero) (h t tF td 1 w wF h1 (Or.inr h2)) h3

end RTKA.Fund.CEx

namespace RTKA

open Fund Tm W Fund.CEx

/-- 旧 FS では Bachmann 性そのものが破れる：`a = t`、`b = w`、`n = 1` -/
theorem not_omega_bachmann : ¬ ∀ (a b : NF) (n : Nat), domNF a = .omega → fundNF a (ofNatNF n) < b → b < a →
    fundNF a (ofNatNF n) ≤ fundNF b (ofNatNF 0) := by
  intro h
  have hdT := domNF_omega.mpr (show dom (⟨Fund.CEx.t, tF⟩ : NF).1 = .omega from td)
  have e : ∀ n, (fundNF ⟨Fund.CEx.t, tF⟩ (ofNatNF n)).1 = (info Fund.CEx.t).seq.nat n := fun n => by
    show fund Fund.CEx.t (ofNatT n) = _
    exact fund_omega td n
  have h1' : fundNF ⟨Fund.CEx.t, tF⟩ (ofNatNF 1) < (⟨Fund.CEx.w, wF⟩ : NF) := by
    rw [nf_lt, e]
    exact h1
  have h2' : (⟨Fund.CEx.w, wF⟩ : NF) < ⟨Fund.CEx.t, tF⟩ := by
    rw [nf_lt]
    exact lt_transY wF ((seqI_dom_nat tF td).1.good 2).1 tF h2 ((seqI_dom_nat tF td).1.good 2).2.1
  have h3' := h ⟨Fund.CEx.t, tF⟩ ⟨Fund.CEx.w, wF⟩ 1 hdT h1' h2'
  rw [nf_le, e] at h3'
  exact not_lt_of_leY ((seqI_dom_nat tF td).1.good 1).1 (fund_wnf wF WNF.zero) h3' h3

/-- `fundNF`・`domNF`・`ofNatNF` を持つ `FS NF` は無い -/
theorem no_fsNF : ¬ ∃ I : FS NF, I.fund = fundNF ∧ I.dom = domNF ∧ I.ofNat = ofNatNF := by
  rintro ⟨I, h1, h2, h3⟩
  apply not_omega_bachmann
  intro a b n hd h4 h5
  have := @FS.omega_bachmann NF _ _ _ _ I a b n
  rw [h1, h2, h3] at this
  exact this hd h4 h5

end RTKA
