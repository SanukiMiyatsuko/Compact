import Compact.FS.LadFloorPlain

/-! 底の列（`FloorRest`：目標 `Ξ_m(q)`（`q ≠ 1`）と Mahlo 型）の振り分け。

`Ξ_m(q)` の底の列は `mahloVK`：`q` が後者なら Ξ の生成の近似（種 `Ξ_m(q-1)`）か塔、`q` が極限なら最初の近似
`s0 = Ξ_m(pre ⊕ (R[n] + 1))`（種が `s0` の 0 番目以下）・一つずらし（種が 0 番目に等しい）・種の挿入。
`R` が ω 型の素の近似・一つずらしは `lbi_floor_plain`、`R` の共終数が `Ξ_m(q)` 未満なら列は ω 型でない。
残りは葉（`q` 後者、`R` の対角化、種の挿入、Mahlo 型の目標）。 -/

namespace RTKA.Fund

open Tm W

/-- 底の引数は `q + 1` -/
theorem floor_arg_eq {m : Nat} {q X : Tm} (ht : WNF (.Psi .zero (.Xi m q) X)) (hs : isSucc X = true)
    (hval : validR (.Xi m q) (pred X) = false) : X = sc q := by
  have hXF := ht.psi.aF
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hpF := wnf_pred hXF
  have hqX : Lt q X := arg_lt_of_psi ht rfl
  have hpq : Le (pred X) q := by
    refine le_of_not_ltY hqF hpF fun h => ?_
    have h' : validR (.Xi m q) (pred X) = ltB q (pred X) := rfl
    rw [h', ltB_iff.mpr h] at hval
    cases hval
  have hqp : Le q (pred X) := le_of_lt_succT hqF hpF (by rw [succT_pred hXF hs]; exact hqX)
  have e : pred X = q := by
    rcases hpq with e | h
    · exact e
    · rcases hqp with e' | h'
      · exact e'.symm
      · exact absurd h (Lt.asymmY hqF hpF h')
  rw [← succT_pred hXF hs, e]
  rfl

/-- 底の場合（`Ξ_m(q)`、`q` 後者）の仮定 -/
def FloorXiSuccCase : Prop :=
  ∀ (m : Nat) q, WNF (.Psi .zero (.Xi m q) (sc q)) → q ≠ .one → isSucc q = true →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

/-- 底の場合（`Ξ_m(q)`、`q` 極限）のうち、素の近似の列でないもの -/
def FloorXiLimRest : Prop :=
  ∀ (m : Nat) q, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true →
    SubLad (.Psi .zero (.Xi m q) (sc q)) →
    ¬ (∃ pre R j, summands q = pre ++ [R] ∧ dom R = .omega ∧
      ∀ n, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat n =
        .Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

/-- 底の場合（Mahlo 型の目標）の仮定 -/
def FloorMahloCase : Prop :=
  ∀ ζ κ γ X, WNF (.Psi .zero (.Psi ζ κ γ) X) → isSucc X = true → validR (.Psi ζ κ γ) (pred X) = false →
    SubLad (.Psi .zero (.Psi ζ κ γ) X) → LadL (info (.Psi .zero (.Psi ζ κ γ) X)).seq

theorem floorRest_of (hS : FloorXiSuccCase) (hL : FloorXiLimRest) (hM : FloorMahloCase) : FloorRest := by
  intro π X ht hs hval hIH hne
  rcases ht.psi.tgt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, γ, rfl, -⟩
  · exfalso
    have h' : validR (.Om c) (pred X) = true := rfl
    rw [h'] at hval
    cases hval
  · have hX := floor_arg_eq ht hs hval
    subst hX
    have h1 : q ≠ .one := fun e => hne ⟨m, by rw [e]⟩
    by_cases hq : isSucc q = true
    · exact hS m q ht h1 hq hIH
    · by_cases hpl : ∃ pre R j, summands q = pre ++ [R] ∧ dom R = .omega ∧
          ∀ n, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat n =
            .Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))
      · obtain ⟨pre, R, j, hsum, hdR, hseq⟩ := hpl
        have hRm : R ∈ summands q := by
          rw [hsum]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have hRs : R ∈ subs (.Psi .zero (.Xi m q) (sc q)) := subs_psi_p (subs_xi (mem_subs_of_mem_summands hRm))
        have hRne : R ≠ .Psi .zero (.Xi m q) (sc q) := ne_of_size_lt (by
          have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
          simp only [Tm.size]
          omega)
        have hLR := (hIH R hRs hRne).nat hdR
        exact ladL_of_nat fun hd n => lbi_floor_plain ht hd hsum hdR hLR j hseq n
      · exact hL m q ht hq hIH hpl
  · exact hM ζ κ γ X ht hs hval hIH

/-- 底の場合（`Ξ_m(q)`、`q` 極限）の残り：`R` の共終数が `Ξ_m(q)` 以上（対角化）か、種の挿入 -/
def FloorXiLimRest2 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) →
    ((∃ σ, dom R = .big σ ∧ ltB σ (.Xi m q) = false ∧
      ((info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq .zero .one ∨
       (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (.shift (info R).seq) .zero .one)) ∨
     (∃ p, maxL (frB (.Xi m q) (.Xi m q)) = some p ∧ Lt (s0X (.Xi m q) m q).first p ∧
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p)) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest_of (h : FloorXiLimRest2) : FloorXiLimRest := by
  intro m q ht hq hIH hnp
  have hρ := ht.psi.piF
  have hq0 := hρ.xi.2.2.1
  have hc : Chain (.Xi m q) (.Xi m q) := .refl _
  have hIS : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIS hc
  obtain ⟨pre, R, hsum, hR1, hpre, hR, hs0, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hq
  have h1 : q ≠ .one := fun e => hq (by rw [e]; rfl)
  have hlast : lastS (info q).sums = (info R).seq := by rw [lastS_coh (coh_sums q), hR]
  have hseq := info_base_xi hρ
  unfold mahloVK at hseq
  rw [ite_eq_right h1, ite_eq_right hq] at hseq
  have e0 : SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one =
      .app (.Xi m q) (.xi m) pre R (info R).seq .zero .one := by rw [hpre, hR, hlast]
  have e1 : SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (.shift (lastS (info q).sums))
      .zero .one = .app (.Xi m q) (.xi m) pre R (.shift (info R).seq) .zero .one := by rw [hpre, hR, hlast]
  have hfirst : (s0X (.Xi m q) m q) = .app (.Xi m q) (.xi m) pre R (info R).seq .zero .one := hs0
  -- 素の近似（ずらし `j`）なら仮定に反する
  have hplain : ∀ (j : Nat) (r : SeqD), (∀ n, r.nat n = (info R).seq.nat (n + j)) → (∀ σ, r.dom ≠ .big σ) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R r .zero .one →
      dom R = .omega → False := by
    intro j r hr hnb he hdR
    refine hnp ⟨pre, R, j, hsum, hdR, fun n => ?_⟩
    rw [he, app_nat_of_not_big hnb n, hr n]
    rfl
  -- 最後の加数の共終数で分ける
  have hRm : R ∈ summands q := by
    rw [hsum]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRN := (nfl_summands hρ.xi.2.1).1 R hRm
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hcase : ∀ r : SeqD, (r = (info R).seq ∨ r = .shift (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R r .zero .one →
      LadL (info (.Psi .zero (.Xi m q) (sc q))).seq := by
    intro r hr he
    have hrd : r.dom = (info R).seq.dom := by
      rcases hr with rfl | rfl <;> rfl
    cases hdR : dom R with
    | zero => exact absurd hdR hd0
    | one => exact absurd hdR hd1
    | omega =>
      exfalso
      have hnb : ∀ σ, r.dom ≠ .big σ := fun σ e' => by
        rw [hrd, show (info R).seq.dom = dom R from rfl, hdR] at e'
        cases e'
      rcases hr with rfl | rfl
      · exact hplain 0 _ (fun n => rfl) hnb he hdR
      · exact hplain 1 _ (fun n => rfl) hnb he hdR
    | big σ =>
      cases hl : ltB σ (.Xi m q) with
      | true =>
        refine ladL_of_not_omega ?_
        rw [he]
        have hd' : r.dom = .big σ := by rw [hrd]; exact hdR
        rw [app_dom_big_lt hd' hl]
        intro e'
        cases e'
      | false =>
        refine h m q pre R ht hq hsum hIH (Or.inl ⟨σ, hdR, hl, ?_⟩)
        rcases hr with rfl | rfl
        · exact Or.inl he
        · exact Or.inr he
  cases hP : maxL (frB (.Xi m q) (.Xi m q)) with
  | none =>
    rw [hP] at hseq
    simp only at hseq
    rw [e0] at hseq
    exact hcase _ (Or.inl rfl) hseq
  | some p =>
    rw [hP] at hseq
    simp only at hseq
    by_cases hlt : ltB p (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
        (lastS (info q).sums) .zero .one).first = true
    · rw [ite_eq_left hlt, e0] at hseq
      exact hcase _ (Or.inl rfl) hseq
    · rw [ite_eq_right hlt] at hseq
      by_cases heq : (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = p
      · rw [ite_eq_left heq, e1] at hseq
        exact hcase _ (Or.inr rfl) hseq
      · rw [ite_eq_right heq] at hseq
        have hs0' : s0X (.Xi m q) m q = SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
            (lastS (info q).sums) .zero .one := rfl
        have hpF := (maxL_frt ht hP).1.hF
        have hfF : WNF (s0X (.Xi m q) m q).first := by
          obtain ⟨-, -, -, -, hfF, -⟩ := o0.form _ o0.mem
          exact hfF
        have hlt' : Lt (s0X (.Xi m q) m q).first p := by
          rcases triY hfF hpF with h' | h' | h'
          · exact h'
          · exact absurd (hs0' ▸ h') heq
          · exact absurd (ltB_iff.mpr (hs0' ▸ h')) hlt
        exact h m q pre R ht hq hsum hIH (Or.inr ⟨p, hP, hlt', hseq⟩)

/-- 底の場合（`Ξ_m(q)`、`q` 後者）で Ξ の生成の近似（種 `Ξ_m(q-1)`）の場合の仮定 -/
def FloorXiSuccApp : Prop :=
  ∀ (m : Nat) q (pre : List Tm) R r s, WNF (.Psi .zero (.Xi m q) (sc q)) → q ≠ .one → isSucc q = true →
    splitPosD (.Xi m q) (info q).sums.dropLast = some (pre, R, r) →
    mkApp (.Xi m q) (.xi m) pre R r (.Xi m (pred q)) .zero = some s →
    (info (.Psi .zero (.Xi m q) (sc q))).seq = s → SubLad (.Psi .zero (.Xi m q) (sc q)) → LadL s

/-- `q` 後者の底の列は `Ω` の塔 `tower(Ξ_m(q-1))` か Ξ の生成の近似（`Ξ_m(q)` の前線は `Ξ_m(q-1)` 未満なので
    種は `Ξ_m(q-1)`） -/
theorem floorXiSuccCase_of (h : FloorXiSuccApp) : FloorXiSuccCase := by
  intro m q ht h1 hq hIH
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hseq := info_base_xi hρ
  have hy₁ := wnf_xi_pred_of hρ hq h1
  have hF : ∀ f, f ∈ fr (.Xi m q) (.Xi m q) → Lt f (.Xi m (pred q)) := fun f hf => by
    have e' : fr (.K m) q = fr (.K m) (pred q) := by
      have := fr_succT (.K m) (pred q)
      rwa [succT_pred hqF hq] at this
    have h' := fr_cover_xi hρ hf
    rw [e'] at h'
    exact FWOrder.k2x hy₁ f h'
  have hP : maxO (maxL (frB (.Xi m q) (.Xi m q))) (.Xi m (pred q)) = .Xi m (pred q) := by
    cases hm : maxL (frB (.Xi m q) (.Xi m q)) with
    | none => rfl
    | some p =>
      have hpm : p ∈ fr (.Xi m q) (.Xi m q) := by
        have := maxL_mem hm
        rwa [frB_eq_fr] at this
      show (if ltB p (.Xi m (pred q)) then .Xi m (pred q) else p) = _
      rw [ite_eq_left (ltB_iff.mpr (hF p hpm))]
  unfold mahloVK at hseq
  rw [ite_eq_right h1, ite_eq_left hq, hP] at hseq
  have hfx : FixZ (.Xi m (pred q)) := Or.inr (Or.inr (Or.inl ⟨m, pred q, rfl⟩))
  cases hsp : splitPosD (.Xi m q) (info q).sums.dropLast with
  | some q2 =>
    obtain ⟨pre, R, r⟩ := q2
    rw [hsp] at hseq
    dsimp only at hseq
    cases hm : mkApp (.Xi m q) (.xi m) pre R r (.Xi m (pred q)) .zero with
    | some s =>
      rw [hm] at hseq
      rw [hseq]
      exact h m q pre R r s ht h1 hq hsp hm hseq hIH
    | none =>
      rw [hm] at hseq
      rw [hseq]
      exact ladL_tower hy₁ hfx
  | none =>
    rw [hsp] at hseq
    dsimp only at hseq
    rw [hseq]
    exact ladL_tower hy₁ hfx

/-- 全体の帰着（2026-11-22 時点の葉） -/
theorem ladderLB_of_leaves3 (hA : AdjCaseGen) (hD : DiagRestGen2) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp) (hFL : FloorXiLimRest2) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves2 hA (diagRestGen_of hD) hS hSA hSD hSI hSX hSM
    (floorRest_of (floorXiSuccCase_of hFS) (floorXiLimRest_of hFL) hFM)

end RTKA.Fund
