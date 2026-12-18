import Compact.FS.LadFloorRest26

/-! `K_m` 以上の項の列の項も `K_m` 以上（葉 `LevKeep`）。列の記述を作る関数のすべての枝で、
値は階 `ℓ` の生成関数の値か、階 `ℓ` 以上の種から作られる。 -/

namespace RTKA.Fund

open Tm W

/-- 列の記述の値の階が `ℓ` 以上（共終数 `ω` のとき） -/
def LevOK (ℓ : Nat) (s : SeqD) : Prop := s.dom = .omega → ∀ n, ℓ ≤ lev (s.nat n)

/-- 生成関数の値の階 -/
def GenLev (ℓ : Nat) (g : Gen) : Prop := ∀ x, ℓ ≤ lev (g.ap x)

theorem genLev_psi0 {ℓ : Nat} {π : Tm} (h : ℓ ≤ lev π) : GenLev ℓ (.psi0 π) := fun _ => h
theorem genLev_xi {ℓ m : Nat} (h : ℓ ≤ m) : GenLev ℓ (.xi m) := fun _ => h
theorem genLev_idx {ℓ : Nat} {κ γ : Tm} (h : ℓ ≤ lev κ) : GenLev ℓ (.idx κ γ) := fun _ => h
theorem genLev_mahlo {ℓ : Nat} {ζ π : Tm} (h : ℓ ≤ lev π) : GenLev ℓ (.mahlo ζ π) := fun _ => h

theorem ltB_of_lev_lt {a b : Tm} (h : lev a < lev b) : ltB a b = true := by
  have := lt_of_lev_lt' h
  simp only [Lt] at this
  simp [ltB, this]

theorem lev_le_of_not_ltB {p x : Tm} (h : ¬ ltB p x = true) : lev x ≤ lev p :=
  Nat.le_of_not_lt fun hl => h (ltB_of_lev_lt hl)

theorem lev_maxO {ℓ : Nat} {x : Tm} (P : Option Tm) (h : ℓ ≤ lev x) : ℓ ≤ lev (maxO P x) := by
  cases P with
  | none => exact h
  | some p =>
    simp only [maxO]
    split
    · exact h
    · rename_i hn; exact Nat.le_trans h (lev_le_of_not_ltB hn)

theorem levOK_none {ℓ : Nat} : LevOK ℓ .none := fun hd => by simp [SeqD.dom] at hd

theorem levOK_shift {ℓ : Nat} {s : SeqD} (h : LevOK ℓ s) : LevOK ℓ (.shift s) := fun hd n =>
  h hd (n + 1)

theorem levOK_app {ℓ : Nat} {τ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm}
    (hg : GenLev ℓ g) : LevOK ℓ (.app τ g pre R r P c) := by
  intro hd n
  simp only [SeqD.dom] at hd
  simp only [SeqD.nat]
  split
  · rename_i σ hr
    rw [hr] at hd
    split
    · rename_i hl; simp [hl] at hd
    · split
      · exact hg _
      · exact hg _
  · exact hg _

theorem first_app {τ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} :
    ∃ x, (SeqD.app τ g pre R r P c).first = g.ap x := by
  unfold SeqD.first
  cases hrd : r.dom with
  | big σ =>
    by_cases hl : ltB σ τ = true
    · have hd : (SeqD.app τ g pre R r P c).dom = .big σ := by simp [SeqD.dom, hrd, hl]
      rw [hd]; exact ⟨_, rfl⟩
    · have hd : (SeqD.app τ g pre R r P c).dom = .omega := by simp [SeqD.dom, hrd, hl]
      rw [hd]; simp only [SeqD.nat, hrd]; rw [if_neg hl]
      split <;> exact ⟨_, rfl⟩
  | _ =>
    all_goals
      have hd : (SeqD.app τ g pre R r P c).dom = .omega := by simp [SeqD.dom, hrd]
      rw [hd]; simp only [SeqD.nat, hrd]; exact ⟨_, rfl⟩

theorem levOK_mkApp {ℓ : Nat} {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} {s : SeqD}
    (hg : GenLev ℓ g) (h : mkApp ceil g pre R r P c = some s) : LevOK ℓ s := by
  unfold mkApp at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact levOK_app hg
      · split at h
        · cases h
        · dsimp only at h
          split at h
          · cases h; exact levOK_app hg
          · split at h
            · cases h; exact levOK_shift (levOK_app hg)
            · cases h; exact levOK_app hg
    · cases h; exact levOK_app hg

theorem levOK_getD {ℓ : Nat} {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm}
    (hg : GenLev ℓ g) : LevOK ℓ ((mkApp ceil g pre R r P c).getD .none) := by
  cases h : mkApp ceil g pre R r P c with
  | none => exact levOK_none
  | some s => exact levOK_mkApp hg h

theorem lev_mulNat {x : Tm} : ∀ {n : Nat}, 1 ≤ n → lev (mulNat x n) = lev x
  | 1, _ => rfl
  | n + 2, _ => by
    show lev (ofSummands (x :: List.replicate (n + 1) x)) = lev x
    rfl

theorem levOK_mul {ℓ : Nat} {p : Tm} {k : Nat} (hk : 1 ≤ k) (h : ℓ ≤ lev p) : LevOK ℓ (.mul p k) :=
  fun _ n => by
    show ℓ ≤ lev (mulNat p (n + k))
    rw [lev_mulNat (by omega)]; exact h

theorem lev_tower {G : Tm} (hG : 1 ≤ lev G) : ∀ n, lev (tower G n) = lev G
  | 0 => rfl
  | n + 1 => by
    have ih := lev_tower hG n
    show lev (succT (tower G n)) = lev G
    rw [lev_succT (fun e => by rw [e] at ih; simp [lev] at ih; omega), ih]

theorem levOK_tower {ℓ : Nat} {G : Tm} (hℓ : 1 ≤ ℓ) (h : ℓ ≤ lev G) : LevOK ℓ (.tower G) := fun _ n => by
  show ℓ ≤ lev (tower G (n + 1))
  rw [lev_tower (by omega)]; exact h

theorem lev_floorLev {m : Nat} (hm : 2 ≤ m) : lev (floorLev m) = m := by
  simp only [floorLev, if_neg (show ¬ m ≤ 1 by omega), lev]; omega

/-- `¬ (p < first)` なら `p` の階は列の 0 番目の生成関数の階以上 -/
theorem lev_seed_of_app {ℓ : Nat} {τ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c p : Tm}
    (hg : GenLev ℓ g) (h : ¬ ltB p (SeqD.app τ g pre R r P c).first = true) : ℓ ≤ lev p := by
  obtain ⟨x, hx⟩ := first_app (τ := τ) (g := g) (pre := pre) (R := R) (r := r) (P := P) (c := c)
  rw [hx] at h
  exact Nat.le_trans (hg x) (lev_le_of_not_ltB h)

theorem mahloVK_lev {ℓ m : Nat} (hℓ : 2 ≤ ℓ) (hm : ℓ ≤ m) (q : Tm) (qs : DL) (ceil : Tm) (P : Option Tm) :
    LevOK ℓ (mahloVK m q qs ceil P) := by
  have hg : GenLev ℓ (.xi m) := genLev_xi hm
  unfold mahloVK
  split
  · exact levOK_tower (by omega) (lev_maxO P (by rw [lev_floorLev (by omega)]; exact hm))
  split
  · split
    · split
      · exact levOK_mkApp hg (by assumption)
      · exact levOK_tower (by omega) (lev_maxO P hm)
    · exact levOK_tower (by omega) (lev_maxO P hm)
  dsimp only
  split
  · exact levOK_app hg
  · rename_i p
    split
    · exact levOK_app hg
    split
    · exact levOK_app hg
    rename_i hlt _
    have hp := lev_seed_of_app hg hlt
    split
    · split
      · exact levOK_mkApp hg (by assumption)
      · exact levOK_tower (by omega) hp
    · exact levOK_tower (by omega) hp

/-- 族の階：目標の連鎖の階が `ℓ` 以上 -/
def FamLev (ℓ : Nat) : Fam → Prop
  | .om => True
  | .xi m _ _ => ℓ ≤ m
  | .psi _ _ κ κf _ _ => ℓ ≤ lev κ ∧ FamLev ℓ κf
  | .none => True

theorem fam_lev {ℓ : Nat} (hℓ : 2 ≤ ℓ) : ∀ (n : Nat) (τf : Fam), sizeOf τf ≤ n → FamLev ℓ τf →
    (∀ ceil P, (τf = .om → ∀ p, P = some p → ℓ ≤ lev p) → LevOK ℓ (famSeq τf ceil P)) ∧
    (∀ τ ceil Y' ys μ ms P, ℓ ≤ lev τ → LevOK ℓ (mahloSeq τ τf ceil Y' ys μ ms P)) ∧
    (∀ τ ceil p Y' ys, ℓ ≤ lev τ → ℓ ≤ lev p → LevOK ℓ (insertAtM τ τf ceil p Y' ys)) ∧
    (∀ τ ceil p Y' ys, ℓ ≤ lev τ → ℓ ≤ lev p → LevOK ℓ (deadSeqM τ τf ceil p Y' ys)) := by
  intro n
  induction n with
  | zero => intro τf hn; cases τf <;> simp at hn
  | succ n ih =>
  intro τf hn hF
  have hfam : ∀ ceil P, (τf = .om → ∀ p, P = some p → ℓ ≤ lev p) → LevOK ℓ (famSeq τf ceil P) := by
    intro ceil P hP
    cases τf with
    | om =>
      unfold famSeq
      split
      · rename_i p
        exact levOK_mul (by decide) (hP rfl p rfl)
      · exact levOK_none
    | xi m q qs =>
      unfold famSeq
      exact mahloVK_lev hℓ hF q qs ceil P
    | psi ζ ζs κ κf γ γs =>
      unfold famSeq
      have hs : sizeOf κf ≤ n := by simp at hn; omega
      exact (ih κf hs hF.2).2.1 κ ceil γ γs ζ ζs P hF.1
    | none =>
      unfold famSeq
      exact levOK_none
  have hdead : ∀ τ ceil p Y' ys, ℓ ≤ lev τ → ℓ ≤ lev p → LevOK ℓ (deadSeqM τ τf ceil p Y' ys) := by
    intro τ ceil p Y' ys hτ hp
    have hfp : LevOK ℓ (famSeq τf ceil (some p)) := hfam ceil (some p) fun _ p' e => by cases e; exact hp
    unfold deadSeqM
    split
    · split
      · split
        · split
          · exact levOK_app (genLev_idx hτ)
          · exact hfp
        · exact hfp
      · split
        · exact levOK_mkApp (genLev_mahlo hτ) (by assumption)
        · exact hfp
    · exact hfp
  have hins : ∀ τ ceil p Y' ys, ℓ ≤ lev τ → ℓ ≤ lev p → LevOK ℓ (insertAtM τ τf ceil p Y' ys) := by
    intro τ ceil p Y' ys hτ hp
    unfold insertAtM
    split
    · split
      · exact hdead τ ceil p Y' ys hτ hp
      · split
        · exact levOK_mkApp (genLev_psi0 hτ) (by assumption)
        · exact hdead τ ceil p Y' ys hτ hp
    · exact hfam ceil (some p) fun _ p' e => by cases e; exact hp
  refine ⟨hfam, ?_, hins, hdead⟩
  intro τ ceil Y' ys μ ms P hτ
  have hg : GenLev ℓ (.idx τ Y') := genLev_idx hτ
  unfold mahloSeq
  split
  · exact hins τ ceil _ Y' ys hτ (lev_maxO P hτ)
  split
  · split
    · split
      · exact levOK_mkApp hg (by assumption)
      · exact hins τ ceil _ Y' ys hτ (lev_maxO P hτ)
    · exact hins τ ceil _ Y' ys hτ (lev_maxO P hτ)
  dsimp only
  have hs0 : mkApp ceil (.idx τ Y') (preT ms) (lastT ms) (lastS ms) .zero .zero =
      some (.app ceil (.idx τ Y') (preT ms) (lastT ms) (lastS ms) .zero .zero) := by
    simp [mkApp, Gen.tgt?]
  split
  · exact levOK_getD hg
  · rename_i p
    split
    · exact levOK_getD hg
    split
    · exact levOK_getD hg
    rename_i hlt _
    rw [hs0, Option.getD_some] at hlt
    have hp := lev_seed_of_app hg hlt
    split
    · split
      · exact levOK_mkApp hg (by assumption)
      · exact hins τ ceil p Y' ys hτ hp
    · exact hins τ ceil p Y' ys hτ hp

theorem famLev_info {ℓ : Nat} : ∀ π : Tm, ℓ ≤ lev π → FamLev ℓ (info π).fam
  | .zero, _ => trivial
  | .one, _ => trivial
  | .K _, _ => trivial
  | .plus _ _, _ => trivial
  | .Om _, _ => trivial
  | .Xi _ _, h => h
  | .Psi _ κ _, h => ⟨h, famLev_info κ h⟩

theorem deadSeq_lev {ℓ : Nat} (hℓ : 2 ≤ ℓ) {τ : Tm} {τf : Fam} (hτ : ℓ ≤ lev τ) (hF : FamLev ℓ τf)
    (ceil p : Tm) (ys : DL) (hp : τf = .om → ℓ ≤ lev p) : LevOK ℓ (deadSeq τ τf ceil p ys) := by
  have hfp : LevOK ℓ (famSeq τf ceil (some p)) :=
    (fam_lev hℓ _ τf (Nat.le_refl _) hF).1 ceil (some p) fun e p' e' => by cases e'; exact hp e
  unfold deadSeq
  split
  · split
    · exact levOK_mkApp (genLev_mahlo hτ) (by assumption)
    · exact hfp
  · exact hfp

theorem insertAtL_lev {ℓ : Nat} (hℓ : 2 ≤ ℓ) {τ : Tm} {τf : Fam} (hτ : ℓ ≤ lev τ) (hF : FamLev ℓ τf)
    (ceil p : Tm) (ys : DL) (hp : τf = .om → ℓ ≤ lev p) : LevOK ℓ (insertAtL τ τf ceil p ys) := by
  unfold insertAtL
  split
  · split
    · exact deadSeq_lev hℓ hτ hF ceil p ys hp
    · split
      · exact levOK_mkApp (genLev_psi0 hτ) (by assumption)
      · exact deadSeq_lev hℓ hτ hF ceil p ys hp
  · exact (fam_lev hℓ _ τf (Nat.le_refl _) hF).1 ceil (some p) fun e p' e' => by cases e'; exact hp e

theorem lev_ofSummands_cons (a : Tm) : ∀ t : List Tm, lev (ofSummands (a :: t)) = lev a
  | [] => rfl
  | _ :: _ => rfl

theorem lev_omHat_pred {c : Tm} (hc : WNF c) (hs : isSucc c = true) (hl : 2 ≤ lev c) :
    lev c ≤ lev (omHat (pred c)) := by
  cases c with
  | plus a b =>
    have hb := hc.plus.2.2.2
    have hsb : summands b ≠ [] := fun h => hb (eq_zero_of_summands_nil h)
    have hp : pred (.plus a b) = ofSummands (a :: (summands b).dropLast) := by
      simp only [pred, summands_plus]; rw [List.dropLast_cons_of_ne_nil hsb]
    have hlp : lev (pred (.plus a b)) = lev a := by rw [hp, lev_ofSummands_cons]
    have hla : lev (.plus a b) = lev a := rfl
    have hne : pred (.plus a b) ≠ .zero := fun e => by
      rw [e] at hlp; simp only [lev] at hlp; omega
    unfold omHat
    rw [if_neg hne]
    split
    · omega
    · show lev _ ≤ lev (pred _); omega
  | one => simp [lev] at hl
  | zero => simp [lev] at hl
  | _ => simp [isSucc, summands] at hs

theorem cseq_lev {π X : Tm} (hR : WNF (.Psi .zero π X)) (hℓ : 2 ≤ lev π) :
    LevOK (lev π) (cseq π (info π).fam X (info X).sums) := by
  have hF := famLev_info (ℓ := lev π) π (Nat.le_refl _)
  have hg : GenLev (lev π) (.psi0 π) := genLev_psi0 (Nat.le_refl _)
  have hT := hR.psi.tgt
  unfold cseq
  split
  · split
    · rename_i c
      obtain ⟨c', e, hcs⟩ | ⟨n, p, e⟩ | ⟨ζ, κ, b, e, -⟩ := hT
      · cases e
        have hcF := hR.psi.piF.om.1
        have hl : 2 ≤ lev c := hℓ
        have hc1 : c ≠ .one := fun e => by rw [e] at hl; simp [lev] at hl
        refine levOK_mul (by decide) ?_
        rw [if_neg hc1]
        exact lev_omHat_pred hcF hcs hl
      · cases e
      · cases e
    · exact levOK_none
  · split
    · split
      · rename_i hv
        refine (fam_lev hℓ _ _ (Nat.le_refl _) hF).1 π _ fun e => ?_
        cases π with
        | Om c => simp [validR, argR?] at hv
        | _ => simp [info] at e
      · exact (fam_lev hℓ _ _ (Nat.le_refl _) hF).2.1 π π _ _ _ _ _ (Nat.le_refl _)
    · unfold limitSeq
      dsimp only
      split
      · exact levOK_getD hg
      · rename_i p hmx
        split
        · exact levOK_getD hg
        split
        · exact levOK_getD hg
        rename_i hlt _
        refine insertAtL_lev hℓ (Nat.le_refl _) hF π p _ fun e => ?_
        cases π with
        | Om c =>
          have hs0 : ∃ k, mkApp (.Om c) (.psi0 (.Om c)) (preT (info X).sums) (lastT (info X).sums)
              (lastS (info X).sums) .zero .zero =
              some (.app (.Om c) (.psi0 (.Om c)) (preT (info X).sums) (lastT (info X).sums)
                (lastS (info X).sums) .zero k) :=
            ⟨kAdj (.Om c) (.Om c) (.psi0 (.Om c)) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums), by simp [mkApp, Gen.tgt?, tailRaw, argR?]⟩
          obtain ⟨k, hk⟩ := hs0
          rw [hk, Option.getD_some] at hlt
          exact lev_seed_of_app hg hlt
        | _ => simp [info] at e

theorem leB_of_lev_lt {a b : Tm} (h : lev a < lev b) : leB a b = true := by
  have := ltB_of_lev_lt h
  unfold leB; unfold ltB at this
  revert this; cases cmp a b <;> simp

theorem lev_le_oadd (a y : Tm) : lev a ≤ lev (oadd a y) := by
  unfold oadd
  cases hy : summands y with
  | nil => exact Nat.le_refl _
  | cons h t =>
    dsimp only
    cases ha : summands a with
    | nil =>
      have : a = .zero := by cases a <;> simp_all [summands]
      subst this; simp [lev]
    | cons a1 as =>
      have hl := lev_head ha
      rw [List.takeWhile_cons]
      cases hb : leB h a1 with
      | true =>
        simp only [ite_true, List.cons_append]
        rw [lev_ofSummands_cons]; omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.nil_append]
        rw [lev_ofSummands_cons]
        have hh := lev_head hy
        have : ¬ lev h < lev a1 := fun e => by rw [leB_of_lev_lt e] at hb; cases hb
        omega

/-- 標準形の極限 `t`（階 2 以上、共終数 ω）の列の各項の階は `t` の階以上 -/
theorem lev_seq_nat : ∀ (t : Tm), WNF t → dom t = .omega → 2 ≤ lev t →
    ∀ n, lev t ≤ lev ((info t).seq.nat n)
  | .zero, _, hd, _, _ => by simp [dom, info, SeqD.dom] at hd
  | .one, _, hd, _, _ => by simp [dom, info, SeqD.dom] at hd
  | .K _, _, hd, _, _ => by simp [dom, info, SeqD.dom] at hd
  | .Xi _ _, _, hd, _, _ => by simp [dom, info, SeqD.dom] at hd
  | .plus a b, _, _, _, n => by
    show lev a ≤ lev (oadd a ((info b).seq.nat n))
    exact lev_le_oadd _ _
  | .Om c, hR, hd, hl, n => by
    by_cases hs : isSucc c = true
    · simp [dom, info, SeqD.dom, hs] at hd
    · have hsf : isSucc c = false := by simpa using hs
      have hcF := hR.om.1
      have hdc : dom c = .omega := by simpa [dom, info, SeqD.dom, hsf] using hd
      have hlc : 2 ≤ lev c := hl
      have ih := lev_seq_nat c hcF hdc hlc n
      have hne : (info c).seq.nat n ≠ .zero := fun e => by rw [e] at ih; simp [lev] at ih; omega
      show lev c ≤ lev ((if isSucc c then SeqD.reg (Tm.Om c) (base (Tm.Om c)) else .om (info c).seq).nat n)
      rw [hsf]
      show lev c ≤ lev (succT ((info c).seq.nat n))
      rw [lev_succT hne]; exact ih
  | .Psi ζ π X, hR, hd, hl, n => by
    by_cases hz : ζ = .zero
    · subst hz
      have hlπ : 2 ≤ lev π := hl
      have h := cseq_lev hR hlπ
      have hd' : (cseq π (info π).fam X (info X).sums).dom = .omega := by
        simpa [dom, info] using hd
      have := h hd' n
      simpa [info, lev] using this
    · simp [dom, info, SeqD.dom, hz] at hd

theorem levKeep_proved : LevKeep := by
  intro m R hm hR _ hd hlt
  have hl : m < lev R := by
    apply Classical.byContradiction; intro hc
    exact hlt ((lt_K_iffY hR hm).mpr (by omega))
  have hR0 : WNF ((info R).seq.nat 0) := ((seqI_dom_nat hR hd).1.good 0).1
  intro h0
  have h1 := (lt_K_iffY hR0 hm).mp h0
  have := lev_seq_nat R hR hd (by omega) 0
  omega

theorem ladderLB_of_leaves111 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsi) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves110 hI hD hS hSA hSD hSI hFL levKeep_proved hLP hFM

end RTKA.Fund
