import Compact.FS.LadDispOm

/-! 種つきの近似の列の下界の道具。

* `desc_lin`：降下列は一本の鎖（`x, y ∈ D(z)`、`x < y` なら `x ∈ D(y)`）。`desc_prefix`：接頭辞は和の降下列に現れる。
* `nsum_insert`：大きい順の加数の並びへの主要項の挿入としての自然な和。
* `homog_first`：主要項の 0 番目は均質（`0`・主要項・主要項の 2 倍のどれか）。`cs` の出力の形 `SeqD.isC2`。
* `gap_first`：隙間（主要項の真の部分項でその項未満のものは 0 番目未満）。 -/

namespace RTKA.Fund

open Tm W

/-! ### 降下列 -/

/-- 降下列の線形性：`x, y ∈ D(z)`、`x < y` なら `x ∈ D(y)` -/
theorem desc_lin {x y : Tm} (hy : WNF y) (hxy : Lt x y) :
    ∀ {z : Tm}, DescT y z → WNF z → DescT x z → DescT x y := by
  intro z hyz
  induction hyz with
  | refl => intro _ h; exact h
  | @step b hyb ih =>
    intro hb hxb
    have hb0 := fund_wnf hb WNF.zero
    have hne : x ≠ b := by
      intro e
      subst e
      have h1 := DescT.le hy hb0 hyb
      exact not_lt_of_leY hy hb (le_transY hy hb0 hb h1 (fund_zero_le hb)) hxy
    exact ih hb0 (hxb.of_ne hne)

/-- 接頭辞は和の降下列に現れる：`pre ∈ D(pre ⊕ L)` -/
theorem desc_prefix {pre : List Tm} {L : Tm} (hpre : NFL pre) (hL : WNF L)
    (hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands L → Le u s) :
    DescT (ofSummands pre) (oadd (ofSummands pre) L) := by
  have h := desc_oadd_pre hpre (desc_zero ⟨L, hL⟩) hL hge
  rwa [oadd_zero] at h

/-! ### 自然な和の挿入 -/

/-- 大きい順の並び `hi ++ P :: lo` から `P` を除いても大きい順 -/
theorem nfl_erase_mid {hi lo : List Tm} {P : Tm} (hN : NFL (hi ++ P :: lo)) : NFL (hi ++ lo) := by
  have hPN := hN.1 P (List.mem_append_right _ List.mem_cons_self)
  have hhi : NFL hi := nfl_append_left hN
  have hPlo : NFL (P :: lo) := nfl_append_right hN
  have hlo : NFL lo := nfl_tail hPlo
  refine nfl_append hhi hlo fun a b ha hb => ?_
  have ha' : a ∈ hi := List.mem_of_getLast? ha
  have hb' : b ∈ lo := List.mem_of_mem_head? hb
  have haF := (hhi.1 a ha').1
  have hbF := (hlo.1 b hb').1
  have h1 : Le P a := le_of_ne_gtY hPN.1 haF (le_of_nfl_append hN a ha')
  have h2 : Le b P := le_of_ne_gtY hbF hPN.1 (le_head_of_nfl hPlo b hb')
  exact ne_gt_of_le (le_transY hbF hPN.1 haF h2 h1)

/-- 自然な和の挿入：`hi ++ P :: lo` が大きい順なら `(hi ⊕ lo) # P = hi ++ P :: lo` -/
theorem nsum_insert {hi lo : List Tm} {P : Tm} (hN : NFL (hi ++ P :: lo)) :
    nsum (ofSummands (hi ++ lo)) P = ofSummands (hi ++ P :: lo) := by
  have hPN := hN.1 P (List.mem_append_right _ List.mem_cons_self)
  have hN' := nfl_erase_mid hN
  unfold nsum
  rw [summands_ofSummands _ (nfl_principal hN'), summands_principal hPN.2]
  congr 1
  have h1 : ((hi ++ lo) ++ [P]).Perm (P :: (hi ++ lo)) := List.perm_append_comm
  exact eq_of_perm_nfl (nfl_merge hN' (nfl_of_wnf_principal hPN.1 hPN.2)) hN
    ((merge_perm _ _).trans (h1.trans List.perm_middle.symm))

/-! ### 0 番目の均質性 -/

/-- 列の記述の形（`mul` は 2 倍から始まる） -/
def SeqD.isC2 : SeqD → Bool
  | .none | .tower _ | .app _ _ _ _ _ _ _ => true
  | .mul _ k => k == 2
  | .shift (.app _ _ _ _ _ _ _) => true
  | _ => false

theorem mkApp_isC2 {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} {s : SeqD}
    (h : mkApp ceil g pre R r P c = some s) : s.isC2 = true := by
  obtain ⟨c', rfl | rfl⟩ := mkApp_eq_some h <;> rfl

theorem getD_isC2 {o : Option SeqD} (h : ∀ s, o = some s → s.isC2 = true) : (o.getD .none).isC2 = true := by
  cases o with
  | none => rfl
  | some s => exact h s rfl

theorem mahloVK_isC2 (m : Nat) (q : Tm) (qs : DL) (ceil : Tm) (P : Option Tm) :
    (mahloVK m q qs ceil P).isC2 = true := by
  unfold mahloVK
  dsimp only
  repeat' split
  all_goals first | exact mkApp_isC2 (by assumption) | rfl

section
variable {τ : Tm} {τf : Fam} (hf : ∀ c P, (famSeq τf c P).isC2 = true)
include hf

theorem deadSeqM_isC2 (c p Y' : Tm) (ys : DL) : (deadSeqM τ τf c p Y' ys).isC2 = true := by
  unfold deadSeqM
  repeat' split
  all_goals first | exact hf _ _ | exact mkApp_isC2 (by assumption) | rfl

theorem insertAtM_isC2 (c p Y' : Tm) (ys : DL) : (insertAtM τ τf c p Y' ys).isC2 = true := by
  unfold insertAtM
  repeat' split
  all_goals first | exact hf _ _ | exact deadSeqM_isC2 hf _ _ _ _ | exact mkApp_isC2 (by assumption)

theorem mahloSeq_isC2 (c Y' : Tm) (ys : DL) (μ : Tm) (ms : DL) (P : Option Tm) :
    (mahloSeq τ τf c Y' ys μ ms P).isC2 = true := by
  unfold mahloSeq
  dsimp only
  repeat' split
  all_goals first
    | exact insertAtM_isC2 hf _ _ _ _
    | exact mkApp_isC2 (by assumption)
    | exact getD_isC2 (fun s hs => mkApp_isC2 hs)

theorem deadSeq_isC2 (c p : Tm) (ys : DL) : (deadSeq τ τf c p ys).isC2 = true := by
  unfold deadSeq
  repeat' split
  all_goals first | exact hf _ _ | exact mkApp_isC2 (by assumption)

theorem insertAtL_isC2 (c p : Tm) (ys : DL) : (insertAtL τ τf c p ys).isC2 = true := by
  unfold insertAtL
  repeat' split
  all_goals first | exact hf _ _ | exact deadSeq_isC2 hf _ _ _ | exact mkApp_isC2 (by assumption)

theorem limitSeq_isC2 (c X : Tm) (xs : DL) (P : Option Tm) : (limitSeq τ τf c X xs P).isC2 = true := by
  unfold limitSeq
  dsimp only
  repeat' split
  all_goals first
    | exact insertAtL_isC2 hf _ _ _
    | exact getD_isC2 (fun s hs => mkApp_isC2 hs)

end

theorem famSeq_isC2 : ∀ (πf : Fam) (ceil : Tm) (P : Option Tm), (famSeq πf ceil P).isC2 = true
  | .om, _, P => by unfold famSeq; cases P <;> rfl
  | .xi m q qs, ceil, P => by unfold famSeq; exact mahloVK_isC2 _ _ _ _ _
  | .psi ζ ζs κ κf γ γs, ceil, P => by
    unfold famSeq
    exact mahloSeq_isC2 (famSeq_isC2 κf) _ _ _ _ _ _
  | .none, _, _ => by unfold famSeq; rfl

theorem cseq_isC2 (π : Tm) (πf : Fam) (X : Tm) (xs : DL) : (cseq π πf X xs).isC2 = true := by
  unfold cseq
  repeat' split
  all_goals first
    | rfl
    | exact famSeq_isC2 _ _ _
    | exact mahloSeq_isC2 (famSeq_isC2 πf) _ _ _ _ _ _
    | exact limitSeq_isC2 (famSeq_isC2 πf) _ _ _ _

/-- 均質：`0`、主要項、主要項の 2 倍のどれか -/
def Homog (x : Tm) : Prop := x = .zero ∨ isPrincipal x = true ∨ ∃ B, isPrincipal B = true ∧ x = mulNat B 2

theorem gen_ap_principal (g : Gen) (δ : Tm) : isPrincipal (g.ap δ) = true := by
  cases g <;> rfl

theorem homog_of_principal {x : Tm} (h : isPrincipal x = true) : Homog x := Or.inr (Or.inl h)

/-- `mulNat B 2` が標準形なら `B` は主要項 -/
theorem principal_of_mul2 {B : Tm} (h : WNF (mulNat B 2)) : isPrincipal B = true := by
  have e : mulNat B 2 = .plus B B := rfl
  rw [e] at h
  exact h.plus.2.2.1

theorem homog_app_first (τ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (P c : Tm) :
    isPrincipal (SeqD.app τ g pre R r P c).first = true := by
  unfold SeqD.first
  split
  · exact gen_ap_principal _ _
  · rename_i hd
    show isPrincipal (SeqD.nat (.app τ g pre R r P c) 0) = true
    unfold SeqD.nat
    split
    · rename_i σ hσ
      split
      · rename_i hl
        exfalso
        apply hd σ
        simp [SeqD.dom, hσ, hl]
      · split <;> exact gen_ap_principal _ _
    · exact gen_ap_principal _ _

theorem homog_first_of_isC2 {s : SeqD} (hs : s.isC2 = true) (hF : WNF s.first) : Homog s.first := by
  cases s with
  | none => exact Or.inl rfl
  | tower G => exact homog_of_principal rfl
  | app τ g pre R r P c => exact homog_of_principal (homog_app_first τ g pre R r P c)
  | mul B k =>
    have hk : k = 2 := by simpa [SeqD.isC2] using hs
    subst hk
    have e : (SeqD.mul B 2).first = mulNat B 2 := rfl
    rw [e] at hF ⊢
    exact Or.inr (Or.inr ⟨B, principal_of_mul2 hF, rfl⟩)
  | shift s =>
    cases s with
    | app τ g pre R r P c =>
      refine homog_of_principal ?_
      unfold SeqD.first
      split
      · exact gen_ap_principal _ _
      · rename_i hd
        show isPrincipal (SeqD.nat (.app τ g pre R r P c) 1) = true
        unfold SeqD.nat
        split
        · rename_i σ hσ
          split
          · rename_i hl
            exfalso
            exact hd σ (by simp [SeqD.dom, hσ, hl])
          · split <;> exact gen_ap_principal _ _
        · exact gen_ap_principal _ _
    | _ => simp [SeqD.isC2] at hs
  | _ => simp [SeqD.isC2] at hs

/-- 主要項の 0 番目は均質 -/
theorem homog_first {S : Tm} (hS : WNF S) (hp : isPrincipal S = true) : Homog (fund S .zero) := by
  by_cases hd0 : dom S = .zero
  · rw [fund_eq, hd0]
    exact Or.inl rfl
  by_cases hd1 : dom S = .one
  · have hs := (dom_eq_one_iff hS).mp hd1
    rw [isSucc_principal hp] at hs
    have e : S = .one := by simpa using hs
    subst e
    exact Or.inl rfl
  have hF := fund_wnf hS WNF.zero
  rw [fund_zero_first hd0 hd1] at hF ⊢
  cases S with
  | zero => cases hp
  | one => exact absurd rfl hd1
  | plus a b => cases hp
  | K m =>
    show Homog (SeqD.reg (.K m) (base (.K m))).first
    unfold SeqD.first
    simp only [SeqD.dom, SeqD.big, base]
    split
    · exact Or.inl rfl
    · exact homog_of_principal rfl
  | Om c =>
    by_cases hc : isSucc c = true
    · have e : (info (.Om c)).seq = .reg (.Om c) (base (.Om c)) := by simp [info, hc]
      rw [e]
      exact homog_of_principal rfl
    · have e : (info (.Om c)).seq = .om (info c).seq := by simp [info, hc]
      rw [e]
      unfold SeqD.first
      split <;> exact homog_of_principal rfl
  | Xi m q => exact homog_of_principal rfl
  | Psi ζ π X =>
    by_cases hζ : ζ = .zero
    · subst hζ
      rw [info_seq_psi0] at hF ⊢
      exact homog_first_of_isC2 (cseq_isC2 _ _ _ _) hF
    · have e : (info (.Psi ζ π X)).seq = .reg (.Psi ζ π X) (base (.Psi ζ π X)) := by simp [info, hζ]
      rw [e]
      exact homog_of_principal rfl

/-! ### 隙間 -/

/-- 隙間：主要項 `S` の真の部分項で `S` 未満のものは `S[0]` 未満 -/
theorem gap_first {S v : Tm} (hS : WNF S) (hp : isPrincipal S = true) (hd0 : dom S ≠ .zero)
    (hd1 : dom S ≠ .one) (hv : v ∈ subs S) (hne : v ≠ S) (hlt : Lt v S) : Lt v (fund S .zero) := by
  have hI := seqI_all S hS
  unfold SeqI at hI
  rw [show (info S).seq.dom = dom S from rfl] at hI
  rw [fund_eq]
  cases hd : dom S with
  | zero => exact absurd hd hd0
  | one => exact absurd hd hd1
  | omega =>
    rw [hd] at hI
    exact hI.2 (natOf .zero) v hv hne hlt
  | big σ =>
    rw [hd] at hI
    obtain ⟨-, hG, hreg⟩ := hI
    show Lt v ((info S).seq.big (if ltB .zero σ = true then .zero else .zero))
    have e : (if ltB Tm.zero σ = true then Tm.zero else Tm.zero) = .zero := by split <;> rfl
    rw [e]
    exact hG hp .zero WNF.zero (zero_lt hreg.ne_zero) v hv hne hlt

end RTKA.Fund
