import Compact.FS.LadKeepFr

/-! 種の前線が列の 0 番目に運ばれる場合（`insertAtM` の挿入・塞がり）。 -/

namespace RTKA.Fund

open Tm W

theorem fr_eq_flatMap (R : Tm) : ∀ y : Tm, fr R y = (summands y).flatMap (fr R)
  | .zero => rfl
  | .plus a b => by
    show fr R a ++ fr R b = (a :: summands b).flatMap (fr R)
    rw [List.flatMap_cons, fr_eq_flatMap R b]
  | .one => by simp [summands, fr]
  | .K _ => by simp [summands, fr]
  | .Om _ => by simp [summands]
  | .Xi _ _ => by simp [summands]
  | .Psi _ _ _ => by simp [summands]

theorem fr_nsum_right' {R x y f : Tm} (h : f ∈ fr R y) : f ∈ fr R (nsum x y) := by
  unfold nsum
  rw [fr_ofSummands, List.mem_flatMap]
  rw [fr_eq_flatMap, List.mem_flatMap] at h
  obtain ⟨s, hs, hf⟩ := h
  exact ⟨s, (merge_perm _ _).mem_iff.mpr (List.mem_append_right _ hs), hf⟩

theorem fr_nsum_left' {R x y f : Tm} (h : f ∈ fr R x) : f ∈ fr R (nsum x y) := by
  unfold nsum
  rw [fr_ofSummands, List.mem_flatMap]
  rw [fr_eq_flatMap, List.mem_flatMap] at h
  obtain ⟨s, hs, hf⟩ := h
  exact ⟨s, (merge_perm _ _).mem_iff.mpr (List.mem_append_left _ hs), hf⟩

theorem fr_oadd_right' {R x y f : Tm} (h : f ∈ fr R y) : f ∈ fr R (oadd x y) := by
  unfold oadd
  rw [fr_eq_flatMap, List.mem_flatMap] at h
  obtain ⟨s, hs, hf⟩ := h
  split
  · rename_i hn; rw [hn] at hs; cases hs
  · rename_i hd tl hn
    rw [fr_ofSummands, List.mem_flatMap]
    exact ⟨s, List.mem_append_right _ (by rw [hn] at hs ⊢; exact hs), hf⟩

theorem fr_combine_P {R P f : Tm} (g : Gen) (pre : List Tm) (c x : Tm) (h : f ∈ fr R P) :
    f ∈ fr R (combine g pre c P x) := by
  unfold combine
  split
  · exact fr_oadd_right' (fr_nsum_right' h)
  · exact fr_oadd_right' (fr_nsum_right' h)
  · exact fr_oadd_right' (fr_nsum_right' (fr_nsum_left' h))


theorem fr_ap {m : Nat} {Z f : Tm} (g : Gen) (hK : ¬ Lt (g.ap Z) (.K m)) (h : f ∈ fr (.K m) Z) :
    f ∈ fr (.K m) (g.ap Z) := by
  cases g with
  | psi0 π => exact (mem_fr_psi_K hK).mpr (Or.inr (Or.inr h))
  | xi n => exact (mem_fr_xi_K hK).mpr h
  | idx κ γ => exact (mem_fr_psi_K hK).mpr (Or.inl h)
  | mahlo ζ π => exact (mem_fr_psi_K hK).mpr (Or.inr (Or.inr h))

/-- 列の 0 番目（`first`）が種 `P` の前線を運ぶ -/
def Carries (m : Nat) (P : Tm) (s : SeqD) : Prop :=
  ¬ Lt s.first (.K m) → ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) s.first

theorem carries_app {m : Nat} {τ P c R : Tm} {g : Gen} {pre : List Tm} {r : SeqD}
    (hr : ∀ σ, r.dom = .big σ → ltB σ τ = true) : Carries m P (.app τ g pre R r P c) := by
  intro hK f hf
  cases hd : r.dom with
  | big σ =>
    have hl := hr σ hd
    have e : (SeqD.app τ g pre R r P c).first = g.ap (combine g pre c P (r.big .zero)) := by
      unfold SeqD.first
      simp only [SeqD.dom, hd, hl, if_true]
      rfl
    rw [e] at hK ⊢
    exact fr_ap g hK (fr_combine_P g pre c _ hf)
  | _ =>
    all_goals
    have hnb : ∀ σ, r.dom ≠ .big σ := fun σ e => by rw [hd] at e; cases e
    have hdA : (SeqD.app τ g pre R r P c).dom = .omega := by simp only [SeqD.dom, hd]
    rw [first_of_nat hdA, app_nat_of_not_big hnb] at hK ⊢
    exact fr_ap g hK (fr_combine_P g pre c _ hf)

theorem carries_shift_app {m : Nat} {τ P c R : Tm} {g : Gen} {pre : List Tm} {r : SeqD}
    (hr : ∀ σ, r.dom = .big σ → ltB σ τ = true) : Carries m P (.shift (.app τ g pre R r P c)) := by
  intro hK f hf
  cases hd : r.dom with
  | big σ =>
    have hl := hr σ hd
    have e : (SeqD.shift (.app τ g pre R r P c)).first = g.ap (combine g pre c P (r.big .zero)) := by
      unfold SeqD.first
      simp only [SeqD.dom, hd, hl, if_true]
      rfl
    rw [e] at hK ⊢
    exact fr_ap g hK (fr_combine_P g pre c _ hf)
  | _ =>
    all_goals
    have hnb : ∀ σ, r.dom ≠ .big σ := fun σ e => by rw [hd] at e; cases e
    have hdA : (SeqD.shift (.app τ g pre R r P c)).dom = .omega := by simp only [SeqD.dom, hd]
    rw [first_of_nat hdA] at hK ⊢
    show f ∈ fr (.K m) ((SeqD.app τ g pre R r P c).nat 1)
    have hK' : ¬ Lt ((SeqD.app τ g pre R r P c).nat 1) (.K m) := hK
    rw [app_nat_of_not_big hnb] at hK' ⊢
    exact fr_ap g hK' (fr_combine_P g pre c _ hf)

theorem carries_mkApp {m : Nat} {τ P c R : Tm} {g : Gen} {pre : List Tm} {r : SeqD} {s : SeqD}
    (h : mkApp τ g pre R r P c = some s) (hr : ∀ σ, r.dom = .big σ → ltB σ τ = true) : Carries m P s := by
  obtain ⟨c', e | e⟩ := mkApp_form h
  · subst e; exact carries_app hr
  · subst e; exact carries_shift_app hr

/-- Mahlo 添字が種 `p` の生成は、何であれ 0 番目が `Ψ^p_τ(…)` -/
theorem carries_mahlo_app {m : Nat} {p τ ceil R P c : Tm} {pre : List Tm} {r : SeqD} :
    Carries m p (.app ceil (.mahlo p τ) pre R r P c) := by
  intro hK f hf
  obtain ⟨z, e⟩ := app_first_ap ceil (.mahlo p τ) pre R r P c
  rw [e] at hK ⊢
  exact (mem_fr_psi_K hK).mpr (Or.inl hf)

theorem carries_mahlo_shift {m : Nat} {p τ ceil R P c : Tm} {pre : List Tm} {r : SeqD} :
    Carries m p (.shift (.app ceil (.mahlo p τ) pre R r P c)) := by
  intro hK f hf
  have hz : ∀ n, (SeqD.app ceil (.mahlo p τ) pre R r P c).nat n = .zero ∨
      ∃ z, (SeqD.app ceil (.mahlo p τ) pre R r P c).nat n = .Psi p τ z := fun n => by
    unfold SeqD.nat
    split
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hfirst : (SeqD.shift (.app ceil (.mahlo p τ) pre R r P c)).first = .zero ∨
      ∃ z, (SeqD.shift (.app ceil (.mahlo p τ) pre R r P c)).first = .Psi p τ z := by
    unfold SeqD.first
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact hz 1
  rcases hfirst with e | ⟨z, e⟩
  · rw [e] at hK; exact absurd (zero_lt (by simp)) hK
  · rw [e] at hK ⊢
    exact (mem_fr_psi_K hK).mpr (Or.inl hf)

theorem carries_mkApp_mahlo {m : Nat} {p τ ceil R P c : Tm} {pre : List Tm} {r : SeqD} {s : SeqD}
    (h : mkApp ceil (.mahlo p τ) pre R r P c = some s) : Carries m p s := by
  obtain ⟨c', e | e⟩ := mkApp_form h
  · subst e; exact carries_mahlo_app
  · subst e; exact carries_mahlo_shift

theorem carries_mul {m : Nat} {p : Tm} : Carries m p (.mul p 2) := by
  intro hK f hf
  have hd : (SeqD.mul p 2).dom = .omega := rfl
  rw [first_of_nat hd] at hK ⊢
  show f ∈ fr (.K m) (mulNat p (0 + 2))
  unfold mulNat
  rw [fr_ofSummands]
  simp [hf]

theorem carries_tower {m : Nat} {p : Tm} : Carries m p (.tower p) := by
  intro hK f hf
  have hd : (SeqD.tower p).dom = .omega := rfl
  rw [first_of_nat hd] at hK ⊢
  show f ∈ fr (.K m) (tower p (0 + 1))
  simp only [tower, sc, fr, fr_succT]
  exact hf

/-- 加数の記述の各項が、その項自身の列で、項は正規 -/
def DLok (ys : DL) : Prop := ∀ x, x ∈ ys → x.2 = (info x.1).seq ∧ WNF x.1

theorem dlok_info : ∀ t : Tm, WNF t → DLok (info t).sums
  | .zero, _ => fun x hx => by cases hx
  | .plus a b, h => fun x hx => by
    obtain ⟨ha, hb, -, -⟩ := WNF.plus h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨rfl, ha⟩
    · exact dlok_info b hb x hx
  | .one, h | .K _, h | .Om _, h | .Xi _ _, h | .Psi _ _ _, h => fun x hx => by
    cases hx with
    | head => exact ⟨rfl, h⟩
    | tail _ h' => cases h'

/-- 族の各段の Mahlo 添字の加数が `DLok` -/
def FamDL : Fam → Prop
  | .om => True
  | .xi _ _ qs => DLok qs
  | .psi _ ζs _ κf _ γs => DLok ζs ∧ DLok γs ∧ FamDL κf
  | .none => True

theorem famDL_info : ∀ t : Tm, WNF t → FamDL (info t).fam
  | .zero, _ | .one, _ | .K _, _ | .plus _ _, _ | .Om _, _ => trivial
  | .Xi _ q, h => dlok_info q h.xi.2.1
  | .Psi ζ κ γ, h => ⟨dlok_info ζ h.psi.xiF, dlok_info γ h.psi.aF, famDL_info κ h.psi.piF⟩

theorem dlok_mdl {f : Fam} (h : FamDL f) : DLok f.mdl := by
  cases f with
  | om => intro x hx; cases hx with
    | head => exact ⟨rfl, WNF.one⟩
    | tail _ h' => cases h'
  | xi _ _ qs => exact h
  | psi _ ζs _ _ _ _ => exact h.1
  | none => intro x hx; cases hx with
    | head => exact ⟨rfl, WNF.one⟩
    | tail _ h' => cases h'

theorem dlok_dropLast {ys : DL} (h : DLok ys) : DLok ys.dropLast :=
  fun x hx => h x (List.dropLast_subset _ hx)

theorem dlok_last {ys : DL} (h : DLok ys) : lastS ys = (info (lastT ys)).seq ∧ WNF (lastT ys) := by
  unfold lastS lastT
  cases e : ys.getLast? with
  | none => exact ⟨rfl, WNF.zero⟩
  | some x => exact h x (List.mem_of_getLast? e)

theorem dlok_takeWhile_last {ys : DL} (h : DLok ys) {f : Tm × SeqD → Bool} {R : Tm} {r : SeqD}
    (e : (ys.takeWhile f).getLast? = some (R, r)) : r = (info R).seq ∧ WNF R :=
  h (R, r) (List.takeWhile_subset _ (List.mem_of_getLast? e))

theorem dlok_splitGtD {ys : DL} (h : DLok ys) {th : Tm} {pre : List Tm} {R : Tm} {r : SeqD}
    (e : splitGtD th ys = some (pre, R, r)) : r = (info R).seq ∧ WNF R := by
  unfold splitGtD at e
  split at e
  · cases e
  · rename_i R' r' e'
    cases e
    exact dlok_takeWhile_last h e'

theorem dlok_splitPosD {ys : DL} (h : DLok ys) {th : Tm} {pre : List Tm} {R : Tm} {r : SeqD}
    (e : splitPosD th ys = some (pre, R, r)) : r = (info R).seq ∧ WNF R := by
  unfold splitPosD at e
  split at e
  · cases e
  · rename_i R' r' e'
    cases e
    exact dlok_takeWhile_last h e'

/-- `mkApp` の出力の形：ずらしは K の正準な塔のときだけ -/
theorem mkApp_form2 {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} {s : SeqD}
    (h : mkApp ceil g pre R r P c = some s) :
    ∃ c', s = .app ceil g pre R r P c' ∨
      (s = .shift (.app ceil g pre R r P c') ∧ ∃ n, r.dom = .big (.K n) ∧ canonK (.K n) g pre R = true) := by
  unfold mkApp at h
  split at h
  · cases h
  · split at h
    · dsimp only at h
      split at h
      · cases h
        exact ⟨_, Or.inl rfl⟩
      · split at h
        · cases h
        · split at h
          · cases h
            exact ⟨_, Or.inl rfl⟩
          · split at h
            · rename_i hcv
              cases h
              refine ⟨_, Or.inr ⟨rfl, ?_⟩⟩
              unfold canonSecondValid at hcv
              split at hcv
              · rename_i n hd
                simp only [Bool.and_eq_true] at hcv
                exact ⟨n, hd, hcv.1.2⟩
              · cases hcv
            · cases h
              exact ⟨_, Or.inl rfl⟩
    · cases h
      exact ⟨_, Or.inl rfl⟩

/-- 加数の記述の各項が `1` か、`ceil` より小さい（大きさ） -/
def DLlt (ceil : Tm) (ys : DL) : Prop := ∀ x, x ∈ ys → x.1 = .one ∨ x.1.size < ceil.size

theorem dllt_sums {ceil T : Tm} (h : T.size < ceil.size) : DLlt ceil (info T).sums := by
  intro x hx
  right
  have hm : x.1 ∈ summands T := by
    rw [← info_sums_fst]; exact List.mem_map_of_mem hx
  have := size_le_of_mem_summands T x.1 hm
  omega

theorem dllt_mdl {ceil τ : Tm} (h : τ.size ≤ ceil.size) : DLlt ceil (info τ).fam.mdl := by
  cases τ with
  | Xi m q =>
    show DLlt ceil (info q).sums
    exact dllt_sums (by simp only [Tm.size] at h ⊢; omega)
  | Psi ζ κ γ =>
    show DLlt ceil (info ζ).sums
    exact dllt_sums (by simp only [Tm.size] at h ⊢; omega)
  | _ =>
    intro x hx
    cases hx with
    | head => exact Or.inl rfl
    | tail _ h' => cases h'

theorem dllt_dropLast {ceil : Tm} {ys : DL} (h : DLlt ceil ys) : DLlt ceil ys.dropLast :=
  fun x hx => h x (List.dropLast_subset _ hx)

theorem mem_splitGtD {ys : DL} {th : Tm} {pre : List Tm} {R : Tm} {r : SeqD}
    (e : splitGtD th ys = some (pre, R, r)) : (R, r) ∈ ys := by
  unfold splitGtD at e
  split at e
  · cases e
  · rename_i R' r' e'
    cases e
    exact List.takeWhile_subset _ (List.mem_of_getLast? e')

theorem mem_splitPosD {ys : DL} {th : Tm} {pre : List Tm} {R : Tm} {r : SeqD}
    (e : splitPosD th ys = some (pre, R, r)) : (R, r) ∈ ys := by
  unfold splitPosD at e
  split at e
  · cases e
  · rename_i R' r' e'
    cases e
    exact List.takeWhile_subset _ (List.mem_of_getLast? e')

theorem tgt_of_canonK {σ : Tm} {g : Gen} {pre : List Tm} {R : Tm} (h : canonK σ g pre R = true) :
    ∃ τ, g.tgt? = some τ := by
  cases g <;> cases σ <;> simp [canonK, Gen.tgt?] at h ⊢

/-- 対角化の生成（種 `p`、`r` の共終数が `ceil` 以上の正則項） -/
def DiagSeed (ceil p : Tm) (s : SeqD) : Prop :=
  ∃ g pre R r c σ, r.dom = .big σ ∧ ltB σ ceil = false ∧ (r = (info R).seq ∧ WNF R) ∧
    (seedOut g = false → R = .one ∨ R.size < ceil.size) ∧
    (s = .app ceil g pre R r p c ∨ (s = .shift (.app ceil g pre R r p c) ∧ canonK σ g pre R = true ∧
      ∃ τ, g.tgt? = some τ ∧ WNF τ ∧ Chain ceil τ ∧
        ∃ X rest, WNF X ∧ summands X = pre ++ R :: rest ∧ inC X X τ = true))

theorem mkApp_carries_or {m : Nat} {ceil p c R : Tm} {g : Gen} {pre : List Tm} {r : SeqD} {s : SeqD}
    (h : mkApp ceil g pre R r p c = some s) (hR : r = (info R).seq ∧ WNF R)
    (hS : seedOut g = false → R = .one ∨ R.size < ceil.size)
    (hT : ∀ τ, g.tgt? = some τ → WNF τ ∧ Chain ceil τ ∧
      ∃ X rest, WNF X ∧ summands X = pre ++ R :: rest ∧ inC X X τ = true) : Carries m p s ∨ DiagSeed ceil p s := by
  by_cases hb : ∃ σ, r.dom = .big σ ∧ ltB σ ceil = false
  · obtain ⟨σ, hd, hl⟩ := hb
    obtain ⟨c', e | ⟨e, n, hd', hcK⟩⟩ := mkApp_form2 h
    · exact Or.inr ⟨g, pre, R, r, c', σ, hd, hl, hR, hS, Or.inl e⟩
    · rw [hd] at hd'; cases hd'
      obtain ⟨τ, hτ⟩ := tgt_of_canonK hcK
      exact Or.inr ⟨g, pre, R, r, c', _, hd, hl, hR, hS, Or.inr ⟨e, hcK, τ, hτ, hT τ hτ⟩⟩
  · refine Or.inl (carries_mkApp h fun σ hd => ?_)
    cases hl : ltB σ ceil
    · exact absurd ⟨σ, hd, hl⟩ hb
    · rfl

theorem app_carries_or {m : Nat} {ceil p c R : Tm} {g : Gen} {pre : List Tm} {r : SeqD} (hR : r = (info R).seq ∧ WNF R)
    (hS : seedOut g = false → R = .one ∨ R.size < ceil.size) :
    Carries m p (.app ceil g pre R r p c) ∨ DiagSeed ceil p (.app ceil g pre R r p c) := by
  by_cases hb : ∃ σ, r.dom = .big σ ∧ ltB σ ceil = false
  · obtain ⟨σ, hd, hl⟩ := hb
    exact Or.inr ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, Or.inl rfl⟩
  · refine Or.inl (carries_app fun σ hd => ?_)
    cases hl : ltB σ ceil
    · exact absurd ⟨σ, hd, hl⟩ hb
    · rfl

/-- 塞がった挿入（後者）は、種を運ぶか、族の閉包か、対角化 -/
theorem deadSeqM_cases (m : Nat) (τ : Tm) (τf : Fam) (ceil p Y' : Tm) (ys : DL) (hf : DLok τf.mdl) (hfl : DLlt ceil τf.mdl) :
    Carries m p (deadSeqM τ τf ceil p Y' ys) ∨ deadSeqM τ τf ceil p Y' ys = famSeq τf ceil (some p) ∨
      DiagSeed ceil p (deadSeqM τ τf ceil p Y' ys) := by
  rw [deadSeqM]
  split
  · split
    · split
      · split
        · rename_i pre R r e
          rcases app_carries_or (m := m) (ceil := ceil) (p := p) (c := .zero) (R := R)
            (g := .idx τ (pred Y')) (pre := pre) (r := r) (dlok_splitGtD hf e)
            (fun _ => hfl _ (mem_splitGtD e)) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · split
      · rename_i s hs
        exact Or.inl (carries_mkApp_mahlo hs)
      · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)

/-- 種の挿入（後者）は、種を運ぶか、族の閉包か、対角化 -/
theorem insertAtM_cases (m : Nat) (τ : Tm) (τf : Fam) (ceil p Y' : Tm) (ys : DL) (hys : DLok ys) (hf : DLok τf.mdl) (hfl : DLlt ceil τf.mdl)
    (hτF : WNF τ) (hch : Chain ceil τ) (hYF : WNF Y') (hYC : inC Y' Y' τ = true) (hye : ys = (info Y').sums) :
    Carries m p (insertAtM τ τf ceil p Y' ys) ∨ insertAtM τ τf ceil p Y' ys = famSeq τf ceil (some p) ∨
      DiagSeed ceil p (insertAtM τ τf ceil p Y' ys) := by
  rw [insertAtM]
  split
  · rename_i pre R r eS
    split
    · exact deadSeqM_cases m τ τf ceil p Y' ys hf hfl
    · split
      · rename_i s hs
        rcases mkApp_carries_or (m := m) hs (dlok_splitGtD hys eS) (fun h => by simp [seedOut] at h)
          (fun τ' hτ' => by
            cases hτ'
            subst hye
            obtain ⟨-, ⟨rest, hsum⟩, -⟩ := splitGtD_sums hYF ⟨[], by simp⟩ eS
            exact ⟨hτF, hch, Y', rest, hYF, hsum, hYC⟩) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact deadSeqM_cases m τ τf ceil p Y' ys hf hfl
  · exact Or.inr (Or.inl rfl)

/-- 種 `Ψ^z_π(X - 1)` の前線は `Ψ^0_π(X)` の前線を含む -/
theorem fr_sub_seed {m : Nat} {π X z : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hqF : WNF (.Psi z π (pred X))) :
    ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) (.Psi z π (pred X)) := by
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hqK : ¬ Lt (.Psi z π (pred X)) (.K m) :=
    not_lt_K_of_lev hm hqF (by simpa [lev] using hlR)
  intro f hf
  have e : X = succT (pred X) := (succT_pred hRF.psi.aF hs).symm
  rcases (mem_fr_psi0_K hRK).mp hf with h | h
  · exact (mem_fr_psi_K hqK).mpr (Or.inr (Or.inl h))
  · rw [e, fr_succT] at h
    exact (mem_fr_psi_K hqK).mpr (Or.inr (Or.inr h))

/-- 葉：`LostFrPsiRest9` で、後者の引数（`X - 1` が有効）なら列は族の閉包か対角化 -/
def LostFrPsiRest10 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      ((info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))) ∨
        DiagSeed π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq)) →
    KeptOr m π X

theorem rest9_of_rest10 (h : LostFrPsiRest10) : LostFrPsiRest9 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4
  by_cases hB : isSucc X = true ∧ validR π (pred X) = true
  · obtain ⟨z, hzF, he⟩ := h4 hB.1 hB.2
    rcases insertAtM_cases m π (info π).fam π (.Psi z π (pred X)) (pred X) (info (pred X)).sums
      (dlok_info _ (wnf_pred hRF.psi.aF)) (dlok_mdl (famDL_info _ hRF.psi.piF)) (dllt_mdl (Nat.le_refl _))
      hRF.psi.piF (Chain.refl π) (wnf_pred hRF.psi.aF) (inC_pred_self hRF.psi.aF hB.1 hRF.psi.Ca) rfl
      with hc | hc | hc
    · rw [← he] at hc
      have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
      have e0 := first_of_nat hd'
      refine Or.inl fun f hf => ?_
      rw [← e0] at hR0 ⊢
      exact hc hR0 f (fr_sub_seed hm hRF hB.1 hRK hzF f hf)
    · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, Or.inl (by rw [he, hc])⟩
    · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, Or.inr (by rw [he]; exact hc)⟩
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun h1' h2' => absurd ⟨h1', h2'⟩ hB

theorem ladderLB_of_leaves121 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest10) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves120 hI hD hS hSA hSD hSI hFL (rest9_of_rest10 hLP) hFM

end RTKA.Fund
