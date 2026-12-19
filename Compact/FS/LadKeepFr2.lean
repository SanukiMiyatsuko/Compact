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

/-- 対角化の生成（種 `p`、`r` の共終数が `ceil` 以上の正則項） -/
def DiagSeed (ceil p : Tm) (s : SeqD) : Prop :=
  ∃ g pre R r c σ, r.dom = .big σ ∧ ltB σ ceil = false ∧
    (s = .app ceil g pre R r p c ∨ s = .shift (.app ceil g pre R r p c))

theorem mkApp_carries_or {m : Nat} {ceil p c R : Tm} {g : Gen} {pre : List Tm} {r : SeqD} {s : SeqD}
    (h : mkApp ceil g pre R r p c = some s) : Carries m p s ∨ DiagSeed ceil p s := by
  by_cases hb : ∃ σ, r.dom = .big σ ∧ ltB σ ceil = false
  · obtain ⟨σ, hd, hl⟩ := hb
    obtain ⟨c', e⟩ := mkApp_form h
    exact Or.inr ⟨g, pre, R, r, c', σ, hd, hl, e⟩
  · refine Or.inl (carries_mkApp h fun σ hd => ?_)
    cases hl : ltB σ ceil
    · exact absurd ⟨σ, hd, hl⟩ hb
    · rfl

theorem app_carries_or {m : Nat} {ceil p c R : Tm} {g : Gen} {pre : List Tm} {r : SeqD} :
    Carries m p (.app ceil g pre R r p c) ∨ DiagSeed ceil p (.app ceil g pre R r p c) := by
  by_cases hb : ∃ σ, r.dom = .big σ ∧ ltB σ ceil = false
  · obtain ⟨σ, hd, hl⟩ := hb
    exact Or.inr ⟨g, pre, R, r, c, σ, hd, hl, Or.inl rfl⟩
  · refine Or.inl (carries_app fun σ hd => ?_)
    cases hl : ltB σ ceil
    · exact absurd ⟨σ, hd, hl⟩ hb
    · rfl

/-- 塞がった挿入（後者）は、種を運ぶか、族の閉包か、対角化 -/
theorem deadSeqM_cases (m : Nat) (τ : Tm) (τf : Fam) (ceil p Y' : Tm) (ys : DL) :
    Carries m p (deadSeqM τ τf ceil p Y' ys) ∨ deadSeqM τ τf ceil p Y' ys = famSeq τf ceil (some p) ∨
      DiagSeed ceil p (deadSeqM τ τf ceil p Y' ys) := by
  rw [deadSeqM]
  split
  · split
    · split
      · split
        · rename_i pre R r _
          rcases app_carries_or (m := m) (ceil := ceil) (p := p) (c := .zero) (R := R)
            (g := .idx τ (pred Y')) (pre := pre) (r := r) with h | h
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
theorem insertAtM_cases (m : Nat) (τ : Tm) (τf : Fam) (ceil p Y' : Tm) (ys : DL) :
    Carries m p (insertAtM τ τf ceil p Y' ys) ∨ insertAtM τ τf ceil p Y' ys = famSeq τf ceil (some p) ∨
      DiagSeed ceil p (insertAtM τ τf ceil p Y' ys) := by
  rw [insertAtM]
  split
  · split
    · exact deadSeqM_cases m τ τf ceil p Y' ys
    · split
      · rename_i s hs
        rcases mkApp_carries_or (m := m) hs with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact deadSeqM_cases m τ τf ceil p Y' ys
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
