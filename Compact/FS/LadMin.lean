import Compact.FS.TgtInv
import Compact.FS.LadSeedCase

/-! 区間の下界の帰着：極小な元と、区間に入る正則項。

* `lbi_of_min`：区間 `(y, y']` の主要項 `w` に、`y` 以上で `w` 未満の真の部分項 `u` があれば、隙間（`gap_first`）で
  `u < w[0]`。したがって、そういう部分項を持たない（極小な）主要項だけ調べればよい。
* `lt_base_of_interval`：`ω` 型の列の `t[n] < w ≤ t[n+1]` に入る正則項 `w`（`Ξ_m(q)`・Mahlo 型の `Ψ^s_ρ(a)`）の
  底 `w[0] = Ψ^0_w(r + 1)` は `t[n]` より大きい。底が `t[n]` 以下なら `above_coll` で `t[n]` に目標 `w` の崩壊が
  あり、目標の不変量（`tgtInv_nat`）で `w` は `t` の部分項、`t` の隙間で `w < t[n]` となり矛盾する。 -/

namespace RTKA.Fund

open Tm W

/-- 区間の下界の帰着：極小な主要項だけ調べればよい -/
theorem lbi_of_min {y y' : Tm} (hy : WNF y) (hyp : isPrincipal y = true)
    (h : ∀ w, WNF w → isPrincipal w = true → Lt y w → Le w y' →
      (∀ u, u ∈ subs w → u ≠ w → Lt u w → Lt u y) → Le y (fund w .zero)) : LBI y y' := by
  intro w hw h1 h2
  by_cases hwp : isPrincipal w = true
  · by_cases hmin : ∀ u, u ∈ subs w → u ≠ w → Lt u w → Lt u y
    · exact h w hw hwp h1 h2 hmin
    · obtain ⟨u, hu, hne, hlt, hyu⟩ : ∃ u, u ∈ subs w ∧ u ≠ w ∧ Lt u w ∧ ¬ Lt u y :=
        Classical.byContradiction fun hn => hmin fun u hu hne hlt =>
          Classical.byContradiction fun h' => hn ⟨u, hu, hne, hlt, h'⟩
      have huF := hw.of_mem_subs hu
      have hyu' : Le y u := le_of_not_ltY huF hy hyu
      have hy0 : y ≠ .zero := fun e => by rw [e] at hyp; cases hyp
      have hw1 : w ≠ .one := fun e => by
        rw [e] at h1
        exact hy0 (lt_oneY hy h1)
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hw hwp hw1
      exact le_transY hy huF (fund_wnf hw WNF.zero) hyu' (Or.inr (gap_first hw hwp hd0 hd1 hu hne hlt))
  · cases w with
    | plus a b =>
      have hya := le_head_of_lt_plus hy hyp hw h1
      have hb0F := fund_wnf hw.plus.2.1 WNF.zero
      have hw0F := fund_wnf hw WNF.zero
      rw [fund_plus hw .zero] at hw0F ⊢
      exact le_transY hy hw.plus.1 hw0F hya (le_oadd_left hw.plus.1 hb0F)
    | zero => exact absurd h1 (not_lt_zero _)
    | _ => exact absurd rfl hwp

/-- 正則項の 0 番目は底 -/
theorem fund_reg_zero {w : Tm} (h : (info w).seq = .reg w (base w)) : fund w .zero = base w := by
  have e : fund w .zero = (SeqD.reg w (base w)).big (if ltB .zero w = true then .zero else .zero) := by
    simp only [fund, h, SeqD.dom]
  rw [e]
  split <;> exact oadd_zero _

/-- `Ξ_m(q)`・Mahlo 型の `Ψ^s_ρ(a)` の列は正則項の列 -/
theorem info_reg_of {w : Tm} (h : (∃ m q, w = .Xi m q) ∨ ∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero) :
    (info w).seq = .reg w (base w) := by
  rcases h with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩
  · rfl
  · simp [info, hs]

/-- 区間に入る正則項（`Ξ`・Mahlo 型の崩壊）の底は、下の元より大きい -/
theorem lt_base_of_interval {t : Tm} (ht : WNF t) (hd : dom t = .omega) (n : Nat) {w : Tm}
    (hw : WNF w) (hreg : (∃ m q, w = .Xi m q) ∨ ∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero)
    (h1 : Lt ((info t).seq.nat n) w) (h2 : Le w ((info t).seq.nat (n + 1))) :
    Lt ((info t).seq.nat n) (base w) := by
  have hI := seqI_dom_nat ht hd
  have hy := (hI.1.good n).1
  have hy' := (hI.1.good (n + 1)).1
  have hwt : Lt w t := lt_of_le_of_ltY hw hy' ht h2 (hI.1.good (n + 1)).2.1
  -- 底は `Ψ^0_w(r + 1)`
  obtain ⟨r, hbe, hbF⟩ : ∃ r, base w = .Psi .zero w (sc r) ∧ WNF (.Psi .zero w (sc r)) := by
    rcases hreg with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩
    · exact ⟨q, rfl, wnf_base_xi hw⟩
    · exact ⟨a, rfl, wnf_base_psi hw hs⟩
  rw [hbe]
  refine Classical.byContradiction fun hn => ?_
  have hle : Le (.Psi .zero w (sc r)) ((info t).seq.nat n) := le_of_not_ltY hy hbF hn
  obtain ⟨s, a, hm, -⟩ := above_coll hbF _ (Nat.le_refl _) hy h1 hle
  rcases tgtInv_nat t n s w a hm with hws | ⟨m, e⟩
  · have hwy := hI.2 n w hws hwt.ne hwt
    exact Lt.asymmY hy hw h1 hwy
  · rcases hreg with ⟨m', q, rfl⟩ | ⟨s', ρ, a', rfl, -⟩ <;> cases e

/-- 区間に入る正則項（`Ξ`・Mahlo 型の崩壊）の 0 番目は、下の元より大きい -/
theorem lt_fund_reg_of_interval {t : Tm} (ht : WNF t) (hd : dom t = .omega) (n : Nat) {w : Tm}
    (hw : WNF w) (hreg : (∃ m q, w = .Xi m q) ∨ ∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero)
    (h1 : Lt ((info t).seq.nat n) w) (h2 : Le w ((info t).seq.nat (n + 1))) :
    Lt ((info t).seq.nat n) (fund w .zero) := by
  rw [fund_reg_zero (info_reg_of hreg)]
  exact lt_base_of_interval ht hd n hw hreg h1 h2


/-! ### 崩壊の区間の極小な元の分類 -/

/-- 崩壊 `y = Ψ^0_π(A)` 以上で `π` 未満の極小な主要項は、`Ξ`・Mahlo 型の正則項か `Ψ^0` 型の崩壊
    （`Ω` は添字が `[y, w)` に入り、`K` は閉包に入るので現れない） -/
theorem min_shape {π A w : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF w) (hwp : isPrincipal w = true)
    (h1 : Lt (.Psi .zero π A) w) (hwπ : Lt w π)
    (hmin : ∀ u, u ∈ subs w → u ≠ w → Lt u w → Lt u (.Psi .zero π A)) :
    (∃ m q, w = .Xi m q) ∨ (∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero) ∨ ∃ ρ a, w = .Psi .zero ρ a := by
  have hnC : ¬ inC w A (.Psi .zero π A) = true := fun hC =>
    Lt.asymmY hy hw h1 (coll_psiY hy w hw hC hwπ)
  cases w with
  | zero => cases hwp
  | one => exact absurd (lt_oneY hy h1) (fun e => by cases e)
  | K m => exact absurd (inC_K _ _ _) hnC
  | plus a b => cases hwp
  | Om e =>
    exfalso
    have heF := hw.om.1
    have heO : Lt e (.Om e) := hw.om.2.2
    have hey : ¬ Lt e (.Psi .zero π A) := fun h => hnC (by rw [inC_om]; exact W.WFY.inC_of_ltY _ heF hy h)
    exact hey (hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO)
  | Xi m q => exact Or.inl ⟨m, q, rfl⟩
  | Psi s ρ a =>
    by_cases hs : s = .zero
    · subst hs
      exact Or.inr (Or.inr ⟨ρ, a, rfl⟩)
    · exact Or.inr (Or.inl ⟨s, ρ, a, rfl, hs⟩)

/-- 崩壊 `t[n] = Ψ^0_π(A)` の区間の下界の帰着：極小な `Ψ^0` 型の崩壊だけ調べればよい
    （目標が `π` のものと、別の目標のもの） -/
theorem lbi_psi_reduce {t π A : Tm} (ht : WNF t) (hd : dom t = .omega) (n : Nat)
    (hy : (info t).seq.nat n = .Psi .zero π A) (hy'π : Lt ((info t).seq.nat (n + 1)) π)
    (hOther : ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ π → Lt (.Psi .zero π A) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) ((info t).seq.nat (n + 1)) →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero π A)) →
      Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero))
    (hMain : ∀ W, WNF (.Psi .zero π W) → Lt (.Psi .zero π A) (.Psi .zero π W) →
      Le (.Psi .zero π W) ((info t).seq.nat (n + 1)) →
      (∀ u, u ∈ subs (.Psi .zero π W) → u ≠ .Psi .zero π W → Lt u (.Psi .zero π W) →
        Lt u (.Psi .zero π A)) →
      Le (.Psi .zero π A) (fund (.Psi .zero π W) .zero)) :
    LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hI := seqI_dom_nat ht hd
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  rw [hy]
  refine lbi_of_min hyF rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy'F hyF.psi.piF h2 hy'π
  have h1' : Lt ((info t).seq.nat n) w := by rw [hy]; exact h1
  rcases min_shape hyF hw hwp h1 hwπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl⟩
  · have := lt_fund_reg_of_interval ht hd n hw (Or.inl ⟨m, q, rfl⟩) h1' h2
    rw [hy] at this
    exact Or.inr this
  · have := lt_fund_reg_of_interval ht hd n hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1' h2
    rw [hy] at this
    exact Or.inr this
  · by_cases hρ : ρ = π
    · subst hρ
      exact hMain a hw h1 h2 hmin
    · exact hOther ρ a hw hρ h1 h2 hmin

end RTKA.Fund
