import Compact.FS.LadXi

/-! 床の下界 `FloorXi` の証明。

`Ξ_m(q)` の底 `Ψ^0_{Ξ_m(q)}(q+1)` の列（`mahloVK`）の項は最初の近似 `xcanon` 以上（`vk_below`）。
`q` が後者なら `xcanon = Ξ_m(q-1)`、極限（`q = pre ⊕ R`）なら `Ξ_m(pre ⊕ (R[0] + 1))` で、どちらも
`Ξ_m(B)`（`B ∈ D(q)`、`B < q`）以上（Ξ の降下列に沿った単調性 `le_xi_of_descT`）。 -/

namespace RTKA.Fund

open Tm W

/-- `1 # x = x + 1` -/
theorem nsum_one_left {x : Tm} (hx : WNF x) : nsum .one x = succT x := by
  refine nf_eq_of_perm (wnf_nsum WNF.one hx) (succT_WNF hx) ?_
  rw [summands_nsum WNF.one hx, summands_succT]
  exact (merge_perm _ _).trans List.perm_append_comm

/-- Ξ の生成・調整 `1`・種なしの `app` の 0 番目は `Ξ_m(pre ⊕ (1 # R[0]))` -/
theorem app_xi_first {π : Tm} {m : Nat} {pre : List Tm} {R : Tm}
    (hR : dom R = .omega ∨ ∃ σ, dom R = .big σ) :
    (SeqD.app π (.xi m) pre R (info R).seq .zero .one).first = .Xi m (xA .one pre .zero (fund R .zero)) := by
  rcases hR with hd | ⟨σ, hd⟩
  · have hd' : (info R).seq.dom = .omega := hd
    have hf : fund R .zero = (info R).seq.nat 0 := by
      unfold fund
      simp only [hd']
      rfl
    have hdA : (SeqD.app π (.xi m) pre R (info R).seq .zero .one).dom = .omega := by
      simp only [SeqD.dom, hd']
    rw [first_of_nat hdA, hf]
    simp only [SeqD.nat, hd']
    rfl
  · have hd' : (info R).seq.dom = .big σ := hd
    have hf : fund R .zero = (info R).seq.big .zero := by
      unfold fund
      simp only [hd']
      split <;> rfl
    by_cases hlt : ltB σ π = true
    · have hdA : (SeqD.app π (.xi m) pre R (info R).seq .zero .one).dom = .big σ := by
        simp only [SeqD.dom, hd', hlt, ↓reduceIte]
      rw [first_of_big hdA, hf]
      rfl
    · have hdA : (SeqD.app π (.xi m) pre R (info R).seq .zero .one).dom = .omega := by
        simp only [SeqD.dom, hd', hlt, ↓reduceIte, Bool.false_eq_true]
      rw [first_of_nat hdA, hf]
      have hcan : canonK σ (.xi m) pre R = false := by
        unfold canonK
        split <;> first | rfl | (rename_i h; cases h)
      have hg0 : gam π σ (.xi m) pre R (info R).seq .one .zero 0 = .zero := by
        simp only [gam, hcan, Bool.false_eq_true, ↓reduceIte, seedOut]
        split
        · split <;> rfl
        · split <;> rfl
      have hsc : startCut π σ (.xi m) pre R (info R).seq .one .zero = false := startCut_noseed rfl
      simp only [SeqD.nat, hd', hlt, Bool.false_eq_true, ↓reduceIte, hg0, argOf, hcan, seedOut, Bool.false_and,
        hsc, and_false, seedN_zero]
      split <;> rfl

/-- 0 でも後者でもない項の 0 番目は列の最初の項 -/
theorem fund0_eq_first {t : Tm} (h0 : dom t ≠ .zero) (h1 : dom t ≠ .one) :
    fund t .zero = (info t).seq.first := by
  cases hd : dom t with
  | zero => exact absurd hd h0
  | one => exact absurd hd h1
  | omega =>
    have hd' : (info t).seq.dom = .omega := hd
    rw [first_of_nat hd']
    unfold fund
    simp only [hd']
    rfl
  | big σ =>
    have hd' : (info t).seq.dom = .big σ := hd
    rw [first_of_big hd']
    unfold fund
    simp only [hd']
    split <;> rfl

/-- `Ξ_m(q)` の底の列は `mahloVK` -/
theorem info_base_xi {m : Nat} {q : Tm} (hρ : WNF (.Xi m q)) :
    (info (.Psi .zero (.Xi m q) (sc q))).seq =
      mahloVK m q (info q).sums (.Xi m q) (maxL (frB (.Xi m q) (.Xi m q))) := by
  have ht : WNF (.Psi .zero (.Xi m q) (sc q)) := wnf_base_xi hρ
  have hqF := hρ.xi.2.1
  have hss : isSucc (sc q) = true := isSucc_succT q
  have hval : validR (.Xi m q) (pred (sc q)) = false := by
    show validR (.Xi m q) (pred (succT q)) = false
    rw [pred_succT hqF]
    show ltB q q = false
    exact ltB_self q
  rw [info_seq_psi0, cs_floor ht hss hval, info_fam_xi, famSeq]

/-- `Ξ_m(q)` の底の 0 番目は最初の近似 `xcanon` 以上 -/
theorem xcanon_le_floor0 {m : Nat} {q : Tm} (hρ : WNF (.Xi m q)) :
    Le (xcanon (.Xi m q) m q) (fund (base (.Xi m q)) .zero) := by
  have ht : WNF (.Psi .zero (.Xi m q) (sc q)) := wnf_base_xi hρ
  have hbe : base (.Xi m q) = .Psi .zero (.Xi m q) (sc q) := rfl
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hc : Chain (.Xi m q) (.Xi m q) := .refl _
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
  have hqF := hρ.xi.2.1
  have hq0 := hρ.xi.2.2.1
  have hd0 : dom (.Psi .zero (.Xi m q) (sc q)) ≠ .zero := fun h => by
    have := (dom_eq_zero_iff ht).mp h
    cases this
  have hd1 : dom (.Psi .zero (.Xi m q) (sc q)) ≠ .one := fun h => by
    have := (dom_eq_one_iff ht).mp h
    simp [isSucc, summands] at this
  have hin := inSeq_first ht hd0 hd1
  rw [← fund0_eq_first hd0 hd1, info_base_xi hρ] at hin
  rw [hbe]
  have hne : ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → ¬ isSucc q = true → q ≠ .one →
      XiOut (.Xi m q) (sc q) m q .zero .one (preT (info q).sums) (lastT (info q).sums) (s0X (.Xi m q) m q) →
      (s0X (.Xi m q) m q).first ≠ p := by
    intro p hm' hs _ _
    obtain ⟨pre, R, hsum, hR1, -, -, -, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
    obtain ⟨P₀, x₀, hP₀, hz₀, -, hx₀F, hx₀R, hz₀q, -, -, hx₀0, hx₀g⟩ := o0.form _ o0.mem
    have e0 : P₀ = .zero := by
      rcases hP₀ with h | h <;> exact h
    subst e0
    have hRm : R ∈ summands q := by
      rw [hsum]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hRp := nfl_principal (nfl_summands hqF) R hRm
    have hR0 : R ≠ .zero := by
      intro e'
      rw [e'] at hRp
      cases hRp
    have G : XiG m q .zero .one pre [] R :=
      ⟨hρ, hsum, WNF.zero, zero_lt hR0, zero_lt (by intro e'; cases e'), Or.inr rfl, hR1⟩
    have hA : ∀ {n a : Tm}, n ∈ subs q → isPrincipal n = true → a ∈ subs n → a.size < n.size → Lt a q →
        Lt a (xA .one pre .zero x₀) := fun hn hnp ha hsz hlt => by
      obtain ⟨S, hSm, hnS⟩ := mem_subs_summand hnp hn
      rw [hsum] at hSm
      exact G.lt_xA hx₀F hx₀R hx₀0 hx₀g hSm (subs_trans hnS ha)
        (ne_of_size_lt (Nat.lt_of_lt_of_le hsz (size_le_of_mem_subs hnS))) hlt
    have hc1x : ∀ m' b, Tm.Xi m' b ∈ subs q → Lt b q → Lt b (xA .one pre .zero x₀) := fun m' b hn hlt =>
      hA hn rfl (subs_xi (self_mem_subs b)) (by simp only [Tm.size]; omega) hlt
    have hpm := (maxL_frt ht hm').2.1
    intro e'
    rw [hz₀] at e'
    subst e'
    have hps := (fr_spec hpm).1
    simp only [subs, List.mem_cons] at hps
    rcases hps with e' | h
    · exact (fr_spec hpm).2.ne e'
    · exact Lt.irrefl _ (hc1x _ _ h hz₀q)
  exact (vk_below ht hc hS hqs hqσ (fun p hm' => (maxL_frt ht hm').1) hne _ hin).2.1

/-- 床の下界（Ξ の頂点）：`B < q`、`B ∈ D(q)` なら `Ξ_m(B) ≤ base(Ξ_m(q))[0]`（前線の仮定は使わない） -/
theorem floorXi_holds : FloorXi := by
  intro m B q hy hq hBq hD _
  have hm := hy.xi.1
  have hBF := hy.xi.2.1
  have hB0 := hy.xi.2.2.1
  have hqF := hq.xi.2.1
  have hq0 := hq.xi.2.2.1
  have h := xcanon_le_floor0 hq
  have hbF : WNF (fund (base (.Xi m q)) .zero) := fund_wnf (wnf_base_xi hq) WNF.zero
  have hBq' : B ≠ q := fun e => by rw [e] at hBq; exact Lt.irrefl _ hBq
  have hD' := hD.of_ne hBq'
  by_cases h1 : q = .one
  · exfalso
    subst h1
    exact hB0 (lt_oneY hBF hBq)
  by_cases hs : isSucc q = true
  · have hc' : xcanon (.Xi m q) m q = .Xi m (pred q) := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_left hs]
    rw [hc'] at h
    have hpq : Lt (pred q) q := pred_lt hqF hs
    have hpF := wnf_pred hqF
    have hpne : pred q ≠ .zero := by
      intro e'
      apply h1
      rw [← succT_pred hqF hs, e']
      rfl
    have hy₁ : WNF (.Xi m (pred q)) := wnf_xi_mk hm hpF hpne
      (ne_gt_of_le (le_transY hpF hqF (WNF.succK hm) (Or.inr hpq)
        (le_of_ne_gtY hqF (WNF.succK hm) hq.xi.2.2.2.1)))
      (inC_pred_self hqF hs hq.xi.2.2.2.2)
    have hDp : DescT B (pred q) := by
      rwa [fund_eq, (dom_eq_one_iff hqF).mpr hs] at hD'
    exact le_transY hy hy₁ hbF (le_xi_of_descT hy ⟨pred q, hpF⟩ hy₁ hDp) h
  · -- 極限
    have ht := wnf_base_xi hq
    have hc : Chain (.Xi m q) (.Xi m q) := .refl _
    have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
        SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
    obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
    obtain ⟨pre, R, hsum, hR1, -, -, hs0, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
    obtain ⟨-, -, -, -, hfF, -⟩ := o0.form _ o0.mem
    have hc' : xcanon (.Xi m q) m q = (s0X (.Xi m q) m q).first := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_right hs]
    have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
    have hRm : R ∈ summands q := by
      rw [hsum]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hRN := (nfl_summands hqF).1 R hRm
    have hRF := hRN.1
    have hR0 : R ≠ .zero := by
      intro e'
      have := hRN.2
      rw [e'] at this
      cases this
    have hRs : ¬ isSucc R = true := fun h' => by
      rw [isSucc_principal hRN.2] at h'
      exact hR1 (beq_iff_eq.mp h')
    have hdR : dom R = .omega ∨ ∃ σ, dom R = .big σ := by
      cases hd : dom R with
      | zero => exact absurd ((dom_eq_zero_iff hRF).mp hd) hR0
      | one => exact absurd ((dom_eq_one_iff hRF).mp hd) hRs
      | omega => exact Or.inl rfl
      | big σ => exact Or.inr ⟨σ, rfl⟩
    rw [hs0, app_xi_first hdR] at hfF
    rw [hc', hs0, app_xi_first hdR] at h
    have hx0F := fund_wnf hRF WNF.zero
    have hV : xA .one pre .zero (fund R .zero) = oadd (ofSummands pre) (succT (fund R .zero)) := by
      unfold xA
      rw [zero_nsum _ hx0F, nsum_one_left hx0F]
    have hfq : fund q .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hqF hsum
    have hpreN : NFL pre := nfl_append_left hN
    have h1R : Lt .one R := one_lt_of_prin hRF hRN.2 hR1
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (succT (fund R .zero)) → Le u s := by
      intro s hs' u hu
      rw [summands_succT] at hu
      have hsF := (hpreN.1 s hs').1
      have hRs' : Le R s := le_of_ne_gtY hRF hsF (le_of_nfl_append (rest := []) hN s hs')
      rcases List.mem_append.mp hu with hu | hu
      · have huF := ((nfl_summands hx0F).1 u hu).1
        exact le_transY huF hRF hsF (le_transY huF hx0F hRF (summand_le hx0F hu) (fund_zero_le hRF)) hRs'
      · rw [List.mem_singleton] at hu
        subst hu
        exact le_transY WNF.one hRF hsF (Or.inr h1R) hRs'
    have hDV : DescT (fund q .zero) (xA .one pre .zero (fund R .zero)) := by
      rw [hV, hfq]
      refine desc_oadd_pre hpreN ?_ (succT_WNF hx0F) hge
      refine .step ?_
      have e : fund (succT (fund R .zero)) .zero = fund R .zero := by
        rw [fund_eq, (dom_eq_one_iff (succT_WNF hx0F)).mpr (isSucc_succT _)]
        exact pred_succT hx0F
      rw [e]
      exact .refl
    exact le_transY hy hfF hbF (le_xi_of_descT hy ⟨_, hfF.xi.2.1⟩ hfF (hD'.trans hDV)) h

end RTKA.Fund
