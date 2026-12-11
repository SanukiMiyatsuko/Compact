import Compact.FS.LadFloorKsp2

/-! `Ξ` 型の段（目標 `Ξ_n(q)` の底 `R = Ψ^0_{Ξ_n(q)}(q+1)`、`q = Q ⊕ R'`、列は `R[ζ] = Ξ_n(Q ⊕ (R'[ζ] + 1))`）の梯子。

`lbi_xi_coll` は引数の梯子 `LBI B B'` を床の下界 `FloorXi`（`B ∈ D(q₀)`）にだけ使う。ここでは `B = u + 1` で
`u ∈ D(q₀)` しか言えないので、床の下界を後者の形にする。

* `le_xi_succ_of_descT`：`u ∈ D(V)`、`u < V` なら `Ξ_m(u + 1) ≤ Ξ_m(V)`（`V` が後者でなければ `u + 1` は `V` の閉包に入る）。
* `floorXiA`：`u ∈ D(q)`、`u + 1 < q` なら `Ξ_m(u + 1) ≤ base(Ξ_m(q))[0]`（最初の近似 `xcanon` と前項）。
* `lbi_xi_collF`：床の下界を区間の元について仮定した `lbi_xi_coll`。
* `lbi_xi_level`：`LBI Ξ_n(Q ⊕ (x + 1)) Ξ_n(Q ⊕ (x' + 1))`（`(x, x']` の元が `x` を降下列に持つなら）。 -/

namespace RTKA.Fund

open Tm W

/-- `u ∈ D(V)`、`u < V` なら `Ξ_m(u + 1) ≤ Ξ_m(V)` -/
theorem le_xi_succ_of_descT {m : Nat} {u : Tm} (hy : WNF (.Xi m (succT u))) (huF : WNF u) (V : NF) :
    WNF (.Xi m V.1) → DescT u V.1 → Lt u V.1 → Le (.Xi m (succT u)) (.Xi m V.1) := by
  have hm := hy.xi.1
  refine WellFounded.induction (C := fun V : NF => WNF (.Xi m V.1) → DescT u V.1 → Lt u V.1 →
    Le (.Xi m (succT u)) (.Xi m V.1)) wellFounded_isNF V ?_
  intro V ih hq hD huV
  by_cases hAV : succT u = V.1
  · rw [hAV]
    exact Or.inl rfl
  have hVF := V.2
  by_cases hs : isSucc V.1 = true
  · have hpF := wnf_pred hVF
    have hne : u ≠ V.1 := fun e => by rw [e] at huV; exact Lt.irrefl _ huV
    have hD' : DescT u (pred V.1) := by
      have := hD.of_ne hne
      rwa [fund_eq, (dom_eq_one_iff hVF).mpr hs] at this
    have hup : Lt u (pred V.1) := by
      rcases DescT.le huF hpF hD' with e | h
      · exfalso
        apply hAV
        rw [e, succT_pred hVF hs]
      · exact h
    have hp0 : pred V.1 ≠ .zero := fun e => by rw [e] at hup; exact not_lt_zero _ hup
    obtain ⟨-, -, -, hle, hVC⟩ := hq.xi
    have hpV := pred_lt hVF hs
    have hq' : WNF (.Xi m (pred V.1)) := by
      refine wnf_xi_mk hm hpF hp0 ?_ (inC_pred_self hVF hs hVC)
      exact ne_gt_of_le (le_transY hpF hVF (WNF.succK hm) (Or.inr hpV) (le_of_ne_gtY hVF (WNF.succK hm) hle))
    have h1 := ih ⟨pred V.1, hpF⟩ hpV hq' hD' hup
    have h2 : Lt (.Xi m (pred V.1)) (.Xi m V.1) := by
      have hne' : pred V.1 ≠ V.1 := fun e => by rw [e] at hpV; exact Lt.irrefl _ hpV
      have e1 : fr (.K m) (succT (pred V.1)) = fr (.K m) (pred V.1) := fr_succT _ _
      rw [succT_pred hVF hs] at e1
      refine (ff_xiY hq' hq hne').mpr (Or.inl ⟨hpV, fun w hw => FWOrder.k2x hq w ?_⟩)
      rw [e1]
      exact hw
    exact le_transY hy hq' hq h1 (Or.inr h2)
  · have hsV : Lt (succT u) V.1 := by
      rcases succT_le_of_lt huF hVF huV with e | h
      · exact absurd e hAV
      · exact h
    have hV0 : Lt .zero V.1 := lt_of_le_of_ltY WNF.zero huF hVF (zero_le u) huV
    have huC : inC u V.1 (.Xi m V.1) = true :=
      inC_of_descT hVF hq hV0 hD hVF (fun w σ hw _ _ hdw => bigOK_of_ns (seqI_dom_big hw hdw).1.hσF hVF hs)
        (inC_arg_xi hq)
    have hAC : inC (succT u) V.1 (.Xi m V.1) = true := inC_succT huC
    have hyC : inC (.Xi m (succT u)) V.1 (.Xi m V.1) = true := by
      rw [inC_xi]
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
      exact Or.inr ⟨hAC, hsV⟩
    exact Or.inr (coll_xi0 hq _ hy hyC ((lt_K_iffY hy hm).mpr (by simp only [lev]; exact Nat.le_refl _)))

/-- 床の下界（後者の形）：`u ∈ D(q)`、`u + 1 < q` なら `Ξ_m(u + 1) ≤ base(Ξ_m(q))[0]` -/
theorem floorXiA {m : Nat} {u q : Tm} (hy : WNF (.Xi m (succT u))) (hq : WNF (.Xi m q)) (huF : WNF u)
    (hBq : Lt (succT u) q) (hD : DescT u q) : Le (.Xi m (succT u)) (fund (base (.Xi m q)) .zero) := by
  have hm := hy.xi.1
  have hqF := hq.xi.2.1
  have hq0 := hq.xi.2.2.1
  have h := xcanon_le_floor0 hq
  have hbF : WNF (fund (base (.Xi m q)) .zero) := fund_wnf (wnf_base_xi hq) WNF.zero
  have huq : Lt u q := lt_transY huF (succT_WNF huF) hqF (lt_succT u) hBq
  have hne : u ≠ q := fun e => by rw [e] at huq; exact Lt.irrefl _ huq
  have hD' := hD.of_ne hne
  by_cases h1 : q = .one
  · exfalso
    subst h1
    exact succT_ne_zero u (lt_oneY (succT_WNF huF) hBq)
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
    have hDp : DescT u (pred q) := by
      rwa [fund_eq, (dom_eq_one_iff hqF).mpr hs] at hD'
    have hup : Lt u (pred q) := by
      rcases DescT.le huF hpF hDp with e | h'
      · exfalso
        rw [e, succT_pred hqF hs] at hBq
        exact Lt.irrefl _ hBq
      · exact h'
    exact le_transY hy hy₁ hbF (le_xi_succ_of_descT hy huF ⟨pred q, hpF⟩ hy₁ hDp hup) h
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
    have hpreF := wnf_ofSummands hpreN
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
    have hq0F' := fund_wnf hqF WNF.zero
    have hVF : WNF (xA .one pre .zero (fund R .zero)) := hfF.xi.2.1
    have hlt : Lt (fund q .zero) (xA .one pre .zero (fund R .zero)) := by
      rw [hV, hfq]
      exact oadd_lt_oadd hpreF hx0F (succT_WNF hx0F) (lt_succT _)
    have huV : Lt u (xA .one pre .zero (fund R .zero)) :=
      lt_of_le_of_ltY huF hq0F' hVF (DescT.le huF hq0F' hD') hlt
    exact le_transY hy hfF hbF (le_xi_succ_of_descT hy huF ⟨_, hVF⟩ hfF (hD'.trans hDV) huV) h

/-- 床の下界を区間の元について仮定した `lbi_xi_coll` -/
theorem lbi_xi_collF {m : Nat} {B B' : Tm} (hy : WNF (.Xi m B)) (hy' : WNF (.Xi m B'))
    (hfr' : ∀ f, f ∈ fr (.K m) B' → Le f (.Xi m B)) (hR : RegLB (.Xi m B) (.Xi m B'))
    (hF : ∀ q, WNF (.Xi m q) → Lt B q → Le q B' → (∀ f, f ∈ fr (.K m) q → Lt f (.Xi m B)) →
      Le (.Xi m B) (fund (base (.Xi m q)) .zero)) :
    LBI (.Xi m B) (.Xi m B') := by
  have hm := hy.xi.1
  have hB'F := hy'.xi.2.1
  have hKF := WNF.K' hm
  have hy'K : Lt (.Xi m B') (.K m) := (lt_K_iffY hy' hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hy' hKF h2 hy'K
  rcases min_shape_xi hy hw hwp h1 hwK hmin with ⟨n, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl, -⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨n, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨n, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2)
  · have hρF := hw.psi.piF
    have hyρ : Lt (.Xi m B) ρ := lt_transY hy hw hρF h1 (lt_psi_targetY hw)
    have hρK : Lt ρ (.K m) := by
      have a2 := (lt_K_iffY hw hm).mp hwK
      simp only [lev] at a2
      exact (lt_K_iffY hρF hm).mpr a2
    obtain ⟨q₀, hch⟩ := chain_of_min_xi hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρK (MinOver.tgt hw hmin)
    obtain ⟨hBq, hfrq, hb⟩ := chain_ineq_xi hch
    obtain ⟨hqF, hle⟩ := hb a hw
    obtain ⟨hq0F, r, hr, hqr⟩ := chain_arg_xi hch hρF
    have hra : Lt r a := arg_lt_of_psi hw hr
    have hq0a : Lt q₀ a := lt_of_le_of_ltY hq0F (wnf_of_argR hρF hr) hw.psi.aF hqr hra
    have hq0B' : Le q₀ B' := by
      refine le_of_not_ltY hB'F hq0F fun hlt => ?_
      have hy'ρ := chain_push_xi hy hy' hfr' hch hρF hyρ hρK hlt
      have hB'a : Lt B' a := lt_transY hB'F hq0F hw.psi.aF hlt hq0a
      have hC : inC (.Xi m B') a (.Psi .zero ρ a) = true := by
        rw [inC_xi]
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
        refine Or.inr ⟨inC_of_fr_lt hB'F hKF hw hB'F hw.psi.aF hy'.xi.2.2.2.2 (Or.inr hwK) (Or.inr hB'a)
          (fun f hf => lt_of_le_of_ltY (hB'F.of_mem_subs (fr_spec hf).1) hy hw (hfr' f hf) h1), hB'a⟩
      exact not_lt_of_leY hw hy' h2 (coll_psiY hw _ hy' hC hy'ρ)
    have hBq' : Lt B q₀ := by
      rcases hBq with e | h
      · exfalso
        subst e
        obtain ⟨-, hρt⟩ := chain_le_top_xi hch hρF
        exact not_lt_of_leY hρF hy hρt hyρ
      · exact h
    exact le_transY hy (fund_wnf (wnf_base_xi hqF) WNF.zero) (fund_wnf hw WNF.zero)
      (hF q₀ hqF hBq' hq0B' hfrq) hle

/-- `Ξ` 型の段の梯子：`(x, x']` の元が `x` を降下列に持てば `LBI Ξ_n(Q ⊕ (x + 1)) Ξ_n(Q ⊕ (x' + 1))`
    （`x'` は主要項で `Q` の後ろに置ける） -/
theorem lbi_xi_level {n : Nat} {Q : List Tm} {x x' : Tm}
    (hy : WNF (.Xi n (oadd (ofSummands Q) (succT x)))) (hy' : WNF (.Xi n (oadd (ofSummands Q) (succT x'))))
    (hN : NFL (Q ++ [x'])) (hxF : WNF x) (hxx' : Lt x x')
    (hD : ∀ v, WNF v → Lt x v → Le v x' → DescT x v)
    (hfr' : ∀ f, f ∈ fr (.K n) (oadd (ofSummands Q) (succT x')) → Le f (.Xi n (oadd (ofSummands Q) (succT x))))
    (hR : RegLB (.Xi n (oadd (ofSummands Q) (succT x))) (.Xi n (oadd (ofSummands Q) (succT x')))) :
    LBI (.Xi n (oadd (ofSummands Q) (succT x))) (.Xi n (oadd (ofSummands Q) (succT x'))) := by
  have hQN := nfl_append_left hN
  have hQF := wnf_ofSummands hQN
  have hx'N := hN.1 x' (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hx'F := hx'N.1
  have hx'p := hx'N.2
  have hge' : ∀ s, s ∈ Q → Le x' s := fun s hs => nfl_split_ge hN s hs x' (List.mem_singleton.mpr rfl)
  have h1Q : ∀ s, s ∈ Q → Le .one s := fun s hs => by
    by_cases e : s = .one
    · exact Or.inl e.symm
    · exact Or.inr (one_lt_of_prin (hQN.1 s hs).1 (hQN.1 s hs).2 e)
  have hgx : ∀ s, s ∈ Q → ∀ u, u ∈ summands x → Le u s := fun s hs u hu =>
    le_transY ((nfl_summands hxF).1 u hu).1 hx'F (hQN.1 s hs).1
      (Or.inr (lt_of_le_of_ltY ((nfl_summands hxF).1 u hu).1 hxF hx'F (summand_le hxF hu) hxx')) (hge' s hs)
  have hgx' : ∀ s, s ∈ Q → ∀ u, u ∈ summands x' → Le u s := fun s hs u hu => by
    rw [summands_principal hx'p, List.mem_singleton] at hu
    rw [hu]
    exact hge' s hs
  have eB : oadd (ofSummands Q) (succT x) = succT (oadd (ofSummands Q) x) := oadd_succT hQN hxF hgx h1Q
  have eB' : oadd (ofSummands Q) (succT x') = succT (oadd (ofSummands Q) x') := oadd_succT hQN hx'F hgx' h1Q
  have huF := wnf_oadd hQF hxF
  have hu'F := wnf_oadd hQF hx'F
  have hDu' : DescT (oadd (ofSummands Q) x) (oadd (ofSummands Q) x') :=
    desc_oadd_pre hQN (hD x' hx'F hxx' (Or.inl rfl)) hx'F hgx'
  refine lbi_xi_collF hy hy' hfr' hR fun q hq hBq hqB' _ => ?_
  rw [eB] at hy hBq ⊢
  rw [eB'] at hqB'
  have hqF := hq.xi.2.1
  refine floorXiA hy hq huF hBq ?_
  -- `q ∈ (u + 1, u' + 1]` は `u` を降下列に持つ
  rcases hqB' with e | hlt
  · rw [e]
    refine .step ?_
    rw [fund_eq, (dom_eq_one_iff (succT_WNF hu'F)).mpr (isSucc_succT _), pred_succT hu'F]
    exact hDu'
  · have hqu' : Le q (oadd (ofSummands Q) x') := le_of_lt_succT hqF hu'F hlt
    have huq : Lt (oadd (ofSummands Q) x) q := lt_transY huF (succT_WNF huF) hqF (lt_succT _) hBq
    obtain ⟨v, hvF, hxv, hvx', hqe, hgev⟩ := between_pre_le hN hxF hxx' hqF (Or.inr huq) hqu'
    have hxv' : Lt x v := by
      rcases hxv with e | h
      · exfalso
        rw [← e] at hqe
        rw [hqe] at huq
        exact Lt.irrefl _ huq
      · exact h
    rw [hqe]
    exact desc_oadd_pre hQN (hD v hvF hxv' hvx') hvF hgev

end RTKA.Fund
