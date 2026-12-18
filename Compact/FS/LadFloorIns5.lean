import Compact.FS.LadFloorIns4

/-! 大きい目標の塔の列（`FSeedSCase`）の床の葉 `FSeedFloorS` を閉じる。 -/

namespace RTKA.Fund

open Tm W

theorem fseedS_core_facts {π X ξ κ ζπ γ σ : Tm} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hs : isSucc X = true) (hval : validR π (pred X) = true) (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π)
    (hC : FSeedSCase π X ξ κ ζπ γ σ pre rest) :
    WNF κ ∧ IsTgt κ ∧ WNF (.Psi ξ π (pred X)) ∧ Lt (.Psi ξ π (pred X)) κ ∧
      (∀ e, WNF (.Om e) → Lt (.Psi ξ π (pred X)) (.Om e) → Lt (.Om e) κ → Le (.Psi ξ π (pred X)) e) ∧
      (∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) (.Psi ξ π (pred X))) ∧
      (Lt (mi κ) κ → Le (mi κ) (.Psi ξ π (pred X))) ∧ NFL (pre ++ [σ]) ∧
      (∀ n, WNF (xT .zero σ pre (info σ).seq .zero .zero n) ∧
        (xT .zero σ pre (info σ).seq .zero .zero n = .zero ∨
          isPrincipal (xT .zero σ pre (info σ).seq .zero .zero n) = true) ∧
        Lt (nsum (xT .zero σ pre (info σ).seq .zero .zero n) (.Psi ξ π (pred X))) σ ∧
        LBI (xT .zero σ pre (info σ).seq .zero .zero n) (xT .zero σ pre (info σ).seq .zero .zero (n + 1))) ∧
      ∀ n c, WNF c → Lt c (fsS σ pre (.Psi ξ π (pred X)) (n + 1)) → Lt c γ ∧ Lt c (pred X) := by
  obtain ⟨hπe, hsumγ, hpreK, hσt, hκσ, hrest, he, hS0, hPb, hκC, hγCY⟩ := hC
  obtain ⟨hmiξ, hξπ, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hPF := hP
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hκt := hπW.psi.tgt
  have hγF := hπW.psi.aF
  have hN0 : NFL (pre ++ σ :: rest) := hsumγ ▸ nfl_summands hγF
  have hN : NFL (pre ++ [σ]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [σ]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hσm : σ ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hσF : WNF σ := hγF.of_mem_subs (mem_subs_of_mem_summands hσm)
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hπσ : Lt π σ := lt_transY hπF hκF hσF hπκ hκσ
  have hPσ : Lt (.Psi ξ π (pred X)) σ := lt_transY hP hκF hσF hPκ hκσ
  have hσκ : σ ≠ κ := fun e => by rw [e] at hκσ; exact Lt.irrefl _ hκσ
  have hlt : ltB σ π = false := by
    cases e : ltB σ π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hπF hσF hπσ)
  -- `γ < X - 1`
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hX'F : WNF (oadd (ofSummands pre) σ) := wnf_oadd hpreF hσF
  have hX'le : Le (oadd (ofSummands pre) σ) γ := top_le hγF hsumγ
  have hKπ' : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) π := fun n hK h => by
    rw [hπe]; exact seed_hK hπW n hK h
  have hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) (.Psi ξ π (pred X)) := by
    intro n hK h
    rcases hKπ' n hK h with e | h'
    · exact absurd e.symm (IsTgt.ne_K ht.psi.tgt n)
    · exact seed_hK hP n hK h'
  have hΩ : ∀ e, WNF (.Om e) → Lt (.Psi ξ π (pred X)) (.Om e) → Lt (.Om e) κ →
      Le (.Psi ξ π (pred X)) e := by
    intro e hO h1 h2
    rcases triY hO hπF with h | h | h
    · exact seed_hΩ hP e hO h1 h
    · rw [hπe] at h; cases h
    · have h3 : Le (.Psi ζπ κ γ) e := seed_hΩ hπW e hO (by rw [← hπe]; exact h) h2
      rw [← hπe] at h3
      rcases h3 with e3 | h3
      · rw [← e3]; exact Or.inr hPπ
      · exact Or.inr (lt_transY hP hπF hO.om.1 hPπ h3)
  -- 仮想的な `Ψ^0_σ(γ)` の塔
  have hr := info_tgt_reg hσt
  have hdσ : (info σ).seq.dom = .big σ := by rw [hr]; rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hσF hdσ
  have hRG : BigGap σ σ (info σ).seq := by
    have h := seqI_all σ hσF
    unfold SeqI at h
    rw [hdσ] at h
    exact h.2.1 hσt.principal
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  have hRC' : inC σ γ κ = true := inC_of_mem_summands hγF hπW.psi.Ca hσm
  have htσ : WNF (.Psi .zero σ γ) :=
    wnf_psi0 hσF hσt hγF (inC_mono_d hκF hσF (Or.inr hκσ) hγF hπW.psi.Ca)
      (fun q hq => (arg_of_inC hq hRC' (Lt.asymmY hκF hσF hκσ)).2)
  have H : DiagHyp .zero σ γ .zero .zero pre rest σ (info σ).seq :=
    { ht := htσ, hsum := hsumγ, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := hσ0, hQσ := hσ0,
      hI := IdxHyp.zero htσ, hξ := zero_le _ }
  obtain ⟨hx0, hT, hxs, hbγ⟩ := tower_self_shape H hσt
  have hγtF : ∀ k, WNF (gamT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ pre (info σ).seq .zero .zero k) σ := fun k => (H.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
  have hxR : ∀ k, Lt (xT .zero σ pre (info σ).seq .zero .zero k) σ := fun k => (H.tower k).2.2.hxR
  have hbF : WNF (base σ) := by rw [← hx0]; exact hxF 0
  have hxp : ∀ k, isPrincipal (xT .zero σ pre (info σ).seq .zero .zero k) = true := by
    intro k
    cases k with
    | zero =>
      obtain ⟨B, hbe, -, -⟩ := base_psi_form hσF hσt
      rw [hx0, hbe]; rfl
    | succ k => rw [hxs k, hT k]; rfl
  have hLx : ∀ k, LBI (xT .zero σ pre (info σ).seq .zero .zero k)
      (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact lbi_base hσF hσt (hγtF (0 + 1)) (hγσ (0 + 1))
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact tower_self_lbi H hσt hrest k
  have hmi : Lt (mi κ) κ → Le (mi κ) (.Psi ξ π (pred X)) := by
    intro hmκ
    have hmF : WNF (mi κ) := WFY.WNF.mi hκF
    have hκCπ : inC κ γ (.Psi ζπ κ γ) = true := inC_tgt_of_k2t hπW fun v hv => FWOrder.k2t hπW v hv
    have h1 : inC (mi κ) γ (.Psi ζπ κ γ) = true :=
      inC_mi_of hκt (not_lt_of_leY hπW hκF (Or.inr (lt_psi_targetY hπW))) hκCπ
    have h2 : Lt (mi κ) π := by rw [hπe]; exact coll_psiY hπW _ hmF h1 hmκ
    have h3 : inC (mi κ) (pred X) (.Psi ξ π (pred X)) = true :=
      inC_mi_of hκt (not_lt_of_leY hP hκF (Or.inr hPκ)) hκC
    exact Or.inr (coll_psiY hP _ hmF h3 h2)
  refine ⟨hκF, hκt, hPF, hPκ, hΩ, hK, hmi, hN,
    fun n => ⟨hxF n, Or.inr (hxp n), nsum_lt_prin (hxF n) hPF hσt.principal (hxR n) hPσ, hLx n⟩, ?_⟩
  intro n c hcF hc
  have hA'F := wnf_nsum (hxF (n + 1)) hPF
  have hA'X : Lt (fsS σ pre (.Psi ξ π (pred X)) (n + 1)) (oadd (ofSummands pre) σ) :=
    oadd_lt_oadd hpreF hA'F hσF (nsum_lt_prin (hxF (n + 1)) hPF hσt.principal (hxR (n + 1)) hPσ)
  have hcX' := lt_transY hcF (wnf_oadd hpreF hA'F) hX'F hc hA'X
  have hcγ := lt_of_lt_of_leY hcF hX'F hγF hcX' hX'le
  exact ⟨hcγ, lt_transY hcF hγF hYF hcγ hγY⟩

theorem fSeedFloorS_holds : FSeedFloorS := by
  intro π X ξ κ ζπ γ σ pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk
  obtain ⟨hκF, hκt, hPF, hPκ, hΩ, hK, hmi, hN, hX, hcB⟩ := fseedS_core_facts ht hs hval hξ hμπ hC
  have hAF := hyF.psi.aF
  have hb := wnf_base_psi hk hζ
  obtain ⟨e0, hF0F, hseed⟩ := base_fund0 hk hζ
  by_cases hsm : ∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))
  · exfalso
    obtain ⟨hcγ, hcY⟩ := hcB n c hk.psi.aF hcA'
    obtain ⟨hπe, -, -, -, -, -, -, -, -, hκC, -⟩ := hC
    subst hπe
    have hTP := small_front_lt hPF (wnf_pred ht.psi.aF) hκC hk hcY hcγ hfrc hsm
    have hPy := FWOrder.k2 hyF _ hPm
    exact Lt.irrefl _ (lt_transY hPF hyF hPF hPy (lt_transY hyF hk hPF hyk hTP))
  have hex : ∃ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) ∧ Le (.Psi ξ π (pred X)) f := Classical.byContradiction fun hn =>
    hsm fun f hf => Classical.byContradiction fun hlt =>
      hn ⟨f, hf, le_of_not_ltY (hk.of_mem_subs (fr_spec hf).1) hPF hlt⟩
  obtain ⟨f, hf, hPf⟩ := hex
  cases hm : maxL (frB (.Psi ζ κ c) (.Psi ζ κ c)) with
  | none =>
    have e := maxL_none hm
    rw [frB_eq_fr] at e
    rw [e] at hf
    cases hf
  | some p =>
    obtain ⟨Sp, -, hle⟩ := maxL_frt hb hm
    have hpF : WNF p := Sp.hF
    have hPp : Le (.Psi ξ π (pred X)) p := le_transY hPF (hk.of_mem_subs (fr_spec hf).1) hpF hPf (hle f hf)
    have hpF0 : Lt p (fund (base (.Psi ζ κ c)) .zero) := hseed p hm
    have hfrF0 : ∀ g, g ∈ fr κ (fsS σ pre (.Psi ξ π (pred X)) n) → Lt g (fund (base (.Psi ζ κ c)) .zero) := fun g hg =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hg).1) hpF hF0F
        (le_transY (hAF.of_mem_subs (fr_spec hg).1) hPF hpF (hfrA g hg) hPp) hpF0
    have key : ∀ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e → Le (fsS σ pre (.Psi ξ π (pred X)) n) e → Le (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero) := by
      intro s e he hAe
      rw [he] at hF0F hfrF0 ⊢
      exact psi0_le_of_form hyF hF0F hAe hfrF0
    rw [hm] at e0
    rcases mahlo_first_seed hb hζ Sp with ⟨z, hz⟩ | ⟨q, Sq, hpq, heq⟩
    · exact key z c (e0.trans hz) hAc
    · have hcF := hk.psi.aF
      have hqp : isPrincipal q = true := by
        rcases Sq.hn with ⟨m', a, e⟩ | ⟨s', q', a, e⟩ <;> rw [e] <;> rfl
      have hqT : Lt q (.Psi ζ κ c) := lt_transY Sq.hF hb hk Sq.hlt (lt_psi_targetY hb)
      have ht0 : WNF (.Psi .zero κ c) := WNF.mk_psi {
        tgt := hk.psi.tgt, xiF := WNF.zero, piF := hκF, aF := hcF, le := ne_gt_of_le (zero_le c),
        Ca := hk.psi.Ca, Cxi := inC_zero _ _, Cpi := hk.psi.Cpi,
        mlt := zero_lt (fun e => by
          have := hk.psi.mlt
          rw [e] at this
          exact not_lt_zero _ this),
        mC := inC_zero _ _ }
      obtain ⟨s, e, hfst, hAe⟩ := ins_floor_core hκF hκt hPF (Or.inr ⟨ξ, π, pred X, rfl⟩) hPκ hΩ hK hmi hN
        (hX n).1 (hX n).2.1 (hX (n + 1)).1 (hX n).2.2.1 (hX (n + 1)).2.2.1 (hX n).2.2.2 hyF hk ht0 hfrc
        hAc hcA' Sq.hF hqp (le_transY hPF hpF Sq.hF hPp hpq) hqT
      exact key s e (by rw [e0, heq]; exact hfst) hAe

theorem ladderLB_of_leaves88 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves87 hI hD hS hSA hSD fSeedFloorS_holds hSI hFS hFL hFM

end RTKA.Fund
