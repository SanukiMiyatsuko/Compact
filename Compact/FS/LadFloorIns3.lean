import Compact.FS.LadFloorIns2

/-! 始点が調整の塔の列（`FSeedCCase`）の床の、底の列が種の挿入の場合を `ins_floor_core` で閉じる。 -/

namespace RTKA.Fund

open Tm W

theorem fseedC_core_facts {π X ξ κ ζπ γ w : Tm} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hs : isSucc X = true) (hval : validR π (pred X) = true) (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π)
    (hC : FSeedCCase π X ξ κ ζπ γ pre rest w) :
    WNF κ ∧ IsTgt κ ∧ WNF (.Psi ξ π (pred X)) ∧ Lt (.Psi ξ π (pred X)) κ ∧
      (∀ e, WNF (.Om e) → Lt (.Psi ξ π (pred X)) (.Om e) → Lt (.Om e) κ → Le (.Psi ξ π (pred X)) e) ∧
      (∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) (.Psi ξ π (pred X))) ∧
      (Lt (mi κ) κ → Le (mi κ) (.Psi ξ π (pred X))) ∧ NFL (pre ++ [.K 1]) ∧
      ∀ n, WNF (xcT pre w n) ∧ (xcT pre w n = .zero ∨ isPrincipal (xcT pre w n) = true) ∧
        Lt (nsum (xcT pre w n) (.Psi ξ π (pred X))) (.K 1) ∧ LBI (xcT pre w n) (xcT pre w (n + 1)) := by
  obtain ⟨hπe, hsumγ, hpreK, hlt, hcan, hk, hG, hTw, hGP, hadj, he, hgtN, hκC⟩ := hC
  obtain ⟨hmiξ, hξπ, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hPF := hP
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hκt := hπW.psi.tgt
  have hγF := hπW.psi.aF
  have hN0 : NFL (pre ++ .K 1 :: rest) := hsumγ ▸ nfl_summands hγF
  have hN : NFL (pre ++ [.K 1]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [.K 1]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K 1 ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K 1) := hγF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hπK : Lt π (.K 1) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt 1)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hPK : Lt (.Psi ξ π (pred X)) (.K 1) := lt_transY hP hπF hKF hPπ hπK
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hX'F : WNF (oadd (ofSummands pre) (.K 1)) := wnf_oadd hpreF hKF
  have hX'le : Le (oadd (ofSummands pre) (.K 1)) γ := top_le hγF hsumγ
  have hX'Y : Lt (oadd (ofSummands pre) (.K 1)) (pred X) := lt_of_le_of_ltY hX'F hγF hYF hX'le hγY
  have hKπ' : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) π := fun n hK h => by
    rw [hπe]; exact seed_hK hπW n hK h
  have hκK : Le κ (.K 1) := le_of_not_ltY hKF hκF fun h => by
    rcases hKπ' 1 hKF h with e | h'
    · exact IsTgt.ne_K ht.psi.tgt 1 e.symm
    · exact Lt.asymmY hKF hπF h' hπK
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
  have hfrP0 : fr κ (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, hPκ]
  -- 塔
  have hdK : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  have hγC : inC γ γ (.K 1) = true := inC_mono_d hκF hKF hκK hγF hπW.psi.Ca
  have hT : Lt (oadd (ofSummands pre) (.K 1)) (succK 1) := by
    have h1 : ¬ leB (succK 1) (oadd (ofSummands pre) (.K 1)) = true := by
      intro h
      have h2 : kOld 1 pre (.K 1) = true := h
      have h3 : canonK (.K 1) (.psi0 κ) pre (.K 1) = !kOld 1 pre (.K 1) := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK (Nat.le_refl 1)) hX'F ?_
    rw [leB_iff] at h1
    simpa using h1
  have hB : BigInv (.K 1) (.K 1) (info (.K 1)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K 1) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hsX : summands (oadd (ofSummands pre) (.K 1)) = pre ++ [.K 1] := by
    rw [summands_oadd_pre hpreN hKF (fun s h' r hs e => ?_), summands_principal rfl]
    rw [summands_principal rfl] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hXC' := inC_prefix_K hγF hsumγ hγC
  have hGK : Lt (.Xi 1 w) (.K 1) := (lt_K_iffY hG (Nat.le_refl 1)).mpr (by simp only [lev]; exact Nat.le_refl _)
  have H : KCanon 1 (oadd (ofSummands pre) (.K 1)) pre [] (.K 1) (info (.K 1)).seq (.Xi 1 w) :=
    ⟨Nat.le_refl 1, hX'F, hXC', hsX, hB, hT, hG, hGK⟩
  have hγtF : ∀ k, WNF (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) (.K 1) := fun k => (H.tower k).2
  have hγX : ∀ k, ∃ b, kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k = .Xi 1 b := fun k => by
    cases k with
    | zero => exact ⟨w, rfl⟩
    | succ k => exact kTow_succ_xi _ _ _ _ k
  have hbig : ∀ k, (info (.K 1)).seq.big (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) =
      kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k := by
    intro k
    obtain ⟨b, hb⟩ := hγX k
    show oadd (base (.K 1)) _ = _
    rw [hb]
    exact oadd_base_xi (hb ▸ hγtF k)
  have hγs : ∀ k, kTow 1 pre (info (.K 1)).seq (.Xi 1 w) (k + 1) =
      .Xi 1 (oadd (ofSummands pre) (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k)) := by
    intro k
    obtain ⟨D, e, -, hD⟩ := H.form k
    rw [e, hbig k] at *
    rcases hD with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exfalso
      have h1 := le_oadd_right hpreF (hγtF k)
      rw [h0] at h1
      obtain ⟨b, hb⟩ := hγX k
      rw [hb] at h1
      rcases h1 with e1 | e1
      · cases e1
      · exact not_lt_zero _ e1
    · rfl
  have hγL := tow_lbi hpreK hpreN hG hTw rfl hγs hγtF hγK H.mono
  have hγp : ∀ k, isPrincipal (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) = true := fun k => by
    obtain ⟨b, hb⟩ := hγX k; rw [hb]; rfl
  -- 列の元 `x`
  have hb0 : (info (.K 1)).seq.big .zero = .zero := rfl
  have hxF : ∀ k, WNF (xcT pre w k) := fun k => by
    cases k with
    | zero => exact WNF.zero
    | succ k => exact hγtF _
  have hxK : ∀ k, Lt (xcT pre w k) (.K 1) := fun k => by
    cases k with
    | zero => exact zero_lt (by intro e; cases e)
    | succ k => exact hγK _
  have hxne : ∀ k, xcT pre w (k + 1) ≠ .zero := fun k => by
    show kTow 1 pre (info (.K 1)).seq (.Xi 1 w) (k + 1) ≠ .zero
    obtain ⟨b, hb⟩ := hγX (k + 1); rw [hb]; intro e; cases e
  have hxp : ∀ k, isPrincipal (xcT pre w (k + 1)) = true := fun k => hγp (k + 1)
  have hxm : ∀ k, Lt (xcT pre w k) (xcT pre w (k + 1)) := fun k => by
    cases k with
    | zero => exact zero_lt (hxne 0)
    | succ k => exact H.mono (k + 1)
  have hLx : ∀ k, LBI (xcT pre w k) (xcT pre w (k + 1)) := fun k => by
    cases k with
    | zero => exact lbi_zero _
    | succ k => exact hγL (k + 1)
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
  refine ⟨hκF, hκt, hPF, hPκ, hΩ, hK, hmi, hN, fun n => ⟨hxF n, ?_, nsum_lt_prin (hxF n) hPF rfl (hxK n) hPK, hLx n⟩⟩
  cases n with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr (hxp k)

/-- 葉：`FSeedCFloor` に、端 `T` の前線が全て種 `P` 未満という仮定を足したもの（底の列が種の挿入の場合は
    `ins_floor_core` で閉じた） -/
def FSeedCFloor3 : Prop :=
  ∀ π X ξ κ ζπ γ (pre rest : List Tm) w, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FSeedCCase π X ξ κ ζπ γ pre rest w →
    ∀ n, (∀ f, f ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) → (.Psi ξ π (pred X)) ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → WNF (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsAc pre w (.Psi ξ π (pred X)) n) c → Lt c (fsAc pre w (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      (∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))) →
      Le (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)

theorem fSeedCFloor_of3 (h : FSeedCFloor3) : FSeedCFloor := by
  intro π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk
  have hAF := hyF.psi.aF
  have hPF : WNF (.Psi ξ π (pred X)) := hAF.of_mem_subs (fr_spec hPm).1
  have hb := wnf_base_psi hk hζ
  obtain ⟨e0, hF0F, hseed⟩ := base_fund0 hk hζ
  by_cases hsm : ∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))
  · exact h π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk hsm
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
    have hfrF0 : ∀ g, g ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → Lt g (fund (base (.Psi ζ κ c)) .zero) := fun g hg =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hg).1) hpF hF0F
        (le_transY (hAF.of_mem_subs (fr_spec hg).1) hPF hpF (hfrA g hg) hPp) hpF0
    have key : ∀ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e → Le (fsAc pre w (.Psi ξ π (pred X)) n) e → Le (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero) := by
      intro s e he hAe
      rw [he] at hF0F hfrF0 ⊢
      exact psi0_le_of_form hyF hF0F hAe hfrF0
    rw [hm] at e0
    rcases mahlo_first_seed hb hζ Sp with ⟨z, hz⟩ | ⟨q, Sq, hpq, heq⟩
    · exact key z c (e0.trans hz) hAc
    · obtain ⟨hκF, hκt, -, hPκ, hΩ, hK, hmi, hN, hX⟩ := fseedC_core_facts ht hs hval hξ hμπ hC
      have hcF := hk.psi.aF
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

theorem fSeedCFloor2_of (h : FSeedCFloor) : FSeedCFloor2 := by
  intro π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk _
  exact h π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk

theorem ladderLB_of_leaves86 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hFC : FSeedCFloor3) (hFSF : FSeedFloor3)
    (hFSS : FSeedFloorS) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves85 hI hD hS hSA hSD (fSeedCFloor2_of (fSeedCFloor_of3 hFC)) hFSF hFSS hSI hFS hFL hFM

end RTKA.Fund
