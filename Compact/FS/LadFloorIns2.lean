import Compact.FS.LadFloorIns

/-! 床の葉 `FSeedFloor2` の第二の場合（底の列が種の挿入）を `ins_floor_core` で閉じる。
残りは端の前線が全て種未満の場合（`FSeedFloor3`）。 -/

namespace RTKA.Fund

open Tm W

/-- 端 `T = Ψ^ζ_κ(c)` の底の列（種 `p`）の 0 番目：添字の生成か、`p` 以上の種 `q` の挿入で `q` は種 -/
theorem mahlo_first_seed {ζ κ c p : Tm} (hb : WNF (.Psi .zero (.Psi ζ κ c) (sc c))) (hζ : ζ ≠ .zero)
    (Sp : SeedP (.Psi ζ κ c) (sc c) p) :
    (∃ z, (mahloSeq κ (info κ).fam (.Psi ζ κ c) c (info c).sums ζ (info ζ).sums (some p)).first = .Psi z κ c) ∨
      ∃ q, SeedP (.Psi ζ κ c) (sc c) q ∧ Le p q ∧
        mahloSeq κ (info κ).fam (.Psi ζ κ c) c (info c).sums ζ (info ζ).sums (some p) =
          insertAtM κ (info κ).fam (.Psi ζ κ c) q c (info c).sums := by
  have C := mctx_chain (X := sc c) hb (.refl _)
  have hζF := C.hμF
  have hPs : ∀ p', some p = some p' → SeedP (.Psi ζ κ c) (sc c) p' := fun p' e => by
    cases e; exact Sp
  rw [mahloSeq]
  by_cases h1 : ζ = one
  · rw [ite_eq_left h1]
    exact Or.inr ⟨_, (maxO_seed (C.seed0 hζ) hPs).1, le_maxO_some, rfl⟩
  rw [ite_eq_right h1]
  by_cases hs : isSucc ζ = true
  · rw [ite_eq_left hs]
    have hpμ : Lt (pred ζ) ζ := pred_lt hζF hs
    have hpF := wnf_pred hζF
    have hy₁ : WNF (.Psi (pred ζ) κ c) := C.nfI hpF hpμ h1 (inC_pred_of hζF C.hμ1) (inC_pred_of hζF C.hμ2)
    have Sx : SeedP (.Psi ζ κ c) (sc c) (.Psi (pred ζ) κ c) := C.seedI hy₁ hpμ
      (fun g d h => inC_pred_of hζF (C.hT g d h).2.2.2.2.2.2.2)
      (fun g d h => inC_pred_of hζF (C.comp g d h).2.2.2.2)
    have Sq := (maxO_seed Sx hPs).1
    cases hsp : splitPosD (.Psi ζ κ c) (info ζ).sums.dropLast with
    | none => exact Or.inr ⟨_, Sq, le_maxO_some, rfl⟩
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      simp only []
      cases hm : mkApp (.Psi ζ κ c) (.idx κ c) pre R r (maxO (some p) (Psi (pred ζ) κ c)) zero with
      | none => exact Or.inr ⟨_, Sq, le_maxO_some, rfl⟩
      | some s => exact Or.inl (idx_first_of_some hm)
  rw [ite_eq_right hs]
  simp only []
  rw [mkApp_idx_zero]
  simp only [Option.getD_some]
  by_cases hl : ltB p (SeqD.app (.Psi ζ κ c) (.idx κ c) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) zero zero).first = true
  · rw [ite_eq_left hl]
    exact Or.inl (app_first_ap _ _ _ _ _ _ _)
  rw [ite_eq_right hl]
  by_cases he : (SeqD.app (.Psi ζ κ c) (.idx κ c) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) zero zero).first = p
  · rw [ite_eq_left he, mkApp_idx_zero]
    exact Or.inl (app_first_ap _ _ _ _ _ _ _)
  rw [ite_eq_right he]
  cases hsp : splitGtD p (info ζ).sums with
  | none => exact Or.inr ⟨p, Sp, Or.inl rfl, rfl⟩
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    simp only []
    cases hm : mkApp (.Psi ζ κ c) (.idx κ c) pre R r p zero with
    | none => exact Or.inr ⟨p, Sp, Or.inl rfl, rfl⟩
    | some s => exact Or.inl (idx_first_of_some hm)

/-- `FSeedCase` から `ins_floor_core` の前提（目標・種・塔の性質）を取り出す -/
theorem fseed_core_facts {π X ξ κ ζπ γ : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hs : isSucc X = true) (hval : validR π (pred X) = true) (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π)
    (hC : FSeedCase π X ξ κ ζπ γ m pre rest) :
    WNF κ ∧ IsTgt κ ∧ WNF (.Psi ξ π (pred X)) ∧ Lt (.Psi ξ π (pred X)) κ ∧
      (∀ e, WNF (.Om e) → Lt (.Psi ξ π (pred X)) (.Om e) → Lt (.Om e) κ → Le (.Psi ξ π (pred X)) e) ∧
      (∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) (.Psi ξ π (pred X))) ∧
      (Lt (mi κ) κ → Le (mi κ) (.Psi ξ π (pred X))) ∧ NFL (pre ++ [.K m]) ∧
      ∀ n, WNF ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) ∧
        ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n) = .zero ∨
          isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) = true) ∧
        Lt (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi ξ π (pred X))) (.K m) ∧
        LBI ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n))
          ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) := by
  obtain ⟨hπe, hsumγ, hpreK, hlt, hcan, -, -, -, hκC⟩ := hC
  obtain ⟨-, -, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hPF := hP
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hκt := hπW.psi.tgt
  have hγF := hπW.psi.aF
  have hN0 : NFL (pre ++ .K m :: rest) := hsumγ ▸ nfl_summands hγF
  have hN : NFL (pre ++ [.K m]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [.K m]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K m) := hγF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF hPπ hπK
  have hX'F : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hKπ' : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) π := fun n hK h => by
    rw [hπe]; exact seed_hK hπW n hK h
  have hκK : Le κ (.K m) := le_of_not_ltY hKF hκF fun h => by
    rcases hKπ' m hKF h with e | h'
    · exact IsTgt.ne_K ht.psi.tgt m e.symm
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
  -- `mi κ < κ` なら `mi κ < P`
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
  -- 塔
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hγC : inC γ γ (.K m) = true := inC_mono_d hκF hKF hκK hγF hπW.psi.Ca
  have hT : Lt (oadd (ofSummands pre) (.K m)) (succK m) := by
    have h1 : ¬ leB (succK m) (oadd (ofSummands pre) (.K m)) = true := by
      intro h
      have h2 : kOld m pre (.K m) = true := h
      have h3 : canonK (.K m) (.psi0 κ) pre (.K m) = !kOld m pre (.K m) := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hm) hX'F ?_
    rw [leB_iff] at h1
    simpa using h1
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hsX : summands (oadd (ofSummands pre) (.K m)) = pre ++ [.K m] := by
    rw [summands_oadd_pre hpreN hKF (fun s h' r hs e => ?_), summands_principal rfl]
    rw [summands_principal rfl] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hXC' := inC_prefix_K hγF hsumγ hγC
  have H : KCanon m (oadd (ofSummands pre) (.K m)) pre [] (.K m) (info (.K m)).seq .zero :=
    ⟨hm, hX'F, hXC', hsX, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  have hLx := ktow_lbi hX'F hsX hXC' hT
  refine ⟨hκF, hκt, hPF, hPκ, hΩ, hK, hmi, hN, fun n => ⟨H.x_F n, ?_, ?_, hLx n⟩⟩
  · cases n with
    | zero =>
      have hx0 : (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero 0) = base (.K m) := by
        show oadd (base (.K m)) .zero = base (.K m)
        exact oadd_zero _
      rw [hx0]
      by_cases hm1 : m ≤ 1
      · left; simp [base, hm1]
      · right; simp [base, hm1, isPrincipal]
    | succ k =>
      right
      obtain ⟨D, e, hy, -⟩ := H.form k
      show isPrincipal (oadd (base (.K m)) (kTow m pre (info (.K m)).seq .zero (k + 1))) = true
      rw [e, oadd_base_xi hy]
      rfl
  · exact nsum_lt_prin (H.x_F n) hPF rfl (H.hxR (H.tower n).1 (H.tower n).2) hPK

/-- 葉：`FSeedFloor` に、端 `T` の前線が全て種 `P` 未満という仮定を足したもの（底の列が種の挿入の場合は
    `ins_floor_core` で閉じた） -/
def FSeedFloor3 : Prop :=
  ∀ π X ξ κ ζπ γ (m : Nat) (pre rest : List Tm), WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FSeedCase π X ξ κ ζπ γ m pre rest →
    ∀ n, (∀ f, f ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) → (.Psi ξ π (pred X)) ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → WNF (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsA m pre (.Psi ξ π (pred X)) n) c → Lt c (fsA m pre (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      (∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))) →
      Le (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)

theorem fSeedFloor_of3 (h : FSeedFloor3) : FSeedFloor := by
  intro π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk
  have hAF := hyF.psi.aF
  have hPF : WNF (.Psi ξ π (pred X)) := hAF.of_mem_subs (fr_spec hPm).1
  have hb := wnf_base_psi hk hζ
  obtain ⟨e0, hF0F, hseed⟩ := base_fund0 hk hζ
  by_cases hsm : ∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))
  · exact h π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk hsm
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
    have hfrF0 : ∀ g, g ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → Lt g (fund (base (.Psi ζ κ c)) .zero) := fun g hg =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hg).1) hpF hF0F
        (le_transY (hAF.of_mem_subs (fr_spec hg).1) hPF hpF (hfrA g hg) hPp) hpF0
    have key : ∀ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e → Le (fsA m pre (.Psi ξ π (pred X)) n) e → Le (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero) := by
      intro s e he hAe
      rw [he] at hF0F hfrF0 ⊢
      exact psi0_le_of_form hyF hF0F hAe hfrF0
    rw [hm] at e0
    rcases mahlo_first_seed hb hζ Sp with ⟨z, hz⟩ | ⟨q, Sq, hpq, heq⟩
    · exact key z c (e0.trans hz) hAc
    · obtain ⟨hκF, hκt, -, hPκ, hΩ, hK, hmi, hN, hX⟩ := fseed_core_facts ht hs hval hξ hμπ hC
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

theorem fSeedFloor2_of (h : FSeedFloor) : FSeedFloor2 := by
  intro π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk _
  exact h π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk

theorem ladderLB_of_leaves85 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hFC : FSeedCFloor2) (hFSF : FSeedFloor3)
    (hFSS : FSeedFloorS) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves84 hI hD hS hSA hSD hFC (fSeedFloor2_of (fSeedFloor_of3 hFSF)) hFSS hSI hFS hFL hFM

end RTKA.Fund
