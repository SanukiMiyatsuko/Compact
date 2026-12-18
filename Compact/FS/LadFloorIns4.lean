import Compact.FS.LadFloorIns3

/-! 前線が全て種未満のとき（種が `none` でもよい）の底の列の 0 番目の形。 -/

namespace RTKA.Fund

open Tm W

/-- `mahloSeq` の 0 番目は `Ψ^z_κ(c)` の形か、`Ψ^0_κ(c)` 以上の種 `q` の挿入 -/
theorem mahlo_first_seed0 {ζ κ c : Tm} {P' : Option Tm} (hb : WNF (.Psi .zero (.Psi ζ κ c) (sc c)))
    (hζ : ζ ≠ .zero) (hPs : ∀ p, P' = some p → SeedP (.Psi ζ κ c) (sc c) p) :
    (∃ z, (mahloSeq κ (info κ).fam (.Psi ζ κ c) c (info c).sums ζ (info ζ).sums P').first = .Psi z κ c) ∨
      ∃ q, SeedP (.Psi ζ κ c) (sc c) q ∧ Le (.Psi .zero κ c) q ∧
        mahloSeq κ (info κ).fam (.Psi ζ κ c) c (info c).sums ζ (info ζ).sums P' =
          insertAtM κ (info κ).fam (.Psi ζ κ c) q c (info c).sums := by
  have C := mctx_chain (X := sc c) hb (.refl _)
  have hζF := C.hμF
  have hw0 := C.hw0
  rw [mahloSeq]
  by_cases h1 : ζ = one
  · rw [ite_eq_left h1]
    obtain ⟨S1, S2, -⟩ := maxO_seed (C.seed0 hζ) hPs
    exact Or.inr ⟨_, S1, S2, rfl⟩
  rw [ite_eq_right h1]
  by_cases hs : isSucc ζ = true
  · rw [ite_eq_left hs]
    have hpμ : Lt (pred ζ) ζ := pred_lt hζF hs
    have hpF := wnf_pred hζF
    have hpne : pred ζ ≠ .zero := by
      intro e
      apply h1
      rw [← succT_pred hζF hs, e]
      rfl
    have hy₁ : WNF (.Psi (pred ζ) κ c) := C.nfI hpF hpμ h1 (inC_pred_of hζF C.hμ1) (inC_pred_of hζF C.hμ2)
    have Sx : SeedP (.Psi ζ κ c) (sc c) (.Psi (pred ζ) κ c) := C.seedI hy₁ hpμ
      (fun g d h => inC_pred_of hζF (C.hT g d h).2.2.2.2.2.2.2)
      (fun g d h => inC_pred_of hζF (C.comp g d h).2.2.2.2)
    obtain ⟨S1, S2, -⟩ := maxO_seed Sx hPs
    have hle := le_transY hw0 hy₁ S1.hF (Or.inr (psi0_lt_idx hw0 hy₁ hpne)) S2
    cases hsp : splitPosD (.Psi ζ κ c) (info ζ).sums.dropLast with
    | none => exact Or.inr ⟨_, S1, hle, rfl⟩
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      simp only []
      cases hm : mkApp (.Psi ζ κ c) (.idx κ c) pre R r (maxO P' (Psi (pred ζ) κ c)) zero with
      | none => exact Or.inr ⟨_, S1, hle, rfl⟩
      | some s => exact Or.inl (idx_first_of_some hm)
  rw [ite_eq_right hs]
  simp only []
  rw [mkApp_idx_zero]
  simp only [Option.getD_some]
  cases P' with
  | none => exact Or.inl (app_first_ap _ _ _ _ _ _ _)
  | some p =>
  have Sp := hPs p rfl
  simp only []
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
  -- `s0` の 0 番目は `Ψ^0_κ(c)` 以上で、`p` 未満
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ c) (sc c)) → u ≠ .Psi .zero (.Psi ζ κ c) (sc c) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (hb.of_mem_subs hu)
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH (.refl _)
  obtain ⟨pre0, R0, -, -, -, -, hs0, o0⟩ := s0_out C hSμ hμs hζ hs
  have hs0' : s0Of (.Psi ζ κ c) κ c ζ = SeqD.app (.Psi ζ κ c) (.idx κ c) (preT (info ζ).sums)
      (lastT (info ζ).sums) (lastS (info ζ).sums) zero zero := by
    unfold s0Of
    rw [mkApp_idx_zero]
    rfl
  obtain ⟨P₀, x₀, -, hz₀, hfF, -⟩ := o0.form _ o0.mem
  generalize approx _ P₀ x₀ = z₀ at hz₀
  rw [hs0'] at hz₀ hfF
  have hle0 : Le (.Psi .zero κ c) (SeqD.app (.Psi ζ κ c) (.idx κ c) (preT (info ζ).sums)
      (lastT (info ζ).sums) (lastS (info ζ).sums) zero zero).first := by
    rw [hz₀]
    by_cases hz0 : z₀ = .zero
    · rw [hz0]
      exact Or.inl rfl
    · rw [hz₀] at hfF
      exact Or.inr (psi0_lt_idx hw0 hfF hz0)
  have hlt : Lt (SeqD.app (.Psi ζ κ c) (.idx κ c) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) zero zero).first p := by
    rcases triY hfF Sp.hF with h | h | h
    · exact h
    · exact absurd h he
    · exact absurd (ltB_iff.mpr h) hl
  have hle := le_transY hw0 hfF Sp.hF hle0 (Or.inr hlt)
  cases hsp : splitGtD p (info ζ).sums with
  | none => exact Or.inr ⟨p, Sp, hle, rfl⟩
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    simp only []
    cases hm : mkApp (.Psi ζ κ c) (.idx κ c) pre R r p zero with
    | none => exact Or.inr ⟨p, Sp, hle, rfl⟩
    | some s => exact Or.inl (idx_first_of_some hm)

/-- 前線が全て種 `P` 未満の頂 `T = Ψ^ζ_κ(c)` は `P` 未満 -/
theorem small_front_lt {ξ ζπ κ γ Y ζ c : Tm} (hP : WNF (.Psi ξ (.Psi ζπ κ γ) Y)) (hY : WNF Y)
    (hκC : inC κ Y (.Psi ξ (.Psi ζπ κ γ) Y) = true) (hk : WNF (.Psi ζ κ c))
    (hcY : Lt c Y) (hcγ : Lt c γ) (hfrc : ∀ f, f ∈ fr κ c → Lt f (.Psi ξ (.Psi ζπ κ γ) Y))
    (hfrT : ∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ (.Psi ζπ κ γ) Y)) :
    Lt (.Psi ζ κ c) (.Psi ξ (.Psi ζπ κ γ) Y) := by
  have hπW := hP.psi.piF
  have hγF := hπW.psi.aF
  have hκF := hk.psi.piF
  have hcF := hk.psi.aF
  have hζF := hk.psi.xiF
  have hPπ := lt_psi_targetY hP
  have hπκ := lt_psi_targetY hπW
  have hPκ := lt_transY hP hπW hκF hPπ hπκ
  have hTκ := lt_psi_targetY hk
  have hfrζ : ∀ w, w ∈ fr κ ζ → Lt w (.Psi ξ (.Psi ζπ κ γ) Y) := fun w hw => by
    have h1 := fr_sub hκF hk (Or.inr hTκ) hζF hw (FWOrder.k2s hk w hw)
    refine hfrT w ?_
    rw [fr, ite_eq_right (Lt.irrefl _)]
    exact List.mem_append_left _ (List.mem_append_left _ h1)
  have hπC : inC κ γ (.Psi ζπ κ γ) = true := inC_tgt_of_k2t hπW fun v hv => FWOrder.k2t hπW v hv
  have hζγ : inC ζ γ (.Psi ζπ κ γ) = true :=
    inC_of_fr_lt hζF hκF hπW hcF hγF hk.psi.Cxi (Or.inr hπκ) (Or.inr hcγ) fun w hw =>
      lt_transY (hζF.of_mem_subs (fr_spec hw).1) hP hπW (hfrζ w hw) hPπ
  have hcγ' : inC c γ (.Psi ζπ κ γ) = true :=
    inC_of_fr_lt hcF hκF hπW hcF hγF hk.psi.Ca (Or.inr hπκ) (Or.inr hcγ) fun w hw =>
      lt_transY (hcF.of_mem_subs (fr_spec hw).1) hP hπW (hfrc w hw) hPπ
  have hTπ : Lt (.Psi ζ κ c) (.Psi ζπ κ γ) :=
    coll_psiY hπW _ hk (inC_psi_iff.mpr (Or.inr ⟨hπC, hζγ, hcγ', hcγ⟩)) hTκ
  have hζY : inC ζ Y (.Psi ξ (.Psi ζπ κ γ) Y) = true :=
    inC_of_fr_lt hζF hκF hP hcF hY hk.psi.Cxi (Or.inr hPκ) (Or.inr hcY) hfrζ
  have hcY' : inC c Y (.Psi ξ (.Psi ζπ κ γ) Y) = true :=
    inC_of_fr_lt hcF hκF hP hcF hY hk.psi.Ca (Or.inr hPκ) (Or.inr hcY) hfrc
  exact coll_psiY hP _ hk (inC_psi_iff.mpr (Or.inr ⟨hκC, hζY, hcY', hcY⟩)) hTπ

theorem fSeedFloor3_holds : FSeedFloor3 := by
  intro π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk hfrT
  exfalso
  obtain ⟨-, -, -, -, -, -, -, hN, hX⟩ := fseed_core_facts ht hs hval hξ hμπ hC
  obtain ⟨hπe, hsumγ, -, -, -, -, -, -, hκC⟩ := hC
  obtain ⟨-, -, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  subst hπe
  have hπW := hP.psi.piF
  have hγF := hπW.psi.aF
  have hYF := wnf_pred ht.psi.aF
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hKm : Tm.K m ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K m) := hγF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hX'F : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hX'le : Le (oadd (ofSummands pre) (.K m)) γ := top_le hγF hsumγ
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hA'F := wnf_nsum (hX (n + 1)).1 hP
  have hA'X : Lt (fsA m pre (.Psi ξ (.Psi ζπ κ γ) (pred X)) (n + 1)) (oadd (ofSummands pre) (.K m)) :=
    oadd_lt_oadd hpreF hA'F hKF (hX (n + 1)).2.2.1
  have hcF := hk.psi.aF
  have hcX' := lt_transY hcF (wnf_oadd hpreF hA'F) hX'F hcA' hA'X
  have hcγ := lt_of_lt_of_leY hcF hX'F hγF hcX' hX'le
  have hcY := lt_transY hcF hγF hYF hcγ hγY
  have hTP := small_front_lt hP hYF hκC hk hcY hcγ hfrc hfrT
  have hPy := FWOrder.k2 hyF _ hPm
  exact Lt.irrefl _ (lt_transY hP hyF hP hPy (lt_transY hyF hk hP hyk hTP))

theorem fSeedCFloor3_holds : FSeedCFloor3 := by
  intro π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk hfrT
  exfalso
  obtain ⟨-, -, -, -, -, -, -, hN, hX⟩ := fseedC_core_facts ht hs hval hξ hμπ hC
  obtain ⟨hπe, hsumγ, -, -, -, -, -, -, -, -, -, -, hκC⟩ := hC
  obtain ⟨-, -, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  subst hπe
  have hπW := hP.psi.piF
  have hγF := hπW.psi.aF
  have hYF := wnf_pred ht.psi.aF
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hKm : Tm.K 1 ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K 1) := hγF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hX'F : WNF (oadd (ofSummands pre) (.K 1)) := wnf_oadd hpreF hKF
  have hX'le : Le (oadd (ofSummands pre) (.K 1)) γ := top_le hγF hsumγ
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hA'F := wnf_nsum (hX (n + 1)).1 hP
  have hA'X : Lt (fsAc pre w (.Psi ξ (.Psi ζπ κ γ) (pred X)) (n + 1)) (oadd (ofSummands pre) (.K 1)) :=
    oadd_lt_oadd hpreF hA'F hKF (hX (n + 1)).2.2.1
  have hcF := hk.psi.aF
  have hcX' := lt_transY hcF (wnf_oadd hpreF hA'F) hX'F hcA' hA'X
  have hcγ := lt_of_lt_of_leY hcF hX'F hγF hcX' hX'le
  have hcY := lt_transY hcF hγF hYF hcγ hγY
  have hTP := small_front_lt hP hYF hκC hk hcY hcγ hfrc hfrT
  have hPy := FWOrder.k2 hyF _ hPm
  exact Lt.irrefl _ (lt_transY hP hyF hP hPy (lt_transY hyF hk hP hyk hTP))

theorem ladderLB_of_leaves87 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10)
    (hFSS : FSeedFloorS) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves86 hI hD hS hSA hSD fSeedCFloor3_holds fSeedFloor3_holds hFSS hSI hFS hFL hFM

end RTKA.Fund
