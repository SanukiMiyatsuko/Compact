import Compact.FS.LadKTowLeaf
import Compact.FS.LadAdjS

/-! 極限の引数の対角化で、調整 `c = Ξ_m(w)` が `K_m` の正準な塔の始点になる場合（0 番目の近似も `pre ⊕ Ξ_m(w)`）。
列は `Ψ^0_π(pre ⊕ γ_n)`（`γ_0 = Ξ_m(w)`、`γ_{k+1} = Ξ_m(pre ⊕ γ_k)`）で、隣り合う項の区間の下界は `tow_lbi` から。 -/

namespace RTKA.Fund

open Tm W

/-- 調整 `c = Ξ_m(w)` が塔の始点で 0 番目も `pre ⊕ Ξ_m(w)` の、`K_m` の正準な塔の対角化の列の区間の下界 -/
theorem lbi_diag_ktow {π X w : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [.K m]) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hG : WNF (.Xi m w)) (hTw : Le (oadd (ofSummands pre) (.K m)) w)
    (hk : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w)
    (hadj : oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
      .Xi m w) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre (.K m) (shiftN j (info (.K m)).seq) .zero (.Xi m w))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hP := ht.psi
  have hXF := hP.aF
  have hN : NFL (pre ++ [.K m]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKF : WNF (.K m) := (hN.1 (.K m) (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K hP.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hXC : inC X X (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hXF hP.Ca
  have hT : Lt (oadd (ofSummands pre) (.K m)) (succK m) := by
    have h1 : ¬ leB (succK m) (oadd (ofSummands pre) (.K m)) = true := by
      intro h
      have h2 : kOld m pre (.K m) = true := h
      have h3 : canonK (.K m) (.psi0 π) pre (.K m) = !kOld m pre (.K m) := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hKF) ?_
    rw [leB_iff] at h1
    simpa using h1
  have hGK : Lt (.Xi m w) (.K m) := (lt_K_iffY hG hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have H : KCanon m X pre [] (.K m) (info (.K m)).seq (.Xi m w) :=
    ⟨hm, hXF, hXC, hsum, hB, hT, hG, hGK⟩
  -- 塔
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq (.Xi m w) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq (.Xi m w) k) (.K m) := fun k => (H.tower k).2
  have hγX : ∀ k, ∃ b, kTow m pre (info (.K m)).seq (.Xi m w) k = .Xi m b := fun k => by
    cases k with
    | zero => exact ⟨w, rfl⟩
    | succ k => exact kTow_succ_xi _ _ _ _ k
  have hbig : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq (.Xi m w) k) =
      kTow m pre (info (.K m)).seq (.Xi m w) k := by
    intro k
    obtain ⟨b, hb⟩ := hγX k
    show oadd (base (.K m)) _ = _
    rw [hb]
    exact oadd_base_xi (hb ▸ hγF k)
  have hγs : ∀ k, kTow m pre (info (.K m)).seq (.Xi m w) (k + 1) =
      .Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) k)) := by
    intro k
    obtain ⟨D, e, -, hD⟩ := H.form k
    rw [e, hbig k] at *
    rcases hD with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exfalso
      have h1 := le_oadd_right hpreF (hγF k)
      rw [h0] at h1
      obtain ⟨b, hb⟩ := hγX k
      rw [hb] at h1
      rcases h1 with e1 | e1
      · cases e1
      · exact not_lt_zero _ e1
    · rfl
  have hγL := tow_lbi hpreK hpreN hG hTw rfl hγs hγF hγK H.mono
  have hγp : ∀ k, isPrincipal (kTow m pre (info (.K m)).seq (.Xi m w) k) = true := fun k => by
    obtain ⟨b, hb⟩ := hγX k; rw [hb]; rfl
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands (kTow m pre (info (.K m)).seq (.Xi m w) k) → Le u s := by
    intro k s hs u hu
    rw [summands_principal (hγp k), List.mem_singleton] at hu
    rw [hu, hpreK s hs]
    exact Or.inr (hγK k)
  -- 列の項
  have hcut : startCut π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq (.Xi m w) .zero = true := by
    simp [startCut, hcan, gam_canon hcan, kTow, hk]
  have hinner : ∀ k, (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero (.Xi m w)).nat k =
      .Psi .zero π (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) k)) := by
    intro k
    cases k with
    | zero =>
      rw [app_nat_cut hdK hlt hcut]
      show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd _ _) .zero)) = _
      rw [hadj, nsum_zero _ hG]
      rfl
    | succ k =>
      have hseed : seedN π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq (.Xi m w) .zero = .zero := by
        unfold seedN
        split <;> rfl
      rw [app_nat_big hdK hlt _ (Or.inr ⟨Nat.succ_ne_zero k, hseed⟩), gam_canon hcan, argOf_canon hcan, hk, hbig]
      have hGlt : Lt (.Xi m w) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)) :=
        lt_seq_of_lt hγF H.mono (Nat.succ_pos k)
      show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd (.Xi m w) _) .zero)) = _
      rw [oadd_absorb rfl hG (hγF _) (hγp _) hGlt, nsum_zero _ (hγF _)]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i))) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j _ hdK hlt, hinner]
  have hI := seqI_dom_nat ht hd
  have hgapX : ∀ n f, f ∈ fr π X → Le f ((info (.Psi .zero π X)).seq.nat n) := by
    intro n f hfX
    have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    exact Or.inr (hI.2 n f hfs' hne hft)
  intro n
  have hy := hnat n
  have hy2 : (info (.Psi .zero π X)).seq.nat (n + 1) =
      .Psi .zero π (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i + 1))) := by
    rw [hnat (n + 1), show n + 1 + i = n + i + 1 by omega]
  have hyF := (hI.1.good n).1
  rw [hy] at hyF
  refine lbi_seq_coll ht hd n hy hy2 (oadd_lt_oadd hpreF (hγF _) (hγF _) (H.mono _)) ?_
    (lbi_oadd_pre hpreN (hγF _) (hγF _) (Or.inr (H.mono _)) (hgex _) (hγL _))
  intro f hf
  rcases mem_fr_oadd hpreF (hγF _) hf with h | h
  · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
    rw [← hy]
    exact hgapX n f hfX
  · have hyB := hγF (n + i + 1)
    rw [hγs (n + i)] at h hyB
    by_cases hγπ : Lt (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i)))) π
    · rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγπ h]
      exact Or.inr (xi_lt_psi_tgt hyB hyF hγπ (Lt.irrefl _))
    · rw [← frB_eq_fr] at h
      have hltB : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i)))) π = false := by
        cases e : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i)))) π with
        | false => rfl
        | true => exact absurd (ltB_iff.mp e) hγπ
      simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte] at h
      rw [frB_eq_fr] at h
      exact Or.inr (FWOrder.k2 hyF f h)

/-- 対角化の残り（調整 `c = Ξ_m(w)` が `K_m` の正準な塔の始点になる場合も除く） -/
def DiagRestGen11 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true) →
    ¬ (σ = π ∧ R ≠ π ∧ c = .zero ∧ i = 0) →
    ¬ (σ ≠ π ∧ IsTgt σ ∧ R ≠ σ ∧ c = .zero ∧ i = 0 ∧ PSpine σ R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ OSp m R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ KOldLad m R) →
    ¬ (∃ m, σ = .K m ∧ kOld m pre R = true ∧ KOldLad m R ∧ ∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧
      ((∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T))) →
    ¬ (∃ m w, R = .K m ∧ c = .Xi m w ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ (∀ s, s ∈ pre → s = .K m) ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
        .Xi m w) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen10_of (h : DiagRestGen11) : DiagRestGen10 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he
  by_cases hc : ∃ m w, R = .K m ∧ c = .Xi m w ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      (∀ s, s ∈ pre → s = .K m) ∧ WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
        .Xi m w
  · obtain ⟨m, w, rfl, rfl, hcan, hpreK, hG, hTw, hk, hadj⟩ := hc
    have e : (Cof.big (Tm.K m) : Cof Tm) = .big σ := hdR
    cases e
    intros
    exact ladL_of_nat fun hd n => lbi_diag_ktow ht hd hsum hl hcan hpreK hG hTw hk hadj i j he n
  · have h' := h π X pre R σ c i j ht hs hsum hdR hl he
    intros
    apply h' <;> assumption

/-- 全体の帰着（調整が塔の始点になる `K_m` の正準な塔の対角化を証明した後の葉） -/
theorem ladderLB_of_leaves68 (hI : InnerLadRest) (hD : DiagRestGen11) (hS : SeedLimRest7)
    (hSA : SuccAppRest23) (hSD : SuccDeadRest3) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves67 hI (diagRestGen10_of hD) hS hSA hSD hSI hFS hFL hFM

end RTKA.Fund
