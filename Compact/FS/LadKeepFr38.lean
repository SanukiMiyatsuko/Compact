import Compact.FS.LadKeepFr37

/-! 鎖の末端の素の近似（極限の添字）の最初の項は種 `Ψ^z_κ(γ)` 未満：`C(γ, p)` の閉包と列の上界による。 -/

namespace RTKA.Fund

open Tm W

/-- 鎖の末端 `Ξ_j(q)`（`q` 極限）の素の近似の最初の項は種未満 -/
theorem xi_lim_first_lt {z κ γ q π σ0 : Tm} {j : Nat} (hp : WNF (.Psi z κ γ)) (hc : Chain κ (.Xi j q))
    (hπF : WNF π) (hπκ : Le π κ) (hq0 : q ≠ .zero)
    (hd : (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).dom
      = .big σ0)
    (hfF : WNF (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first) :
    Lt (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first
      (.Psi z κ γ) := by
  have hκF := hp.psi.piF
  have hγF := hp.psi.aF
  have hτF : WNF (.Xi j q) := hc.wnf hκF
  have hqF : WNF q := hτF.xi.2.1
  have hsum := summands_pre_last hq0
  have hN : NFL (preT (info q).sums ++ [lastT (info q).sums]) := hsum ▸ nfl_summands hqF
  have hpreF : WNF (ofSummands (preT (info q).sums)) := wnf_ofSummands (nfl_append_left hN)
  have hRm : lastT (info q).sums ∈ summands q := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hqF _ hRm
  have hrs : lastS (info q).sums = (info (lastT (info q).sums)).seq := lastS_coh (coh_sums q)
  obtain ⟨hrd, hlσ⟩ := app_big_dom' rfl hd
  have hdR : dom (lastT (info q).sums) = .big σ0 := by
    show (info (lastT (info q).sums)).seq.dom = _; rw [← hrs]; exact hrd
  obtain ⟨U, hreg⟩ := seqI_dom_big hRF hdR
  have hσF := U.hσF
  have h0σ : Lt .zero σ0 := zero_lt hreg.ne_zero
  obtain ⟨hx0F, hx0R⟩ := U.good.1 .zero WNF.zero h0σ
  have hfirst : (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first
      = .Xi j (oadd (ofSummands (preT (info q).sums))
          (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero)))) := by
    unfold SeqD.first; rw [hd]; simp only [SeqD.big, Gen.ap, combine]; rw [hrs]
  rw [hfirst] at hfF ⊢
  have hyF : WNF (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero))) :=
    wnf_nsum WNF.one (wnf_nsum WNF.zero hx0F)
  have hyR : Lt (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero))) (lastT (info q).sums) :=
    nsum_lt_prin WNF.one (wnf_nsum WNF.zero hx0F) hRp (one_lt_of_big hRF hdR)
      (nsum_lt_prin WNF.zero hx0F hRp (zero_lt (fun e => by rw [e] at hRp; cases hRp)) hx0R)
  have hAF := wnf_oadd hpreF hyF
  have hqe : q = oadd (ofSummands (preT (info q).sums)) (lastT (info q).sums) := eq_oadd_of_sum hqF hsum
  have hAq : Lt (oadd (ofSummands (preT (info q).sums))
      (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero)))) q := by
    have h := oadd_lt_oadd hpreF hyF hRF hyR
    rw [← hqe] at h; exact h
  have hAC : ∀ g d, WNF g → WNF d → Lt .zero g → BigOK σ0 g d → inC q g d = true →
      inC (oadd (ofSummands (preT (info q).sums))
        (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero)))) g d = true := by
    intro g d hg hd' hg0 hok hq
    have hpreC : inC (ofSummands (preT (info q).sums)) g d = true :=
      (inC_ofSummands _).mpr fun s hs => inC_of_mem_summands hqF hq (by rw [hsum]; exact List.mem_append_left _ hs)
    have hRC := inC_of_mem_summands hqF hq hRm
    have hx0C := U.ub g d .zero hg hd' WNF.zero h0σ hg0 hok hRC (inC_zero _ _)
    exact inC_oadd hpreF hyF hpreC (inC_nsum WNF.one (wnf_nsum WNF.zero hx0F) (inC_one _ _)
      (inC_nsum WNF.zero hx0F (inC_zero _ _) hx0C))
  have hσκ : Lt σ0 κ := lt_of_lt_of_leY hσF hπF hκF (ltB_iff.mp hlσ) hπκ
  have hu := hc.up hκF hp (Lt.asymmY hp hκF (lt_psi_targetY hp))
    (inC_tgt_of_k2t hp fun w hw => FWOrder.k2t hp w hw)
  obtain ⟨hqC, hqγ⟩ : inC q γ (.Psi z κ γ) = true ∧ Lt q γ := by
    rcases inC_xi_iff.mp hu.1 with h | h
    · exact absurd h hu.2
    · exact h
  have hσp : Lt σ0 (.Psi z κ γ) := coll_psiY hp σ0 hσF (U.hσC γ _ hγF hp (inC_of_mem_summands hqF hqC hRm)) hσκ
  have h0q : Lt .zero q := zero_lt hq0
  have hfC : inC (.Xi j (oadd (ofSummands (preT (info q).sums))
      (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero))))) γ (.Psi z κ γ) = true :=
    inC_xi_iff.mpr (Or.inr ⟨hAC γ _ hγF hp (lt_transY WNF.zero hqF hγF h0q hqγ) (Or.inl (Or.inr hσp)) hqC,
      lt_transY hAF hqF hγF hAq hqγ⟩)
  have hAne : oadd (ofSummands (preT (info q).sums))
      (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero))) ≠ q := fun e => by
    rw [e] at hAq; exact Lt.irrefl _ hAq
  have hfτ : Lt (.Xi j (oadd (ofSummands (preT (info q).sums))
      (nsum .one (nsum .zero ((info (lastT (info q).sums)).seq.big .zero))))) (.Xi j q) :=
    (lt_xi_xi0 hAne).mpr (Or.inl ⟨hAq, hAC q _ hqF hτF h0q
      (Or.inl (Or.inr (lt_of_lt_of_leY hσF hκF hτF hσκ (hc.le hκF)))) (inC_arg_xi hτF)⟩)
  have hfκ := hc.lt_base hκF hfF hfτ (fun g d hg hd' hle hn hC => by
    rcases inC_xi_iff.mp hC with h | ⟨hq', hqg⟩
    · exact absurd h hn
    · exact inC_xi_iff.mpr (Or.inr ⟨hAC g d hg hd' (lt_transY WNF.zero hqF hg h0q hqg)
        (Or.inl (Or.inr (lt_of_lt_of_leY hσF hκF hd' hσκ hle))) hq', lt_transY hAF hqF hg hAq hqg⟩))
  exact coll_psiY hp _ hfF hfC hfκ


/-- 鎖の末端 `Ψ^{ζ'}_{κ'}(γ')`（`ζ'` 極限、`γ' > 0`）の素の近似の最初の項は種未満 -/
theorem psi_lim_first_lt {z κ γ ζ' κ' γ' π σ0 : Tm} (hp : WNF (.Psi z κ γ)) (hc : Chain κ (.Psi ζ' κ' γ'))
    (hπF : WNF π) (hπκ : Le π κ) (hζ0 : ζ' ≠ .zero) (hγ'0 : Lt .zero γ')
    (hd : (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums) (lastS (info ζ').sums)
      .zero .zero).dom = .big σ0)
    (hfF : WNF (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums) (lastS (info ζ').sums)
      .zero .zero).first) :
    Lt (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums) (lastS (info ζ').sums)
      .zero .zero).first (.Psi z κ γ) := by
  have hκF := hp.psi.piF
  have hγF := hp.psi.aF
  have hτF : WNF (.Psi ζ' κ' γ') := hc.wnf hκF
  have hP := hτF.psi
  have hqF := hP.xiF
  have hκ'F := hP.piF
  have hγ'F := hP.aF
  have hsum := summands_pre_last hζ0
  have hN : NFL (preT (info ζ').sums ++ [lastT (info ζ').sums]) := hsum ▸ nfl_summands hqF
  have hpreF : WNF (ofSummands (preT (info ζ').sums)) := wnf_ofSummands (nfl_append_left hN)
  have hRm : lastT (info ζ').sums ∈ summands ζ' := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hqF _ hRm
  have hrs : lastS (info ζ').sums = (info (lastT (info ζ').sums)).seq := lastS_coh (coh_sums ζ')
  obtain ⟨hrd, hlσ⟩ := app_big_dom' rfl hd
  have hdR : dom (lastT (info ζ').sums) = .big σ0 := by
    show (info (lastT (info ζ').sums)).seq.dom = _; rw [← hrs]; exact hrd
  obtain ⟨U, hreg⟩ := seqI_dom_big hRF hdR
  have hσF := U.hσF
  have h0σ : Lt .zero σ0 := zero_lt hreg.ne_zero
  obtain ⟨hx0F, hx0R⟩ := U.good.1 .zero WNF.zero h0σ
  have hR0 : Lt .zero (lastT (info ζ').sums) := zero_lt (fun e => by rw [e] at hRp; cases hRp)
  have hfirst : (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums) (lastS (info ζ').sums)
      .zero .zero).first
      = .Psi (oadd (ofSummands (preT (info ζ').sums))
          (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero)))) κ' γ' := by
    unfold SeqD.first; rw [hd]; simp only [SeqD.big, Gen.ap, combine]; rw [hrs]
  rw [hfirst] at hfF ⊢
  have hyF : WNF (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero))) :=
    wnf_nsum WNF.zero (wnf_nsum WNF.zero hx0F)
  have hyR : Lt (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero))) (lastT (info ζ').sums) :=
    nsum_lt_prin WNF.zero (wnf_nsum WNF.zero hx0F) hRp hR0 (nsum_lt_prin WNF.zero hx0F hRp hR0 hx0R)
  have hAF := wnf_oadd hpreF hyF
  have hqe : ζ' = oadd (ofSummands (preT (info ζ').sums)) (lastT (info ζ').sums) := eq_oadd_of_sum hqF hsum
  have hAq : Lt (oadd (ofSummands (preT (info ζ').sums))
      (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero)))) ζ' := by
    have h := oadd_lt_oadd hpreF hyF hRF hyR
    rw [← hqe] at h; exact h
  have hAC : ∀ g d, WNF g → WNF d → Lt .zero g → BigOK σ0 g d → inC ζ' g d = true →
      inC (oadd (ofSummands (preT (info ζ').sums))
        (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero)))) g d = true := by
    intro g d hg hd' hg0 hok hq
    have hpreC : inC (ofSummands (preT (info ζ').sums)) g d = true :=
      (inC_ofSummands _).mpr fun s hs => inC_of_mem_summands hqF hq (by rw [hsum]; exact List.mem_append_left _ hs)
    have hRC := inC_of_mem_summands hqF hq hRm
    have hx0C := U.ub g d .zero hg hd' WNF.zero h0σ hg0 hok hRC (inC_zero _ _)
    exact inC_oadd hpreF hyF hpreC (inC_nsum WNF.zero (wnf_nsum WNF.zero hx0F) (inC_zero _ _)
      (inC_nsum WNF.zero hx0F (inC_zero _ _) hx0C))
  have hσκ : Lt σ0 κ := lt_of_lt_of_leY hσF hπF hκF (ltB_iff.mp hlσ) hπκ
  have hu := hc.up hκF hp (Lt.asymmY hp hκF (lt_psi_targetY hp))
    (inC_tgt_of_k2t hp fun w hw => FWOrder.k2t hp w hw)
  obtain ⟨hκ'C, hqC, hγ'C, hγ'γ⟩ : inC κ' γ (.Psi z κ γ) = true ∧ inC ζ' γ (.Psi z κ γ) = true ∧
      inC γ' γ (.Psi z κ γ) = true ∧ Lt γ' γ := by
    rcases inC_psi_iff.mp hu.1 with h | h
    · exact absurd h hu.2
    · exact h
  have hσp : Lt σ0 (.Psi z κ γ) := coll_psiY hp σ0 hσF (U.hσC γ _ hγF hp (inC_of_mem_summands hqF hqC hRm)) hσκ
  have hfC := inC_psi_iff.mpr (Or.inr ⟨hκ'C, hAC γ _ hγF hp (lt_transY WNF.zero hγ'F hγF hγ'0 hγ'γ)
    (Or.inl (Or.inr hσp)) hqC, hγ'C, hγ'γ⟩)
  have hAne : oadd (ofSummands (preT (info ζ').sums))
      (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero))) ≠ ζ' := fun e => by
    rw [e] at hAq; exact Lt.irrefl _ hAq
  have hne : Tm.Psi (oadd (ofSummands (preT (info ζ').sums))
      (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero)))) κ' γ' ≠ .Psi ζ' κ' γ' := fun e => by
    injection e with e1; exact hAne e1
  have hτκ' : Lt (.Psi ζ' κ' γ') κ' := lt_psi_targetY hτF
  have hζC : inC ζ' γ' (.Psi ζ' κ' γ') = true :=
    inC_of_fr_lt hqF hκ'F hτF hγ'F hγ'F hP.Cxi (Or.inr hτκ') (Or.inl rfl) (fun w hw => FWOrder.k2s hτF w hw)
  have hfτ : Lt (.Psi (oadd (ofSummands (preT (info ζ').sums))
      (nsum .zero (nsum .zero ((info (lastT (info ζ').sums)).seq.big .zero)))) κ' γ') (.Psi ζ' κ' γ') := by
    rw [lt_psi_psiY rfl hne]
    exact Or.inr ⟨hτκ', lt_psi_targetY hfF, Or.inr (Or.inr (Or.inl ⟨cmp_self γ', rfl, hAq,
      hAC γ' _ hγ'F hτF hγ'0 (Or.inl (Or.inr (lt_of_lt_of_leY hσF hκF hτF hσκ (hc.le hκF)))) hζC⟩))⟩
  have hfκ := hc.lt_base hκF hfF hfτ (fun g d hg hd' hle hn hC => by
    rcases inC_psi_iff.mp hC with h | ⟨hk, hz, ha, hlt⟩
    · exact absurd h hn
    · exact inC_psi_iff.mpr (Or.inr ⟨hk, hAC g d hg hd'
        (lt_of_le_of_ltY WNF.zero hγ'F hg (zero_le _) hlt)
        (Or.inl (Or.inr (lt_of_lt_of_leY hσF hκF hd' hσκ hle))) hz, ha, hlt⟩))
  exact coll_psiY hp _ hfF hfC hfκ


/-- 鎖の末端 `Ψ^{ζ'}_{κ'}(0)`（`ζ'` 極限）の素の近似で、種が最初の項より小さいもの（残りの葉） -/
def FamLimLeaf0 (π p : Tm) (s : SeqD) : Prop :=
  ltB p s.first = true ∧ ∃ ζ' κ', s = .app π (.idx κ' .zero) (preT (info ζ').sums) (lastT (info ζ').sums)
    (lastS (info ζ').sums) .zero .zero

set_option maxHeartbeats 1000000 in
/-- 鎖をたどる族の閉包（種 `p = Ψ^z_κ(γ)`）は、一般形か、鎖の末端の素の近似で種が最初の項より小さいものだけ -/
theorem famChain2 {π X z κ γ σ : Tm} (C : FamCtx π X z κ γ σ) (hπκ : Le π κ) :
    ∀ n τ, τ.size ≤ n → Chain κ τ →
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some (.Psi z κ γ)) →
      GenForm π X (info (.Psi .zero π X)).seq ∨ FamLimLeaf0 π (.Psi z κ γ) (info (.Psi .zero π X)).seq := by
  have hpF := C.hp
  have hπF := C.ht.psi.piF
  obtain ⟨UL, hregL⟩ := seqI_dom_big C.ht C.hd
  have hfirstF : WNF (info (.Psi .zero π X)).seq.first := by
    have e : (info (.Psi .zero π X)).seq.first = (info (.Psi .zero π X)).seq.big .zero := by
      unfold SeqD.first; rw [show (info (.Psi .zero π X)).seq.dom = .big σ from C.hd]
    rw [e]; exact (UL.good.1 .zero WNF.zero (zero_lt hregL.ne_zero)).1
  have hd0 : (info (.Psi .zero π X)).seq.dom = .big σ := C.hd
  have htow : ∀ t, (info (.Psi .zero π X)).seq ≠ .tower t := fun t e => by rw [e] at hd0; cases hd0
  intro n
  induction n with
  | zero => intro τ hs; cases τ <;> simp [Tm.size] at hs
  | succ n ih =>
  intro τ hsz hc he
  have hτs : τ.size < (Tm.Psi .zero π X).size := Nat.lt_of_le_of_lt (size_le_of_mem_subs hc.subs) C.hκs
  have hτlev : lev τ = lev π := by rw [← C.hlev, hc.lev_eq]
  cases τ with
  | zero | one | K _ | plus _ _ => rw [he] at hd0; simp [info, famSeq, SeqD.dom] at hd0
  | Om c => rw [he] at hd0; simp [info, famSeq, SeqD.dom] at hd0
  | Xi j q =>
    have hτF : WNF (.Xi j q) := hc.wnf hpF.psi.piF
    have hqF : WNF q := hτF.xi.2.1
    have hfrq : ∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ∀ f, f ∈ fr (.K m) q → f ∈ fr (.K m) (.Psi z κ γ) :=
      fun m hm hLK f h => by
        have hl := C.mlt hm hLK
        rw [hc.lev_eq] at hl
        exact C.frp hc hm hLK ((mem_fr_xi_K (not_lt_K_of_lev hm hτF hl)).mpr h)
    have he1 : (info (.Psi .zero π X)).seq = mahloVK j q (info q).sums π (some (.Psi z κ γ)) := by
      rw [he, info_fam_xi]; unfold famSeq; rfl
    have hqs' : q.size < (Tm.Psi .zero π X).size := by simp only [Tm.size] at hτs ⊢; omega
    by_cases hq1 : q = .one
    · exfalso; apply htow (maxO (some (.Psi z κ γ)) (floorLev j)); rw [he1]; unfold mahloVK; simp [hq1]
    by_cases hqs : isSucc q = true
    · have hcp := chain_cand_lt_xi hpF hc hqs hq1
      have hmx : maxO (some (.Psi z κ γ)) (.Xi j (pred q)) = .Psi z κ γ :=
        maxO_some_of_not (not_ltB_of_lt (wnf_xi_pred_of hτF hqs hq1) hpF hcp)
      cases hsp : splitPosD π (info q).sums.dropLast with
      | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hsp, hmx]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.xi j) pre R r (.Psi z κ γ) .zero with
        | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hsp, hmx, hm]
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by rw [he1]; unfold mahloVK; simp [hq1, hqs, hsp, hmx, hm]
          obtain ⟨rfl, hPR⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, -⟩ := dlok_splitPosD (dlok_dropLast (dlok_info q hqF)) hsp
          subst hr
          obtain ⟨L, rest, hys, hpre, -⟩ := splitPosD_spec hsp
          have hpq : summands (pred q) = pre ++ R :: rest.map Prod.fst := by
            rw [summands_pred_sums hqF, hys]; simp [hpre]
          have hsq : summands q = pre ++ R :: (rest.map Prod.fst ++ [.one]) := by
            rw [summands_eq_dropLast_one hqs]
            have : (summands q).dropLast = summands (pred q) := by
              rw [summands_pred_sums hqF, ← info_sums_fst, List.map_dropLast]
            rw [this, hpq]; simp
          have hRm : R ∈ summands q := by rw [hsq]; simp
          have hRp := (summands_WNF _ hqF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          have hpR : Lt (.Psi z κ γ) R := hPR.resolve_left (fun e => by cases e)
          refine genform_split hqF ?_ hsq ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .xi j) (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands q R hRm; omega
          · intro m hm hLK s' hs' f hf
            exact hfrq m hm hLK f (fr_of_summand hqF (by rw [hsq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs')) hf)
    · by_cases hl : ltB (.Psi z κ γ) (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = true
      · exfalso
        have hes : (info (.Psi .zero π X)).seq = SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
            (lastS (info q).sums) .zero .one := by rw [he1]; unfold mahloVK; simp [hq1, hqs, hl]
        have hq0 : q ≠ .zero := fun e => by subst e; exact hτF.xi.2.2.1 rfl
        have hd1 := hd0; rw [hes] at hd1
        have hf1 := hfirstF; rw [hes] at hf1
        exact not_ltB_of_lt hf1 hpF (xi_lim_first_lt hpF hc hπF hπκ hq0 hd1 hf1) hl
      have hf : ¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = .Psi z κ γ := by
        obtain ⟨z', hz'⟩ := app_first_ap π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one
        rw [hz']; simp [Gen.ap]
      cases hsp : splitGtD (.Psi z κ γ) (info q).sums with
      | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.xi j) pre R r (.Psi z κ γ) .zero with
        | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp, hm]
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by rw [he1]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp, hm]
          obtain ⟨rfl, -⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hqF ⟨[], by simp⟩ hsp
          subst hr
          have hRm : R ∈ summands q := by rw [hsum]; simp
          have hRp := (summands_WNF _ hqF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          refine genform_split hqF ?_ hsum ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .xi j) (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands q R hRm; omega
          · intro m hm hLK s' hs' f hf
            exact hfrq m hm hLK f (fr_of_summand hqF (by rw [hsum]; simp [hs']) hf)
  | Psi ζ' κ' γ' =>
    have hτF : WNF (.Psi ζ' κ' γ') := hc.wnf hpF.psi.piF
    have hP := hτF.psi
    have hζF := hP.xiF
    have hκF := hP.piF
    have hγF := hP.aF
    have hc' : Chain κ κ' := hc.snoc rfl
    have hτK : ∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt (.Psi ζ' κ' γ') (.K m) := fun m hm hLK => by
      have hl := C.mlt hm hLK
      rw [hc.lev_eq] at hl
      exact not_lt_K_of_lev hm hτF hl
    have hfrτ : ∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ∀ f,
        (f ∈ fr (.K m) ζ' ∨ f ∈ fr (.K m) κ' ∨ f ∈ fr (.K m) γ') → f ∈ fr (.K m) (.Psi z κ γ) :=
      fun m hm hLK f h => C.frp hc hm hLK ((mem_fr_psi_K (hτK m hm hLK)).mpr h)
    have hI : InsP π X (.Psi z κ γ) κ' γ' :=
      { ht := C.ht, hpF := hpF, hτF := hκF, hYF := hγF, hlevτ := hτlev,
        hYs := by simp only [Tm.size] at hτs ⊢; omega,
        hτs := by simp only [Tm.size] at hτs ⊢; omega,
        hcov := fun m f hm hLK hf => Or.inr (Or.inl (C.hcov m f hm hLK hf)),
        hYp := fun m f hm hLK h => hfrτ m hm hLK f (Or.inr (Or.inr h)),
        hτp := fun m f hm hLK h => hfrτ m hm hLK f (Or.inr (Or.inl h)) }
    have hrec : (info (.Psi .zero π X)).seq = insertAtM κ' (info κ').fam π (.Psi z κ γ) γ' (info γ').sums →
        GenForm π X (info (.Psi .zero π X)).seq ∨ FamLimLeaf0 π (.Psi z κ γ) (info (.Psi .zero π X)).seq := by
      intro hI'
      rcases insMP_cases hI hI' C.hd with g | hf
      · exact Or.inl g
      · exact ih κ' (by simp only [Tm.size] at hsz; omega) hc' hf
    have he1 : (info (.Psi .zero π X)).seq =
        mahloSeq κ' (info κ').fam π γ' (info γ').sums ζ' (info ζ').sums (some (.Psi z κ γ)) := by
      rw [he, info_fam_psi]; unfold famSeq; rfl
    by_cases h1 : ζ' = .one
    · have hs1 : isSucc ζ' = true := by rw [h1]; rfl
      have hcp := chain_cand_lt_psi hpF hc hs1
      have hcF := wnf_psi_pred_of hτF hs1
      have e0 : pred ζ' = .zero := by rw [h1]; rfl
      rw [e0] at hcp hcF
      have hmx : maxO (some (.Psi z κ γ)) (.Psi .zero κ' γ') = .Psi z κ γ :=
        maxO_some_of_not (not_ltB_of_lt hcF hpF hcp)
      exact hrec (by rw [he1]; unfold mahloSeq; rw [if_pos h1, hmx])
    by_cases hζs : isSucc ζ' = true
    · have hcp := chain_cand_lt_psi hpF hc hζs
      have hmx : maxO (some (.Psi z κ γ)) (.Psi (pred ζ') κ' γ') = .Psi z κ γ :=
        maxO_some_of_not (not_ltB_of_lt (wnf_psi_pred_of hτF hζs) hpF hcp)
      cases hsp : splitPosD π (info ζ').sums.dropLast with
      | none => exact hrec (by rw [he1]; unfold mahloSeq; simp [h1, hζs, hsp, hmx])
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.idx κ' γ') pre R r (.Psi z κ γ) .zero with
        | none => exact hrec (by rw [he1]; unfold mahloSeq; simp [h1, hζs, hsp, hmx, hm])
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by rw [he1]; unfold mahloSeq; simp [h1, hζs, hsp, hmx, hm]
          obtain ⟨rfl, hPR⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, -⟩ := dlok_splitPosD (dlok_dropLast (dlok_info ζ' hζF)) hsp
          subst hr
          obtain ⟨L, rest, hys, hpre, -⟩ := splitPosD_spec hsp
          have hpq : summands (pred ζ') = pre ++ R :: rest.map Prod.fst := by
            rw [summands_pred_sums hζF, hys]; simp [hpre]
          have hsq : summands ζ' = pre ++ R :: (rest.map Prod.fst ++ [.one]) := by
            rw [summands_eq_dropLast_one hζs]
            have : (summands ζ').dropLast = summands (pred ζ') := by
              rw [summands_pred_sums hζF, ← info_sums_fst, List.map_dropLast]
            rw [this, hpq]; simp
          have hRm : R ∈ summands ζ' := by rw [hsq]; simp
          have hRp := (summands_WNF _ hζF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          have hpR : Lt (.Psi z κ γ) R := hPR.resolve_left (fun e => by cases e)
          refine genform_split hζF ?_ hsq ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .idx κ' γ') (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands ζ' R hRm; simp only [Tm.size] at hτs ⊢; omega
          · intro m hm hLK s' hs' f hf
            exact hfrτ m hm hLK f (Or.inl (fr_of_summand hζF (by rw [hsq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs')) hf))
    · have hs0 := mkApp_idx_zero π κ' γ' (preT (info ζ').sums) (lastT (info ζ').sums) (lastS (info ζ').sums) .zero
      by_cases hl : ltB (.Psi z κ γ) (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
          (lastS (info ζ').sums) .zero .zero).first = true
      · have hes : (info (.Psi .zero π X)).seq = SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
            (lastS (info ζ').sums) .zero .zero := by
          rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]; rw [if_pos hl]
        by_cases hγ0 : γ' = .zero
        · right; subst hγ0; rw [hes]; exact ⟨hl, ζ', κ', rfl⟩
        exfalso
        have hd1 := hd0; rw [hes] at hd1
        have hf1 := hfirstF; rw [hes] at hf1
        have hζ0 : ζ' ≠ .zero := fun e => by
          subst e
          obtain ⟨hrd, -⟩ := app_big_dom' rfl hd1
          simp [info, lastS, SeqD.dom] at hrd
        exact not_ltB_of_lt hf1 hpF (psi_lim_first_lt hpF hc hπF hπκ hζ0 (zero_lt hγ0) hd1 hf1) hl
      have hκκ : Lt κ κ' := lt_of_le_of_ltY hpF.psi.piF hτF hκF (hc.le hpF.psi.piF) (lt_psi_targetY hτF)
      have hf : ¬ (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
          (lastS (info ζ').sums) .zero .zero).first = .Psi z κ γ := by
        obtain ⟨z', hz'⟩ := app_first_ap π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
          (lastS (info ζ').sums) .zero .zero
        rw [hz']; simp only [Gen.ap]; intro e
        injection e with _ e2
        rw [e2] at hκκ; exact Lt.irrefl _ hκκ
      cases hsp : splitGtD (.Psi z κ γ) (info ζ').sums with
      | none =>
        exact hrec (by rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]
                       rw [if_neg hl, if_neg hf, hsp])
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.idx κ' γ') pre R r (.Psi z κ γ) .zero with
        | none =>
          exact hrec (by rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]
                         rw [if_neg hl, if_neg hf, hsp]; simp only [hm])
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by
            rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]
            rw [if_neg hl, if_neg hf, hsp]; simp only [hm]
          obtain ⟨rfl, -⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hζF ⟨[], by simp⟩ hsp
          subst hr
          have hRm : R ∈ summands ζ' := by rw [hsum]; simp
          have hRp := (summands_WNF _ hζF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          refine genform_split hζF ?_ hsum ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .idx κ' γ') (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands ζ' R hRm; simp only [Tm.size] at hτs ⊢; omega
          · intro m hm hLK s' hs' f hf
            exact hfrτ m hm hLK f (Or.inl (fr_of_summand hζF (by rw [hsum]; simp [hs']) hf))

/-- 後者の引数・`X - 1` 有効で種 `Ψ^z_π(X - 1)` の族の閉包は、一般形か残りの葉 -/
theorem famL2' {π X σ z : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hd : dom (.Psi .zero π X) = .big σ) (hzF : WNF (.Psi z π (pred X)))
    (hf : (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))))
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    FamLimLeaf0 π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have C : FamCtx π X z π (pred X) σ :=
    { ht := ht, hp := hzF, hlev := rfl, hκs := by simp only [Tm.size]; omega,
      hcov := fun m f hm hLK hf => by
        have hl : m < lev (.Psi .zero π X) := by
          apply Classical.byContradiction; intro hc
          exact hLK ((lt_K_iffY ht hm).mpr (by omega))
        have hpK : ¬ Lt (.Psi z π (pred X)) (.K m) := not_lt_K_of_lev hm hzF (by simpa [lev] using hl)
        rcases (mem_fr_psi0_K hLK).mp hf with h | h
        · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inl h))
        · rw [← succT_pred hXF hs, fr_succT] at h
          exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inr h)),
      hd := hd }
  rcases famChain2 C (Or.inl rfl) _ π (Nat.le_refl _) (Chain.refl π) hf with g | l
  · exact absurd g hg
  · exact l

/-- 目標 `Ψ^ζ_κ(γ)`・`X - 1` 無効で種 `Ψ^{ζ-1}_κ(γ)` の族の閉包は、一般形か残りの葉 -/
theorem famL5' {ζ κ γ X σ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true)
    (hv : validR (.Psi ζ κ γ) (pred X) = false) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ)
    (hζs : isSucc ζ = true)
    (hf : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)))
    (hg : ¬ GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq) :
    FamLimLeaf0 (.Psi ζ κ γ) (.Psi (pred ζ) κ γ) (info (.Psi .zero (.Psi ζ κ γ) X)).seq := by
  have hπF := ht.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  have hpF : WNF (.Psi (pred ζ) κ γ) := wnf_psi_pred_of hπF hζs
  have G := insG_psi ht hXe hpF (fun m f h => fr_pred_of_succ hζF hζs h)
  have C : FamCtx (.Psi ζ κ γ) X (pred ζ) κ γ σ :=
    { ht := ht, hp := hpF, hlev := rfl, hκs := by simp only [Tm.size]; omega,
      hcov := fun m f hm hLK hf => by
        have hl : m < lev (.Psi .zero (.Psi ζ κ γ) X) := by
          apply Classical.byContradiction; intro hc
          exact hLK ((lt_K_iffY ht hm).mpr (by omega))
        have hpK : ¬ Lt (.Psi (pred ζ) κ γ) (.K m) := not_lt_K_of_lev hm hpF (by simpa [lev] using hl)
        rcases G.hcov m f hm hLK hf with h | h | h
        · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inr h))
        · exact h
        · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inl h)),
      hd := hd }
  rcases famChain2 C (Or.inr (lt_psi_targetY hπF)) _ κ (Nat.le_refl _) (Chain.refl κ) hf with g | l
  · exact absurd g hg
  · exact l

/-- 葉：`BigKeepRest12` で、種 `Ψ^z_τ(Y')` の族の閉包を鎖の末端 `Ψ^{ζ'}_{κ'}(0)` の葉に絞る -/
def BigKeepRest14 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R r P c, (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R r P c) →
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      SeedRestBad π X (info (.Psi .zero π X)).seq ∨
        ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, FamLimLeaf0 π p (info (.Psi .zero π X)).seq) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        FamLimLeaf0 π (.Psi (pred ζ) κ γ) (info (.Psi .zero π X)).seq) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest10` で、種 `Ψ^z_τ(Y')` の族の閉包を鎖の末端 `Ψ^{ζ'}_{κ'}(0)` の葉に絞る -/
def BigKeepKRest12 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R P c, WNF R → R.size < (Tm.Psi .zero π X).size →
      (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R (info R).seq P c) →
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      SeedRestBad π X (info (.Psi .zero π X)).seq ∨
        ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        ∃ p, FamLimLeaf0 π p (info (.Psi .zero π X)).seq) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        FamLimLeaf0 π (.Psi (pred ζ) κ γ) (info (.Psi .zero π X)).seq) →
    BigKeepKAt (.Psi .zero π X)

theorem psi_hyp3 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        FamLimLeaf0 π (.Psi (pred ζ) κ γ) (info (.Psi .zero π X)).seq := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  rcases psi_hyp h3 hg ζ κ γ e hs hv ht ⟨σ, hd⟩ with h | ⟨hζs, hf⟩
  · exact Or.inl h
  · subst e
    exact Or.inr (famL5' ht hs hv hd hζs hf hg)

theorem bigKeepRest12_of_14 (h : BigKeepRest14) : BigKeepRest12 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 ?_ h10 (psi_hyp3 h3 h7)
  intro hs hv ht ⟨σ, hd⟩
  rcases succ_true_cases2 ht hs hv hd with g | hi | ⟨z, hzF, hf⟩
  · exact absurd g h7
  · obtain ⟨ceil, pre, R, r, P, c, e⟩ := hi
    exact absurd e (h6 hs ceil pre R r P c)
  · exact ⟨_, famL2' ht hs hd hzF hf h7⟩

theorem bigKeepKRest10_of_12 (h : BigKeepKRest12) : BigKeepKRest10 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 ?_ h10 (psi_hyp3 h3 h7)
  intro hs hv ht ⟨σ, hd⟩
  rcases succ_true_cases2 ht hs hv hd with g | hi | ⟨z, hzF, hf⟩
  · exact absurd g h7
  · exact Or.inl hi
  · exact Or.inr ⟨_, famL2' ht hs hd hzF hf h7⟩

theorem ladderLB_of_leaves158 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest14) (hBK : BigKeepKRest12)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves156 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest12_of_14 hB) (bigKeepKRest10_of_12 hBK) hFM

end RTKA.Fund
