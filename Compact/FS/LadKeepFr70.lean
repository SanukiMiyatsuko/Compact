import Compact.FS.LadKeepFr69

/-!
# 前線の保存（70）：目標 Ψ の床で、γ 後者・添字の生成の枝では前線が保たれる
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 `Ψ^ζ_κ(γ)` の族の、種 `p` の閉包が「`ζ` の分割なし → `γ` への挿入が塞がる → `γ` 後者で添字の生成」の枝を通るとき -/
theorem famSeq_psi_deadOne {ζ κ γ p : Tm} (hz1 : ζ ≠ .one) (hzs : ¬ isSucc ζ = true)
    (hge : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true)
    (hne : ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first ≠ p)
    (hsz : splitGtD p (info ζ).sums = none)
    {t : List Tm × Tm × SeqD} (hsg : splitGtD p (info γ).sums = some t)
    (hlt : ¬ ltB p (lastT (info γ).sums) = true) (hok : idxOK κ p = true)
    (hd1 : (lastS (info γ).sums).dom = .one)
    (hc : (leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = true)
    {pre : List Tm} {R : Tm} {r : SeqD} (hsm : splitGtD p (info κ).fam.mdl = some (pre, R, r)) :
    famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p) = .app (.Psi ζ κ γ) (.idx κ (pred γ)) pre R r p .zero := by
  have e : (info (.Psi ζ κ γ)).fam = .psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums := rfl
  rw [e, famSeq, mahloSeq, if_neg hz1, if_neg hzs]
  simp only []
  rw [if_neg hge, if_neg hne, hsz, insertAtM]
  obtain ⟨pre', R', r'⟩ := t
  rw [hsg]
  simp only []
  have hc' : (!ltB p (lastT (info γ).sums) && idxOK κ p) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by simpa using hlt, hok⟩
  rw [if_pos hc', deadSeqM, if_pos hok, hd1]
  simp only []
  rw [if_pos hc, hsm]

/-- 添字の生成の枝（`γ` 後者）に入らないという仮定 -/
def DeadOneNot (m : Nat) (π X : Tm) : Prop :=
  ∀ ζ κ γ p, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true → maxL (frB π π) = some p →
    ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true →
    splitGtD p (info ζ).sums = none → p ∈ fr κ (lastT (info ζ).sums) →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
    ∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
    (lastS (info γ).sums).dom = .one → (leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = true →
    ∀ pre R r, splitGtD p (info κ).fam.mdl = some (pre, R, r) → False

/-- 葉：`SuccResid7Or` に、添字の生成の枝に入らないという仮定を足したもの -/
def SuccResid8Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → SuccResid7 m π X → KeptOr m π X

theorem succResid7Or_of (h : SuccResid8Or) : SuccResid7Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hr
  by_cases hdo : DeadOneNot m π X
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hr
  left
  simp only [DeadOneNot, Classical.not_forall, Classical.not_imp] at hdo
  obtain ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, he, hcar, t, hsg, hlt, hok, hd1, hc, pre, R, r, hsm, -⟩ := hdo
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have ht := wnf_base_psi hρ hζ0
  have hne : (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p :=
    floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hzs p (maxL_frt ht hP).2.1
  have hge' : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true := by
    rw [mkApp_idx_zero]; exact hl
  have hfam := famSeq_psi_deadOne hz1 hzs hge' hne hsn hsg hlt hok hd1 hc hsm
  have hX := floor_eq_succ_psi hRF hs hv
  subst hX
  have hγF : WNF γ := hPρ.aF
  have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
  have hsumγ := summands_pre_last hγ0
  have hLm : lastT (info γ).sums ∈ summands γ := by rw [hsumγ]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hγF _ hLm
  have hlastγ : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
  have hL1 : lastT (info γ).sums = .one := by
    apply Classical.byContradiction; intro hne1
    exact (dom_ne_of_principal hLF hLp hne1).2 (by rw [← hlastγ]; exact hd1)
  have hγs : isSucc γ = true := by
    show (summands γ).getLast? == some one
    rw [hsumγ, hL1]; simp
  have hseq := he.trans hfam
  have hKF : WNF (.K m) := WNF.K' hm
  obtain ⟨I, h0⟩ : ∃ I, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0 = .Psi I κ (pred γ) := by
    rw [hseq]
    rcases nat_app_idx_form (τ := .Psi ζ κ γ) (κ := κ) (Y := pred γ) (pre := pre) (R := R) (r := r) (P := p) (c := .zero) 0 with
      h0 | h0
    · exfalso; apply hR0; rw [hseq, h0]
      exact (lt_K_iffY WNF.zero hm).mpr (by simp only [lev]; omega)
    · exact h0
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
  have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
  have hζ0' : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) := by
    intro f hf
    have hfp := (fr_iff_of_all_eq hζF hζ0 hall f).mp hf
    have := hcar (by rw [first_of_nat hd']; exact hR0) f hfp
    rwa [first_of_nat hd'] at this
  exact keptFr_idx_pred hm hRF hγs hRK hR0 h0 hζ0'

theorem ladderLB_of_leaves188 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid8Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves187 hI hD hS hSA hSD hSI hFL (succResid7Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
