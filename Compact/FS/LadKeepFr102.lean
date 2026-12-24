import Compact.FS.LadKeepFr101

/-!
# 前線の保存（102）：第 4 形の残りで、床の目標 `Ψ^ζ_κ(γ)` が種の目標 `ρ` 以下なら、族の閉包は
種を運ぶ（`famSeq_chain_carries_le`）。残りは種の目標が床の目標より小さい場合だけ
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 鎖の上の族の閉包（種 `Ψ^ξ_ρ(Y)`、`π ≤ ρ`、`π` と `ρ` はともに `τ` へ鎖でつながる）は、種を運ぶか対角化 -/
theorem famSeq_chain_carries_le (m : Nat) {π X ξ ρ Y : Tm} (ht : WNF (.Psi .zero π X)) (hP : WNF (.Psi ξ ρ Y))
    (hle : Le π ρ) :
    ∀ τ : Tm, WNF τ → IsTgt τ → Chain ρ τ → Chain π τ →
      Carries m (.Psi ξ ρ Y) (famSeq (info τ).fam π (some (.Psi ξ ρ Y))) ∨
        DiagSeed π (.Psi ξ ρ Y) (famSeq (info τ).fam π (some (.Psi ξ ρ Y))) := by
  have hπF : WNF π := ht.psi.piF
  have hρF : WNF ρ := hP.psi.piF
  have hYF : WNF Y := hP.psi.aF
  have hρC : inC ρ Y (.Psi ξ ρ Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
  have hnρ : ¬ Lt ρ (.Psi ξ ρ Y) := not_lt_of_leY hP hρF (Or.inr (lt_psi_targetY hP))
  have hltρ : ∀ v, WNF v → Lt v π → Lt v ρ := fun v hv h => lt_of_lt_of_leY hv hπF hρF h hle
  intro τ
  induction τ with
  | zero | one | K _ | plus _ _ _ _ =>
    intro _ hT _ _
    rcases hT with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, -⟩ <;> cases e
  | Om c _ =>
    intro _ _ _ _
    left
    show Carries m _ (famSeq .om π (some _))
    rw [famSeq]
    exact carries_mul
  | Xi j q _ =>
    intro hτ _ hc hπτ
    obtain ⟨hτC, hnτ⟩ := hc.up hρF hP hnρ hρC
    rcases inC_xi_iff.mp hτC with h | ⟨hqC, hqY⟩
    · exact absurd h hnτ
    have hqF : WNF q := hτ.xi.2.1
    rw [info_fam_xi]
    have e1 : famSeq (.xi j q (info q).sums) π (some (.Psi ξ ρ Y)) =
        mahloVK j q (info q).sums π (some (.Psi ξ ρ Y)) := by unfold famSeq; rfl
    rw [e1]
    rcases mahloVK_seed_cases m j q (info q).sums π (.Psi ξ ρ Y) (dlok_info q hqF)
      (dllt_sums (by have := size_le_of_mem_subs hπτ.subs; simp only [Tm.size] at this ⊢; omega)) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    exfalso
    rcases h with ⟨h1, hl⟩ | ⟨h1, hs, hl⟩ | ⟨h1, hs, hc'⟩
    · have hl' := ltB_iff.mp hl
      unfold floorLev at hl'
      by_cases hj : j ≤ 1
      · rw [if_pos hj] at hl'; exact not_lt_zero _ hl'
      · rw [if_neg hj] at hl'
        have hlev : lev (.Psi ξ ρ Y) = j := by
          have := hc.lev_eq; simp only [lev] at this ⊢; exact this
        have hK : Lt (.K (j - 1)) (.Psi ξ ρ Y) :=
          bot_ltY rfl (by rw [hlev]; simp only [lev]; omega) rfl rfl hP
        exact Lt.asymmY (WNF.K' (by omega)) hP hK hl'
    · have hzF : WNF (.Xi j (pred q)) := wnf_xi_pred_of hτ hs h1
      have hpF := wnf_pred hqF
      have hpq : Lt (pred q) q := pred_lt hqF hs
      have hzτ := xi_pred_lt_xi hτ hs h1
      have hzπ : Lt (.Xi j (pred q)) ρ := hc.lt_base hρF hzF hzτ fun g d hg _ _ hn hC => by
        rcases inC_xi_iff.mp hC with h' | ⟨h3, h4⟩
        · exact absurd h' hn
        · exact inC_xi_iff.mpr (Or.inr ⟨inC_pred_of hqF h3, lt_transY hpF hqF hg hpq h4⟩)
      have hzC : inC (.Xi j (pred q)) Y (.Psi ξ ρ Y) = true :=
        inC_xi_iff.mpr (Or.inr ⟨inC_pred_of hqF hqC, lt_transY hpF hqF hYF hpq hqY⟩)
      have hzP := coll_psiY hP _ hzF hzC hzπ
      exact Lt.asymmY hzF hP hzP (ltB_iff.mp hl)
    · obtain ⟨hfF, hfP⟩ := xiFirst_lt_gen ht hP hle hπτ hqC hqY hs
      rcases hc' with hl | he
      · exact Lt.asymmY hfF hP hfP (ltB_iff.mp hl)
      · have : Lt (xiFirst π j q) (.Psi ξ ρ Y) := hfP
        unfold xiFirst at this
        rw [he] at this
        exact Lt.irrefl _ this
  | Psi ζ κ γ _ ihκ _ =>
    intro hτ hT hc hπτ
    have H := hτ.psi
    have hζ0 : ζ ≠ .zero := by
      rcases hT with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h⟩
      · cases e
      · cases e
      · cases e; exact h
    obtain ⟨hτC, hnτ⟩ := hc.up hρF hP hnρ hρC
    rcases inC_psi_iff.mp hτC with h | ⟨hκC, hζC, hγC, hγY⟩
    · exact absurd h hnτ
    have C := mctx_chain ht hπτ
    have hζF : WNF ζ := H.xiF
    rw [info_fam_psi]
    have e1 : famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) π (some (.Psi ξ ρ Y)) =
        mahloSeq κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums (some (.Psi ξ ρ Y)) := by unfold famSeq; rfl
    rw [e1]
    refine mahloSeq_seed_cases m κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums _
      (dlok_info γ H.aF) (dlok_info ζ H.xiF) (dlok_mdl (famDL_info κ H.piF))
      (dllt_sums (by have := size_le_of_mem_subs hπτ.subs; simp only [Tm.size] at this ⊢; omega))
      (dllt_mdl (by have := size_le_of_mem_subs hπτ.subs; simp only [Tm.size] at this ⊢; omega))
      H.piF (hπτ.snoc rfl) H.aF H.Ca rfl ?_ ?_ ?_
      (ihκ H.piF H.tgt (hc.snoc rfl) (hπτ.snoc rfl))
    · intro _ hl
      have hxF : WNF (.Psi .zero κ γ) := wnf_psi_zero_of hτ
      have hxπ : Lt (.Psi .zero κ γ) ρ := hltρ _ hxF
        (C.ltI .zero hxF (zero_lt hζ0) fun _ _ _ => inC_zero _ _)
      have hxC : inC (.Psi .zero κ γ) Y (.Psi ξ ρ Y) = true :=
        inC_psi_iff.mpr (Or.inr ⟨hκC, inC_zero _ _, hγC, hγY⟩)
      exact Lt.asymmY hxF hP (coll_psiY hP _ hxF hxC hxπ) (ltB_iff.mp hl)
    · intro h1 hs hl
      have hxF : WNF (.Psi (pred ζ) κ γ) :=
        C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hs) h1 (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
      have hxπ : Lt (.Psi (pred ζ) κ γ) ρ := hltρ _ hxF
        (C.ltI (pred ζ) hxF (pred_lt hζF hs) fun g d hT' => inC_pred_of hζF (C.hT g d hT').2.2.2.2.2.2.2)
      have hxC : inC (.Psi (pred ζ) κ γ) Y (.Psi ξ ρ Y) = true :=
        inC_psi_iff.mpr (Or.inr ⟨hκC, inC_pred_of hζF hζC, hγC, hγY⟩)
      exact Lt.asymmY hxF hP (coll_psiY hP _ hxF hxC hxπ) (ltB_iff.mp hl)
    · intro _ hs
      obtain ⟨hfF, hfP⟩ := idxFirst_lt_gen ht hP hle hπτ hκC hγC hγY hζC hζ0 hs
      refine ⟨fun hl => Lt.asymmY hfF hP hfP (ltB_iff.mp hl), fun he => ?_⟩
      have : Lt (idxFirst π κ γ ζ) (.Psi ξ ρ Y) := hfP
      unfold idxFirst at this
      rw [he] at this
      exact Lt.irrefl _ this



/-- 後者の引数の残りの形：`SuccResid7y` で、種の目標 `ρ` が床の目標より小さい -/
def SuccResid7z (m : Nat) (π X : Tm) : Prop :=
  ∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
    (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
    (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∧
    ¬ Carries m p (info (.Psi .zero π X)).seq ∧
    ∃ s ρ a, p = .Psi s ρ a ∧ ρ ≠ κ ∧ Chain ρ κ ∧ Lt ρ π

/-- 葉：`SuccResid37Or` で、残りの形を `SuccResid7z` に狭めたもの -/
def SuccResid38Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7z m π X → KeptOr m π X

theorem succResid37Or_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid38Or) : SuccResid37Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  obtain ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hfam, hc, s, ρ, a, hpe, hρκ, hch⟩ := hr
  have hρ' := hRF.psi.piF
  have hpm := (maxL_frt hRF hP).2.1
  have hpF : WNF p := hρ'.of_mem_subs (fr_spec hpm).1
  have hρF : WNF ρ := by subst hpe; exact hpF.psi.piF
  by_cases hlt : Lt ρ (.Psi ζ κ γ)
  · exact h m _ _ hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
      ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hfam, hc, s, ρ, a, hpe, hρκ, hch, hlt⟩
  · exfalso
    have hle : Le (.Psi ζ κ γ) ρ := le_of_not_ltY hρF hρ' hlt
    have hKF : WNF (.K m) := WNF.K' hm
    have hKπ : Lt (.K m) (.Psi ζ κ γ) :=
      lt_of_le_of_ltY hKF hRF hρ' (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
    have hpπ := (fr_spec hpm).2
    subst hpe
    rcases famSeq_chain_carries_le m hRF hpF hle κ hρ'.psi.piF hρ'.psi.tgt hch
        (Chain.step (Chain.refl κ)) with hc' | hdg
    · rw [← hfam] at hc'; exact hc hc'
    · rw [← hfam] at hdg
      exact hc (carries_of_diagSeed hm hBK hρ' hpF hpπ hKπ hdg)

/-- `LadderLB` への帰着（葉 218） -/
theorem ladderLB_of_leaves218 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid38Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves217 hI hD hS hSA hSD hSI hFL (succResid37Or_of (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
