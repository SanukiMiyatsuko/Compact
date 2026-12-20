import Compact.FS.LadKeepFr6

/-! 鎖の補題の一般化：値の上限 `π`（`R = Ψ^0_π(X)` の目標）と、種 `Ψ^ξ_ρ(Y)`（`π` の鎖の上の `ρ` が目標）。 -/

namespace RTKA.Fund

open Tm W

theorem Chain.trans {π ρ τ : Tm} (h1 : Chain π ρ) (h2 : Chain ρ τ) : Chain π τ := by
  induction h1 with
  | refl _ => exact h2
  | step _ ih => exact Chain.step (ih h2)

/-- 鎖の上の極限の `Ξ` の段：素の近似の 0 番目は種 `Ψ^ξ_ρ(Y)` 未満（値の上限は `π`） -/
theorem xiFirst_lt_gen {π X ξ ρ Y q : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hP : WNF (.Psi ξ ρ Y))
    (hπρ : Le π ρ) (hc : Chain π (.Xi m q))
    (hqC : inC q Y (.Psi ξ ρ Y) = true) (hqY : Lt q Y) (hs : ¬ isSucc q = true) :
    WNF (xiFirst π m q) ∧ Lt (xiFirst π m q) (.Psi ξ ρ Y) := by
  have hIH : ∀ u, u ∈ subs (.Psi .zero π X) → u ≠ .Psi .zero π X → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hπF := ht.psi.piF
  have hρF := hP.psi.piF
  have hρ : WNF (.Xi m q) := hc.wnf hπF
  have hqF := hρ.xi.2.1
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
  obtain ⟨pre, R, -, -, -, -, -, o⟩ := s0x_out ht hc hS hqs hqσ hρ.xi.2.2.1 hs
  have e : xiFirst π m q = (s0X π m q).first := rfl
  rw [e]
  obtain ⟨P', x, -, hy, hyF, -⟩ := o.form _ o.mem
  have hYF : WNF Y := hP.psi.aF
  have hltρ : ∀ v, WNF v → Lt v π → Lt v ρ := fun v hv h => lt_of_lt_of_leY hv hπF hρF h hπρ
  have hfC := o.ubF Y (.Psi ξ ρ Y) hYF hP (zero_lt_of_lt hqF hYF hqY)
    (fun v hv hvπ hvC => coll_psiY hP v (hqF.of_mem_subs hv) hvC (hltρ v (hqF.of_mem_subs hv) hvπ))
    hqC hqY (inC_zero _ _)
  exact ⟨hyF, coll_psiY hP _ hyF hfC (hltρ _ hyF o.ltπ)⟩

/-- 鎖の上の極限の Mahlo 添字の段：素の近似の 0 番目は種 `Ψ^ξ_ρ(Y)` 未満（値の上限は `π`） -/
theorem idxFirst_lt_gen {π X ξ ρ Y ζ κ γ : Tm} (ht : WNF (.Psi .zero π X)) (hP : WNF (.Psi ξ ρ Y))
    (hπρ : Le π ρ) (hc : Chain π (.Psi ζ κ γ))
    (hκC : inC κ Y (.Psi ξ ρ Y) = true) (hγC : inC γ Y (.Psi ξ ρ Y) = true) (hγY : Lt γ Y)
    (hζC : inC ζ Y (.Psi ξ ρ Y) = true) (hζ0 : ζ ≠ .zero) (hs : ¬ isSucc ζ = true) :
    WNF (idxFirst π κ γ ζ) ∧ Lt (idxFirst π κ γ ζ) (.Psi ξ ρ Y) := by
  have hIH : ∀ u, u ∈ subs (.Psi .zero π X) → u ≠ .Psi .zero π X → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hπF := ht.psi.piF
  have hρF := hP.psi.piF
  have C := mctx_chain ht hc
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, -, -, -, -, -, o⟩ := s0_out C hSμ hμs hζ0 hs
  have e : idxFirst π κ γ ζ = (s0Of π κ γ ζ).first := rfl
  rw [e]
  obtain ⟨P', x, -, hy, hyF, -⟩ := o.form _ o.mem
  have hYF : WNF Y := hP.psi.aF
  have hγF : WNF γ := C.hYF
  have hζF : WNF ζ := C.hμF
  have hltρ : ∀ v, WNF v → Lt v π → Lt v ρ := fun v hv h => lt_of_lt_of_leY hv hπF hρF h hπρ
  have hfC := o.ubF Y (.Psi ξ ρ Y) hYF hP (zero_lt_of_lt hγF hYF hγY)
    (fun v hv hvπ hvC => coll_psiY hP v (hζF.of_mem_subs hv) hvC (hltρ v (hζF.of_mem_subs hv) hvπ))
    hκC hγC hγY hζC (inC_zero _ _)
  exact ⟨hyF, coll_psiY hP _ hyF hfC (hltρ _ hyF o.ltπ)⟩

/-- 鎖の上の族の閉包（種 `Ψ^ξ_ρ(Y)`、`ρ` は `π` の鎖の上、値の上限は `π`）は、種を運ぶか対角化 -/
theorem famSeq_chain_carries_gen (m : Nat) {π X ξ ρ Y : Tm} (ht : WNF (.Psi .zero π X)) (hP : WNF (.Psi ξ ρ Y))
    (hπρ : Chain π ρ) :
    ∀ τ : Tm, WNF τ → IsTgt τ → Chain ρ τ →
      Carries m (.Psi ξ ρ Y) (famSeq (info τ).fam π (some (.Psi ξ ρ Y))) ∨
        DiagSeed π (.Psi ξ ρ Y) (famSeq (info τ).fam π (some (.Psi ξ ρ Y))) := by
  have hπF : WNF π := ht.psi.piF
  have hρF : WNF ρ := hP.psi.piF
  have hYF : WNF Y := hP.psi.aF
  have hle : Le π ρ := hπρ.le hπF
  have hρC : inC ρ Y (.Psi ξ ρ Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
  have hnρ : ¬ Lt ρ (.Psi ξ ρ Y) := not_lt_of_leY hP hρF (Or.inr (lt_psi_targetY hP))
  have hltρ : ∀ v, WNF v → Lt v π → Lt v ρ := fun v hv h => lt_of_lt_of_leY hv hπF hρF h hle
  intro τ
  induction τ with
  | zero | one | K _ | plus _ _ _ _ =>
    intro _ hT _
    rcases hT with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, -⟩ <;> cases e
  | Om c _ =>
    intro _ _ _
    left
    show Carries m _ (famSeq .om π (some _))
    rw [famSeq]
    exact carries_mul
  | Xi j q _ =>
    intro hτ _ hc
    obtain ⟨hτC, hnτ⟩ := hc.up hρF hP hnρ hρC
    rcases inC_xi_iff.mp hτC with h | ⟨hqC, hqY⟩
    · exact absurd h hnτ
    have hqF : WNF q := hτ.xi.2.1
    rw [info_fam_xi]
    have e1 : famSeq (.xi j q (info q).sums) π (some (.Psi ξ ρ Y)) =
        mahloVK j q (info q).sums π (some (.Psi ξ ρ Y)) := by unfold famSeq; rfl
    rw [e1]
    rcases mahloVK_seed_cases m j q (info q).sums π (.Psi ξ ρ Y) (dlok_info q hqF)
      (dllt_sums (by have := size_le_of_mem_subs (hπρ.trans hc).subs; simp only [Tm.size] at this ⊢; omega)) with h | h | h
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
    · obtain ⟨hfF, hfP⟩ := xiFirst_lt_gen ht hP hle (hπρ.trans hc) hqC hqY hs
      rcases hc' with hl | he
      · exact Lt.asymmY hfF hP hfP (ltB_iff.mp hl)
      · have : Lt (xiFirst π j q) (.Psi ξ ρ Y) := hfP
        unfold xiFirst at this
        rw [he] at this
        exact Lt.irrefl _ this
  | Psi ζ κ γ _ ihκ _ =>
    intro hτ hT hc
    have H := hτ.psi
    have hζ0 : ζ ≠ .zero := by
      rcases hT with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h⟩
      · cases e
      · cases e
      · cases e; exact h
    obtain ⟨hτC, hnτ⟩ := hc.up hρF hP hnρ hρC
    rcases inC_psi_iff.mp hτC with h | ⟨hκC, hζC, hγC, hγY⟩
    · exact absurd h hnτ
    have C := mctx_chain ht (hπρ.trans hc)
    have hζF : WNF ζ := H.xiF
    rw [info_fam_psi]
    have e1 : famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) π (some (.Psi ξ ρ Y)) =
        mahloSeq κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums (some (.Psi ξ ρ Y)) := by unfold famSeq; rfl
    rw [e1]
    refine mahloSeq_seed_cases m κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums _
      (dlok_info γ H.aF) (dlok_info ζ H.xiF) (dlok_mdl (famDL_info κ H.piF))
      (dllt_sums (by have := size_le_of_mem_subs (hπρ.trans hc).subs; simp only [Tm.size] at this ⊢; omega))
      (dllt_mdl (by have := size_le_of_mem_subs (hπρ.trans hc).subs; simp only [Tm.size] at this ⊢; omega))
      H.piF ((hπρ.trans hc).snoc rfl) H.aF H.Ca rfl ?_ ?_ ?_
      (ihκ H.piF H.tgt (hc.snoc rfl))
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
      obtain ⟨hfF, hfP⟩ := idxFirst_lt_gen ht hP hle (hπρ.trans hc) hκC hγC hγY hζC hζ0 hs
      refine ⟨fun hl => Lt.asymmY hfF hP hfP (ltB_iff.mp hl), fun he => ?_⟩
      have : Lt (idxFirst π κ γ ζ) (.Psi ξ ρ Y) := hfP
      unfold idxFirst at this
      rw [he] at this
      exact Lt.irrefl _ this


/-- 葉：`LostFrPsiRest16` で、後者の引数・`X - 1` 無効・目標 Ψ の `ζ` が `1` か後者では対角化だけが残る -/
def LostFrPsiRest17 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagSeed π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagSeed π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        DiagSeed π x (info (.Psi .zero π X)).seq) →
    KeptOr m π X

theorem rest16_of_rest17 (h : LostFrPsiRest17) : LostFrPsiRest16 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6
  by_cases hC : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ ζ κ γ, π = .Psi ζ κ γ ∧
      ∃ x, WNF x ∧ ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some x)
  · obtain ⟨hs, hv, ζ, κ, γ, rfl, x, hxF, hx, he⟩ := hC
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    have hκF := hRF.psi.piF.psi.piF
    have hκt := hRF.psi.piF.psi.tgt
    obtain ⟨z, rfl⟩ : ∃ z, x = .Psi z κ γ := by
      rcases hx with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rcases famSeq_chain_carries_gen m hRF hxF (Chain.step (Chain.refl κ)) κ hκF hκt (Chain.refl κ) with hc | hc
    · rw [← he] at hc
      subst hXe
      exact Or.inl <| keptFr_of_carries hd hR0 hc (fr_R_psi_bound hRF hRK hm hxF hx)
    · rw [← he] at hc
      exact h m _ X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 fun _ _ ζ' κ' γ' e' => by
        cases e'; exact Or.inr ⟨_, hxF, hx, hc⟩
  · refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 fun hs hv ζ κ γ e => ?_
    rcases h6 hs hv ζ κ γ e with h' | ⟨x, hxF, hx, hc | hc⟩
    · exact Or.inl h'
    · exact absurd ⟨hs, hv, ζ, κ, γ, e, x, hxF, hx, hc⟩ hC
    · exact Or.inr ⟨x, hxF, hx, hc⟩

theorem ladderLB_of_leaves128 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest17) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves127 hI hD hS hSA hSD hSI hFL (rest16_of_rest17 hLP) hFM

end RTKA.Fund
