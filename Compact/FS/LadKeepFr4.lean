import Compact.FS.LadKeepFr3

/-! 族の閉包（種 `p = Ψ^ξ_π(Y)`）は、目標の鎖をたどって、種を運ぶか対角化になる。
各段の上限（`Ψ^0_κ(γ)`・`Ψ^{ζ-1}_κ(γ)`・`Ξ_j(q-1)`・`K_{j-1}`）と素の近似の 0 番目は種より小さい。 -/

namespace RTKA.Fund

open Tm W

/-- `Ξ_j(q - 1) < Ξ_j(q)` -/
theorem xi_pred_lt_xi {j : Nat} {q : Tm} (hρ : WNF (.Xi j q)) (hs : isSucc q = true) (h1 : q ≠ .one) :
    Lt (.Xi j (pred q)) (.Xi j q) := by
  have hqF : WNF q := hρ.xi.2.1
  have hy₁ : WNF (.Xi j (pred q)) := wnf_xi_pred_of hρ hs h1
  have hpF := wnf_pred hqF
  have hpq : Lt (pred q) q := pred_lt hqF hs
  refine (lt_xi_xi0 (fun e => Lt.irrefl _ (e ▸ hpq))).mpr (Or.inl ⟨hpq, ?_⟩)
  refine inC_of_fr (pred q) hy₁.xi.2.2.2.2 (fun v hv h => lt_transY (hpF.of_mem_subs hv) hpF hqF h hpq)
    (fun w hw => inC_of_lt_node (fr_node hw) (FWOrder.k2x hρ w ?_))
  have e := fr_succT (.K j) (pred q)
  rw [succT_pred hqF hs] at e
  rw [e]; exact hw

/-- Ψ の段の閉包：各上限が種に負けなければ、種を運ぶか対角化（次の段の族の閉包に帰着） -/
theorem mahloSeq_seed_cases (m : Nat) (κ : Tm) (κf : Fam) (ceil γ : Tm) (γs : DL) (ζ : Tm) (ζs : DL) (p : Tm)
    (hγs : DLok γs) (hζs : DLok ζs) (hκf : DLok κf.mdl) (hζl : DLlt ceil ζs) (hκl : DLlt ceil κf.mdl)
    (hκF : WNF κ) (hch : Chain ceil κ) (hγF : WNF γ) (hγC : inC γ γ κ = true) (hγe : γs = (info γ).sums)
    (h1 : ζ = .one → ¬ ltB p (.Psi .zero κ γ) = true)
    (h2 : ζ ≠ .one → isSucc ζ = true → ¬ ltB p (.Psi (pred ζ) κ γ) = true)
    (h3 : ζ ≠ .one → ¬ isSucc ζ = true →
      ¬ ltB p ((mkApp ceil (.idx κ γ) (preT ζs) (lastT ζs) (lastS ζs) .zero .zero).getD .none).first = true ∧
      ((mkApp ceil (.idx κ γ) (preT ζs) (lastT ζs) (lastS ζs) .zero .zero).getD .none).first ≠ p)
    (hrec : Carries m p (famSeq κf ceil (some p)) ∨ DiagSeed ceil p (famSeq κf ceil (some p))) :
    Carries m p (mahloSeq κ κf ceil γ γs ζ ζs (some p)) ∨ DiagSeed ceil p (mahloSeq κ κf ceil γ γs ζ ζs (some p)) := by
  have hins : ∀ q, q = p → Carries m p (insertAtM κ κf ceil q γ γs) ∨ DiagSeed ceil p (insertAtM κ κf ceil q γ γs) := by
    intro q e; subst e
    rcases insertAtM_cases m κ κf ceil q γ γs hγs hκf hκl hκF hch hγF hγC hγe with h | h | h
    · exact Or.inl h
    · rw [h]; exact hrec
    · exact Or.inr h
  unfold mahloSeq
  by_cases hz1 : ζ = .one
  · rw [if_pos hz1]
    exact hins _ (maxO_some_of_not (h1 hz1))
  rw [if_neg hz1]
  by_cases hs : isSucc ζ = true
  · rw [if_pos hs]
    have e := maxO_some_of_not (h2 hz1 hs)
    split
    · rename_i pre R r eS
      rw [e]
      split
      · rename_i s hm
        rcases mkApp_carries_or (m := m) hm (dlok_splitPosD (dlok_dropLast hζs) eS)
          (fun _ => hζl _ (List.dropLast_subset _ (mem_splitPosD eS))) (fun τ h => by simp [Gen.tgt?] at h) with h | h
        · exact Or.inl h
        · exact Or.inr h
      · exact hins _ rfl
    · exact hins _ e
  rw [if_neg hs]
  dsimp only
  obtain ⟨n1, n2⟩ := h3 hz1 hs
  rw [if_neg n1, if_neg n2]
  split
  · rename_i pre R r eS
    split
    · rename_i s hm
      rcases mkApp_carries_or (m := m) hm (dlok_splitGtD hζs eS) (fun _ => hζl _ (mem_splitGtD eS)) (fun τ h => by simp [Gen.tgt?] at h) with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact hins _ rfl
  · exact hins _ rfl

/-- 鎖の上の族の閉包（種 `Ψ^ξ_π(Y)`）は、種を運ぶか対角化 -/
theorem famSeq_chain_carries (m : Nat) {π X ξ Y : Tm} (ht : WNF (.Psi .zero π X)) (hP : WNF (.Psi ξ π Y)) :
    ∀ τ : Tm, WNF τ → IsTgt τ → Chain π τ →
      Carries m (.Psi ξ π Y) (famSeq (info τ).fam π (some (.Psi ξ π Y))) ∨
        DiagSeed π (.Psi ξ π Y) (famSeq (info τ).fam π (some (.Psi ξ π Y))) := by
  have hπF : WNF π := hP.psi.piF
  have hYF : WNF Y := hP.psi.aF
  have hπC : inC π Y (.Psi ξ π Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
  have hnπ : ¬ Lt π (.Psi ξ π Y) := not_lt_of_leY hP hπF (Or.inr (lt_psi_targetY hP))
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
    obtain ⟨hτC, hnτ⟩ := hc.up hπF hP hnπ hπC
    rcases inC_xi_iff.mp hτC with h | ⟨hqC, hqY⟩
    · exact absurd h hnτ
    have hqF : WNF q := hτ.xi.2.1
    rw [info_fam_xi]
    have e1 : famSeq (.xi j q (info q).sums) π (some (.Psi ξ π Y)) =
        mahloVK j q (info q).sums π (some (.Psi ξ π Y)) := by unfold famSeq; rfl
    rw [e1]
    rcases mahloVK_seed_cases m j q (info q).sums π (.Psi ξ π Y) (dlok_info q hqF)
      (dllt_sums (by have := size_le_of_mem_subs hc.subs; simp only [Tm.size] at this ⊢; omega)) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    exfalso
    rcases h with ⟨h1, hl⟩ | ⟨h1, hs, hl⟩ | ⟨h1, hs, hc'⟩
    · have hl' := ltB_iff.mp hl
      unfold floorLev at hl'
      by_cases hj : j ≤ 1
      · rw [if_pos hj] at hl'; exact not_lt_zero _ hl'
      · rw [if_neg hj] at hl'
        have hlev : lev (.Psi ξ π Y) = j := by
          have := hc.lev_eq; simp only [lev] at this ⊢; exact this
        have hK : Lt (.K (j - 1)) (.Psi ξ π Y) :=
          bot_ltY rfl (by rw [hlev]; simp only [lev]; omega) rfl rfl hP
        exact Lt.asymmY (WNF.K' (by omega)) hP hK hl'
    · have hzF : WNF (.Xi j (pred q)) := wnf_xi_pred_of hτ hs h1
      have hpF := wnf_pred hqF
      have hpq : Lt (pred q) q := pred_lt hqF hs
      have hzτ := xi_pred_lt_xi hτ hs h1
      have hzπ : Lt (.Xi j (pred q)) π := hc.lt_base hπF hzF hzτ fun g d hg _ _ hn hC => by
        rcases inC_xi_iff.mp hC with h' | ⟨h3, h4⟩
        · exact absurd h' hn
        · exact inC_xi_iff.mpr (Or.inr ⟨inC_pred_of hqF h3, lt_transY hpF hqF hg hpq h4⟩)
      have hzC : inC (.Xi j (pred q)) Y (.Psi ξ π Y) = true :=
        inC_xi_iff.mpr (Or.inr ⟨inC_pred_of hqF hqC, lt_transY hpF hqF hYF hpq hqY⟩)
      have hzP := coll_psiY hP _ hzF hzC hzπ
      exact Lt.asymmY hzF hP hzP (ltB_iff.mp hl)
    · obtain ⟨hfF, hfP⟩ := xiFirst_lt hP hc hqC hqY hs
      rcases hc' with hl | he
      · exact Lt.asymmY hfF hP hfP (ltB_iff.mp hl)
      · have : Lt (xiFirst π j q) (.Psi ξ π Y) := hfP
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
    obtain ⟨hτC, hnτ⟩ := hc.up hπF hP hnπ hπC
    rcases inC_psi_iff.mp hτC with h | ⟨hκC, hζC, hγC, hγY⟩
    · exact absurd h hnτ
    have C := mctx_chain ht hc
    have hζF : WNF ζ := H.xiF
    rw [info_fam_psi]
    have e1 : famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) π (some (.Psi ξ π Y)) =
        mahloSeq κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums (some (.Psi ξ π Y)) := by unfold famSeq; rfl
    rw [e1]
    refine mahloSeq_seed_cases m κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums _
      (dlok_info γ H.aF) (dlok_info ζ H.xiF) (dlok_mdl (famDL_info κ H.piF))
      (dllt_sums (by have := size_le_of_mem_subs hc.subs; simp only [Tm.size] at this ⊢; omega))
      (dllt_mdl (by have := size_le_of_mem_subs hc.subs; simp only [Tm.size] at this ⊢; omega))
      H.piF (hc.snoc rfl) H.aF H.Ca rfl ?_ ?_ ?_
      (ihκ H.piF H.tgt (hc.snoc rfl))
    · intro _ hl
      have hxF : WNF (.Psi .zero κ γ) := wnf_psi_zero_of hτ
      have hxπ : Lt (.Psi .zero κ γ) π :=
        C.ltI .zero hxF (zero_lt hζ0) fun _ _ _ => inC_zero _ _
      have hxC : inC (.Psi .zero κ γ) Y (.Psi ξ π Y) = true :=
        inC_psi_iff.mpr (Or.inr ⟨hκC, inC_zero _ _, hγC, hγY⟩)
      exact Lt.asymmY hxF hP (coll_psiY hP _ hxF hxC hxπ) (ltB_iff.mp hl)
    · intro h1 hs hl
      have hxF : WNF (.Psi (pred ζ) κ γ) :=
        C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hs) h1 (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
      have hxπ : Lt (.Psi (pred ζ) κ γ) π :=
        C.ltI (pred ζ) hxF (pred_lt hζF hs) fun g d hT' => inC_pred_of hζF (C.hT g d hT').2.2.2.2.2.2.2
      have hxC : inC (.Psi (pred ζ) κ γ) Y (.Psi ξ π Y) = true :=
        inC_psi_iff.mpr (Or.inr ⟨hκC, inC_pred_of hζF hζC, hγC, hγY⟩)
      exact Lt.asymmY hxF hP (coll_psiY hP _ hxF hxC hxπ) (ltB_iff.mp hl)
    · intro _ hs
      obtain ⟨hfF, hfP⟩ := idxFirst_lt hP hc hκC hγC hγY hζC hζ0 hs
      refine ⟨fun hl => Lt.asymmY hfF hP hfP (ltB_iff.mp hl), fun he => ?_⟩
      have : Lt (idxFirst π κ γ ζ) (.Psi ξ π Y) := hfP
      unfold idxFirst at this
      rw [he] at this
      exact Lt.irrefl _ this

/-- 葉：`LostFrPsiRest13` から目標 Ψ の族の閉包を除いたもの（後者の引数・`X - 1` 有効では対角化だけが残る） -/
def LostFrPsiRest14 : Prop :=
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
    KeptOr m π X

theorem rest13_of_rest14 (h : LostFrPsiRest14) : LostFrPsiRest13 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4
  by_cases hB : isSucc X = true ∧ validR π (pred X) = true
  · obtain ⟨z, hzF, hc⟩ := h4 hB.1 hB.2
    rcases hc with hD | ⟨ζ, κ, γ, hπ, he⟩
    · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, hD⟩
    · have hπF := hRF.psi.piF
      rcases famSeq_chain_carries m hRF hzF π hπF hRF.psi.tgt (Chain.refl π) with hc | hc
      · rw [← he] at hc
        exact Or.inl <| keptFr_of_carries hd hR0 hc (fr_sub_seed hm hRF hB.1 hRK hzF)
      · rw [← he] at hc
        exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, hc⟩
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun h1' h2' => absurd ⟨h1', h2'⟩ hB

theorem ladderLB_of_leaves125 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest14) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves124 hI hD hS hSA hSD hSI hFL (rest13_of_rest14 hLP) hFM

end RTKA.Fund
