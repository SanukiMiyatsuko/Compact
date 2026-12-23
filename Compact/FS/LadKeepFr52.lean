import Compact.FS.LadKeepFr51

/-!
# 前線の保存（52）：`Ψ^ξ_π(Y)` 以上の種の族の閉包

`famSeq_chain_carries` の種を一般にしたもの：種 `p` が `Ψ^ξ_π(Y)` 以上なら、`π` の鎖の上の目標の族の閉包は
種を運ぶか対角化。
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem famSeq_chain_carries_y (m : Nat) {π X ξ Y p : Tm} (ht : WNF (.Psi .zero π X)) (hP : WNF (.Psi ξ π Y))
    (hpF : WNF p) (hyp : Le (.Psi ξ π Y) p) :
    ∀ τ : Tm, WNF τ → IsTgt τ → Chain π τ →
      Carries m p (famSeq (info τ).fam π (some p)) ∨ DiagSeed π p (famSeq (info τ).fam π (some p)) := by
  have ab : ∀ x, WNF x → Lt x (.Psi ξ π Y) → ltB p x = true → False := fun x hxF hx hl =>
    Lt.asymmY hxF hpF (lt_of_lt_of_leY hxF hP hpF hx hyp) (ltB_iff.mp hl)
  have ae : ∀ x, WNF x → Lt x (.Psi ξ π Y) → x = p → False := fun x hxF hx he => by
    have := lt_of_lt_of_leY hxF hP hpF hx hyp
    rw [he] at this
    exact Lt.irrefl _ this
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
    have e1 : famSeq (.xi j q (info q).sums) π (some p) =
        mahloVK j q (info q).sums π (some p) := by unfold famSeq; rfl
    rw [e1]
    rcases mahloVK_seed_cases m j q (info q).sums π p (dlok_info q hqF)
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
        exact ab _ (WNF.K' (by omega)) hK (ltB_iff.mpr hl')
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
      exact ab _ hzF hzP hl
    · obtain ⟨hfF, hfP⟩ := xiFirst_lt hP hc hqC hqY hs
      rcases hc' with hl | he
      · exact ab _ hfF hfP hl
      · exact ae _ hfF hfP he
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
    have e1 : famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) π (some p) =
        mahloSeq κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums (some p) := by unfold famSeq; rfl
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
      exact ab _ hxF (coll_psiY hP _ hxF hxC hxπ) hl
    · intro h1 hs hl
      have hxF : WNF (.Psi (pred ζ) κ γ) :=
        C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hs) h1 (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
      have hxπ : Lt (.Psi (pred ζ) κ γ) π :=
        C.ltI (pred ζ) hxF (pred_lt hζF hs) fun g d hT' => inC_pred_of hζF (C.hT g d hT').2.2.2.2.2.2.2
      have hxC : inC (.Psi (pred ζ) κ γ) Y (.Psi ξ π Y) = true :=
        inC_psi_iff.mpr (Or.inr ⟨hκC, inC_pred_of hζF hζC, hγC, hγY⟩)
      exact ab _ hxF (coll_psiY hP _ hxF hxC hxπ) hl
    · intro _ hs
      obtain ⟨hfF, hfP⟩ := idxFirst_lt hP hc hκC hγC hγY hζC hζ0 hs
      exact ⟨fun hl => ab _ hfF hfP hl, fun he => ae _ hfF hfP he⟩

/-- 極限の引数の素の近似は、`LostFrPsiRest40` の仮定（素の近似・大きい共終数の調整・ずらし）で除かれる -/
theorem lim_plain_excluded {π X : Tm} (hw : WNF (.Psi .zero π X)) (hW0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    {s0 : SeqD}
    (h0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0)
    (he : (info (.Psi .zero π X)).seq = s0)
    (h1 : ∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none)
    (h9 : dom (lastT (info X).sums) ≠ .omega → ∀ c, WNF c → Lt c (lastT (info X).sums) →
      (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c)
    (h13 : ∀ s0 t, ¬ isSucc X = true →
      mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0 →
      (info (.Psi .zero π X)).seq = s0 → s0 = .shift t → False) : False := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info X).sums := ⟨_, rfl⟩
  have hr : lastS (info X).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hW0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands X).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have h0' := h0
  rw [← hpre_def, ← hR_def, hr] at h0'
  have hRI := seqI_all R hRN.1
  obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
  have hk := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  have hsum' : summands X = pre ++ R :: [] := hsum
  obtain ⟨c, adj, -, -, ⟨hs0e, -⟩ | ⟨hs0e, -⟩⟩ :=
    mkApp_psi (genPsi0 π) hw hsum' (seed_zero hw.psi.tgt.ne_zero hR0) hR1 hx0F hx0R hk h0'
  · by_cases hdR : dom R = .omega
    · apply h1 pre R hsum hdR
      rw [h0', he]
      rfl
    · apply h9 (by rw [← hR_def]; exact hdR) c adj.hF (by rw [← hR_def]; exact adj.hR)
      rw [he, hs0e, ← hpre_def, ← hR_def, hr]
  · exact h13 s0 _ hs h0 he hs0e

/-- 極限の引数で種 `p` の分割がなければ `X = p` -/
theorem lim_split_none_single {π X p : Tm} {s0 : SeqD} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hs : ¬ isSucc X = true) (hp : maxL (frB π X) = some p)
    (hs0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0)
    (hge : ¬ ltB p s0.first = true) (hsp : splitGtD p (info X).sums = none) : X = p := by
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have hpF := (wnf_of_maxL_frB hXF hp).1
  have hpL := lim_seed_from_last ht hX0 hs hp hs0 hge
  have hsum := summands_pre_last hX0
  have hLm : lastT (info X).sums ∈ summands X := by rw [hsum]; simp
  have hLF := (summands_WNF _ hXF _ hLm).1
  have hle := le_last_of_fr hπF hLF hpF hpL
  have hall := split_none_all_p hXF hX0 hpF hle hsp
  have hpre := lim_pre_false ht hX0 hs hp hs0 hge
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hself : p ∈ fr π p := mem_fr_self (fr_shape hpX) (fr_spec hpX).2
  have hsing : summands X = [p] := by
    cases hpe : preT (info X).sums with
    | nil =>
      rw [hsum, hpe, hall _ hLm]; rfl
    | cons s rest =>
      exfalso
      have hsm : s ∈ preT (info X).sums := by rw [hpe]; exact List.mem_cons_self
      have hsX : s ∈ summands X := by rw [hsum]; exact List.mem_append_left _ hsm
      exact hpre s hsm (by rw [hall s hsX]; exact hself)
  have e := ofSummands_summands X hXF
  rw [hsing] at e
  exact e.symm

/-- 極限の引数で分割のない族の閉包：`Ψ^0_π(p[0])` が素の近似の 0 番目なら、前線が保たれるか対角化 -/
theorem lostFr_famNone {m : Nat} {π X p : Tm} {s0 : SeqD} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hp : maxL (frB π X) = some p)
    (hs0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0)
    (hge : ¬ ltB p s0.first = true) (hsp : splitGtD p (info X).sums = none)
    (he : (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p))
    (hy0 : s0.first = .Psi .zero π (fund p .zero)) :
    KeptFr m (.Psi .zero π X) ∨ DiagSeed π p (info (.Psi .zero π X)).seq := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hXp := lim_split_none_single hRF hX0 hs hp hs0 hge hsp
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF := (wnf_of_maxL_frB hXF hp).1
  have hpπ : Lt p π := (fr_spec hpX).2
  have hyF : WNF (.Psi .zero π (fund p .zero)) := by
    rw [← hy0]; exact (plain_first_wnf hRF hX0 hs hs0).1
  have hyp : ¬ Lt p (.Psi .zero π (fund p .zero)) := by
    rw [← hy0]; intro h'; exact hge (ltB_iff.mpr h')
  have hlR : m < lev π := by
    have : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    simpa only [lev] using this
  have hsub := fr_pi_sub_seed hm hpF (fr_shape hpX) hyF hyp hpπ hlR
  rcases famSeq_chain_carries_y m hRF hyF hpF (le_of_not_ltY hpF hyF hyp) π hπF hRF.psi.tgt (Chain.refl π)
    with hc | hc
  · rw [← he] at hc
    refine Or.inl (keptFr_of_carries hd hR0 hc ?_)
    intro f hf
    rcases (mem_fr_psi_K hRK).mp hf with h' | h' | h'
    · simp [fr] at h'
    · exact hsub f h'
    · rw [hXp] at h'; exact h'
  · rw [← he] at hc
    exact Or.inr hc

end RTKA.Fund
