import Compact.FS.LadKeepFr41

/-! 目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）の前線の最大 `p` が素の近似の最初の項以上なら、`p` は `ζ` の最後の加数の前線にある。 -/

namespace RTKA.Fund

open Tm W

theorem psi_seed_from_last {ζ κ γ X p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hζ0 : ζ ≠ .zero)
    (hs : ¬ isSucc ζ = true) (hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p)
    (hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true) : p ∈ fr (.Psi ζ κ γ) (lastT (info ζ).sums) := by
  have hρ := ht.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hγF := hPρ.aF
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) X) → u ≠ .Psi .zero (.Psi ζ κ γ) X → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hc : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain ht hc
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, hsum, -, -, hR, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, -, -, -, -, -⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by rcases hP₀ with h | h <;> exact h
  subst e0
  rw [hz₀] at hfF hge
  have hltπ : Lt (.Psi (approx pre .zero x₀) κ γ) (.Psi ζ κ γ) := by rw [← hz₀]; exact o0.ltπ
  have hfP := hfF.psi
  have hfκ : Lt (.Psi (approx pre .zero x₀) κ γ) κ := lt_psi_targetY hfF
  have hρκ : Lt (.Psi ζ κ γ) κ := lt_psi_targetY hρ
  -- `x ∈ C(γ, first)` なら `x` の前線（`π` について）の元は `first` 未満
  have key : ∀ x, WNF x → inC x γ (.Psi (approx pre .zero x₀) κ γ) = true → p ∈ fr (.Psi ζ κ γ) x → False := by
    intro x hx hC hpx
    have h0 := inC_mono_d hfF hρ (Or.inr hltπ) hx hC
    have hpC := (inC_frY hx hρ hfF hγF hγF h0 (Or.inr hltπ) (Or.inl rfl)).mp hC p hpx
    obtain ⟨hpsub, hpπ⟩ := fr_spec hpx
    have hpF := hx.of_mem_subs hpsub
    exact hge (ltB_iff.mpr (coll_psiY hfF p hpF hpC (lt_transY hpF hρ hκF hpπ hρκ)))
  have hpX : p ∈ fr (.Psi ζ κ γ) (.Psi ζ κ γ) := by have := maxL_mem hP; rwa [frB_eq_fr] at this
  rw [fr, if_neg (Lt.irrefl _), List.mem_append, List.mem_append] at hpX
  rcases hpX with (hpX | hpX) | hpX
  · obtain ⟨s, hs', hps⟩ := (mem_fr_iff hζF).mp hpX
    rw [hsum, List.mem_append, List.mem_singleton] at hs'
    rcases hs' with hs' | rfl
    · exfalso
      have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hζF
      have hpreN := nfl_append_left hN
      have hyF : WNF (nsum x₀ .zero) := wnf_nsum hx₀F WNF.zero
      have hAF := hfP.xiF
      have hsA : s ∈ summands (approx pre .zero x₀) := by
        show s ∈ summands (oadd (ofSummands pre) (nsum x₀ .zero))
        rw [summands_oadd_pre hpreN hyF (head_le_pre (rest := []) hN hyF hyR)]
        exact List.mem_append_left _ hs'
      have hsF := (summands_WNF _ hζF _ (by rw [hsum]; exact List.mem_append_left _ hs')).1
      have hAC : inC (approx pre .zero x₀) γ (.Psi (approx pre .zero x₀) κ γ) = true :=
        inC_of_fr_lt hAF hκF hfF hγF hγF hfP.Cxi (Or.inr hfκ) (Or.inl rfl) (fun w hw => FWOrder.k2s hfF w hw)
      exact key s hsF (inC_of_mem_summands hAF hAC hsA) hps
    · rw [hR]; exact hps
  · exact (key κ hκF (inC_of_fr_lt hκF hκF hfF hγF hγF hfP.Cpi (Or.inr hfκ) (Or.inl rfl)
      (fun w hw => FWOrder.k2t hfF w hw)) hpX).elim
  · exact (key γ hγF (inC_of_fr_lt hγF hκF hfF hγF hγF hfP.Ca (Or.inr hfκ) (Or.inl rfl)
      (fun w hw => FWOrder.k2 hfF w hw)) hpX).elim

/-- 目標 `Ψ^ζ_κ(γ)`、`X - 1` 無効：前線の最大を種とするのは `ζ` が極限で `κ` への挿入のときだけ -/
theorem psi_false_cases3 {ζ κ γ X σ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true)
    (hv : validR (.Psi ζ κ γ) (pred X) = false) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ) :
    GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero ∨
      (¬ isSucc ζ = true ∧ ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧
        (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums) ∨
      isSucc ζ = true ∧ (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)) := by
  have hπF := ht.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  have he0 : (info (.Psi .zero (.Psi ζ κ γ) X)).seq =
      mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) := by
    rw [info_seq_psi0, cs_fam ht hs hv, info_fam_psi]; unfold famSeq; rfl
  have hcand : isSucc ζ = true →
      maxO (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) (.Psi (pred ζ) κ γ) = .Psi (pred ζ) κ γ := by
    intro hs'
    cases hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
    | none => rfl
    | some p => simp [maxO, ltB_iff.mpr (maxL_frB_lt_psi_pred hπF hs' hP)]
  have hins : isSucc ζ = true →
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) (.Psi (pred ζ) κ γ) γ (info γ).sums →
      GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero ∨
      (¬ isSucc ζ = true ∧ ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧
        (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums) ∨
      isSucc ζ = true ∧ (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)) := by
    intro hζs he
    have G := insG_psi ht hXe (wnf_psi_pred_of hπF hζs) (fun m f h => fr_pred_of_succ hζF hζs h)
    rcases insMG_cases G he hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨hζs, h⟩))
  by_cases h1 : ζ = .one
  · have hζs : isSucc ζ = true := by rw [h1]; rfl
    have hz : pred ζ = .zero := by rw [h1]; rfl
    have hc := hcand hζs
    rw [hz] at hc
    exact hins hζs (by rw [he0]; unfold mahloSeq; rw [if_pos h1, hc, hz])
  by_cases hζs : isSucc ζ = true
  · have hc := hcand hζs
    cases hsp : splitPosD (.Psi ζ κ γ) (info ζ).sums.dropLast with
    | none => exact hins hζs (by rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hc])
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      cases hm : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r (.Psi (pred ζ) κ γ) .zero with
      | none => exact hins hζs (by rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hc, hm])
      | some s =>
        exact Or.inl (psiIdx_genform ht hXe hζs hsp hm
          (by rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hc, hm]) hd)
  · have hs0 := mkApp_idx_zero (Tm.Psi ζ κ γ) κ γ (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) Tm.zero
    have hs1 := mkApp_idx_zero (Tm.Psi ζ κ γ) κ γ (preT (info ζ).sums) (lastT (info ζ).sums)
      (.shift (lastS (info ζ).sums)) Tm.zero
    cases hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
    | none =>
      right; left
      rw [he0, hP]; unfold mahloSeq; rw [if_neg h1, if_neg hζs]; simp only [hs0]; rfl
    | some p =>
      by_cases hl : ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero).first = true
      · right; left
        rw [he0, hP]; unfold mahloSeq; rw [if_neg h1, if_neg hζs]; simp only [hs0, Option.getD]; rw [if_pos hl]
      by_cases hf : (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero).first = p
      · left
        exact psiShift_genform ht hXe (by
          rw [he0, hP]; unfold mahloSeq; rw [if_neg h1, if_neg hζs]; simp only [hs0, hs1, Option.getD]
          rw [if_neg hl, if_pos hf]) hd
      cases hsp : splitGtD p (info ζ).sums with
      | none =>
        right; right; left
        refine ⟨hζs, p, rfl, ?_⟩
        rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero with
        | none =>
          right; right; left
          refine ⟨hζs, p, rfl, ?_⟩
          rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp, hm]
        | some s =>
          obtain ⟨e, hPR⟩ := mkApp_noTgt rfl hm
          left
          have hes : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = s := by
            rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp, hm]
          have hζ0 : ζ ≠ .zero := fun e0 => by subst e0; simp [info, splitGtD] at hsp
          have hpF := (wnf_of_maxL_frB hπF hP).1
          have hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by
            unfold s0Of; rw [hs0]; exact hl
          have hpL := psi_seed_from_last ht hζ0 hζs hP hge
          have hsum := summands_pre_last hζ0
          have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [hsum]; simp
          have hLF := (summands_WNF _ hζF _ hLm).1
          have hle := le_last_of_fr hπF hLF hpF hpL
          obtain ⟨restL, hsumR, hall, hpR, hr'⟩ := split_rest_p hζF hζ0 hpF hle hsp
          subst hr'
          have hRm : R ∈ summands ζ := by rw [hsumR]; simp
          have hRp := (summands_WNF _ hζF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          rw [hes, e]
          refine ⟨ζ, pre, R, (info R).seq, restL, p, .zero, _, .idx κ γ, ⟨rfl, fun _ => rfl⟩, hζF, ?_, hsumR,
            ?_, WNF.zero, zero_lt hR0, hpF, hpR, fun _ => rfl, ?_, rfl⟩
          · have := size_le_of_mem_summands ζ R hRm; simp only [Tm.size]; omega
          · intro m _ _ s' hs' f hf
            rw [hall s' hs'] at hf; exact hf
          · intro m f hm1 hLK hf
            have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h =>
              hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
            rcases (mem_fr_psi0_K hLK).mp hf with h | h
            · rcases (mem_fr_psi_K hπK).mp h with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))
            · rw [hXe, fr_succT] at h
              exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))


/-- 葉：`BigKeepRest17` で、目標 `Ψ`（添字が極限）の前線の最大を種とするのは `κ` への挿入だけ -/
def BigKeepRest18 : Prop :=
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
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest15` で、目標 `Ψ`（添字が極限）の前線の最大を種とするのは `κ` への挿入だけ -/
def BigKeepKRest16 : Prop :=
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
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums) →
    BigKeepKAt (.Psi .zero π X)

theorem psi_hyp5 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  subst e
  rcases psi_false_cases3 ht hs hv hd with g | pl | b | ⟨hζs, hf⟩
  · exact absurd g hg
  · have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
    exact absurd pl (h3 ζ κ γ rfl hXe)
  · exact b
  · exact (famL5' ht hs hv hd hζs hf hg).elim

theorem bigKeepRest17_of_18 (h : BigKeepRest18) : BigKeepRest17 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp5 h3 h7)

theorem bigKeepKRest15_of_16 (h : BigKeepKRest16) : BigKeepKRest15 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp5 h3 h7)

theorem ladderLB_of_leaves162 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest18) (hBK : BigKeepKRest16)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves161 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest17_of_18 hB) (bigKeepKRest15_of_16 hBK) hFM

end RTKA.Fund
