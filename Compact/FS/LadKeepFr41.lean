import Compact.FS.LadKeepFr40

/-! 目標 `Ξ_j(q)` の前線の最大を種とする場合：後者の `q` では種は `Ξ_j(q-1)` 未満で使われず、
極限の `q` では種は最後の加数の前線にあって、分割の後ろの加数は全て種なので一般形。 -/

namespace RTKA.Fund

open Tm W

/-- 目標 `Ξ_j(q)`（`q` 後者）の前線の元は `Ξ_j(q - 1)` 未満 -/
theorem xi_fr_lt_pred {j : Nat} {q p : Tm} (hρ : WNF (.Xi j q)) (hs : isSucc q = true) (hq1 : q ≠ .one)
    (hp : p ∈ fr (.Xi j q) (.Xi j q)) : Lt p (.Xi j (pred q)) := by
  obtain ⟨hj, hqF, -, -, -⟩ := hρ.xi
  have hcF : WNF (.Xi j (pred q)) := wnf_xi_pred_of hρ hs hq1
  have hcρ := xi_lt_xi_pred hρ hs
  have hpqF := wnf_pred hqF
  rw [fr, if_neg (Lt.irrefl _)] at hp
  obtain ⟨s, hs', hps⟩ := (mem_fr_iff hqF).mp hp
  have hsq : summands q = summands (pred q) ++ [.one] := by
    rw [summands_eq_dropLast_one hs, summands_pred_sums hqF, ← info_sums_fst, List.map_dropLast]
  rw [hsq, List.mem_append, List.mem_singleton] at hs'
  rcases hs' with hs' | rfl
  · have hsF := (summands_WNF _ hpqF _ hs').1
    have h1 : inC s (pred q) (.Xi j (pred q)) = true := inC_of_mem_summands hpqF (inC_arg_xi hcF) hs'
    have h0 : inC s (pred q) (.Xi j q) = true := inC_mono_d hcF hρ (Or.inr hcρ) hsF h1
    have hpC := (inC_frY hsF hρ hcF hpqF hpqF h0 (Or.inr hcρ) (Or.inl rfl)).mp h1 p hps
    obtain ⟨hpsub, hpπ⟩ := fr_spec hps
    have hpF := hsF.of_mem_subs hpsub
    have hπK : Lt (.Xi j q) (.K j) := (lt_K_iffY hρ hj).mpr (by simp [lev])
    exact coll_xi0 hcF p hpF hpC (lt_transY hpF hρ (WNF.K' hj) hpπ hπK)
  · simp [fr] at hps

/-- 目標 `Ξ_j(q)`（`q` 極限）：前線の最大が素の近似の最初の項以上なら、最後の加数の前線にある -/
theorem xi_seed_from_last {j : Nat} {q p X : Tm} (ht : WNF (.Psi .zero (.Xi j q) X)) (hs : ¬ isSucc q = true)
    (hP : maxL (frB (.Xi j q) (.Xi j q)) = some p)
    (hge : ¬ ltB p (s0X (.Xi j q) j q).first = true) : p ∈ fr (.Xi j q) (lastT (info q).sums) := by
  have hρ := ht.psi.piF
  obtain ⟨hj, hqF, hq0, -, -⟩ := hρ.xi
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi j q) X) → u ≠ .Psi .zero (.Xi j q) X → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hc : Chain (.Xi j q) (.Xi j q) := .refl _
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
  obtain ⟨pre, R, hsum, hR1', hpre, hR, -, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hyF, hx₀F, hx₀R, -, -, -, -, -⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by rcases hP₀ with h | h <;> exact h
  subst e0
  have hpX : p ∈ fr (.Xi j q) (.Xi j q) := by have := maxL_mem hP; rwa [frB_eq_fr] at this
  rw [fr, if_neg (Lt.irrefl _)] at hpX
  obtain ⟨s, hs', hps⟩ := (mem_fr_iff hqF).mp hpX
  rw [hsum, List.mem_append, List.mem_singleton] at hs'
  rcases hs' with hs' | rfl
  · exfalso
    have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
    have hpreN := nfl_append_left hN
    have hpreF := wnf_ofSummands hpreN
    have hyF' : WNF (nsum .one (nsum .zero x₀)) := wnf_nsum WNF.one (wnf_nsum WNF.zero hx₀F)
    have hRm : R ∈ summands q := by rw [hsum]; simp
    obtain ⟨hRF, hRp⟩ := summands_WNF _ hqF _ hRm
    have hR0 : Lt .zero R := zero_lt (fun e => by rw [e] at hRp; cases hRp)
    have hyR : Lt (nsum .one (nsum .zero x₀)) R := by
      have hR1 : Lt .one R := by
        rcases le_of_not_ltY hRF WNF.one (fun h => by
          rw [lt_oneY hRF h] at hRp; cases hRp) with e | h
        · exact absurd e.symm hR1'
        · exact h
      exact nsum_lt_prin WNF.one (wnf_nsum WNF.zero hx₀F) hRp hR1 (nsum_lt_prin WNF.zero hx₀F hRp hR0 hx₀R)
    have hfF : WNF (.Xi j (xA .one pre .zero x₀)) := by rw [← hz₀]; exact hyF
    have hAF := hfF.xi.2.1
    have hltπ : Lt (.Xi j (xA .one pre .zero x₀)) (.Xi j q) := by rw [← hz₀]; exact o0.ltπ
    have hsA : s ∈ summands (xA .one pre .zero x₀) := by
      show s ∈ summands (oadd (ofSummands pre) (nsum .one (nsum .zero x₀)))
      rw [summands_oadd_pre hpreN hyF' (head_le_pre (rest := []) hN hyF' hyR)]
      exact List.mem_append_left _ hs'
    have hsF := (summands_WNF _ hqF _ (by rw [hsum]; exact List.mem_append_left _ hs')).1
    have hsC : inC s (xA .one pre .zero x₀) (.Xi j (xA .one pre .zero x₀)) = true :=
      inC_of_mem_summands hAF (inC_arg_xi hfF) hsA
    have h0 := inC_mono_d hfF hρ (Or.inr hltπ) hsF hsC
    have hpC := (inC_frY hsF hρ hfF hAF hAF h0 (Or.inr hltπ) (Or.inl rfl)).mp hsC p hps
    obtain ⟨hpsub, hpπ⟩ := fr_spec hps
    have hpF := hsF.of_mem_subs hpsub
    have hπK : Lt (.Xi j q) (.K j) := (lt_K_iffY hρ hj).mpr (by simp [lev])
    have hlt := coll_xi0 hfF p hpF hpC (lt_transY hpF hρ (WNF.K' hj) hpπ hπK)
    rw [hz₀] at hge
    exact hge (ltB_iff.mpr hlt)
  · rw [hR]; exact hps

theorem xi_false_cases2 {j : Nat} {q X σ : Tm} (ht : WNF (.Psi .zero (.Xi j q) X)) (hs : isSucc X = true)
    (hv : validR (.Xi j q) (pred X) = false) (hd : dom (.Psi .zero (.Xi j q) X) = .big σ) :
    GenForm (.Xi j q) X (info (.Psi .zero (.Xi j q) X)).seq ∨
      (info (.Psi .zero (.Xi j q) X)).seq = .app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
        (lastS (info q).sums) .zero .one := by
  have hπF := ht.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hpe : pred X = q := pred_eq_arg ht hs hv rfl
  have hXe : X = succT q := by rw [← hpe, succT_pred ht.psi.aF hs]
  have he0 : (info (.Psi .zero (.Xi j q) X)).seq =
      mahloVK j q (info q).sums (.Xi j q) (maxL (frB (.Xi j q) (.Xi j q))) := by
    rw [info_seq_psi0, cs_fam ht hs hv, info_fam_xi]; unfold famSeq; rfl
  have hd' : (info (.Psi .zero (.Xi j q) X)).seq.dom = .big σ := hd
  have htow : ∀ t, (info (.Psi .zero (.Xi j q) X)).seq ≠ .tower t := fun t e => by
    rw [e] at hd'; cases hd'
  by_cases hq1 : q = .one
  · exfalso
    apply htow (maxO (maxL (frB (.Xi j q) (.Xi j q))) (floorLev j))
    rw [he0]; unfold mahloVK; simp [hq1]
  by_cases hqs : isSucc q = true
  · cases hsp : splitPosD (.Xi j q) (info q).sums.dropLast with
    | none =>
      exfalso
      apply htow (maxO (maxL (frB (.Xi j q) (.Xi j q))) (.Xi j (pred q)))
      rw [he0]; unfold mahloVK; simp [hq1, hqs, hsp]
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      cases hm : mkApp (.Xi j q) (.xi j) pre R r (maxO (maxL (frB (.Xi j q) (.Xi j q))) (.Xi j (pred q))) .zero with
      | none =>
        exfalso
        apply htow (maxO (maxL (frB (.Xi j q) (.Xi j q))) (.Xi j (pred q)))
        rw [he0]; unfold mahloVK; simp [hq1, hqs, hsp, hm]
      | some s =>
        have he : (info (.Psi .zero (.Xi j q) X)).seq = s := by
          rw [he0]; unfold mahloVK; simp [hq1, hqs, hsp, hm]
        cases hP : maxL (frB (.Xi j q) (.Xi j q)) with
        | none =>
          rw [hP] at hm
          exact Or.inl (xiSucc_genform ht hXe hqs hq1 hsp hm he hd)
        | some p =>
          rw [hP] at hm
          by_cases hl : ltB p (.Xi j (pred q)) = true
          · have e : maxO (some p) (.Xi j (pred q)) = .Xi j (pred q) := by simp [maxO, hl]
            rw [e] at hm
            exact Or.inl (xiSucc_genform ht hXe hqs hq1 hsp hm he hd)
          · exfalso
            have hpm : p ∈ fr (.Xi j q) (.Xi j q) := by have := maxL_mem hP; rwa [frB_eq_fr] at this
            exact hl (ltB_iff.mpr (xi_fr_lt_pred hπF hqs hq1 hpm))
  · cases hP : maxL (frB (.Xi j q) (.Xi j q)) with
    | none =>
      right
      rw [he0, hP]; unfold mahloVK; simp [hq1, hqs]
    | some p =>
      by_cases hl : ltB p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = true
      · right
        rw [he0, hP]; unfold mahloVK; simp [hq1, hqs, hl]
      by_cases hf : (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = p
      · left
        have hq0 : q ≠ .zero := by
          intro e; subst e; simp [isSucc, summands] at hqs
          exact absurd (show WNF (.Xi j .zero) from hπF) (by
            intro h'; have := h'.xi.2.2.1; exact this rfl)
        exact xiShift_genform ht hXe hq0 (by
          rw [he0, hP]; unfold mahloVK; rw [if_neg hq1, if_neg hqs]; dsimp only; rw [if_neg hl, if_pos hf]) hd
      cases hsp : splitGtD p (info q).sums with
      | none =>
        exfalso
        apply htow p
        rw [he0, hP]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp (.Xi j q) (.xi j) pre R r p .zero with
        | none =>
          exfalso
          apply htow p
          rw [he0, hP]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp, hm]
        | some s =>
          obtain ⟨e, hPR⟩ := mkApp_noTgt rfl hm
          left
          have hes : (info (.Psi .zero (.Xi j q) X)).seq = s := by
            rw [he0, hP]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp, hm]
          have hq0 : q ≠ .zero := hπF.xi.2.2.1
          have hpF := (wnf_of_maxL_frB hπF hP).1
          have hpL := xi_seed_from_last ht hqs hP hl
          have hsum := summands_pre_last hq0
          have hLm : lastT (info q).sums ∈ summands q := by rw [hsum]; simp
          have hLF := (summands_WNF _ hqF _ hLm).1
          have hle := le_last_of_fr hπF hLF hpF hpL
          obtain ⟨restL, hsumR, hall, hpR, hr'⟩ := split_rest_p hqF hq0 hpF hle hsp
          subst hr'
          have hRm : R ∈ summands q := by rw [hsumR]; simp
          have hRp := (summands_WNF _ hqF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          rw [hes, e]
          refine ⟨q, pre, R, (info R).seq, restL, p, .zero, _, .xi j, ⟨rfl, fun _ => rfl⟩, hqF, ?_, hsumR,
            ?_, WNF.zero, zero_lt hR0, hpF, hpR, fun _ => rfl, ?_, rfl⟩
          · have := size_le_of_mem_summands q R hRm; simp only [Tm.size]; omega
          · intro m _ _ s' hs' f hf
            rw [hall s' hs'] at hf; exact hf
          · intro m f hm1 hLK hf
            have hπK : ¬ Lt (.Xi j q) (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
            rcases (mem_fr_psi0_K hLK).mp hf with h | h
            · exact Or.inl ((mem_fr_xi_K hπK).mp h)
            · rw [hXe, fr_succT] at h; exact Or.inl h


/-- 葉：`BigKeepRest16` から目標 `Ξ` の前線の最大を種とする場合を除く（起きない） -/
def BigKeepRest17 : Prop :=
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
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest14` から目標 `Ξ` の前線の最大を種とする場合を除く（起きない） -/
def BigKeepKRest15 : Prop :=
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
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) →
    BigKeepKAt (.Psi .zero π X)

theorem xi_hyp_false {π X : Tm} (h2 : ∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c := by
  intro j q e hs hv ht ⟨σ, hd⟩
  subst e
  exfalso
  rcases xi_false_cases2 ht hs hv hd with g | pl
  · exact hg g
  · have hpe : pred X = q := pred_eq_arg ht hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred ht.psi.aF hs]
    exact h2 j q rfl hXe pl

theorem bigKeepRest16_of_17 (h : BigKeepRest17) : BigKeepRest16 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _ h11
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h11

theorem bigKeepKRest14_of_15 (h : BigKeepKRest15) : BigKeepKRest14 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _ h11
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h11

theorem ladderLB_of_leaves161 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest17) (hBK : BigKeepKRest15)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves160 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest16_of_17 hB) (bigKeepKRest14_of_15 hBK) hFM

end RTKA.Fund
