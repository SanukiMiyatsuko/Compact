import Compact.FS.LadKeepFr38

/-! 目標の前線の最大は、目標の添字を一つ下げた崩壊 `Ψ^{ζ-1}_κ(γ)` 未満（`C` の閉包）。
したがって目標 `Ψ^ζ_κ(γ)`（`ζ` 後者）で前線の最大を種とする分割・挿入は起きない。 -/

namespace RTKA.Fund

open Tm W

/-- 目標 `π = Ψ^ζ_κ(γ)`（`ζ` 後者）の前線（`π` について）の元は `Ψ^{ζ-1}_κ(γ)` 未満 -/
theorem fr_tgt_lt_psi_pred {ζ κ γ p : Tm} (hπ : WNF (.Psi ζ κ γ)) (hs : isSucc ζ = true)
    (hp : p ∈ fr (.Psi ζ κ γ) (.Psi ζ κ γ)) : Lt p (.Psi (pred ζ) κ γ) := by
  have hP := hπ.psi
  have hcF : WNF (.Psi (pred ζ) κ γ) := wnf_psi_pred_of hπ hs
  have hC := hcF.psi
  have hcπ := psi_lt_psi_pred_idx hπ hs
  have hπκ : Lt (.Psi ζ κ γ) κ := lt_psi_targetY hπ
  have hcκ : Lt (.Psi (pred ζ) κ γ) κ := lt_psi_targetY hcF
  rw [fr, if_neg (Lt.irrefl _), List.mem_append, List.mem_append] at hp
  have key : ∀ x, WNF x → inC x γ (.Psi ζ κ γ) = true → inC x γ (.Psi (pred ζ) κ γ) = true →
      p ∈ fr (.Psi ζ κ γ) x → Lt p (.Psi (pred ζ) κ γ) := by
    intro x hx h0 h1 hpx
    have hpC := (inC_frY hx hπ hcF hP.aF hP.aF h0 (Or.inr hcπ) (Or.inl rfl)).mp h1 p hpx
    obtain ⟨hps, hpπ⟩ := fr_spec hpx
    exact coll_psiY hcF p (hx.of_mem_subs hps) hpC (lt_transY (hx.of_mem_subs hps) hπ hP.piF hpπ hπκ)
  rcases hp with (hp | hp) | hp
  · refine key ζ hP.xiF ?_ ?_ hp
    · exact inC_of_fr_lt hP.xiF hP.piF hπ hP.aF hP.aF hP.Cxi (Or.inr hπκ) (Or.inl rfl) (fun w hw => FWOrder.k2s hπ w hw)
    · have h := inC_of_fr_lt hC.xiF hC.piF hcF hC.aF hC.aF hC.Cxi (Or.inr hcκ) (Or.inl rfl)
        (fun w hw => FWOrder.k2s hcF w hw)
      have := inC_succT h
      rwa [succT_pred hP.xiF hs] at this
  · exact key κ hP.piF
      (inC_of_fr_lt hP.piF hP.piF hπ hP.aF hP.aF hP.Cpi (Or.inr hπκ) (Or.inl rfl) (fun w hw => FWOrder.k2t hπ w hw))
      (inC_of_fr_lt hC.piF hC.piF hcF hC.aF hC.aF hC.Cpi (Or.inr hcκ) (Or.inl rfl) (fun w hw => FWOrder.k2t hcF w hw)) hp
  · exact key γ hP.aF
      (inC_of_fr_lt hP.aF hP.piF hπ hP.aF hP.aF hP.Ca (Or.inr hπκ) (Or.inl rfl) (fun w hw => FWOrder.k2 hπ w hw))
      (inC_of_fr_lt hC.aF hC.piF hcF hC.aF hC.aF hC.Ca (Or.inr hcκ) (Or.inl rfl) (fun w hw => FWOrder.k2 hcF w hw)) hp

/-- 目標の前線の最大は `Ψ^{ζ-1}_κ(γ)` 未満 -/
theorem maxL_frB_lt_psi_pred {ζ κ γ p : Tm} (hπ : WNF (.Psi ζ κ γ)) (hs : isSucc ζ = true)
    (hp : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p) : Lt p (.Psi (pred ζ) κ γ) := by
  have := maxL_mem hp
  rw [frB_eq_fr] at this
  exact fr_tgt_lt_psi_pred hπ hs this

/-- 目標 `Ψ^ζ_κ(γ)`、`X - 1` 無効：前線の最大を種とする分割・挿入は `ζ` が極限のときだけ -/
theorem psi_false_cases2 {ζ κ γ X σ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true)
    (hv : validR (.Psi ζ κ γ) (pred X) = false) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ) :
    GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero ∨
      (¬ isSucc ζ = true ∧ ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧
        ((∃ pre R r, (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero) ∨
          (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums)) ∨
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
        ((∃ pre R r, (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero) ∨
          (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums)) ∨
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
      right; right; left
      refine ⟨hζs, p, rfl, ?_⟩
      cases hsp : splitGtD p (info ζ).sums with
      | none =>
        right
        rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero with
        | none =>
          right
          rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp, hm]
        | some s =>
          obtain ⟨e, -⟩ := mkApp_noTgt rfl hm
          left
          exact ⟨pre, R, r, by rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp, hm]; exact e⟩


/-- 葉：`BigKeepRest14` で、前線の最大を種とする目標 `Ψ` の場合は添字が後者でないときだけ -/
def BigKeepRest15 : Prop :=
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
      False) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest12` で、前線の最大を種とする目標 `Ψ` の場合は添字が後者でないときだけ -/
def BigKeepKRest13 : Prop :=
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
        False) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) →
    BigKeepKAt (.Psi .zero π X)

theorem psi_hyp4 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums) := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  subst e
  rcases psi_false_cases2 ht hs hv hd with g | pl | b | ⟨hζs, hf⟩
  · exact absurd g hg
  · have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
    exact absurd pl (h3 ζ κ γ rfl hXe)
  · exact b
  · exact (famL5' ht hs hv hd hζs hf hg).elim

theorem bigKeepRest14_of_15 (h : BigKeepRest15) : BigKeepRest14 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (psi_hyp4 h3 h7)

theorem bigKeepKRest12_of_13 (h : BigKeepKRest13) : BigKeepKRest12 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (psi_hyp4 h3 h7)

theorem ladderLB_of_leaves159 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest15) (hBK : BigKeepKRest13)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves158 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest14_of_15 hB) (bigKeepKRest12_of_13 hBK) hFM

end RTKA.Fund
