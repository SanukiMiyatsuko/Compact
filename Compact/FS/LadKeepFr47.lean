import Compact.FS.LadKeepFr46

/-! 極限の引数 `X` の前線の最大 `p` を種とする族の閉包：分割がなければ `X = p`（加数がひとつ）。 -/

namespace RTKA.Fund

open Tm W

theorem lim_pre_false {π X p : Tm} {s0 : SeqD} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hl : ¬ isSucc X = true) (_hP : maxL (frB π X) = some p)
    (hs0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0)
    (hge : ¬ ltB p s0.first = true) :
    ∀ s, s ∈ preT (info X).sums → p ∈ fr π s → False := by
  have hXF := ht.psi.aF
  have hsum := summands_pre_last hX0
  have hN : NFL (preT (info X).sums ++ [lastT (info X).sums]) := hsum ▸ nfl_summands hXF
  intro s hs hps
  · 
    have hL1 : lastT (info X).sums ≠ .one := fun e => by
      apply hl; apply isSucc_of_one_mem hXF; rw [hsum, e]; simp
    have hL0 : lastT (info X).sums ≠ .zero := fun e => by
      have := hN.1 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)); rw [e] at this; cases this.2
    have hrs : lastS (info X).sums = (info (lastT (info X).sums)).seq := lastS_coh (coh_sums X)
    rw [hrs] at hs0
    obtain ⟨k, x, Q, hQ, hfirst, hkF, hxF, -, hkxL⟩ :=
      app_first_gen ht (rest := []) hsum (seed_zero ht.psi.tgt.ne_zero hL0) hL1 hs0
    have hQ0 : Q = .zero := by rcases hQ with h | ⟨h, -⟩ <;> exact h
    subst hQ0
    have hyF : WNF (oadd k x) := wnf_oadd hkF hxF
    rw [nsum_zero _ hyF] at hfirst
    have hfF : WNF s0.first := by
      have := (plain_first_wnf ht hX0 hl (by rw [hrs]; exact hs0)).1; exact this
    rw [hfirst] at hfF hge
    have hpreN := nfl_append_left hN
    have hsA : s ∈ summands (oadd (ofSummands (preT (info X).sums)) (oadd k x)) := by
      rw [summands_oadd_pre hpreN hyF (head_le_pre (rest := []) hN hyF hkxL)]
      exact List.mem_append_left _ hs
    have hAF := hfF.psi.aF
    have hpA : p ∈ fr π (oadd (ofSummands (preT (info X).sums)) (oadd k x)) := (mem_fr_iff hAF).mpr ⟨s, hsA, hps⟩
    exact hge (ltB_iff.mpr (FWOrder.k2 hfF p hpA))


/-- 極限の引数の族の閉包は、`X = p` か、分割のある塞がった挿入から -/
theorem limit_hyp5 {π X : Tm} (hg : ¬ GenForm2 π X (info (.Psi .zero π X)).seq) :
    ¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, maxL (frB π X) = some p ∧ (summands X = [p] ∨ ∃ t, splitGtD p (info X).sums = some t) ∧
        (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
  intro hs hX0 ht ⟨σ, hd⟩
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have he0 : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0, cs_lim ht hX0 hs]
  obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp (mkApp_plain_ne_none hXF hX0 ht.psi π (lastS (info X).sums))
  rcases limitSeq_cases2 (πf := (info π).fam) (s0 := s0) (s1 := _) (by rw [hs0]; rfl) rfl with h | h | ⟨p, hp, hge, h⟩
  · rw [h] at he0
    exact absurd (plain_genform ht hX0 (Or.inl rfl) (by rw [he0, hs0]; rfl) hd).to2 hg
  · rw [h] at he0
    exact absurd (plain_genform ht hX0 (Or.inr rfl) he0 hd).to2 hg
  rw [h] at he0
  have hpF := (wnf_of_maxL_frB hXF hp).1
  have hdead : (info (.Psi .zero π X)).seq = deadSeq π (info π).fam π p (info X).sums →
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
    intro hD
    rcases deadSeqL_cases ht hX0 hD hd with h' | h'
    · exact absurd h'.to2 hg
    · exact h'
  refine ⟨p, hp, ?_⟩
  cases hsp : splitGtD p (info X).sums with
  | none =>
    refine ⟨Or.inl ?_, by rw [he0]; unfold insertAtL; simp [hsp]⟩
    have hpL := lim_seed_from_last ht hX0 hs hp hs0 hge
    have hsum := summands_pre_last hX0
    have hLm : lastT (info X).sums ∈ summands X := by rw [hsum]; simp
    have hLF := (summands_WNF _ hXF _ hLm).1
    have hle := le_last_of_fr hπF hLF hpF hpL
    have hall := split_none_all_p hXF hX0 hpF hle hsp
    have hpre := lim_pre_false ht hX0 hs hp hs0 hge
    have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
    have hself : p ∈ fr π p := mem_fr_self (fr_shape hpX) (fr_spec hpX).2
    cases hpe : preT (info X).sums with
    | nil =>
      rw [hsum, hpe, hall _ hLm]; rfl
    | cons s rest =>
      exfalso
      have hsm : s ∈ preT (info X).sums := by rw [hpe]; exact List.mem_cons_self
      have hsX : s ∈ summands X := by rw [hsum]; exact List.mem_append_left _ hsm
      exact hpre s hsm (by rw [hall s hsX]; exact hself)
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    refine ⟨Or.inr ⟨_, rfl⟩, ?_⟩
    by_cases hc : (!ltB p (lastT (info X).sums) && idxOK π p) = true
    · exact hdead (by rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_pos hc])
    cases hm : mkApp π (.psi0 π) pre R r p .zero with
    | none =>
      exact hdead (by rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_neg hc, hm])
    | some s =>
      exfalso
      have he' : (info (.Psi .zero π X)).seq = s := by
        rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_neg hc, hm]
      by_cases hr : ∀ rest, summands X = pre ++ R :: rest → ∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p
      · exact hg (seededL_genform ht hpF hsp hm he' hd hr).to2
      · exact seedRestBad_false ht hX0 hs ⟨p, pre, R, r, hp, hsp, he' ▸ hm, hr⟩

/-- 葉：`BigKeepRest22` で、極限の引数の族の閉包は `X = p` か分割のある塞がった挿入から -/
def BigKeepRest23 : Prop :=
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
    ¬ GenForm2 π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, maxL (frB π X) = some p ∧ (summands X = [p] ∨ ∃ t, splitGtD p (info X).sums = some t) ∧
        (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest20` で、同上 -/
def BigKeepKRest21 : Prop :=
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
    ¬ GenForm2 π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, maxL (frB π X) = some p ∧ (summands X = [p] ∨ ∃ t, splitGtD p (info X).sums = some t) ∧
        (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest22_of_23 (h : BigKeepRest23) : BigKeepRest22 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 _ h9 h10
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 (limit_hyp5 h7) h9 h10

theorem bigKeepKRest20_of_21 (h : BigKeepKRest21) : BigKeepKRest20 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 _ h9 h10
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 (limit_hyp5 h7) h9 h10

theorem ladderLB_of_leaves167 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest23) (hBK : BigKeepKRest21)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves166 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest22_of_23 hB) (bigKeepKRest20_of_21 hBK) hFM

end RTKA.Fund
