import Compact.FS.LadKeepFr34

/-! 共終数が正則項の崩壊の列の形（後者の引数で `X - 1` 無効、目標 `Ξ_j(q)`）：
`q` が後者で種が上限 `Ξ_j(q - 1)` のときの分割、`q` が極限のずらしは一般形。 -/

namespace RTKA.Fund

open Tm W

theorem mkApp_noTgt {ceil R P c : Tm} {g : Gen} {pre : List Tm} {r s : SeqD} (hg : g.tgt? = none)
    (h : mkApp ceil g pre R r P c = some s) : s = .app ceil g pre R r P c ∧ (P = .zero ∨ Lt P R) := by
  unfold mkApp at h
  split at h
  · cases h
  · rename_i hP
    rw [hg] at h
    refine ⟨(Option.some.inj h).symm, ?_⟩
    by_cases h0 : P = .zero
    · exact Or.inl h0
    · right
      apply ltB_iff.mp
      cases e : ltB P R
      · exact absurd ⟨h0, e⟩ hP
      · rfl

/-- 目標 `Ξ_j(q)`（`q` 後者）・引数 `q + 1`：種 `Ξ_j(q - 1)` の分割は一般形 -/
theorem xiSucc_genform {j : Nat} {q X σ R : Tm} {pre : List Tm} {r s : SeqD}
    (ht : WNF (.Psi .zero (.Xi j q) X)) (hX : X = succT q) (hqs : isSucc q = true) (hq1 : q ≠ .one)
    (hsp : splitPosD (.Xi j q) (info q).sums.dropLast = some (pre, R, r))
    (hm : mkApp (.Xi j q) (.xi j) pre R r (.Xi j (pred q)) .zero = some s)
    (he : (info (.Psi .zero (.Xi j q) X)).seq = s) (hd : dom (.Psi .zero (.Xi j q) X) = .big σ) :
    GenForm (.Xi j q) X (info (.Psi .zero (.Xi j q) X)).seq := by
  have hπF := ht.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hpF : WNF (.Xi j (pred q)) := wnf_xi_pred_of hπF hqs hq1
  obtain ⟨rfl, hPR⟩ := mkApp_noTgt rfl hm
  have hd' : (info (.Psi .zero (.Xi j q) X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, -⟩ := app_big_dom' rfl hd'
  obtain ⟨hr, hRF⟩ := dlok_splitPosD (dlok_dropLast (dlok_info q hqF)) hsp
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
  have hR0 : R ≠ .zero := fun e => by rw [e] at hrd; cases hrd
  have hPR' : Lt (.Xi j (pred q)) R := by
    rcases hPR with h | h
    · cases h
    · exact h
  refine ⟨q, pre, R, (info R).seq, rest.map Prod.fst ++ [.one], _, .zero, _, .xi j, ⟨rfl, fun _ => rfl⟩, hqF,
    ?_, hsq, ?_, WNF.zero, zero_lt hR0, hpF, hPR', fun _ => rfl, ?_, rfl⟩
  · have := size_le_of_mem_summands q R hRm; simp only [Tm.size]; omega
  · intro m hm1 hLK s hs f hf
    have hlR : m < lev (.Psi .zero (.Xi j q) X) := by
      apply Classical.byContradiction; intro hc
      exact hLK ((lt_K_iffY ht hm1).mpr (by omega))
    have hpK : ¬ Lt (.Xi j (pred q)) (.K m) := not_lt_K_of_lev hm1 hpF (by simpa [lev] using hlR)
    rcases List.mem_append.mp hs with hs | hs
    · have hsP : s ∈ summands (pred q) := by rw [hpq]; simp [hs]
      exact (mem_fr_xi_K hpK).mpr (fr_of_summand (wnf_pred hqF) hsP hf)
    · rw [List.mem_singleton] at hs; subst hs; simp [fr] at hf
  · intro m f hm1 hLK hf
    have hπK : ¬ Lt (.Xi j q) (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · exact Or.inl ((mem_fr_xi_K hπK).mp h)
    · rw [hX, fr_succT] at h; exact Or.inl h

/-- 目標 `Ξ_j(q)`（`q` 極限）・引数 `q + 1`：素の近似のずらしは一般形 -/
theorem xiShift_genform {j : Nat} {q X σ : Tm} (ht : WNF (.Psi .zero (.Xi j q) X)) (hX : X = succT q)
    (hq0 : q ≠ .zero)
    (he : (info (.Psi .zero (.Xi j q) X)).seq = .app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
      (.shift (lastS (info q).sums)) .zero .one)
    (hd : dom (.Psi .zero (.Xi j q) X) = .big σ) :
    GenForm (.Xi j q) X (info (.Psi .zero (.Xi j q) X)).seq := by
  have hπF := ht.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hd' : (info (.Psi .zero (.Xi j q) X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, -⟩ := app_big_dom' rfl hd'
  have hsum := summands_pre_last hq0
  have hLm : lastT (info q).sums ∈ summands q := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hqF _ hLm
  have hrs : lastS (info q).sums = (info (lastT (info q).sums)).seq := lastS_coh (coh_sums q)
  have hdL : dom (lastT (info q).sums) = .big σ := by
    show (info (lastT (info q).sums)).seq.dom = _; rw [← hrs]; exact hrd
  have hL0 : lastT (info q).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
  refine ⟨q, preT (info q).sums, lastT (info q).sums, .shift (lastS (info q).sums), [], .zero, .one, _, .xi j,
    ⟨by show (lastS (info q).sums).dom = _; rw [hrs]; rfl, fun ξ => by show (lastS (info q).sums).big ξ = _; rw [hrs]⟩,
    hqF, ?_, hsum, ?_, WNF.one, one_lt_of_big hLF hdL, WNF.zero, zero_lt hL0, fun _ => rfl, ?_, rfl⟩
  · have := lastT_size q; simp only [Tm.size]; omega
  · intro _ _ _ _ h; cases h
  · intro m f hm1 hLK hf
    have hπK : ¬ Lt (.Xi j q) (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · exact Or.inl ((mem_fr_xi_K hπK).mp h)
    · rw [hX, fr_succT] at h; exact Or.inl h

/-- 目標 `Ξ_j(q)`、`X - 1` 無効：共終数が正則項の列は、一般形か、素の近似か、目標の前線の最大 `p` を種とする分割 -/
theorem xi_false_cases {j : Nat} {q X σ : Tm} (ht : WNF (.Psi .zero (.Xi j q) X)) (hs : isSucc X = true)
    (hv : validR (.Xi j q) (pred X) = false) (hd : dom (.Psi .zero (.Xi j q) X) = .big σ) :
    GenForm (.Xi j q) X (info (.Psi .zero (.Xi j q) X)).seq ∨
      (info (.Psi .zero (.Xi j q) X)).seq = .app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
        (lastS (info q).sums) .zero .one ∨
      ∃ p, maxL (frB (.Xi j q) (.Xi j q)) = some p ∧
        ∃ pre R r c, (info (.Psi .zero (.Xi j q) X)).seq = .app (.Xi j q) (.xi j) pre R r p c := by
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
          · rw [maxO_some_of_not hl] at hm
            obtain ⟨e, -⟩ := mkApp_noTgt rfl hm
            exact Or.inr (Or.inr ⟨p, rfl, pre, R, r, .zero, he.trans e⟩)
  · cases hP : maxL (frB (.Xi j q) (.Xi j q)) with
    | none =>
      right; left
      rw [he0, hP]; unfold mahloVK; simp [hq1, hqs]
    | some p =>
      by_cases hl : ltB p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = true
      · right; left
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
          obtain ⟨e, -⟩ := mkApp_noTgt rfl hm
          right; right
          exact ⟨p, rfl, pre, R, r, .zero, by
            rw [he0, hP]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp, hm]; exact e⟩

/-- 葉：`BigKeepRest10` で、目標 `Ξ_j(q)`・`X - 1` 無効なら目標の前線の最大を種とする近似だけ -/
def BigKeepRest11 : Prop :=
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
      ∃ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest8` で、目標 `Ξ_j(q)`・`X - 1` 無効なら目標の前線の最大を種とする近似だけ -/
def BigKeepKRest9 : Prop :=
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
        ∃ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    BigKeepKAt (.Psi .zero π X)

theorem xi_hyp {π X : Tm} (h2 : ∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c := by
  intro j q e hs hv ht ⟨σ, hd⟩
  subst e
  rcases xi_false_cases ht hs hv hd with g | pl | b
  · exact absurd g hg
  · have hpe : pred X = q := pred_eq_arg ht hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred ht.psi.aF hs]
    exact absurd pl (h2 j q rfl hXe)
  · exact b

theorem bigKeepRest10_of_11 (h : BigKeepRest11) : BigKeepRest10 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (xi_hyp h2 h7)

theorem bigKeepKRest8_of_9 (h : BigKeepKRest9) : BigKeepKRest8 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (xi_hyp h2 h7)

theorem ladderLB_of_leaves155 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest11) (hBK : BigKeepKRest9)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves154 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest10_of_11 hB) (bigKeepKRest8_of_9 hBK) hFM

end RTKA.Fund
