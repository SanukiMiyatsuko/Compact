import Compact.FS.LadKeepFr39

/-! 極限の引数で、引数の前線の最大 `p` が素の近似の最初の項以上なら、`p` は最後の加数の前線にある
（前の加数の前線は最初の項の引数の前線なので最初の項未満）。 -/

namespace RTKA.Fund

open Tm W

theorem lim_seed_from_last {π X p : Tm} {s0 : SeqD} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hl : ¬ isSucc X = true) (hP : maxL (frB π X) = some p)
    (hs0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0)
    (hge : ¬ ltB p s0.first = true) : p ∈ fr π (lastT (info X).sums) := by
  have hXF := ht.psi.aF
  have hsum := summands_pre_last hX0
  have hN : NFL (preT (info X).sums ++ [lastT (info X).sums]) := hsum ▸ nfl_summands hXF
  have hpX : p ∈ fr π X := by have := maxL_mem hP; rwa [frB_eq_fr] at this
  obtain ⟨s, hs, hps⟩ := (mem_fr_iff hXF).mp hpX
  rw [hsum, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exfalso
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
  · exact hps


theorem fr_ne_zero {R w : Tm} : ∀ {x : Tm}, w ∈ fr R x → w ≠ .zero
  | .zero, h | .one, h | .K _, h => by simp [fr] at h
  | .plus a b, h => by
    rw [fr, List.mem_append] at h
    rcases h with h | h
    · exact fr_ne_zero h
    · exact fr_ne_zero h
  | .Om a, h => by rw [fr] at h; exact fr_ne_zero h
  | .Xi m a, h => by
    rw [fr] at h
    split at h
    · rw [List.mem_singleton] at h; subst h; intro e; cases e
    · exact fr_ne_zero h
  | .Psi s k a, h => by
    rw [fr] at h
    split at h
    · rw [List.mem_singleton] at h; subst h; intro e; cases e
    · rw [List.mem_append, List.mem_append] at h
      rcases h with (h | h) | h
      · exact fr_ne_zero h
      · exact fr_ne_zero h
      · exact fr_ne_zero h

/-- 極限の引数の列の場合分け（種の分割では種が素の近似の最初の項以上） -/
theorem limitSeq_cases2 {π X : Tm} {πf : Fam} {s0 s1 : SeqD}
    (hs0 : (mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
      .none = s0)
    (hs1 : (mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (.shift (lastS (info X).sums)) .zero
      .zero).getD .none = s1) :
    limitSeq π πf π X (info X).sums none = s0 ∨ limitSeq π πf π X (info X).sums none = s1 ∨
      ∃ p, maxL (frB π X) = some p ∧ ¬ ltB p s0.first = true ∧
        limitSeq π πf π X (info X).sums none = insertAtL π πf π p (info X).sums := by
  unfold limitSeq
  dsimp only
  rw [hs0]
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  rw [hmo]
  cases hm : maxL (frB π X) with
  | none => exact Or.inl rfl
  | some p =>
    dsimp only
    by_cases h1 : ltB p s0.first = true
    · rw [if_pos h1]; exact Or.inl rfl
    rw [if_neg h1]
    by_cases h2 : s0.first = p
    · rw [if_pos h2, hs1]; exact Or.inr (Or.inl rfl)
    rw [if_neg h2]
    exact Or.inr (Or.inr ⟨p, rfl, h1, rfl⟩)


/-- 極限の引数の分割で、後ろの加数が種に入らないことはない -/
theorem seedRestBad_false {π X : Tm} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero) (hl : ¬ isSucc X = true)
    (hb : SeedRestBad π X (info (.Psi .zero π X)).seq) : False := by
  obtain ⟨p, pre, R, r, hP, hsp, hm, hbad⟩ := hb
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have hpF := (wnf_of_maxL_frB hXF hP).1
  have hpX : p ∈ fr π X := by have := maxL_mem hP; rwa [frB_eq_fr] at this
  have hp0 : p ≠ .zero := fr_ne_zero hpX
  have he0 : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0, cs_lim ht hX0 hl]
  obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp (mkApp_plain_ne_none hXF hX0 ht.psi π (lastS (info X).sums))
  obtain ⟨s1, hs1⟩ := Option.ne_none_iff_exists'.mp
    (mkApp_plain_ne_none hXF hX0 ht.psi π (.shift (lastS (info X).sums)))
  -- 列は種 `p` を持つ
  obtain ⟨c, hc⟩ := mkApp_form2 hm
  have hnotZ : ∀ (pre' : List Tm) R' r' c' (s' : SeqD),
      mkApp π (.psi0 π) pre' R' r' .zero c' = some s' → (info (.Psi .zero π X)).seq ≠ s' := by
    intro pre' R' r' c' s' hm' e
    obtain ⟨c'', hc'⟩ := mkApp_form2 hm'
    rcases hc with e1 | ⟨e1, -⟩ <;> rcases hc' with e2 | ⟨e2, -⟩
    · have h := e1.symm.trans (e.trans e2)
      injection h with _ _ _ _ _ hp; exact hp0 hp
    · have h := e1.symm.trans (e.trans e2); cases h
    · have h := e1.symm.trans (e.trans e2); cases h
    · have h := e1.symm.trans (e.trans e2)
      injection h with h'
      injection h' with _ _ _ _ _ hp; exact hp0 hp
  rcases limitSeq_cases2 (πf := (info π).fam) (s0 := s0) (s1 := s1) (by rw [hs0]; rfl) (by rw [hs1]; rfl)
    with h | h | ⟨p', hp', hge, -⟩
  · exact hnotZ _ _ _ _ _ hs0 (he0.trans h)
  · exact hnotZ _ _ _ _ _ hs1 (he0.trans h)
  rw [hP] at hp'; cases hp'
  have hpL := lim_seed_from_last ht hX0 hl hP hs0 hge
  have hsum := summands_pre_last hX0
  have hLm : lastT (info X).sums ∈ summands X := by rw [hsum]; simp
  have hLF := (summands_WNF _ hXF _ hLm).1
  have hle := le_last_of_fr hπF hLF hpF hpL
  obtain ⟨restL, hsumR, hall, -, -⟩ := split_rest_p hXF hX0 hpF hle hsp
  apply hbad
  intro rest hrest m s hs f hf
  rw [hsumR] at hrest
  have := List.append_cancel_left hrest
  injection this with _ e
  subst e
  rw [hall s hs] at hf
  exact hf


/-- 葉：`BigKeepRest15` で、極限の引数は族の閉包だけ -/
def BigKeepRest16 : Prop :=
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
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest13` で、極限の引数は族の閉包だけ -/
def BigKeepKRest14 : Prop :=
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
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest15_of_16 (h : BigKeepRest16) : BigKeepRest15 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7
    (fun hl hX0 ht hd => (h8 hl hX0 ht hd).resolve_left (seedRestBad_false ht hX0 hl)) h9 h10 h11

theorem bigKeepKRest13_of_14 (h : BigKeepKRest14) : BigKeepKRest13 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7
    (fun hl hX0 ht hd => (h8 hl hX0 ht hd).resolve_left (seedRestBad_false ht hX0 hl)) h9 h10 h11

theorem ladderLB_of_leaves160 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest16) (hBK : BigKeepKRest14)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves159 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest15_of_16 hB) (bigKeepKRest13_of_14 hBK) hFM

end RTKA.Fund
