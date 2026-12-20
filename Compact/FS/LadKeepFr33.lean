import Compact.FS.LadKeepFr32

/-! 共終数が正則項の崩壊の列の形（極限の引数）：素の近似とそのずらしは一般形。 -/

namespace RTKA.Fund

open Tm W

theorem kAdj_big_lt {τ ceil σ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD}
    (hd : r.dom = .big σ) (hl : ltB σ ceil = true) : kAdj τ ceil g pre R r = .zero := by
  unfold kAdj
  rw [hd]
  cases σ <;> simp [hl]

theorem csv_big_lt {τ ceil σ P k : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD}
    (hd : r.dom = .big σ) (hl : ltB σ ceil = true) : canonSecondValid τ ceil g pre R r P k = false := by
  unfold canonSecondValid
  rw [hd]
  cases σ <;> simp [hl]

/-- 共終数が `ceil` 未満の正則項の `mkApp`（目標あり）：出力は調整 `c < R` つきの `app` -/
theorem mkApp_big_lt {ceil τ σ R P : Tm} {g : Gen} {pre : List Tm} {r s : SeqD} (hg : g.tgt? = some τ)
    (hτF : WNF τ) (hRF : WNF R) (hRp : isPrincipal R = true) (hR1 : R ≠ .one)
    (hd : r.dom = .big σ) (hl : ltB σ ceil = true) (h : mkApp ceil g pre R r P .zero = some s) :
    ∃ c, s = .app ceil g pre R r P c ∧ WNF c ∧ Lt c R := by
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
  unfold mkApp at h
  split at h
  · cases h
  rw [hg] at h
  dsimp only at h
  rw [kAdj_big_lt hd hl] at h
  cases htl : tailRaw (argR? τ) pre with
  | none =>
    rw [htl] at h
    exact ⟨.zero, (Option.some.inj h).symm, WNF.zero, zero_lt hR0⟩
  | some rt =>
    rw [htl] at h
    dsimp only at h
    obtain ⟨q, -, -, hrtF⟩ := tailRaw_some hτF htl
    by_cases hle : leB R rt = true
    · rw [ite_eq_left hle] at h; cases h
    rw [ite_eq_right hle] at h
    have hrtL : Lt rt R := by
      apply lt_of_gtY hRF hrtF
      rw [leB_iff] at hle
      simpa using hle
    split at h
    · exact ⟨.zero, (Option.some.inj h).symm, WNF.zero, zero_lt hR0⟩
    rw [csv_big_lt hd hl] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    refine ⟨_, h.symm, ?_⟩
    rw [oadd_zero]
    rcases adjC_spec2 τ (fun c => combine g pre (oadd c .zero) P r.first) rt with ⟨k, hk⟩ | ⟨hk, -⟩
    · rw [hk]
      have hN := nfl_summands hrtF
      obtain ⟨hT, hle'⟩ := ofSummands_take_le hN k
      rw [ofSummands_summands rt hrtF] at hle'
      have hcF := wnf_ofSummands hT
      exact ⟨hcF, lt_of_le_of_ltY hcF hrtF hRF hle' hrtL⟩
    · rw [hk]
      exact ⟨succT_WNF hrtF, succT_lt_prin hRp hR1 hRF hrtF hrtL⟩

/-- `mkApp` の出力（`app` かそのずらし）の共終数が正則項なら、`r` の共終数は `ceil` 未満の同じ項 -/
theorem mkApp_dom_big_lt {ceil R P c σ : Tm} {g : Gen} {pre : List Tm} {r s : SeqD}
    (h : mkApp ceil g pre R r P c = some s) (hd : s.dom = .big σ) : r.dom = .big σ ∧ ltB σ ceil = true := by
  obtain ⟨c', e | e⟩ := mkApp_form h
  · exact app_big_dom' e hd
  · subst e
    exact app_big_dom' (s := .app ceil g pre R r P c') rfl hd

/-- 目標 `π`・`X`（`Y = X`）の生成 `psi0 π` の近似の被覆 -/
theorem hcov_psi0 {π X : Tm} : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) →
    f ∈ fr (.K m) X ∨ f ∈ fr (.K m) (.zero : Tm) ∨ ∀ Z, ¬ Lt (Gen.ap (.psi0 π) Z) (.K m) →
      f ∈ fr (.K m) (Gen.ap (.psi0 π) Z) := by
  intro m f _ hLK hf
  rcases (mem_fr_psi0_K hLK).mp hf with h | h
  · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi0_K hZ).mpr (Or.inl h))
  · exact Or.inl h

/-- 極限の引数の素の近似（ずらしを含む）は、共終数が正則項なら一般形 -/
theorem plain_genform {π X σ : Tm} {r : SeqD} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hr : r = lastS (info X).sums ∨ r = .shift (lastS (info X).sums))
    (he : (info (.Psi .zero π X)).seq =
      (mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) r .zero .zero).getD .none)
    (hd : dom (.Psi .zero π X) = .big σ) : GenForm π X (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  cases hm : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) r .zero .zero with
  | none => rw [he, hm] at hd'; cases hd'
  | some s =>
    rw [he, hm] at hd' ⊢
    simp only [Option.getD] at hd' ⊢
    obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
    have hsum := summands_pre_last hX0
    have hLm : lastT (info X).sums ∈ summands X := by rw [hsum]; simp
    obtain ⟨hLF, hLp⟩ := summands_WNF _ hXF _ hLm
    have hrs : lastS (info X).sums = (info (lastT (info X).sums)).seq := lastS_coh (coh_sums X)
    have hrdom : r.dom = dom (lastT (info X).sums) := by
      rcases hr with rfl | rfl
      · rw [hrs]; rfl
      · show (lastS (info X).sums).dom = _
        rw [hrs]; rfl
    have hdL : dom (lastT (info X).sums) = .big σ := hrdom ▸ hrd
    have hL1 : lastT (info X).sums ≠ .one := fun e => by
      have := one_lt_of_big hLF hdL; rw [e] at this; exact Lt.irrefl _ this
    have hL0 : lastT (info X).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
    obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hπF hLF hLp hL1 hrd hl hm
    refine ⟨X, preT (info X).sums, lastT (info X).sums, r, [], .zero, c, π, .psi0 π,
      ⟨hrdom, ?_⟩, hXF, ?_, hsum, ?_, hcF, hcL, WNF.zero, zero_lt hL0, fun _ => rfl, hcov_psi0, rfl⟩
    · intro ξ
      rcases hr with rfl | rfl
      · rw [hrs]
      · show (lastS (info X).sums).big ξ = _
        rw [hrs]
    · have := lastT_size X; simp only [Tm.size]; omega
    · intro _ _ _ _ h; cases h

/-- 極限の引数の、種の挿入の分割（種つきの近似）は、後ろの加数の前線が種に入るなら一般形 -/
theorem seededL_genform {π X p R σ : Tm} {pre : List Tm} {r s : SeqD} (ht : WNF (.Psi .zero π X))
    (hpF : WNF p) (hsp : splitGtD p (info X).sums = some (pre, R, r))
    (hm : mkApp π (.psi0 π) pre R r p .zero = some s) (he : (info (.Psi .zero π X)).seq = s)
    (hd : dom (.Psi .zero π X) = .big σ)
    (hrest : ∀ rest, summands X = pre ++ R :: rest → ∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hXF ⟨[], by simp⟩ hsp
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hRm : R ∈ summands X := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hXF _ hRm
  subst hr
  have hR1 : R ≠ .one := fun e => by
    have := one_lt_of_big hRF hrd; rw [e] at this; exact Lt.irrefl _ this
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hπF hRF hRp hR1 hrd hl hm
  refine ⟨X, pre, R, (info R).seq, rest, p, c, π, .psi0 π, ⟨rfl, fun _ => rfl⟩, hXF, ?_, hsum,
    fun m _ _ => hrest rest hsum m, hcF, hcL, hpF, hpR, fun _ => rfl, ?_, rfl⟩
  · have := size_le_of_mem_summands X R hRm; simp only [Tm.size]; omega
  · intro m f hm hLK hf
    rcases hcov_psi0 m f hm hLK hf with h | h | h
    · exact Or.inl h
    · simp [fr] at h
    · exact Or.inr (Or.inr h)

/-- 塞がった挿入の Mahlo 型の近似（目標 `π` 自身、`Y` の最後の加数）は一般形 -/
theorem deadL_genform {π X Y p σ : Tm} {s : SeqD} (ht : WNF (.Psi .zero π X)) (hYF : WNF Y) (hY0 : Y ≠ .zero)
    (hYX : (∀ m f, f ∈ fr (.K m) X → f ∈ fr (.K m) Y)) (hYs : (lastT (info Y).sums).size ≤ X.size)
    (hm : mkApp π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hπF := ht.psi.piF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hsum := summands_pre_last hY0
  have hLm : lastT (info Y).sums ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hYF _ hLm
  have hrs : lastS (info Y).sums = (info (lastT (info Y).sums)).seq := lastS_coh (coh_sums Y)
  have hdL : dom (lastT (info Y).sums) = .big σ := by show (info (lastT (info Y).sums)).seq.dom = _; rw [← hrs]; exact hrd
  have hL1 : lastT (info Y).sums ≠ .one := fun e => by
    have := one_lt_of_big hLF hdL; rw [e] at this; exact Lt.irrefl _ this
  have hL0 : lastT (info Y).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hπF hLF hLp hL1 hrd hl hm
  refine ⟨Y, preT (info Y).sums, lastT (info Y).sums, lastS (info Y).sums, [], .zero, c, π, .mahlo p π,
    ⟨by rw [hrs]; rfl, fun ξ => by rw [hrs]⟩, hYF, by simp only [Tm.size]; omega, hsum, ?_, hcF, hcL,
    WNF.zero, zero_lt hL0, fun _ => rfl, ?_, rfl⟩
  · intro _ _ _ _ h; cases h
  · intro m f _ hLK hf
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
    · exact Or.inl (hYX m f h)

/-- 塞がった挿入（極限の引数）は、一般形か族の閉包 -/
theorem deadSeqL_cases {π X p σ : Tm} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (he : (info (.Psi .zero π X)).seq = deadSeq π (info π).fam π p (info X).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
  by_cases hi : idxOK π p = true
  · cases hm : mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero with
    | none => right; rw [he]; unfold deadSeq; simp [hi, hm]
    | some s =>
      left
      have he' : (info (.Psi .zero π X)).seq = s := by rw [he]; unfold deadSeq; simp [hi, hm]
      exact deadL_genform ht ht.psi.aF hX0 (fun _ _ h => h) (lastT_size X) hm he' hd
  · right; rw [he]; unfold deadSeq; simp [hi]

/-- 種の挿入の分割で、後ろの加数の前線が種に入らない場合 -/
def SeedRestBad (π X : Tm) (s : SeqD) : Prop :=
  ∃ p pre R r, maxL (frB π X) = some p ∧ splitGtD p (info X).sums = some (pre, R, r) ∧
    mkApp π (.psi0 π) pre R r p .zero = some s ∧
    ¬ (∀ rest, summands X = pre ++ R :: rest → ∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p)

/-- 極限の引数（共終数が正則項）の列は、一般形か、後ろの加数が種に入らない分割か、族の閉包 -/
theorem limit_cases {π X σ : Tm} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨ SeedRestBad π X (info (.Psi .zero π X)).seq ∨
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
  have hXF := ht.psi.aF
  have he0 : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0, cs_lim ht hX0 hs]
  rcases limitSeq_cases (πf := (info π).fam) rfl rfl with h | h | ⟨p, hp, h⟩
  · rw [h] at he0
    exact Or.inl (plain_genform ht hX0 (Or.inl rfl) he0 hd)
  · rw [h] at he0
    exact Or.inl (plain_genform ht hX0 (Or.inr rfl) he0 hd)
  rw [h] at he0
  have hpF := (wnf_of_maxL_frB hXF hp).1
  have hdead : (info (.Psi .zero π X)).seq = deadSeq π (info π).fam π p (info X).sums →
      GenForm π X (info (.Psi .zero π X)).seq ∨ SeedRestBad π X (info (.Psi .zero π X)).seq ∨
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
    intro hD
    rcases deadSeqL_cases ht hX0 hD hd with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr ⟨p, hp, h'⟩)
  cases hsp : splitGtD p (info X).sums with
  | none =>
    right; right
    exact ⟨p, hp, by rw [he0]; unfold insertAtL; simp [hsp]⟩
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    by_cases hc : (!ltB p (lastT (info X).sums) && idxOK π p) = true
    · exact hdead (by rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_pos hc])
    cases hm : mkApp π (.psi0 π) pre R r p .zero with
    | none =>
      exact hdead (by rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_neg hc, hm])
    | some s =>
      have he' : (info (.Psi .zero π X)).seq = s := by
        rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_neg hc, hm]
      by_cases hr : ∀ rest, summands X = pre ++ R :: rest → ∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p
      · exact Or.inl (seededL_genform ht hpF hsp hm he' hd hr)
      · exact Or.inr (Or.inl ⟨p, pre, R, r, hp, hsp, he' ▸ hm, hr⟩)

/-- 葉：`BigKeepRest8` で、極限の引数は後ろの加数が種に入らない分割か族の閉包だけ -/
def BigKeepRest9 : Prop :=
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
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest6` で、極限の引数は後ろの加数が種に入らない分割か族の閉包だけ -/
def BigKeepKRest7 : Prop :=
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
    BigKeepKAt (.Psi .zero π X)

theorem limit_hyp {π X : Tm} (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      SeedRestBad π X (info (.Psi .zero π X)).seq ∨
        ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
  intro hs hX0 ht ⟨σ, hd⟩
  rcases limit_cases ht hX0 hs hd with h | h | h
  · exact absurd h hg
  · exact Or.inl h
  · exact Or.inr h

theorem bigKeepRest8_of_9 (h : BigKeepRest9) : BigKeepRest8 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 (limit_hyp h7)

theorem bigKeepKRest6_of_7 (h : BigKeepKRest7) : BigKeepKRest6 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 (limit_hyp h7)

theorem ladderLB_of_leaves153 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest9) (hBK : BigKeepKRest7)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves152 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest8_of_9 hB) (bigKeepKRest6_of_7 hBK) hFM

end RTKA.Fund
