import Compact.FS.LadKeepFr35

/-! 種 `p = Ψ^z_τ(Y')` の挿入（後者、目標 `τ`、値の上限 `π`）の一般化：`Ψ^0_π(X)` の前線が `Y'`・`p`・`τ` に入るなら、
分割の種つきの近似・塞がりの Mahlo 型・Mahlo 添字の閉包は一般形。 -/

namespace RTKA.Fund

open Tm W

/-- 種 `Ψ^z_τ(Y')` の前線は `τ`・`Y'` の前線を含む（`τ` の段が上限 `π` と同じ） -/
theorem fr_seedG {m : Nat} {π X z τ Y f : Tm} (ht : WNF (.Psi .zero π X)) (hpF : WNF (.Psi z τ Y))
    (hlev : lev τ = lev π) (hm : 1 ≤ m) (hLK : ¬ Lt (.Psi .zero π X) (.K m)) :
    (f ∈ fr (.K m) τ ∨ f ∈ fr (.K m) Y) → f ∈ fr (.K m) (.Psi z τ Y) := by
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY ht hm).mpr (by omega))
  have hpK : ¬ Lt (.Psi z τ Y) (.K m) := not_lt_K_of_lev hm hpF (by simp only [lev] at hlR ⊢; omega)
  intro h
  rcases h with h | h
  · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inl h))
  · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inr h))

/-- 一般化の前提 -/
structure InsG (π X z τ Y : Tm) : Prop where
  ht : WNF (.Psi .zero π X)
  hpF : WNF (.Psi z τ Y)
  hlev : lev τ = lev π
  hYs : Y.size < (Tm.Psi .zero π X).size
  hτs : τ.size < (Tm.Psi .zero π X).size
  hcov : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) →
    f ∈ fr (.K m) Y ∨ f ∈ fr (.K m) (.Psi z τ Y) ∨ f ∈ fr (.K m) τ

theorem seededG_genform {π X z τ Y σ R : Tm} {pre : List Tm} {r s : SeqD} (G : InsG π X z τ Y)
    (hsp : splitGtD (.Psi z τ Y) (info Y).sums = some (pre, R, r))
    (hm : mkApp π (.psi0 τ) pre R r (.Psi z τ Y) .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hτF := G.hpF.psi.piF
  have hYF := G.hpF.psi.aF
  obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hYF ⟨[], by simp⟩ hsp
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hRm : R ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hYF _ hRm
  subst hr
  have hR1 : R ≠ .one := fun e => by
    have := one_lt_of_big hRF hrd; rw [e] at this; exact Lt.irrefl _ this
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hτF hRF hRp hR1 hrd hl hm
  refine ⟨Y, pre, R, (info R).seq, rest, _, c, π, .psi0 τ, ⟨rfl, fun _ => rfl⟩, hYF, ?_, hsum,
    ?_, hcF, hcL, G.hpF, hpR, fun _ => G.hlev, ?_, rfl⟩
  · have := size_le_of_mem_summands Y R hRm; have := G.hYs; omega
  · intro m hm1 hLK s hs' f hf
    exact fr_seedG G.ht G.hpF G.hlev hm1 hLK (Or.inr (fr_of_summand hYF (by rw [hsum]; simp [hs']) hf))
  · intro m f hm1 hLK hf
    rcases G.hcov m f hm1 hLK hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi0_K hZ).mpr (Or.inl h))

theorem deadIdxG_genform {π X z τ Y σ R : Tm} {pre : List Tm} {r : SeqD} (G : InsG π X z τ Y)
    (hs2 : isSucc Y = true)
    (hsp : splitGtD (.Psi z τ Y) (info τ).fam.mdl = some (pre, R, r))
    (he : (info (.Psi .zero π X)).seq = .app π (.idx τ (pred Y)) pre R r (.Psi z τ Y) .zero)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hτF := G.hpF.psi.piF
  have hYF := G.hpF.psi.aF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, -⟩ := app_big_dom' rfl hd'
  rcases mdl_cases hτF with ⟨T, hT, hTs, hTF, hTτ⟩ | hT
  · rw [hT] at hsp
    obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hTF ⟨[], by simp⟩ hsp
    subst hr
    have hRm : R ∈ summands T := by rw [hsum]; simp
    obtain ⟨hRF, hRp⟩ := summands_WNF _ hTF _ hRm
    have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
    refine ⟨T, pre, R, (info R).seq, rest, _, .zero, π, .idx τ (pred Y), ⟨rfl, fun _ => rfl⟩, hTF, ?_,
      hsum, ?_, WNF.zero, zero_lt hR0, G.hpF, hpR, fun _ => G.hlev, ?_, rfl⟩
    · have := size_le_of_mem_summands T R hRm; have := G.hτs; omega
    · intro m hm1 hLK s hs' f hf
      have hlR : m < lev (.Psi .zero π X) := by
        apply Classical.byContradiction; intro hc
        exact hLK ((lt_K_iffY G.ht hm1).mpr (by omega))
      have hτK : ¬ Lt τ (.K m) := not_lt_K_of_lev hm1 hτF (by have := G.hlev; simp only [lev] at hlR; omega)
      exact fr_seedG G.ht G.hpF G.hlev hm1 hLK (Or.inl (hTτ m f hτK (fr_of_summand hTF (by rw [hsum]; simp [hs']) hf)))
    · intro m f hm1 hLK hf
      rcases G.hcov m f hm1 hLK hf with h | h | h
      · rw [← succT_pred hYF hs2, fr_succT] at h
        exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
  · rw [hT] at hsp
    exfalso
    have hm := mem_splitGtD hsp
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    cases hrd

theorem deadMahloG_genform {π X z τ Y σ : Tm} {s : SeqD} (G : InsG π X z τ Y) (hY0 : Y ≠ .zero)
    (hm : mkApp π (.mahlo (.Psi z τ Y) τ) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums)
      .zero .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hτF := G.hpF.psi.piF
  have hYF := G.hpF.psi.aF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hsum := summands_pre_last hY0
  have hLm : lastT (info Y).sums ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hYF _ hLm
  have hrs : lastS (info Y).sums = (info (lastT (info Y).sums)).seq := lastS_coh (coh_sums Y)
  have hdL : dom (lastT (info Y).sums) = .big σ := by
    show (info (lastT (info Y).sums)).seq.dom = _; rw [← hrs]; exact hrd
  have hL1 : lastT (info Y).sums ≠ .one := fun e => by
    have := one_lt_of_big hLF hdL; rw [e] at this; exact Lt.irrefl _ this
  have hL0 : lastT (info Y).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hτF hLF hLp hL1 hrd hl hm
  refine ⟨Y, preT (info Y).sums, lastT (info Y).sums, lastS (info Y).sums, [], .zero, c, π,
    .mahlo (.Psi z τ Y) τ, ⟨by rw [hrs]; rfl, fun ξ => by rw [hrs]⟩, hYF, ?_, hsum, ?_, hcF, hcL,
    WNF.zero, zero_lt hL0, fun _ => G.hlev, ?_, rfl⟩
  · have := lastT_size Y; have := G.hYs; omega
  · intro _ _ _ _ h; cases h
  · intro m f hm1 hLK hf
    rcases G.hcov m f hm1 hLK hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inl h))
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))


theorem deadMG_cases {π X z τ Y σ : Tm} (G : InsG π X z τ Y)
    (he : (info (.Psi .zero π X)).seq = deadSeqM τ (info τ).fam π (.Psi z τ Y) Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some (.Psi z τ Y)) := by
  have hYF := G.hpF.psi.aF
  by_cases hi : idxOK τ (.Psi z τ Y) = true
  · cases hdom : (lastS (info Y).sums).dom with
    | one =>
      have hY0 : Y ≠ .zero := by
        intro e; rw [e] at hdom; simp [info, lastS, SeqD.dom] at hdom
      have hs2 : isSucc Y = true := by
        rw [lastS_dom hYF hY0] at hdom; exact (dom_eq_one_iff hYF).mp hdom
      by_cases hc : (leB τ (mOfT τ) && leB τ (pred Y) && validR τ (pred Y)) = true
      · cases hsp : splitGtD (.Psi z τ Y) (info τ).fam.mdl with
        | none => right; rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]
        | some t =>
          obtain ⟨pre, R, r⟩ := t
          left
          exact deadIdxG_genform G hs2 hsp (by rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]) hd
      · right; rw [he]; unfold deadSeqM; simp [hi, hdom, hc]
    | zero | omega | big _ =>
      all_goals
      cases hm : mkApp π (.mahlo (.Psi z τ Y) τ) (preT (info Y).sums) (lastT (info Y).sums)
          (lastS (info Y).sums) .zero .zero with
      | none => right; rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
      | some s =>
        left
        have he' : (info (.Psi .zero π X)).seq = s := by rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
        have hY0 : Y ≠ .zero := by
          intro e
          have hd' : (info (.Psi .zero π X)).seq.dom = _ := hd
          rw [he'] at hd'
          have := (mkApp_dom_big_lt hm hd').1
          rw [e] at this; simp [info, lastS, SeqD.dom] at this
        exact deadMahloG_genform G hY0 hm he' hd
  · right; rw [he]; unfold deadSeqM; simp [hi]

theorem insMG_cases {π X z τ Y σ : Tm} (G : InsG π X z τ Y)
    (he : (info (.Psi .zero π X)).seq = insertAtM τ (info τ).fam π (.Psi z τ Y) Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some (.Psi z τ Y)) := by
  cases hsp : splitGtD (.Psi z τ Y) (info Y).sums with
  | none => right; rw [he]; unfold insertAtM; simp [hsp]
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    by_cases hc : (!ltB (.Psi z τ Y) (lastT (info Y).sums) && idxOK τ (.Psi z τ Y)) = true
    · exact deadMG_cases G (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_pos hc]) hd
    cases hm : mkApp π (.psi0 τ) pre R r (.Psi z τ Y) .zero with
    | none => exact deadMG_cases G (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd
    | some s =>
      left
      exact seededG_genform G hsp hm (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd


/-- 目標 `Ψ^ζ_κ(γ)`、引数 `γ + 1`：種 `Ψ^z_κ(γ)`（`ζ` の前線が `z` に入る）の挿入の前提 -/
theorem insG_psi {ζ κ γ X z : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hXe : X = succT γ)
    (hpF : WNF (.Psi z κ γ)) (hz : ∀ m f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) z) :
    InsG (.Psi ζ κ γ) X z κ γ where
  ht := ht
  hpF := hpF
  hlev := rfl
  hYs := by simp only [Tm.size]; omega
  hτs := by simp only [Tm.size]; omega
  hcov := by
    intro m f hm1 hLK hf
    have hπF := ht.psi.piF
    have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
    have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) X) := by
      apply Classical.byContradiction; intro hc
      exact hLK ((lt_K_iffY ht hm1).mpr (by omega))
    have hpK : ¬ Lt (.Psi z κ γ) (.K m) := not_lt_K_of_lev hm1 hpF (by simpa [lev] using hlR)
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · rcases (mem_fr_psi_K hπK).mp h with h | h | h
      · exact Or.inr (Or.inl ((mem_fr_psi_K hpK).mpr (Or.inl (hz m f h))))
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rw [hXe, fr_succT] at h; exact Or.inl h

theorem fr_pred_of_succ {m : Nat} {ζ f : Tm} (hζF : WNF ζ) (hs : isSucc ζ = true)
    (h : f ∈ fr (.K m) ζ) : f ∈ fr (.K m) (pred ζ) := by
  rw [← succT_pred hζF hs, fr_succT] at h; exact h

/-- 目標 `Ψ^ζ_κ(γ)`（`ζ` 後者）：添字の分割（種 `Ψ^{ζ-1}_κ(γ)`）は一般形 -/
theorem psiIdx_genform {ζ κ γ X σ R : Tm} {pre : List Tm} {r s : SeqD}
    (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hX : X = succT γ) (hζs : isSucc ζ = true)
    (hsp : splitPosD (.Psi ζ κ γ) (info ζ).sums.dropLast = some (pre, R, r))
    (hm : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r (.Psi (pred ζ) κ γ) .zero = some s)
    (he : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = s) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ) :
    GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq := by
  have hπF := ht.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hpF : WNF (.Psi (pred ζ) κ γ) := wnf_psi_pred_of hπF hζs
  obtain ⟨rfl, hPR⟩ := mkApp_noTgt rfl hm
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, -⟩ := app_big_dom' rfl hd'
  obtain ⟨hr, hRF⟩ := dlok_splitPosD (dlok_dropLast (dlok_info ζ hζF)) hsp
  subst hr
  obtain ⟨L, rest, hys, hpre, -⟩ := splitPosD_spec hsp
  have hpq : summands (pred ζ) = pre ++ R :: rest.map Prod.fst := by
    rw [summands_pred_sums hζF, hys]; simp [hpre]
  have hsq : summands ζ = pre ++ R :: (rest.map Prod.fst ++ [.one]) := by
    rw [summands_eq_dropLast_one hζs]
    have : (summands ζ).dropLast = summands (pred ζ) := by
      rw [summands_pred_sums hζF, ← info_sums_fst, List.map_dropLast]
    rw [this, hpq]; simp
  have hRm : R ∈ summands ζ := by rw [hsq]; simp
  have hR0 : R ≠ .zero := fun e => by rw [e] at hrd; cases hrd
  have hPR' : Lt (.Psi (pred ζ) κ γ) R := by
    rcases hPR with h | h
    · cases h
    · exact h
  refine ⟨ζ, pre, R, (info R).seq, rest.map Prod.fst ++ [.one], _, .zero, _, .idx κ γ, ⟨rfl, fun _ => rfl⟩, hζF,
    ?_, hsq, ?_, WNF.zero, zero_lt hR0, hpF, hPR', fun _ => rfl, ?_, rfl⟩
  · have := size_le_of_mem_summands ζ R hRm; simp only [Tm.size]; omega
  · intro m hm1 hLK s hs f hf
    have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) X) := by
      apply Classical.byContradiction; intro hc
      exact hLK ((lt_K_iffY ht hm1).mpr (by omega))
    have hpK : ¬ Lt (.Psi (pred ζ) κ γ) (.K m) := not_lt_K_of_lev hm1 hpF (by simpa [lev] using hlR)
    rcases List.mem_append.mp hs with hs | hs
    · have hsP : s ∈ summands (pred ζ) := by rw [hpq]; simp [hs]
      exact (mem_fr_psi_K hpK).mpr (Or.inl (fr_of_summand (wnf_pred hζF) hsP hf))
    · rw [List.mem_singleton] at hs; subst hs; simp [fr] at hf
  · intro m f hm1 hLK hf
    have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · rcases (mem_fr_psi_K hπK).mp h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))
    · rw [hX, fr_succT] at h
      exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))

/-- 目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）：素の近似のずらしは一般形 -/
theorem psiShift_genform {ζ κ γ X σ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hX : X = succT γ)
    (he : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
      (lastT (info ζ).sums) (.shift (lastS (info ζ).sums)) .zero .zero)
    (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ) :
    GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq := by
  have hπF := ht.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, -⟩ := app_big_dom' rfl hd'
  have hζ0 : ζ ≠ .zero := by
    intro e; subst e; simp [info, lastS, SeqD.dom] at hrd
  have hsum := summands_pre_last hζ0
  have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hζF _ hLm
  have hrs : lastS (info ζ).sums = (info (lastT (info ζ).sums)).seq := lastS_coh (coh_sums ζ)
  have hdL : dom (lastT (info ζ).sums) = .big σ := by
    show (info (lastT (info ζ).sums)).seq.dom = _; rw [← hrs]; exact hrd
  have hL0 : lastT (info ζ).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
  refine ⟨ζ, preT (info ζ).sums, lastT (info ζ).sums, .shift (lastS (info ζ).sums), [], .zero, .zero, _, .idx κ γ,
    ⟨by show (lastS (info ζ).sums).dom = _; rw [hrs]; rfl, fun ξ => by show (lastS (info ζ).sums).big ξ = _; rw [hrs]⟩,
    hζF, ?_, hsum, ?_, WNF.zero, zero_lt hL0, WNF.zero, zero_lt hL0, fun _ => rfl, ?_, rfl⟩
  · have := lastT_size ζ; simp only [Tm.size]; omega
  · intro _ _ _ _ h; cases h
  · intro m f hm1 hLK hf
    have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · rcases (mem_fr_psi_K hπK).mp h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))
    · rw [hX, fr_succT] at h
      exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))


/-- 目標 `Ψ^ζ_κ(γ)`、`X - 1` 無効：共終数が正則項の列は、一般形か、素の近似か、
    目標の前線の最大 `p` を種とする添字の分割・挿入か、種 `Ψ^z_κ(γ)` の族の閉包 -/
theorem psi_false_cases {ζ κ γ X σ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true)
    (hv : validR (.Psi ζ κ γ) (pred X) = false) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ) :
    GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero ∨
      (∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧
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
  -- 種 `x` の挿入（後者の添字）
  have hins : ∀ z, isSucc ζ = true → z = pred ζ →
      ∀ x, (x = .Psi z κ γ ∨ ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧ x = p) →
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) x γ (info γ).sums →
      GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
      (∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧
        ((∃ pre R r, (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero) ∨
          (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums)) ∨
      isSucc ζ = true ∧ (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)) := by
    intro z hζs hz x hx he
    rcases hx with rfl | ⟨p, hP, hxp⟩
    · subst hz
      have G := insG_psi ht hXe (wnf_psi_pred_of hπF hζs) (fun m f h => fr_pred_of_succ hζF hζs h)
      rcases insMG_cases G he hd with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hζs, h⟩)
    · rw [hxp] at he; exact Or.inr (Or.inl ⟨p, hP, Or.inr he⟩)
  have hmax : ∀ x, (maxO (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) x = x ∨
      ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧ maxO (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) x = p) := by
    intro x
    cases hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
    | none => exact Or.inl rfl
    | some p =>
      by_cases hl : ltB p x = true
      · left; simp [maxO, hl]
      · exact Or.inr ⟨p, rfl, maxO_some_of_not hl⟩
  by_cases h1 : ζ = .one
  · have hζs : isSucc ζ = true := by rw [h1]; rfl
    have hz : (Tm.zero) = pred ζ := by rw [h1]; rfl
    have he1 : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ)
        (maxO (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) (.Psi .zero κ γ)) γ (info γ).sums := by
      rw [he0]; unfold mahloSeq; rw [if_pos h1]
    rcases hmax (.Psi .zero κ γ) with e | ⟨p, hP, e⟩ <;> rw [e] at he1
    · rcases hins .zero hζs hz _ (Or.inl rfl) he1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl ⟨p, hP, Or.inr he1⟩))
  by_cases hζs : isSucc ζ = true
  · have hcase : ∀ x, (x = .Psi (pred ζ) κ γ ∨ ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧ x = p) →
        maxO (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) (.Psi (pred ζ) κ γ) = x →
        GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
        (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
          (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero ∨
        (∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧
          ((∃ pre R r, (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums)) ∨
        isSucc ζ = true ∧ (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)) := by
      intro x hx hxe
      cases hsp : splitPosD (.Psi ζ κ γ) (info ζ).sums.dropLast with
      | none =>
        have hms : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) x γ (info γ).sums := by
          rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hxe]
        rcases hins (pred ζ) hζs rfl x hx hms with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r x .zero with
        | none =>
          have hms : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) x γ (info γ).sums := by
            rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hxe, hm]
          rcases hins (pred ζ) hζs rfl x hx hms with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        | some s =>
          have hms : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = s := by
            rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hxe, hm]
          rcases hx with rfl | ⟨p, hP, hxp⟩
          · exact Or.inl (psiIdx_genform ht hXe hζs hsp hm hms hd)
          · rw [hxp] at hm
            obtain ⟨e, -⟩ := mkApp_noTgt rfl hm
            exact Or.inr (Or.inr (Or.inl ⟨p, hP, Or.inl ⟨pre, R, r, hms.trans e⟩⟩))
    rcases hmax (.Psi (pred ζ) κ γ) with e | ⟨p, hP, e⟩
    · exact hcase _ (Or.inl rfl) e
    · exact hcase _ (Or.inr ⟨p, hP, rfl⟩) e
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
      refine ⟨p, rfl, ?_⟩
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

/-- 葉：`BigKeepRest11` で、目標 `Ψ^ζ_κ(γ)`・`X - 1` 無効なら目標の前線の最大を種とする分割・挿入か、種 `Ψ^z_κ(γ)` の族の閉包だけ -/
def BigKeepRest12 : Prop :=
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
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        isSucc ζ = true ∧ (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some (.Psi (pred ζ) κ γ))) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest9` で、目標 `Ψ^ζ_κ(γ)`・`X - 1` 無効なら目標の前線の最大を種とする分割・挿入か、種 `Ψ^z_κ(γ)` の族の閉包だけ -/
def BigKeepKRest10 : Prop :=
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
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        isSucc ζ = true ∧ (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some (.Psi (pred ζ) κ γ))) →
    BigKeepKAt (.Psi .zero π X)

theorem psi_hyp {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        isSucc ζ = true ∧ (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some (.Psi (pred ζ) κ γ)) := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  subst e
  rcases psi_false_cases ht hs hv hd with g | pl | b
  · exact absurd g hg
  · have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
    exact absurd pl (h3 ζ κ γ rfl hXe)
  · exact b

theorem bigKeepRest11_of_12 (h : BigKeepRest12) : BigKeepRest11 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (psi_hyp h3 h7)

theorem bigKeepKRest9_of_10 (h : BigKeepKRest10) : BigKeepKRest9 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (psi_hyp h3 h7)

theorem ladderLB_of_leaves156 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest12) (hBK : BigKeepKRest10)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves155 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest11_of_12 hB) (bigKeepKRest9_of_10 hBK) hFM

end RTKA.Fund
