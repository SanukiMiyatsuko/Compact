import Compact.FS.LadSeedLim

/-! 外側の型の非正則な対角化：`t = Ψ^0_π(X)`、`X = pre ⊕ R`、`dom R = big σ`（`π < σ`、`σ` は目標）、`R ≠ σ`、
調整・ずらしなし、`R` の列は `σ` の上の背骨（`PSpine σ R`）。

塔は仮想的な `T = Ψ^0_σ(X)` の塔 `γ_{k+1} = Ψ^0_σ(pre ⊕ R[γ_k])`、列は `t[n] = Ψ^0_π(pre ⊕ R[γ_n])`。

* 背骨の前線：`σ` についての `R` の前線は `R[ζ]` の前線か `σ` の前線（`spine_fr_sub`）、`R[η]` の前線は `R` の前線か `σ` の前線か
  `η` 自身（`spine_fr_bot`）、`π < σ` についての `R[η]` の前線は `R` の前線か `η` の前線（`spine_fr_low`）。
* 仮想的な `T` の塔の事実（`tower_H_facts`）、塔は `T` 未満（`tower_lt_nonreg`）、`T` の隙間（`tower_gap_nonreg`、`gap_point`）。
* 塔に沿った内側の梯子の一般形 `inner_lad_tower`（`T0 = Ψ^0_σ(X)` の隙間から）。
* 本体 `lbi_diag_out_nonreg`：塔の梯子 `LBI γ_k γ_{k+1}`（`k = 0` は `lbi_base`、次は内側の梯子と `lbi_coll`、前線は
  `spine_fr_bot`、正則項の性質は目標の不変量と `T` の隙間）と、`π` への移し `lbi_seq_coll`（前線は `spine_fr_low`）。
* `DiagRestGen5`（`DiagRestGen4` からこの場合を除く）、`ladderLB_of_leaves15`。 -/

namespace RTKA.Fund

open Tm W

/-- 背骨の項の、底の目標 `σ` についての前線は、列の項 `R[ζ]` の前線か `σ` 自身の前線 -/
theorem spine_fr_sub {σ ζ : Tm} (hσF : WNF σ) (hσt : IsTgt σ) (hζF : WNF ζ) (hζσ : Lt ζ σ)
    (hζp : isPrincipal ((info σ).seq.big ζ) = true) :
    ∀ R, PSpine σ R → WNF R → ∀ f, f ∈ fr σ R → f ∈ fr σ ((info R).seq.big ζ) ∨ f ∈ fr σ σ := by
  intro R hR
  induction hR with
  | base => intro _ f hf; exact Or.inr hf
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hσt hRF hsum hR'
    obtain ⟨hxF, -, hsA, -⟩ := hlev ζ hζF hζσ (hR'.prin hζp)
    obtain ⟨hσR, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hζF hζσ
    have hYF := hRF.psi.aF
    have hQF := wnf_ofSummands (nfl_append_left hN)
    have hAF := wnf_oadd hQF hxF
    have hnR : ¬ Lt (.Psi .zero τ Y) σ := Lt.asymmY hσF hRF hσR
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big ζ) σ := Lt.asymmY hσF hyF hσy
    rw [hbig ζ (by assumption)] at hny ⊢
    simp only [fr, hnR, ↓reduceIte, List.mem_append] at hf
    simp only [fr, hny, ↓reduceIte, List.mem_append]
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (Or.inl (Or.inr hf))
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hYF).mp hf
      rw [hsum] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl (Or.inr ((mem_fr_iff hAF).mpr ⟨s, by rw [hsA]; exact List.mem_append_left _ hs, hfs⟩))
      · rw [List.mem_singleton.mp hs] at hfs
        rcases ih hR'F f hfs with h | h
        · have hxm : (info R').seq.big ζ ∈ summands (oadd (ofSummands Q) ((info R').seq.big ζ)) := by
            rw [hsA]; exact List.mem_append_right _ List.mem_cons_self
          exact Or.inl (Or.inr ((mem_fr_iff hAF).mpr ⟨_, hxm, h⟩))
        · exact Or.inr h
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hσt hRF hsum hR'
    have hxp := hR'.prin hζp
    obtain ⟨hxF, -, -, hgex⟩ := hlev ζ hζF hζσ hxp
    obtain ⟨hσR, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hζF hζσ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    obtain ⟨hcF, -, hcQ⟩ := adjc_facts hRF.psi.piF hr hrT hca
    obtain ⟨cc, hsA, -⟩ := adj_summands hQN hcF hxF hxp hcQ hgex
    have hAF := wnf_oadd hQF (wnf_oadd hcF hxF)
    have hnR : ¬ Lt (.Psi .zero τ Y) σ := Lt.asymmY hσF hRF hσR
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big ζ) σ := Lt.asymmY hσF hyF hσy
    rw [hbig ζ] at hny ⊢
    simp only [fr, hnR, ↓reduceIte, List.mem_append] at hf
    simp only [fr, hny, ↓reduceIte, List.mem_append]
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (Or.inl (Or.inr hf))
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hYF).mp hf
      rw [hsum] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl (Or.inr ((mem_fr_iff hAF).mpr ⟨s, by rw [hsA]; exact List.mem_append_left _ hs, hfs⟩))
      · rw [List.mem_singleton.mp hs] at hfs
        rcases ih hR'F f hfs with h | h
        · have hxm : (info R').seq.big ζ ∈ summands (oadd (ofSummands Q) (oadd ca ((info R').seq.big ζ))) := by
            rw [hsA]; simp
          exact Or.inl (Or.inr ((mem_fr_iff hAF).mpr ⟨_, hxm, h⟩))
        · exact Or.inr h
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF f hf
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, hc'm, hlev⟩ := level_facts hσt hcF hsum hc
    obtain ⟨hxF, -, hsA, -⟩ := hlev ζ hζF hζσ (hc.prin hζp)
    have hQF := wnf_ofSummands (nfl_append_left hN)
    have hAF := wnf_oadd hQF hxF
    have hsAF : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big ζ))) := succT_WNF hAF
    rw [hbig ζ]
    have hf' : f ∈ fr σ c := by simpa [fr] using hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hcF).mp hf'
    rw [hsum] at hs
    have hgoal : f ∈ fr σ (sc (oadd (ofSummands Qc) ((info c').seq.big ζ))) → f ∈ fr σ
        (Tm.Om (sc (oadd (ofSummands Qc) ((info c').seq.big ζ)))) := fun h => by simpa [fr] using h
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl (hgoal ((mem_fr_iff hsAF).mpr ⟨s, by rw [summands_sc_of hsA]; exact List.mem_append_left _ hs,
        hfs⟩))
    · rw [List.mem_singleton.mp hs] at hfs
      rcases ih hc'F f hfs with h | h
      · exact Or.inl (hgoal ((mem_fr_iff hsAF).mpr ⟨_, by rw [summands_sc_of hsA]; simp, h⟩))
      · exact Or.inr h

/-- 背骨の列の項 `R[η]` の、底の目標 `σ` についての前線は、`R` の前線か `σ` の前線か `η` 自身 -/
theorem spine_fr_bot {σ η : Tm} (hσF : WNF σ) (hσt : IsTgt σ) (hηF : WNF η) (hησ : Lt η σ)
    (hbη : Lt ((info σ).seq.big η) σ) (hηsh : ∃ s p a, (info σ).seq.big η = .Psi s p a)
    (hηp : isPrincipal ((info σ).seq.big η) = true) :
    ∀ R, PSpine σ R → WNF R → ∀ f, f ∈ fr σ ((info R).seq.big η) →
      f ∈ fr σ R ∨ f ∈ fr σ σ ∨ f = (info σ).seq.big η := by
  intro R hR
  induction hR with
  | base =>
    intro _ f hf
    obtain ⟨s, p, a, e⟩ := hηsh
    have hbη' := hbη
    rw [e] at hf hbη'
    simp only [fr, hbη', ↓reduceIte, List.mem_singleton] at hf
    exact Or.inr (Or.inr (hf.trans e.symm))
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hσt hRF hsum hR'
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hησ (hR'.prin hηp)
    obtain ⟨hσR, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hηF hησ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hnR : ¬ Lt (.Psi .zero τ Y) σ := Lt.asymmY hσF hRF hσR
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big η) σ := Lt.asymmY hσF hyF hσy
    rw [hbig η (by assumption)] at hny hf
    have hfR : ∀ g, g ∈ fr σ Y → g ∈ fr σ (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inr hg
    simp only [fr, hny, ↓reduceIte, List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (by simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    · rcases mem_fr_oadd hQF hx'F hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
      · rcases ih hR'F f hf with h | h
        · exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨R', hR'm, h⟩))
        · exact Or.inr h
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hσt hRF hsum hR'
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hησ (hR'.prin hηp)
    obtain ⟨hσR, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hηF hησ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    have hnR : ¬ Lt (.Psi .zero τ Y) σ := Lt.asymmY hσF hRF hσR
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big η) σ := Lt.asymmY hσF hyF hσy
    have hτσ : ¬ Lt τ σ := Lt.asymmY hσF hτF hπτ
    rw [hbig η] at hny hf
    have hfR : ∀ g, g ∈ fr σ Y → g ∈ fr σ (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inr hg
    have hfRτ : ∀ g, g ∈ fr σ τ → g ∈ fr σ (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hg)
    simp only [fr, hny, ↓reduceIte, List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (hfRτ f hf)
    · rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
      · rcases mem_fr_oadd hcF hx'F hf with hf | hf
        · exact Or.inl (hfRτ f (fr_argR_sub hr hτσ f (fr_adjc hrF hrT hca f hf)))
        · rcases ih hR'F f hf with h | h
          · exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨R', hR'm, h⟩))
          · exact Or.inr h
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF f hf
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, hc'm, hlev⟩ := level_facts hσt hcF hsum hc
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hησ (hc.prin hηp)
    have hQF := wnf_ofSummands (nfl_append_left hN)
    have hA'F := wnf_oadd hQF hx'F
    have hsA'F : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := succT_WNF hA'F
    rw [hbig η] at hf
    have hf1 : f ∈ fr σ (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := by simpa [fr] using hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hsA'F).mp hf1
    rw [summands_sc_of hsA'] at hs
    have hfc : ∀ g, g ∈ fr σ c → g ∈ fr σ (.Om c) := fun g hg => by simpa [fr] using hg
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl (hfc f ((mem_fr_iff hcF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rcases ih hc'F f hfs with h | h
        · exact Or.inl (hfc f ((mem_fr_iff hcF).mpr ⟨c', hc'm, h⟩))
        · exact Or.inr h
      · simp [fr] at hfs

/-- 背骨の列の項 `R[η]` の、`σ` より小さい `π` についての前線は、`R` の前線か `η` の前線 -/
theorem spine_fr_low {π σ η : Tm} (hπF : WNF π) (hσF : WNF σ) (hσt : IsTgt σ) (hπσ : Lt π σ) (hηF : WNF η)
    (hησ : Lt η σ) (hηb : (info σ).seq.big η = η) (hηp : isPrincipal ((info σ).seq.big η) = true) :
    ∀ R, PSpine σ R → WNF R → ∀ f, f ∈ fr π ((info R).seq.big η) → f ∈ fr π R ∨ f ∈ fr π η := by
  intro R hR
  induction hR with
  | base =>
    intro _ f hf
    rw [hηb] at hf
    exact Or.inr hf
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hσt hRF hsum hR'
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hησ (hR'.prin hηp)
    obtain ⟨hσR, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hηF hησ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hnR : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF (lt_transY hπF hσF hRF hπσ hσR)
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big η) π := Lt.asymmY hπF hyF (lt_transY hπF hσF hyF hπσ hσy)
    rw [hbig η (by assumption)] at hny hf
    have hfR : ∀ g, g ∈ fr π Y → g ∈ fr π (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inr hg
    simp only [fr, hny, ↓reduceIte, List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (by simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    · rcases mem_fr_oadd hQF hx'F hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
      · rcases ih hR'F f hf with h | h
        · exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨R', hR'm, h⟩))
        · exact Or.inr h
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hσt hRF hsum hR'
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hησ (hR'.prin hηp)
    obtain ⟨hσR, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hηF hησ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    have hnR : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF (lt_transY hπF hσF hRF hπσ hσR)
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big η) π := Lt.asymmY hπF hyF (lt_transY hπF hσF hyF hπσ hσy)
    have hτπ : ¬ Lt τ π := Lt.asymmY hπF hτF (lt_transY hπF hσF hτF hπσ hπτ)
    rw [hbig η] at hny hf
    have hfR : ∀ g, g ∈ fr π Y → g ∈ fr π (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inr hg
    have hfRτ : ∀ g, g ∈ fr π τ → g ∈ fr π (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hg)
    simp only [fr, hny, ↓reduceIte, List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (hfRτ f hf)
    · rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
      · rcases mem_fr_oadd hcF hx'F hf with hf | hf
        · exact Or.inl (hfRτ f (fr_argR_sub hr hτπ f (fr_adjc hrF hrT hca f hf)))
        · rcases ih hR'F f hf with h | h
          · exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨R', hR'm, h⟩))
          · exact Or.inr h
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF f hf
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, hc'm, hlev⟩ := level_facts hσt hcF hsum hc
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hησ (hc.prin hηp)
    have hQF := wnf_ofSummands (nfl_append_left hN)
    have hA'F := wnf_oadd hQF hx'F
    have hsA'F : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := succT_WNF hA'F
    rw [hbig η] at hf
    have hf1 : f ∈ fr π (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := by simpa [fr] using hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hsA'F).mp hf1
    rw [summands_sc_of hsA'] at hs
    have hfc : ∀ g, g ∈ fr π c → g ∈ fr π (.Om c) := fun g hg => by simpa [fr] using hg
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl (hfc f ((mem_fr_iff hcF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rcases ih hc'F f hfs with h | h
        · exact Or.inl (hfc f ((mem_fr_iff hcF).mpr ⟨c', hc'm, h⟩))
        · exact Or.inr h
      · simp [fr] at hfs

/-- 背骨の底 `σ` の、`σ` より小さい `π` についての前線は `R` の前線 -/
theorem spine_fr_low_base {π σ : Tm} (hπF : WNF π) (hσF : WNF σ) (hσt : IsTgt σ) (hπσ : Lt π σ) :
    ∀ R, PSpine σ R → WNF R → ∀ f, f ∈ fr π σ → f ∈ fr π R := by
  intro R hR
  induction hR with
  | base => intro _ f hf; exact hf
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF f hf
    obtain ⟨-, hR'F, -, hR'm, -⟩ := psi_level hσt hRF hsum hR'
    obtain ⟨hσR, -, -, -, -, -⟩ := psi_level_lo hσt hRF hdom (ζ := .zero) WNF.zero (zero_lt hσt.ne_zero)
    have hnR : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF (lt_transY hπF hσF hRF hπσ hσR)
    simp only [fr, hnR, ↓reduceIte, List.mem_append]
    exact Or.inr ((mem_fr_iff hRF.psi.aF).mpr ⟨R', hR'm, ih hR'F f hf⟩)
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF f hf
    obtain ⟨-, hR'F, -, hR'm, -⟩ := psi_level hσt hRF hsum hR'
    obtain ⟨hσR, -, -, -, -, -⟩ := psi_level_lo hσt hRF hdom (ζ := .zero) WNF.zero (zero_lt hσt.ne_zero)
    have hnR : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF (lt_transY hπF hσF hRF hπσ hσR)
    simp only [fr, hnR, ↓reduceIte, List.mem_append]
    exact Or.inr ((mem_fr_iff hRF.psi.aF).mpr ⟨R', hR'm, ih hR'F f hf⟩)
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF f hf
    have hcF := hRF.om.1
    have hc'm : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c' := hcF.of_mem_subs (mem_subs_of_mem_summands hc'm)
    have h : f ∈ fr π c := (mem_fr_iff hcF).mpr ⟨c', hc'm, ih hc'F f hf⟩
    simpa [fr] using h

section VTower

variable {σ X : Tm} {pre : List Tm} {R : Tm}

/-- 仮想的な `T = Ψ^0_σ(X)` の塔（`R` は `σ` に共終で正則項でない、調整なし）の事実 -/
theorem tower_H_facts (H : DiagHyp .zero σ X .zero .zero pre [] R (info R).seq) (hσt : IsTgt σ)
    (hdR' : (info R).seq.dom = .big σ) (hRσ : R ≠ σ) :
    (∀ k, xT .zero σ pre (info R).seq .zero .zero k =
        (info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) ∧
      (∀ k, gamT .zero σ pre (info R).seq .zero .zero (k + 1) =
        .Psi .zero σ (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)))) ∧
      (∀ k, (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) =
        gamT .zero σ pre (info R).seq .zero .zero (k + 1)) ∧
      (∀ k, isPrincipal (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) = true) := by
  have hσF := H.ht.psi.piF
  have hXF := H.ht.psi.aF
  have hN : NFL (pre ++ [R]) := H.hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hRU := H.hRU
  have hRG := H.hRG
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  have hγF : ∀ k, WNF (gamT .zero σ pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero k) σ := fun k => (H.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero σ pre (info R).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
  have hxR : ∀ k, Lt (xT .zero σ pre (info R).seq .zero .zero k) R := fun k => (H.tower k).2.2.hxR
  have hxe : ∀ k, xT .zero σ pre (info R).seq .zero .zero k =
      (info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k) := by
    intro k
    cases k with
    | zero =>
      show nsum ((info R).seq.big .zero) .zero = (info R).seq.big .zero
      exact nsum_zero _ (hRU.good.1 .zero WNF.zero hσ0).1
    | succ k => rfl
  have hT : ∀ k, gamT .zero σ pre (info R).seq .zero .zero (k + 1) =
      .Psi .zero σ (oadd (ofSummands pre) (xT .zero σ pre (info R).seq .zero .zero k)) := by
    intro k
    rw [gamT_succ]
    show Tm.Psi .zero σ (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF k)]
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
  have hbp : isPrincipal (base σ) = true := by rw [hbe]; rfl
  have hbF' : WNF (base σ) := by rw [hbe]; exact hbF
  have hγp : ∀ k, isPrincipal (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) = true := fun k => by
    rw [hT k]
    rfl
  have hxp : ∀ k, isPrincipal (xT .zero σ pre (info R).seq .zero .zero k) = true ∧
      xT .zero σ pre (info R).seq .zero .zero k ≠ .one := by
    intro k
    have hσR : Lt σ R := by
      rcases hRU.hσle with e | h
      · exact absurd e.symm hRσ
      · exact h
    have hlo : Lt σ (xT .zero σ pre (info R).seq .zero .zero k) := by
      rw [hxe k]
      exact hRG _ (hγF k) (hγσ k) σ hRU.hσs (fun e => hRσ e.symm) hσR
    refine ⟨by rw [hxe k]; exact big_prin_of_ne hRN.2 hdR' hRσ _, fun e => ?_⟩
    rw [e] at hlo
    exact hσt.ne_zero (lt_oneY hσF hlo)
  have hbγ : ∀ k, Lt (base σ) (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    have hy := hγF (k + 1)
    rw [hT k] at hy ⊢
    have hsA : summands (oadd (ofSummands pre) (xT .zero σ pre (info R).seq .zero .zero k)) =
        pre ++ [xT .zero σ pre (info R).seq .zero .zero k] := by
      rw [summands_oadd_pre hpreN (hxF k) (head_le_pre (rest := []) hN (hxF k) (hxR k)),
        summands_principal (hxp k).1]
    obtain ⟨h0, hs⟩ := lim_of_last hsA (hxp k).2
    exact base_lt_psi_lim hy hσt h0 hs
  have hbig : ∀ ξ, (info σ).seq.big ξ = oadd (base σ) ξ := fun ξ => by rw [info_tgt_reg hσt]; rfl
  refine ⟨hxe, fun k => by rw [hT k, hxe k], fun k => ?_, hγp⟩
  rw [hbig]
  exact oadd_absorb hbp hbF' (hγF (k + 1)) (hγp k) (hbγ k)

/-- 仮想的な塔の元は `T = Ψ^0_σ(X)` 未満 -/
theorem tower_lt_nonreg (H : DiagHyp .zero σ X .zero .zero pre [] R (info R).seq) (hσt : IsTgt σ)
    (hdR' : (info R).seq.dom = .big σ) (hRσ : R ≠ σ) (hsp : PSpine σ R) :
    ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) (.Psi .zero σ X) := by
  obtain ⟨hxe, hT, habs, hγp⟩ := tower_H_facts H hσt hdR' hRσ
  have hσF := H.ht.psi.piF
  have hXF := H.ht.psi.aF
  have hN : NFL (pre ++ [R]) := H.hsum ▸ nfl_summands hXF
  have hRm : R ∈ summands X := by rw [H.hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hpreN := nfl_append_left hN
  obtain ⟨hσU, -⟩ := seqI_dom_big hσF (PSpine.base.domBig hσt)
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  have hb0 : (info σ).seq.big .zero = base σ := by rw [info_tgt_reg hσt]; rfl
  -- `R[γ_k]` の前線は `T` 未満（`γ_k < T` のとき）
  have hfx : ∀ k, (k = 0 ∨ Lt (gamT .zero σ pre (info R).seq .zero .zero k) (.Psi .zero σ X)) →
      ∀ f, f ∈ fr σ (xT .zero σ pre (info R).seq .zero .zero k) → Lt f (.Psi .zero σ X) := by
    intro k hk f hf
    have hγF := (H.tower k).1
    have hγσ := (H.tower k).2.1
    have hbη : Lt ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) σ :=
      (hσU.good.1 _ hγF hγσ).2
    have hsh : ∃ s p a, (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k) = .Psi s p a := by
      cases k with
      | zero => exact ⟨.zero, σ, B, by rw [show gamT .zero σ pre (info R).seq .zero .zero 0 = .zero from rfl, hb0, hbe]⟩
      | succ k => exact ⟨.zero, σ, _, by rw [habs k, hT k]⟩
    have hp : isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) = true := by
      obtain ⟨s, p, a, e⟩ := hsh
      rw [e]; rfl
    rw [hxe k] at hf
    rcases spine_fr_bot hσF hσt hγF hγσ hbη hsh hp R hsp hRF f hf with h | h | h
    · exact FWOrder.k2 H.ht f ((mem_fr_iff hXF).mpr ⟨R, hRm, h⟩)
    · exact FWOrder.k2t H.ht f h
    · rw [h]
      cases k with
      | zero =>
        rw [show gamT .zero σ pre (info R).seq .zero .zero 0 = .zero from rfl, hb0]
        have hR1 : R ≠ .one := fun e => by rw [e] at hdR'; cases hdR'
        obtain ⟨h0, hs⟩ := lim_of_last H.hsum hR1
        exact base_lt_psi_lim H.ht hσt h0 hs
      | succ k =>
        rw [habs k]
        rcases hk with hk | hk
        · cases hk
        · exact hk
  intro k
  induction k with
  | zero =>
    have Ha := (H.tower 0).2.2
    rw [gamT_succ]
    refine psi_lt_psi_of_arg Ha.hnf H.ht Ha.hAlt fun w hw => ?_
    rcases Ha.mem_fr_approx hw with h | h | h
    · obtain ⟨s, hs, hws⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      exact FWOrder.k2 H.ht w ((mem_fr_iff hXF).mpr ⟨s, by rw [H.hsum]; exact List.mem_append_left _ hs, hws⟩)
    · exact hfx 0 (Or.inl rfl) w h
    · rw [← frB_eq_fr] at h
      simp [frB] at h
  | succ k ih =>
    have Ha := (H.tower (k + 1)).2.2
    rw [gamT_succ]
    refine psi_lt_psi_of_arg Ha.hnf H.ht Ha.hAlt fun w hw => ?_
    rcases Ha.mem_fr_approx hw with h | h | h
    · obtain ⟨s, hs, hws⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      exact FWOrder.k2 H.ht w ((mem_fr_iff hXF).mpr ⟨s, by rw [H.hsum]; exact List.mem_append_left _ hs, hws⟩)
    · exact hfx (k + 1) (Or.inr ih) w h
    · rw [← frB_eq_fr] at h
      simp [frB] at h

/-- `T` の隙間：`T = Ψ^0_σ(X)` の真の部分項で `T` 未満のものは塔の元未満 -/
theorem tower_gap_nonreg (H : DiagHyp .zero σ X .zero .zero pre [] R (info R).seq) (hσt : IsTgt σ)
    (hdR' : (info R).seq.dom = .big σ) (hRσ : R ≠ σ) (hsp : PSpine σ R) (k : Nat) :
    ∀ v, v ∈ subs (.Psi .zero σ X) → v ≠ .Psi .zero σ X → Lt v (.Psi .zero σ X) →
      Lt v (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
  obtain ⟨hxe, hT, habs, hγp⟩ := tower_H_facts H hσt hdR' hRσ
  have hσF := H.ht.psi.piF
  have hXF := H.ht.psi.aF
  have hN : NFL (pre ++ [R]) := H.hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hRm : R ∈ summands X := by rw [H.hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have Ha := (H.tower k).2.2
  have hγF := (H.tower k).1
  have hγσ := (H.tower k).2.1
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
  have hp : isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) = true := by
    cases k with
    | zero =>
      rw [show gamT .zero σ pre (info R).seq .zero .zero 0 = .zero from rfl, info_tgt_reg hσt]
      show isPrincipal (oadd (base σ) .zero) = true
      rw [oadd_zero, hbe]; rfl
    | succ k => rw [habs k]; exact hγp k
  have hF : ∀ f, f ∈ fr σ X →
      Lt f (.Psi .zero σ (approx pre .zero (xT .zero σ pre (info R).seq .zero .zero k))) := by
    intro f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hXF).mp hf
    rw [H.hsum] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact FWOrder.k2 Ha.hnf f (Ha.fr_approx_of_pre ((mem_fr_iff (wnf_ofSummands hpreN)).mpr
        ⟨s, by rw [summands_ofSummands _ (nfl_principal hpreN)]; exact hs, hfs⟩))
    · rw [List.mem_singleton.mp hs] at hfs
      rcases spine_fr_sub hσF hσt hγF hγσ hp R hsp hRF f hfs with h | h
      · rw [← hxe k] at h
        exact FWOrder.k2 Ha.hnf f (Ha.fr_approx_of_x h)
      · exact FWOrder.k2t Ha.hnf f h
  intro v hv hne hlt
  rw [gamT_succ]
  exact gap_point Ha (H.x_zero k) (H.x_gap k) hF (fun s hs => by simp at hs) hv hne hlt

end VTower

/-- 塔に沿った内側の梯子（一般形）：`T0 = Ψ^0_σ(X)`、`X = pre ⊕ R`、塔の元は `T0` 未満で、`T0` の真の部分項で `T0` 未満の
    ものは `γ_1` 未満、`R` の `σ` についての前線は `γ_1` 未満なら、塔の梯子 `LBI σ[γ_k] σ[γ_{k+1}]` から
    `LBI R[γ_k] R[γ_{k+1}]` -/
theorem inner_lad_tower {σ X : Tm} {pre : List Tm} {R : Tm} (hT0 : WNF (.Psi .zero σ X))
    (hsum : summands X = pre ++ [R]) (hsp : PSpine σ R)
    (hT : ∀ k, gamT .zero σ pre (info R).seq .zero .zero (k + 1) =
        .Psi .zero σ (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))))
    (habs : ∀ k, (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) =
        gamT .zero σ pre (info R).seq .zero .zero (k + 1))
    (hγF : ∀ k, WNF (gamT .zero σ pre (info R).seq .zero .zero k))
    (hγσ : ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero k) σ)
    (hmono : ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero k)
        (gamT .zero σ pre (info R).seq .zero .zero (k + 1)))
    (hltT : ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) (.Psi .zero σ X))
    (hgap : ∀ v, v ∈ subs (.Psi .zero σ X) → v ≠ .Psi .zero σ X → Lt v (.Psi .zero σ X) →
        Lt v (gamT .zero σ pre (info R).seq .zero .zero 1))
    (hfrR : ∀ f, f ∈ fr σ R → Lt f (gamT .zero σ pre (info R).seq .zero .zero 1)) :
    ∀ k, LBI ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))
        ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) := by
  have hσF := hT0.psi.piF
  have hσt := hT0.psi.tgt
  have hXF := hT0.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRs : R ∈ subs (.Psi .zero σ X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  have hγ0 : gamT .zero σ pre (info R).seq .zero .zero 0 = .zero := rfl
  have hle1 : ∀ k, Le (gamT .zero σ pre (info R).seq .zero .zero 1)
      (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono (k + 1)))
  have hcl : ∀ k, Cl σ (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := fun k => by
    have h := hγF (k + 1)
    rw [hT k] at h ⊢
    exact Cl.of_psi h
  have hsh : ∀ k, ∃ s p a, gamT .zero σ pre (info R).seq .zero .zero (k + 1) = .Psi s p a :=
    fun k => ⟨_, _, _, hT k⟩
  have hpr : ∀ k, isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) = true :=
    fun k => by rw [habs k, hT k]; rfl
  intro k hL
  cases k with
  | zero =>
    obtain ⟨B, hbe, -, -⟩ := base_psi_form hσF hσt
    have hb0 : isPrincipal ((info σ).seq.big .zero) = true := by
      rw [info_tgt_reg hσt]
      show isPrincipal (oadd (base σ) .zero) = true
      rw [oadd_zero, hbe]
      rfl
    refine spine_lbi (fun _ => True) (fun _ _ _ _ => trivial) hσF hσt WNF.zero (hγF 1) (hmono 0) (hγσ 1)
      (habs 0) (hcl 0) (hsh 0) hb0 (hpr 0) hL ?_ R hsp trivial hRF hfrR
    intro τ Y hsp' _ hRF' _
    have hdom' := hsp'.domBig hσt
    obtain ⟨-, -, -, hyF, -, hRG'⟩ := psi_level_lo hσt hRF' hdom' WNF.zero (zero_lt hσt.ne_zero)
    obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_lo hσt hRF' hdom' (hγF 1) (hγσ 1)
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs .zero) (tgtInv_big _ _)
      fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
      exact Lt.asymmY hyF hρF h1 (hRG' .zero WNF.zero (zero_lt hσt.ne_zero) ρ hρ hρR.ne hρR)
    · rw [subs_zero_eq hρ] at hreg
      exact not_xm_zero hreg
  | succ k =>
    have hξF := hγF (k + 1)
    have hηF := hγF (k + 1 + 1)
    have hξη := hmono (k + 1)
    have hησ := hγσ (k + 1 + 1)
    have hG0 : ∀ v, v ∈ subs (.Psi .zero σ X) → Le (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) v →
        Le v (gamT .zero σ pre (info R).seq .zero .zero (k + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := hT0.of_mem_subs hv
      have hvt : Lt v (.Psi .zero σ X) := lt_of_le_of_ltY hvF hηF hT0 h2 (hltT (k + 1))
      have h := hgap v hv hvt.ne hvt
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) hξF hvF (hle1 k) h1) h
    have hξp : isPrincipal (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) = true := by
      rw [hT k]; rfl
    have hηp : isPrincipal (gamT .zero σ pre (info R).seq .zero .zero (k + 1 + 1)) = true := by
      rw [hT (k + 1)]; rfl
    have SG := spine_gap (fun v => v ∈ subs (.Psi .zero σ X)) (fun v hv => hT0.of_mem_subs hv)
      (fun v u hv hu => subs_trans hv hu) hσF hσt hξF hηF hξη hησ (habs k) (habs (k + 1)) hξp hηp hG0
    have htw : ∀ n u, u ∈ subs (gamT .zero σ pre (info R).seq .zero .zero n) → IsXM u →
        u ∈ subs (.Psi .zero σ X) := by
      intro n
      induction n with
      | zero =>
        intro u hu hX
        rw [hγ0] at hu
        rw [subs_zero_eq hu] at hX
        exact absurd hX not_xm_zero
      | succ n ih =>
        intro u hu hX
        rw [hT n] at hu
        rcases mem_subs_psi_iff.mp hu with e | h | h | h
        · subst e
          exact absurd hX not_xm_psi0
        · rw [subs_zero_eq h] at hX
          exact absurd hX not_xm_zero
        · exact subs_psi_p h
        · rcases xm_subs_oadd h hX with h | h
          · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands pre h hX
            have hxX : x ∈ summands X := by rw [hsum]; exact List.mem_append_left _ hx
            exact subs_psi_a (subs_trans (mem_subs_of_mem_summands hxX) hux)
          · rcases spine_xm_subs hσt R hsp _ u (hγF n) h hX with h | h
            · exact subs_trans hRs h
            · exact ih u h hX
    refine spine_lbi (fun v => v ∈ subs (.Psi .zero σ X)) (fun v u hv hu => subs_trans hv hu) hσF hσt hξF hηF
      hξη hησ (habs (k + 1)) (hcl (k + 1)) (hsh (k + 1)) (hpr k) (hpr (k + 1)) hL ?_ R hsp hRs hRF
      fun f hf => lt_of_lt_of_leY (hRF.of_mem_subs (fr_spec hf).1) (hγF 1) hηF (hfrR f hf) (hle1 (k + 1))
    intro τ Y hsp' hS' hRF' _
    have hG := (SG _ hsp' hS' hRF').1
    have hdom' := hsp'.domBig hσt
    obtain ⟨-, -, -, hyF, -, -⟩ := psi_level_lo hσt hRF' hdom' hξF (hγσ (k + 1))
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hσt hRF' hdom' hηF hησ
    refine regLB_of_tgt hyF hy'F
      (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (gamT .zero σ pre (info R).seq .zero .zero (k + 1)))
      (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · exact hG ρ (subs_trans hS' hρ) (Or.inr h1) h2
    · exact hG ρ (htw (k + 1) ρ hρ hreg) (Or.inr h1) h2

/-- 塔の元の `Ξ`・Mahlo 型の部分項は `T0 = Ψ^0_σ(X)` の部分項 -/
theorem tower_xm_subs_gen {σ X : Tm} {pre : List Tm} {R : Tm} (hσt : IsTgt σ)
    (hsum : summands X = pre ++ [R]) (hsp : PSpine σ R)
    (hT : ∀ k, gamT .zero σ pre (info R).seq .zero .zero (k + 1) =
        .Psi .zero σ (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))))
    (hγF : ∀ k, WNF (gamT .zero σ pre (info R).seq .zero .zero k) := by assumption) :
    ∀ n u, u ∈ subs (gamT .zero σ pre (info R).seq .zero .zero n) → IsXM u → u ∈ subs (.Psi .zero σ X) := by
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRs : R ∈ subs (.Psi .zero σ X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  intro n
  induction n with
  | zero =>
    intro u hu hX
    rw [show gamT .zero σ pre (info R).seq .zero .zero 0 = .zero from rfl] at hu
    rw [subs_zero_eq hu] at hX
    exact absurd hX not_xm_zero
  | succ n ih =>
    intro u hu hX
    rw [hT n] at hu
    rcases mem_subs_psi_iff.mp hu with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact subs_psi_p h
    · rcases xm_subs_oadd h hX with h | h
      · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands pre h hX
        have hxX : x ∈ summands X := by rw [hsum]; exact List.mem_append_left _ hx
        exact subs_psi_a (subs_trans (mem_subs_of_mem_summands hxX) hux)
      · rcases spine_xm_subs hσt R hsp _ u (hγF n) h hX with h | h
        · exact subs_trans hRs h
        · exact ih u h hX

/-- 外側の型の非正則な対角化（調整・ずらしなし、`R` は `σ` の上の背骨）の列の区間の下界 -/
theorem lbi_diag_out_nonreg {π X σ : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big σ)
    (hσt : IsTgt σ) (hπσ : Lt π σ) (hRσ : R ≠ σ) (hsp : PSpine σ R) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hdR' : (info R).seq.dom = .big σ := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRN.1 hdR
  have hσF := hRU.hσF
  have hRG : BigGap R σ (info R).seq := by
    have h := seqI_all R hRN.1
    unfold SeqI at h
    rw [hdR'] at h
    exact h.2.1 hRN.2
  have hlt : ltB σ π = false := by
    cases e : ltB σ π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hπF hσF hπσ)
  have hσπ : σ ≠ π := fun e => by rw [e] at hπσ; exact Lt.irrefl _ hπσ
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  -- 仮想的な `T = Ψ^0_σ(X)`
  have hP := ht.psi
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRC : inC R X π = true := inC_of_mem_summands hXF hP.Ca hRm
  have hσC : inC σ X π = true := hRU.hσC X π hXF hπF hRC
  have htσ : WNF (.Psi .zero σ X) :=
    wnf_psi0 hσF hσt hXF (inC_mono_d hπF hσF (Or.inr hπσ) hXF hP.Ca)
      (fun q hq => (arg_of_inC hq hσC (Lt.asymmY hπF hσF hπσ)).2)
  have H : DiagHyp .zero σ X .zero .zero pre [] R (info R).seq :=
    { ht := htσ, hsum := hsum, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := zero_lt hR0, hQσ := hσ0,
      hI := IdxHyp.zero htσ, hξ := zero_le _ }
  have hG : (Tm.zero) = sStart σ (oadd (ofSummands pre) R) .zero .zero := rfl
  obtain ⟨hxe, hT, habs, hγp⟩ := tower_H_facts H hσt hdR' hRσ
  have hγF : ∀ k, WNF (gamT .zero σ pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero k) σ := fun k => (H.tower k).2.1
  have hmono := H.gamT_mono
  have hltT := tower_lt_nonreg H hσt hdR' hRσ hsp
  have hgapT := tower_gap_nonreg H hσt hdR' hRσ hsp
  have hσs : σ ∈ subs (.Psi .zero σ X) := subs_psi_p (self_mem_subs σ)
  have hRs : R ∈ subs (.Psi .zero σ X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero n))) := by
    intro n
    rw [he, app_shiftN_nat j _ hdR' hlt, app_nat_out (genPsi0 π) H hσπ hG hdR' hlt n (Or.inl rfl)]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
    rw [zero_oadd (H.tower n).2.2.hx, nsum_zero _ (H.tower n).2.2.hx, hxe n]
  -- `X` の `σ` についての前線は塔の元未満
  have hfrX : ∀ k f, f ∈ fr σ X → Lt f (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
    intro k f hfX
    have hfT : Lt f (.Psi .zero σ X) := FWOrder.k2 htσ f hfX
    exact hgapT k f (subs_psi_a (fr_spec hfX).1) hfT.ne hfT
  have hfrRσ : ∀ f, f ∈ fr σ R → Lt f (gamT .zero σ pre (info R).seq .zero .zero 1) := fun f hf =>
    hfrX 0 f ((mem_fr_iff hXF).mpr ⟨R, hRm, hf⟩)
  have hIL := inner_lad_tower htσ hsum hsp hT habs hγF hγσ hmono hltT (hgapT 0) hfrRσ
  have htw := tower_xm_subs_gen hσt hsum hsp hT
  -- `R[γ_k]` の性質
  have hxF : ∀ k, WNF ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) := fun k =>
    (hRU.good.1 _ (hγF k) (hγσ k)).1
  have hxlt : ∀ k, Lt ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))
      ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) := fun k =>
    hRU.good.2 _ _ (hγF k) (hγF (k + 1)) (hmono k) (hγσ (k + 1))
  have hxp : ∀ k, isPrincipal ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) = true :=
    fun k => big_prin_of_ne hRN.2 hdR' hRσ _
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) →
      Le u s := by
    intro k s hs u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    have hsF := (hpreN.1 s hs).1
    exact le_of_ne_gtY (hxF k) hsF (leB_iff.mp (head_le_pre (rest := []) hN (hxF k)
      (hRU.good.1 _ (hγF k) (hγσ k)).2 s _ [] hs (summands_principal (hxp k))))
  -- 塔の梯子
  have hTL : ∀ k, LBI ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))
      ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) := by
    intro k
    induction k with
    | zero =>
      rw [habs 0]
      show LBI ((info σ).seq.big .zero) _
      rw [info_tgt_reg hσt]
      show LBI (oadd (base σ) .zero) _
      rw [oadd_zero]
      exact lbi_base hσF hσt (hγF (0 + 1)) (hγσ (0 + 1))
    | succ k ih =>
      have hL := hIL k ih
      have hL' := lbi_oadd_pre hpreN (hxF k) (hxF (k + 1)) (Or.inr (hxlt k)) (hge (k + 1)) hL
      have hAA' := oadd_lt_oadd hpreF (hxF k) (hxF (k + 1)) (hxlt k)
      -- 正則項の性質
      have hR : RegLB (gamT .zero σ pre (info R).seq .zero .zero (k + 1))
          (gamT .zero σ pre (info R).seq .zero .zero (k + 1 + 1)) := by
        have hS0 := tgtOK_self (.Psi .zero σ X)
        have htg : TgtOK (fun ρ => ρ ∈ subs (.Psi .zero σ X) ∨ ρ ∈ subs (gamT .zero σ pre (info R).seq .zero .zero k))
            (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
          rw [hT k]
          refine tgtOK_psi (Or.inl (Or.inl hσs)) (tgtOK_zero _) ((hS0.sub hσs).mono fun _ h => Or.inl h)
            (tgtOK_oadd (tgtOK_ofSummands fun s hs => (hS0.sub (subs_psi_a (mem_subs_of_mem_summands
              (by rw [hsum]; exact List.mem_append_left _ hs)))).mono fun _ h => Or.inl h)
              ((tgtInv_big R _).mono fun ρ h => h.elim (fun h => Or.inl (subs_trans hRs h)) Or.inr))
        refine regLB_of_tgt (hγF (k + 1)) (hγF (k + 1 + 1)) _ htg fun ρ hρ hρF hreg h1 h2 => ?_
        have hρT : Lt ρ (.Psi .zero σ X) := lt_of_le_of_ltY hρF (hγF (k + 1 + 1)) htσ h2 (hltT (k + 1))
        have hne : ρ ≠ .Psi .zero σ X := by
          rcases hreg with ⟨m, q, rfl⟩ | ⟨s, κ, a, rfl, hs⟩
          · intro e
            cases e
          · intro e
            cases e
            exact hs rfl
        have hρs : ρ ∈ subs (.Psi .zero σ X) := hρ.elim id fun h => htw k ρ h hreg
        exact Lt.asymmY (hγF (k + 1)) hρF h1 (hgapT k ρ hρs hne hρT)
      -- 前線の条件
      have hfr' : ∀ f, f ∈ fr σ (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero
          (k + 1)))) → Le f (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
        intro f hf
        rcases mem_fr_oadd hpreF (hxF (k + 1)) hf with h | h
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
          rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
          exact Or.inr (hfrX k f ((mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
        · have hbη : Lt ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) σ := by
            rw [habs k]; exact hγσ (k + 1)
          have hsh : ∃ s p a, (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) = .Psi s p a :=
            ⟨_, _, _, by rw [habs k, hT k]⟩
          have hp : isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) = true := by
            rw [habs k]; exact hγp k
          rcases spine_fr_bot hσF hσt (hγF (k + 1)) (hγσ (k + 1)) hbη hsh hp R hsp hRN.1 f h with h | h | h
          · exact Or.inr (hfrX k f ((mem_fr_iff hXF).mpr ⟨R, hRm, h⟩))
          · have hyF := hγF (k + 1)
            rw [hT k] at hyF ⊢
            exact Or.inr (FWOrder.k2t hyF f h)
          · rw [h, habs k]
            exact Or.inl rfl
      have hyF := hγF (k + 1)
      have hy'F := hγF (k + 1 + 1)
      have hfr'' : ∀ f, f ∈ fr σ (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero
          (k + 1)))) → Le f (.Psi .zero σ (oadd (ofSummands pre) ((info R).seq.big
            (gamT .zero σ pre (info R).seq .zero .zero k)))) := fun f hf => by
        have h := hfr' f hf
        rwa [hT k] at h
      rw [hT k] at hyF hR
      rw [hT (k + 1)] at hy'F hR
      rw [habs k, habs (k + 1), hT k, hT (k + 1)]
      exact lbi_coll hyF hy'F hAA' hfr'' hR hL'
  -- 外側の列：`π` への崩壊
  have hI := seqI_dom_nat ht hd
  have hgapX : ∀ n f, f ∈ fr π X → Lt f ((info (.Psi .zero π X)).seq.nat n) := by
    intro n f hfX
    have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    exact hI.2 n f hfs' hft.ne hft
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  rw [hy] at hyF
  have hL := lbi_oadd_pre hpreN (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hge (n + 1)) (hIL n (hTL n))
  refine lbi_seq_coll ht hd n hy hy' (oadd_lt_oadd hpreF (hxF n) (hxF (n + 1)) (hxlt n)) ?_ hL
  intro f hf
  rcases mem_fr_oadd hpreF (hxF (n + 1)) hf with h | h
  · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    have := hgapX n f ((mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    rw [hy] at this
    exact Or.inr this
  · have hp : isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1))) = true := by
      rw [habs n]; exact hγp n
    rcases spine_fr_low hπF hσF hσt hπσ (hγF (n + 1)) (hγσ (n + 1)) (habs n) hp R hsp hRN.1 f h with h | h
    · have := hgapX n f ((mem_fr_iff hXF).mpr ⟨R, hRm, h⟩)
      rw [hy] at this
      exact Or.inr this
    · have hγF' := hγF (n + 1)
      rw [hT n] at h hγF'
      by_cases hγπ : Lt (.Psi .zero σ (oadd (ofSummands pre) ((info R).seq.big
          (gamT .zero σ pre (info R).seq .zero .zero n)))) π
      · simp only [fr, hγπ, ↓reduceIte, List.mem_singleton] at h
        rw [h]
        exact Or.inr (psi_lt_psi_tgt hγF' hyF hπσ hγπ)
      · simp only [fr, hγπ, ↓reduceIte, List.mem_append] at h
        rcases h with (h | h) | h
        · simp at h
        · have := hgapX n f ((mem_fr_iff hXF).mpr ⟨R, hRm, spine_fr_low_base hπF hσF hσt hπσ R hsp hRN.1 f h⟩)
          rw [hy] at this
          exact Or.inr this
        · exact Or.inr (FWOrder.k2 hyF f h)

/-- 対角化の残り（外側の型の非正則で背骨が素の場合を除く） -/
def DiagRestGen5 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true) →
    ¬ (σ = π ∧ R ≠ π ∧ c = .zero ∧ i = 0) →
    ¬ (σ ≠ π ∧ IsTgt σ ∧ R ≠ σ ∧ c = .zero ∧ i = 0 ∧ PSpine σ R) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen4_of (h : DiagRestGen5) : DiagRestGen4 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hIH
  by_cases hout : σ ≠ π ∧ IsTgt σ ∧ R ≠ σ ∧ c = .zero ∧ i = 0 ∧ PSpine σ R
  · obtain ⟨hσπ, hσt, hRσ, hc, hi, hsp⟩ := hout
    subst hc hi
    have he' : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero := he
    have hXF := ht.psi.aF
    have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
    have hσF := (seqI_dom_big hRF hdR).1.hσF
    have hπF := ht.psi.piF
    have hπσ : Lt π σ := by
      have hn : ¬ Lt σ π := fun h' => by rw [ltB_iff.mpr h'] at hl; cases hl
      rcases le_of_not_ltY hσF hπF hn with e | h'
      · exact absurd e.symm hσπ
      · exact h'
    exact ladL_of_nat fun hd n => lbi_diag_out_nonreg ht hd hsum hdR hσt hπσ hRσ hsp j he' n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hIH

/-- 全体の帰着（外側の型の非正則な対角化は背骨が素でない場合に帰着） -/
theorem ladderLB_of_leaves15 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest)
    (hSA : SuccAppRest4) (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves14 hI (diagRestGen4_of hD) hS hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
