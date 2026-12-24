import Compact.FS.LadKeepFr108

/-! 内側の梯子の一般の背骨（`ISpine`）：素の背骨（`PSpine`）に、添字型の段（`R = Ψ^0_τ(Y'+1)`、
`R[ζ] = Ψ^{Q ⊕ R'[ζ]}_τ(Y')`、`m(τ) = Q ⊕ R'`、`m(τ) < τ`）と `Ξ` 型の段（`R = Ψ^0_{Ξ_n(q)}(q+1)`、`q = Q ⊕ π`、
`R[ζ] = Ξ_n(Q ⊕ (π[ζ] + 1))`）を加え、その上に `Ψ^0` の段を重ねたもの。
* `gspine_gap`：段の隙間と閉包の移し替え（`spine_gap` の一般化）。
* `gspine_fr`：上の目標についての前線（`spine_fr` の一般化）。
* `gspine_lbi`：区間の下界（`spine_lbi` の一般化）。 -/

namespace RTKA.Fund

open Tm W

/-- 一般の背骨 -/
inductive ISpine (π : Tm) : Tm → Prop
  | sp {R : Tm} : PSpine π R → ISpine π R
  | psi {τ Y R' : Tm} {Q : List Tm} : summands Y = Q ++ [R'] → Lt π τ → dom (.Psi .zero τ Y) = .big π →
      (∀ ζ, WNF ζ → (info (.Psi .zero τ Y)).seq.big ζ = .Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big ζ))) →
      ISpine π R' → ISpine π (.Psi .zero τ Y)
  | psiA {τ Y R' c r : Tm} {Q T : List Tm} : summands Y = Q ++ [R'] → Lt π τ → dom (.Psi .zero τ Y) = .big π →
      argR? τ = some r → summands r = Q ++ T → ((∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T)) →
      (∀ ζ, (info (.Psi .zero τ Y)).seq.big ζ =
        .Psi .zero τ (oadd (ofSummands Q) (oadd c ((info R').seq.big ζ)))) →
      ISpine π R' → ISpine π (.Psi .zero τ Y)
  | idx {τ Y Y' R' : Tm} {Q : List Tm} : summands (mi τ) = Q ++ [R'] → Lt (mi τ) τ →
      dom (.Psi .zero τ Y) = .big π → Y = succT Y' →
      (info (.Psi .zero τ Y)).seq = .app τ (.idx τ Y') Q R' (info R').seq .zero .zero →
      ISpine π R' → ISpine π (.Psi .zero τ Y)
  | xi {n : Nat} {q : Tm} {Q : List Tm} : summands q = Q ++ [π] → dom (.Psi .zero (.Xi n q) (sc q)) = .big π →
      (info (.Psi .zero (.Xi n q) (sc q))).seq = .app (.Xi n q) (.xi n) Q π (info π).seq .zero .one →
      ISpine π (.Psi .zero (.Xi n q) (sc q))

theorem ISpine.domBig {π R : Tm} (hπt : IsTgt π) (h : ISpine π R) : dom R = .big π := by
  cases h with
  | sp h => exact h.domBig hπt
  | psi _ _ hd _ _ => exact hd
  | psiA _ _ hd _ _ _ _ _ => exact hd
  | idx _ _ hd _ _ _ => exact hd
  | xi _ hd _ => exact hd

theorem ISpine.prin {π R ζ : Tm} (h : ISpine π R) (h0 : isPrincipal ((info π).seq.big ζ) = true)
    (hζ : WNF ζ := by assumption) :
    isPrincipal ((info R).seq.big ζ) = true := by
  cases h with
  | sp h => exact h.prin h0
  | psi _ _ _ hb _ => rw [hb _ hζ]; rfl
  | psiA _ _ _ _ _ _ hb _ => rw [hb]; rfl
  | idx _ _ _ _ hs _ => rw [hs]; rfl
  | xi _ _ hs => rw [hs]; rfl

theorem ISpine.big_ne_one {π R ζ : Tm} (h : ISpine π R) (h0 : (info π).seq.big ζ ≠ .one)
    (hζ : WNF ζ := by assumption) :
    (info R).seq.big ζ ≠ .one := by
  cases h with
  | sp h => exact h.big_ne_one h0
  | psi _ _ _ hb _ => rw [hb _ hζ]; intro e; cases e
  | psiA _ _ _ _ _ _ hb _ => rw [hb]; intro e; cases e
  | idx _ _ _ _ hs _ => rw [hs]; intro e; cases e
  | xi _ _ hs => rw [hs]; intro e; cases e

/-- 段の性質（`psi_level` の一般化：中の項は共終数が `π` なら何でもよい） -/
theorem psi_levelD {π τ Y R' : Tm} {Q : List Tm} (hRF : WNF (.Psi .zero τ Y))
    (hsum : summands Y = Q ++ [R']) (hdom : dom R' = .big π) :
    NFL (Q ++ [R']) ∧ WNF R' ∧ R' ∈ subs (.Psi .zero τ Y) ∧ R' ∈ summands Y ∧
      ∀ ζ, WNF ζ → Lt ζ π → isPrincipal ((info R').seq.big ζ) = true →
        WNF ((info R').seq.big ζ) ∧ Lt ((info R').seq.big ζ) R' ∧
        summands (oadd (ofSummands Q) ((info R').seq.big ζ)) = Q ++ [(info R').seq.big ζ] ∧
        ∀ s, s ∈ Q → Le ((info R').seq.big ζ) s := by
  have hYF := hRF.psi.aF
  have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
  have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hdom
  have hQN := nfl_append_left hN
  refine ⟨hN, hR'F, subs_psi_a (mem_subs_of_mem_summands hR'm), hR'm, fun ζ hζF hζπ hxp => ?_⟩
  have hxF := (hR'U.good.1 ζ hζF hζπ).1
  have hxR := (hR'U.good.1 ζ hζF hζπ).2
  refine ⟨hxF, hxR, ?_, fun s hs => ?_⟩
  · rw [summands_oadd_pre hQN hxF (head_le_pre (rest := []) hN hxF hxR), summands_principal hxp]
  · have hsF := (hQN.1 s hs).1
    exact le_of_ne_gtY hxF hsF (leB_iff.mp (head_le_pre (rest := []) hN hxF hxR s _ [] hs
      (summands_principal hxp)))

theorem psi_levelG {π τ Y R' : Tm} {Q : List Tm} (hπt : IsTgt π) (hRF : WNF (.Psi .zero τ Y))
    (hsum : summands Y = Q ++ [R']) (hR' : ISpine π R') :
    NFL (Q ++ [R']) ∧ WNF R' ∧ R' ∈ subs (.Psi .zero τ Y) ∧ R' ∈ summands Y ∧
      ∀ ζ, WNF ζ → Lt ζ π → isPrincipal ((info R').seq.big ζ) = true →
        WNF ((info R').seq.big ζ) ∧ Lt ((info R').seq.big ζ) R' ∧
        summands (oadd (ofSummands Q) ((info R').seq.big ζ)) = Q ++ [(info R').seq.big ζ] ∧
        ∀ s, s ∈ Q → Le ((info R').seq.big ζ) s :=
  psi_levelD hRF hsum (hR'.domBig hπt)

/-- 添字型の段の列の項 -/
theorem idx_big_form {π τ Y Y' R' : Tm} {Q : List Tm} (hπt : IsTgt π) (hR' : ISpine π R') (hR'F : WNF R')
    (hseq : (info (.Psi .zero τ Y)).seq = .app τ (.idx τ Y') Q R' (info R').seq .zero .zero)
    {ζ : Tm} (hζF : WNF ζ) (hζπ : Lt ζ π) :
    (info (.Psi .zero τ Y)).seq.big ζ = .Psi (oadd (ofSummands Q) ((info R').seq.big ζ)) τ Y' := by
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
  have hxF := (hR'U.good.1 ζ hζF hζπ).1
  rw [hseq]
  show Tm.Psi (oadd (ofSummands Q) (nsum .zero (nsum .zero ((info R').seq.big ζ)))) τ Y' = _
  rw [zero_nsum _ hxF, zero_nsum _ hxF]

/-- `Ξ` 型の段の列の項 -/
theorem xi_big_form {π : Tm} {n : Nat} {q : Tm} {Q : List Tm} (hπF : WNF π) (hπt : IsTgt π)
    (hseq : (info (.Psi .zero (.Xi n q) (sc q))).seq = .app (.Xi n q) (.xi n) Q π (info π).seq .zero .one)
    {ζ : Tm} (hζF : WNF ζ) (hζπ : Lt ζ π) :
    (info (.Psi .zero (.Xi n q) (sc q))).seq.big ζ = .Xi n (oadd (ofSummands Q) (succT ((info π).seq.big ζ))) := by
  have hrd : dom π = .big π := by
    show (info π).seq.dom = _
    rw [info_tgt_reg hπt]
    rfl
  obtain ⟨hπU, -⟩ := seqI_dom_big hπF hrd
  have hxF := (hπU.good.1 ζ hζF hζπ).1
  rw [hseq]
  show Tm.Xi n (oadd (ofSummands Q) (nsum .one (nsum .zero ((info π).seq.big ζ)))) = _
  rw [zero_nsum _ hxF, nsum_one_left hxF]

/-- 一般の背骨に沿った段の隙間と閉包の移し替え（`spine_gap` の一般化） -/
theorem ispine_gap {π ξ η : Tm} (S : Tm → Prop) (hSF : ∀ v, S v → WNF v)
    (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hπF : WNF π) (hπt : IsTgt π) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η) (hηπ : Lt η π)
    (hξb : (info π).seq.big ξ = ξ) (hηb : (info π).seq.big η = η)
    (hξp : isPrincipal ξ = true) (hηp : isPrincipal η = true)
    (hG0 : ∀ v, S v → Le ξ v → Le v η → False) :
    ∀ R, ISpine π R → S R → WNF R →
      (∀ v, S v → Le ((info R).seq.big ξ) v → Le v ((info R).seq.big η) → False) ∧
      (∀ g d, S g → S d → WNF g → WNF d → Lt η d → inC ((info R).seq.big ξ) g d = true →
        inC ((info R).seq.big η) g d = true) := by
  have hξπ : Lt ξ π := lt_transY hξF hηF hπF hξη hηπ
  have hξp' : isPrincipal ((info π).seq.big ξ) = true := by rw [hξb]; exact hξp
  have hηp' : isPrincipal ((info π).seq.big η) = true := by rw [hηb]; exact hηp
  have hξ1 := big_tgt_ne_one' hπF hπt hξF
  intro R hR
  induction hR with
  | sp h =>
    intro hS hRF
    exact spine_gap S hSF hSsub hπF hπt hξF hηF hξη hηπ hξb hηb hξp hηp hG0 _ h hS hRF
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hS hRF
    obtain ⟨hN, hR'F, hR's, -, hlev⟩ := psi_levelG hπt hRF hsum hR'
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hR's) hR'F
    have hxp := hR'.prin hξp'
    have hx'p := hR'.prin hηp'
    obtain ⟨hxF, -, hsA, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    obtain ⟨-, -, hπy, hyF, -, -⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    rw [hbig ξ (by assumption)] at hπy hyF
    rw [hbig η (by assumption)] at hy'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) ((info R').seq.big ξ)) u →
        Le u (oadd (ofSummands Q) ((info R').seq.big η)) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hxF hxp hx'F hx'p
        (Or.inr hxx') (hSF u hu) hsA hsA' h1 h2
      exact hG' h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, S g → S d → WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) ((info R').seq.big ξ)) g d = true →
        inC (oadd (ofSummands Q) ((info R').seq.big η)) g d = true := by
      intro g d hg hd hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rw [List.mem_singleton.mp hz]
        exact hCT' g d hg hd hgF hdF hηd (hA _ (List.mem_append_right _ List.mem_cons_self))
    have hG := gap_psi0 S hSF hSsub hyF hy'F hAA' hAG fun s κ a hv h1 _ hA => by
      have hvF := hSF _ hv
      exact hCTA a _ (hSsub _ a hv (subs_psi_a (self_mem_subs a))) hv hvF.psi.aF hvF
        (lt_transY hηF hπF hvF hηπ (lt_transY hπF hyF hvF hπy h1)) hA
    rw [hbig ξ (by assumption), hbig η (by assumption)]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_psi_iff.mp hC with h | ⟨hτC, -, hAC, hAg⟩
    · by_cases h' : Lt (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big η))) d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · have hA'g : Lt (oadd (ofSummands Q) ((info R').seq.big η)) g :=
        Classical.byContradiction fun hn => hAG g hg (Or.inr hAg) (le_of_not_ltY hA'F hgF hn)
      exact inC_psi_iff.mpr (Or.inr ⟨hτC, inC_zero _ _, hCTA g d hg hd hgF hdF hηd hAC, hA'g⟩)
  | @psiA τ Y R' c r Q T hsum hπτ hdom hr hrT hc hbig hR' ih =>
    intro hS hRF
    obtain ⟨hN, hR'F, hR's, -, hlev⟩ := psi_levelG hπt hRF hsum hR'
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hR's) hR'F
    have hxp := hR'.prin hξp'
    have hx'p := hR'.prin hηp'
    obtain ⟨hxF, -, -, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, -, hgex'⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    obtain ⟨hcF, hcs, hcQ⟩ := adjc_facts hRF.psi.piF hr hrT hc
    obtain ⟨cc, hsx, hsx', hcc⟩ := adj_level_fixed S hSsub hS hr hcF hcs hxF hxp hx'F hx'p hxx'
      (one_lt_of_prin hxF hxp (hR'.big_ne_one hξ1)) hG'
    obtain ⟨hQ', hsA, hsA'⟩ := adj_level_summands hQN hcF hcQ hxF hx'F hxx' hgex' hsx hsx' hcc
    have hcxF := wnf_oadd hcF hxF
    have hcx'F := wnf_oadd hcF hx'F
    have hAF := wnf_oadd hQF hcxF
    have hA'F := wnf_oadd hQF hcx'F
    obtain ⟨-, -, hπy, hyF, -, -⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    rw [hbig ξ] at hπy hyF
    rw [hbig η] at hy'F
    have hAA' := oadd_lt_oadd hQF hcxF hcx'F (oadd_lt_oadd hcF hxF hx'F hxx')
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) (oadd c ((info R').seq.big ξ))) u →
        Le u (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand hQ' hxF hxp hx'F hx'p
        (Or.inr hxx') (hSF u hu) hsA hsA' h1 h2
      exact hG' h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, S g → S d → WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) (oadd c ((info R').seq.big ξ))) g d = true →
        inC (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) g d = true := by
      intro g d hg hd hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rw [List.mem_singleton.mp hz]
        exact hCT' g d hg hd hgF hdF hηd (hA _ (List.mem_append_right _ List.mem_cons_self))
    have hG := gap_psi0 S hSF hSsub hyF hy'F hAA' hAG fun s κ a hv h1 _ hA => by
      have hvF := hSF _ hv
      exact hCTA a _ (hSsub _ a hv (subs_psi_a (self_mem_subs a))) hv hvF.psi.aF hvF
        (lt_transY hηF hπF hvF hηπ (lt_transY hπF hyF hvF hπy h1)) hA
    rw [hbig ξ, hbig η]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_psi_iff.mp hC with h | ⟨hτC, -, hAC, hAg⟩
    · by_cases h' : Lt (.Psi .zero τ (oadd (ofSummands Q) (oadd c ((info R').seq.big η)))) d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · have hA'g : Lt (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) g :=
        Classical.byContradiction fun hn => hAG g hg (Or.inr hAg) (le_of_not_ltY hA'F hgF hn)
      exact inC_psi_iff.mpr (Or.inr ⟨hτC, inC_zero _ _, hCTA g d hg hd hgF hdF hηd hAC, hA'g⟩)
  | @idx τ Y Y' R' Q hμ hμτ hdom hYs hseq hR' ih =>
    intro hS hRF
    have hτF := hRF.psi.piF
    have hτt := hRF.psi.tgt
    have hR'm : R' ∈ summands (mi τ) := by rw [hμ]; exact List.mem_append_right _ List.mem_cons_self
    have hR'1 : R' ≠ .one := fun e => by
      have hrd := hR'.domBig hπt
      rw [e] at hrd
      simp [dom, info, SeqD.dom] at hrd
    have hμ1 : mi τ ≠ .one := fun e => by
      rw [e] at hR'm
      exact hR'1 (by simpa [summands] using hR'm)
    have hμs := mi_mem_subs hτt hμ1
    have hμF : WNF (mi τ) := hτF.of_mem_subs hμs
    have hN : NFL (Q ++ [R']) := hμ ▸ nfl_summands hμF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'F : WNF R' := hμF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    have hR'sR : R' ∈ subs (.Psi .zero τ Y) := subs_psi_p (subs_trans hμs (mem_subs_of_mem_summands hR'm))
    have hπO : ∀ c, τ ≠ .Om c := fun c e => by
      subst e
      exact hμ1 rfl
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hR'sR) hR'F
    have hxp := hR'.prin hξp'
    have hx'p := hR'.prin hηp'
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxF := (hR'U.good.1 ξ hξF hξπ).1
    have hxR := (hR'U.good.1 ξ hξF hξπ).2
    have hx'F := (hR'U.good.1 η hηF hηπ).1
    have hx'R := (hR'U.good.1 η hηF hηπ).2
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hsA : summands (oadd (ofSummands Q) ((info R').seq.big ξ)) = Q ++ [(info R').seq.big ξ] := by
      rw [summands_oadd_le hQN hxF (ge_of_last hN hR'F hxF hxR), summands_principal hxp]
    have hsA' : summands (oadd (ofSummands Q) ((info R').seq.big η)) = Q ++ [(info R').seq.big η] := by
      rw [summands_oadd_le hQN hx'F (ge_of_last hN hR'F hx'F hx'R), summands_principal hx'p]
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) ((info R').seq.big ξ)) u →
        Le u (oadd (ofSummands Q) ((info R').seq.big η)) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hxF hxp hx'F hx'p
        (Or.inr hxx') (hSF u hu) hsA hsA' h1 h2
      exact hG' h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, S g → S d → WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) ((info R').seq.big ξ)) g d = true →
        inC (oadd (ofSummands Q) ((info R').seq.big η)) g d = true := by
      intro g d hg hd hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rw [List.mem_singleton.mp hz]
        exact hCT' g d hg hd hgF hdF hηd (hA _ (List.mem_append_right _ List.mem_cons_self))
    obtain ⟨-, -, -, hyF0, -, hRG⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F0, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hbξ := idx_big_form hπt hR' hR'F hseq hξF hξπ
    have hbη := idx_big_form hπt hR' hR'F hseq hηF hηπ
    have hyF := hyF0
    have hy'F := hy'F0
    rw [hbξ] at hyF
    rw [hbη] at hy'F
    have hμR := mi_lt_psi0 hRF hμτ hμ1
    have hμy := hRG ξ hξF hξπ _ (subs_psi_p hμs) hμR.ne hμR
    rw [hbξ] at hμy
    have hz'μ : Lt (oadd (ofSummands Q) ((info R').seq.big η)) (mi τ) := hy'F.psi.mlt
    have hz'y := lt_transY hA'F hμF hyF hz'μ hμy
    have hG := gap_idx S hSF hSsub hyF hy'F hπO hAA' hz'y hAG
    rw [hbξ, hbη]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_psi_iff.mp hC with h | ⟨hτC, hAC, hY'C, hY'g⟩
    · by_cases h' : Lt (.Psi (oadd (ofSummands Q) ((info R').seq.big η)) τ Y') d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · exact inC_psi_iff.mpr (Or.inr ⟨hτC, hCTA g d hg hd hgF hdF hηd hAC, hY'C, hY'g⟩)
  | @xi n q Q hsq hdom hseq =>
    intro hS hRF
    have hρF := hRF.psi.piF
    have hqF := hρF.xi.2.1
    have hN : NFL (Q ++ [π]) := hsq ▸ nfl_summands hqF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hgs : ∀ x, WNF x → Lt x π → ∀ s, s ∈ Q → ∀ u, u ∈ summands (succT x) → Le u s := by
      intro x hxF hxπ s hs u hu
      rw [summands_succT] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact ge_of_last hN hπF hxF hxπ s hs u hu
      · rw [List.mem_singleton.mp hu]
        by_cases e : s = .one
        · exact Or.inl e.symm
        · exact Or.inr (one_lt_of_prin (hQN.1 s hs).1 (hQN.1 s hs).2 e)
    have hsA : summands (oadd (ofSummands Q) (succT ξ)) = Q ++ ξ :: [.one] := by
      rw [summands_oadd_le hQN (succT_WNF hξF) (hgs ξ hξF hξπ), summands_succT, summands_principal hξp]
      rfl
    have hsA' : summands (oadd (ofSummands Q) (succT η)) = Q ++ η :: [.one] := by
      rw [summands_oadd_le hQN (succT_WNF hηF) (hgs η hηF hηπ), summands_succT, summands_principal hηp]
      rfl
    have hAF := wnf_oadd hQF (succT_WNF hξF)
    have hA'F := wnf_oadd hQF (succT_WNF hηF)
    have hAA' : Lt (oadd (ofSummands Q) (succT ξ)) (oadd (ofSummands Q) (succT η)) :=
      oadd_lt_oadd hQF (succT_WNF hξF) (succT_WNF hηF) (succT_lt_succT hξF hηF hξη)
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) (succT ξ)) u → Le u (oadd (ofSummands Q) (succT η)) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hξF hξp hηF hηp
        (Or.inr hξη) (hSF u hu) hsA hsA' h1 h2
      exact hG0 h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) (succT ξ)) g d = true → inC (oadd (ofSummands Q) (succT η)) g d = true := by
      intro g d hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rcases List.mem_cons.mp hz with hz | hz
        · subst hz
          exact WFY.inC_of_ltY g hηF hdF hηd
        · rw [List.mem_singleton.mp hz]
          simp [inC]
    obtain ⟨-, -, hπy, hyF0, -, -⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F0, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hbξ := xi_big_form hπF hπt hseq hξF hξπ
    have hbη := xi_big_form hπF hπt hseq hηF hηπ
    rw [hξb] at hbξ
    rw [hηb] at hbη
    have hyF := hyF0
    have hy'F := hy'F0
    rw [hbξ] at hyF hπy
    rw [hbη] at hy'F
    have hG := gap_xi S hSF hSsub hyF hy'F hAA' hAG fun g d _ _ hgF hdF hyd hA =>
      hCTA g d hgF hdF (lt_transY hηF hπF hdF hηπ (lt_transY hπF hyF hdF hπy hyd)) hA
    rw [hbξ, hbη]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_xi_iff.mp hC with h | ⟨hAC, hAg⟩
    · by_cases h' : Lt (.Xi n (oadd (ofSummands Q) (succT η))) d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · have hA'g : Lt (oadd (ofSummands Q) (succT η)) g :=
        Classical.byContradiction fun hn => hAG g hg (Or.inr hAg) (le_of_not_ltY hA'F hgF hn)
      exact inC_xi_iff.mpr (Or.inr ⟨hCTA g d hgF hdF hηd hAC, hA'g⟩)

/-- 一般の背骨の列の項の、上の目標についての前線（`spine_fr` の一般化） -/
theorem ispine_fr {π η : Tm} (hπF : WNF π) (hπt : IsTgt π) (hηF : WNF η) (hηπ : Lt η π)
    (hηb : (info π).seq.big η = η) (hηcl : Cl π η) (hηsh : ∃ s p a, η = .Psi s p a)
    (hηp : isPrincipal ((info π).seq.big η) = true) :
    ∀ R, ISpine π R → WNF R → ∀ τ' y, WNF τ' → IsTgt τ' → Lt π τ' → WNF y → Lt η y →
      (∀ f, f ∈ fr π τ' → Lt f η) → (∀ f, f ∈ fr τ' R → Lt f y) →
      ∀ f, f ∈ fr τ' ((info R).seq.big η) → Lt f y := by
  intro R hR
  induction hR with
  | sp h =>
    intro hRF
    exact spine_fr hπF hπt hηF hηπ hηb hηcl hηsh hηp _ h hRF
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_levelG hπt hRF hsum hR'
    have hx'p := hR'.prin hηp
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    rw [hbig η (by assumption)] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big η))) τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero τ Y) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big π from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηπ hηcl hfrτ'
          rw [hbig η (by assumption)] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero τ Y ∈ fr τ' (.Psi .zero τ Y) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hfrY : ∀ f, f ∈ fr τ' Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrR f (by
          simp only [fr, hnR, ↓reduceIte, List.mem_append]
          exact Or.inl (Or.inr hf))
      · rcases mem_fr_oadd hQF hx'F hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · exact ih hR'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
            (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_levelG hπt hRF hsum hR'
    have hx'p := hR'.prin hηp
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    rw [hbig η] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) (oadd ca ((info R').seq.big η)))) τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero τ Y) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big π from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηπ hηcl hfrτ'
          rw [hbig η] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero τ Y ∈ fr τ' (.Psi .zero τ Y) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hfrY : ∀ f, f ∈ fr τ' Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      have hfrτ : ∀ f, f ∈ fr τ' τ → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inr hf'))
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrτ f hf
      · rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · rcases mem_fr_oadd hcF hx'F hf with hf | hf
          · have hτnτ' : ¬ Lt τ τ' := fun h => hlt (lt_transY hRηF hτF hτ'F (lt_psi_targetY hRηF) h)
            exact hfrτ f (fr_argR_sub hr hτnτ' f (fr_adjc hrF hrT hca f hf))
          · exact ih hR'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
              (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @idx τ Y Y' R' Q hμ hμτ hdom hYs hseq hR' ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    have hτF := hRF.psi.piF
    have hτt := hRF.psi.tgt
    have hR'm : R' ∈ summands (mi τ) := by rw [hμ]; exact List.mem_append_right _ List.mem_cons_self
    have hR'1 : R' ≠ .one := fun e => by
      have hrd := hR'.domBig hπt
      rw [e] at hrd
      simp [dom, info, SeqD.dom] at hrd
    have hμ1 : mi τ ≠ .one := fun e => by
      rw [e] at hR'm
      exact hR'1 (by simpa [summands] using hR'm)
    have hμs := mi_mem_subs hτt hμ1
    have hμF : WNF (mi τ) := hτF.of_mem_subs hμs
    have hN : NFL (Q ++ [R']) := hμ ▸ nfl_summands hμF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'F : WNF R' := hμF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    have hπO : ∀ c, τ ≠ .Om c := fun c e => by
      subst e
      exact hμ1 rfl
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hx'F := (hR'U.good.1 η hηF hηπ).1
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hbη := idx_big_form hπt hR' hR'F hseq hηF hηπ
    rw [hbη] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi (oadd (ofSummands Q) ((info R').seq.big η)) τ Y') τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero τ Y) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big π from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηπ hηcl hfrτ'
          rw [hbη] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero τ Y ∈ fr τ' (.Psi .zero τ Y) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hnτ : ¬ Lt τ τ' := fun h => hnR (lt_transY hRF hτF hτ'F (lt_psi_targetY hRF) h)
      have hfrY : ∀ f, f ∈ fr τ' Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      have hfrτ : ∀ f, f ∈ fr τ' τ → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inr hf'))
      have hfrμ : ∀ f, f ∈ fr τ' (mi τ) → Lt f y := by
        intro f hf'
        apply hfrτ
        rcases hτt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
        · exact absurd rfl (hπO c)
        · simp only [fr, hnτ, ↓reduceIte]
          exact hf'
        · simp only [fr, hnτ, ↓reduceIte, List.mem_append]
          exact Or.inl (Or.inl hf')
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · rcases mem_fr_oadd hQF hx'F hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrμ f ((mem_fr_iff hμF).mpr ⟨s, by rw [hμ]; exact List.mem_append_left _ hs, hfs⟩)
        · exact ih hR'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
            (fun f hf' => hfrμ f ((mem_fr_iff hμF).mpr ⟨R', hR'm, hf'⟩)) f hf
      · exact hfrτ f hf
      · exact hfrY f (by rw [hYs, fr_succT]; exact hf)
  | @xi n q Q hsq hdom hseq =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    have hρF := hRF.psi.piF
    have hqF := hρF.xi.2.1
    have hN : NFL (Q ++ [π]) := hsq ▸ nfl_summands hqF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hbη := xi_big_form hπF hπt hseq hηF hηπ
    rw [hηb] at hbη
    rw [hbη] at hf hRηF hRηR
    by_cases hlt : Lt (.Xi n (oadd (ofSummands Q) (succT η))) τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero (.Xi n q) (sc q)) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero (.Xi n q) (sc q))).seq.dom = .big π from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηπ hηcl hfrτ'
          rw [hbη] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero (.Xi n q) (sc q) ∈ fr τ' (.Psi .zero (.Xi n q) (sc q)) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero (.Xi n q) (sc q)) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hnρ : ¬ Lt (.Xi n q) τ' := fun h => hnR (lt_transY hRF hρF hτ'F (lt_psi_targetY hRF) h)
      have hfrq : ∀ f, f ∈ fr τ' q → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, hnρ, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inr hf'))
      simp only [fr, hlt, ↓reduceIte] at hf
      rcases mem_fr_oadd hQF (succT_WNF hηF) hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact hfrq f ((mem_fr_iff hqF).mpr ⟨s, by rw [hsq]; exact List.mem_append_left _ hs, hfs⟩)
      · rw [fr_succT] at hf
        exact lt_of_le_of_ltY (hηF.of_mem_subs (fr_spec hf).1) hηF hyF (fr_leY hτ'F hηF hf) hηy

/-- 一般の背骨の区間の下界（`spine_lbi` の一般化） -/
theorem ispine_lbi {π ξ η : Tm} (S : Tm → Prop) (hSsub : ∀ v u, S v → u ∈ subs v → S u) (hπF : WNF π) (hπt : IsTgt π) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η)
    (hηπ : Lt η π) (hηb : (info π).seq.big η = η) (hηcl : Cl π η) (hηsh : ∃ s p a, η = .Psi s p a)
    (hξp : isPrincipal ((info π).seq.big ξ) = true) (hηp : isPrincipal ((info π).seq.big η) = true)
    (hL0 : LBI ((info π).seq.big ξ) ((info π).seq.big η))
    (hReg : ∀ τ Y, ISpine π (.Psi .zero τ Y) → S (.Psi .zero τ Y) → WNF (.Psi .zero τ Y) →
      (∀ f, f ∈ fr π (.Psi .zero τ Y) → Lt f η) →
      RegLB ((info (.Psi .zero τ Y)).seq.big ξ) ((info (.Psi .zero τ Y)).seq.big η)) :
    ∀ R, ISpine π R → S R → WNF R → (∀ f, f ∈ fr π R → Lt f η) →
      LBI ((info R).seq.big ξ) ((info R).seq.big η) := by
  have hξπ : Lt ξ π := lt_transY hξF hηF hπF hξη hηπ
  have hξ1 := big_tgt_ne_one' hπF hπt hξF
  have hη1 := big_tgt_ne_one' hπF hπt hηF
  intro R hR
  induction hR with
  | sp h =>
    intro hS hRF hfrR
    exact spine_lbi S hSsub hπF hπt hξF hηF hξη hηπ hηb hηcl hηsh hξp hηp hL0
      (fun τ Y h => hReg τ Y (ISpine.sp h)) _ h hS hRF hfrR
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hS hRF hfrR
    have hRsp : ISpine π (.Psi .zero τ Y) := ISpine.psi hsum hπτ hdom hbig hR'
    obtain ⟨hN, hR'F, hR's, hR'm, hlev⟩ := psi_levelG hπt hRF hsum hR'
    have hxp := hR'.prin hξp
    have hx'p := hR'.prin hηp
    obtain ⟨hxF, -, -, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, -, hge⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    obtain ⟨hπR, -, hπy, hyF, -, hRG⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hReg' := hReg τ Y hRsp hS hRF hfrR
    -- `π` についての前線
    have hnRπ : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF hπR
    have hfrY : ∀ f, f ∈ fr π Y → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inr hf)
    have hfrτ : ∀ f, f ∈ fr π τ → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    have hL := ih (hSsub _ _ hS hR's) hR'F (fun f hf => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf⟩))
    have hL' := lbi_oadd_pre hQN hxF hx'F (Or.inr hxx')
      (fun s hs u hu => by
        rw [summands_principal hx'p, List.mem_singleton] at hu
        rw [hu]
        exact hge s hs) hL
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    -- 前線の条件
    have hfrQY : ∀ f, f ∈ fr τ Y → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2 hRF f hf
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_a (fr_spec hf).1
      exact hRG ξ hξF hξπ f hfs hfR.ne hfR
    rw [hbig ξ (by assumption)] at hπy hyF hReg' hfrQY ⊢
    rw [hbig η (by assumption)] at hy'F hReg' ⊢
    have hηy : Lt η (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big ξ))) :=
      lt_transY hηF hπF hyF hηπ hπy
    refine lbi_coll hyF hy'F hAA' (fun f hf => Or.inr ?_) hReg' hL'
    rcases mem_fr_oadd hQF hx'F hf with hf | hf
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
      rw [summands_ofSummands Q (nfl_principal hQN)] at hs
      exact hfrQY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    · exact ispine_fr hπF hπt hηF hηπ hηb hηcl hηsh hηp R' hR' hR'F τ _ hRF.psi.piF hRF.psi.tgt hπτ hyF hηy
        hfrτ (fun f hf' => hfrQY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hS hRF hfrR
    have hRsp : ISpine π (.Psi .zero τ Y) := ISpine.psiA hsum hπτ hdom hr hrT hca hbig hR'
    obtain ⟨hN, hR'F, hR's, hR'm, hlev⟩ := psi_levelG hπt hRF hsum hR'
    have hxp := hR'.prin hξp
    have hx'p := hR'.prin hηp
    obtain ⟨hxF, -, -, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, -, hge⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    obtain ⟨hπR, -, hπy, hyF, -, hRG⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hReg' := hReg τ Y hRsp hS hRF hfrR
    -- `π` についての前線
    have hnRπ : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF hπR
    have hfrY : ∀ f, f ∈ fr π Y → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inr hf)
    have hfrτ : ∀ f, f ∈ fr π τ → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    have hL := ih (hSsub _ _ hS hR's) hR'F (fun f hf => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf⟩))
    -- 前線の条件
    have hfrQY : ∀ f, f ∈ fr τ Y → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2 hRF f hf
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_a (fr_spec hf).1
      exact hRG ξ hξF hξπ f hfs hfR.ne hfR
    have hfrτc : ∀ f, f ∈ fr τ ca → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfτ : f ∈ fr τ τ := fr_argR_sub hr (Lt.irrefl τ) f (fr_adjc hrF hrT hca f hf)
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2t hRF f hfτ
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_p (fr_spec hfτ).1
      exact hRG ξ hξF hξπ f hfs hfR.ne hfR
    rw [hbig ξ] at hπy hyF hReg' hfrQY hfrτc ⊢
    rw [hbig η] at hy'F hReg' ⊢
    have hηy : Lt η (.Psi .zero τ (oadd (ofSummands Q) (oadd ca ((info R').seq.big ξ)))) :=
      lt_transY hηF hπF hyF hηπ hπy
    refine lbi_level_adj hyF hy'F ?_ (one_lt_of_prin hx'F hx'p (hR'.big_ne_one hη1)) hr hrT hca hxF
      (Or.inr ⟨hxp, one_lt_of_prin hxF hxp (hR'.big_ne_one hξ1)⟩) hxx'
      (fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv hx'F hL h2)) (fun f hf => ?_) hReg'
    · exact nfl_append hQN (nfl_of_wnf_principal hx'F hx'p) fun a b ha hb => by
        have hb' : b = (info R').seq.big η := by simpa using hb.symm
        subst hb'
        exact ne_gt_of_le (hge a (List.mem_of_getLast? ha))
    · refine Or.inr ?_
      rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact hfrQY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
      · rcases mem_fr_oadd hcF hx'F hf with hf | hf
        · exact hfrτc f hf
        · exact ispine_fr hπF hπt hηF hηπ hηb hηcl hηsh hηp R' hR' hR'F τ _ hτF hRF.psi.tgt hπτ hyF hηy
            hfrτ (fun f hf' => hfrQY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @idx τ Y Y' R' Q hμ hμτ hdom hYs hseq hR' ih =>
    intro hS hRF hfrR
    have hRsp : ISpine π (.Psi .zero τ Y) := ISpine.idx hμ hμτ hdom hYs hseq hR'
    have hτF := hRF.psi.piF
    have hτt := hRF.psi.tgt
    have hR'm : R' ∈ summands (mi τ) := by rw [hμ]; exact List.mem_append_right _ List.mem_cons_self
    have hR'1 : R' ≠ .one := fun e => by
      have hrd := hR'.domBig hπt
      rw [e] at hrd
      simp [dom, info, SeqD.dom] at hrd
    have hμ1 : mi τ ≠ .one := fun e => by
      rw [e] at hR'm
      exact hR'1 (by simpa [summands] using hR'm)
    have hμs := mi_mem_subs hτt hμ1
    have hμF : WNF (mi τ) := hτF.of_mem_subs hμs
    have hN : NFL (Q ++ [R']) := hμ ▸ nfl_summands hμF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'F : WNF R' := hμF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    have hR'sR : R' ∈ subs (.Psi .zero τ Y) := subs_psi_p (subs_trans hμs (mem_subs_of_mem_summands hR'm))
    have hπO : ∀ c, τ ≠ .Om c := fun c e => by
      subst e
      exact hμ1 rfl
    have hReg' := hReg τ Y hRsp hS hRF hfrR
    obtain ⟨hπR, -, -, hyF0, -, hRG⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F0, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    -- `R'` の前線
    have hnRπ : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF hπR
    have hnτπ : ¬ Lt τ π := fun h => hnRπ (lt_transY hRF hτF hπF (lt_psi_targetY hRF) h)
    have hfrR' : ∀ f, f ∈ fr π R' → Lt f η := by
      intro f hf
      have hfμ : f ∈ fr π (mi τ) := (mem_fr_iff hμF).mpr ⟨R', hR'm, hf⟩
      apply hfrR
      have hfτ : f ∈ fr π τ := by
        rcases hτt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
        · exact absurd rfl (hπO c)
        · simp only [fr, hnτπ, ↓reduceIte]
          exact hfμ
        · simp only [fr, hnτπ, ↓reduceIte, List.mem_append]
          exact Or.inl (Or.inl hfμ)
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inr hfτ)
    have hL := ih (hSsub _ _ hS hR'sR) hR'F hfrR'
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxF := (hR'U.good.1 ξ hξF hξπ).1
    have hx'F := (hR'U.good.1 η hηF hηπ).1
    have hx'R := (hR'U.good.1 η hηF hηπ).2
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hbξ := idx_big_form hπt hR' hR'F hseq hξF hξπ
    have hbη := idx_big_form hπt hR' hR'F hseq hηF hηπ
    have hyF := hyF0
    have hy'F := hy'F0
    rw [hbξ] at hyF
    rw [hbη] at hy'F
    have hμR := mi_lt_psi0 hRF hμτ hμ1
    have hμy := hRG ξ hξF hξπ _ (subs_psi_p hμs) hμR.ne hμR
    rw [hbξ] at hμy
    have hz'μ : Lt (oadd (ofSummands Q) ((info R').seq.big η)) (mi τ) := hy'F.psi.mlt
    have hz'τ := lt_transY hA'F hμF hτF hz'μ hμτ
    rw [hbξ, hbη] at hReg' ⊢
    exact lbi_idx hyF hy'F hπO hAA' hz'τ hReg' (fun d hdF hyd => WFY.inC_of_ltY Y' hA'F hdF
      (lt_transY hA'F hμF hdF hz'μ (lt_transY hμF hyF hdF hμy hyd)))
      (lbi_oadd_pre hQN hxF hx'F (Or.inr hxx') (ge_of_last hN hR'F hx'F hx'R) hL)
  | @xi n q Q hsq hdom hseq =>
    intro hS hRF hfrR
    have hRsp : ISpine π (.Psi .zero (.Xi n q) (sc q)) := ISpine.xi hsq hdom hseq
    have hReg' := hReg _ _ hRsp hS hRF hfrR
    have hρF := hRF.psi.piF
    have hqF := hρF.xi.2.1
    have hnn : 1 ≤ n := hρF.xi.1
    have hKnF : WNF (.K n) := WNF.K' hnn
    have hN : NFL (Q ++ [π]) := hsq ▸ nfl_summands hqF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hrd : dom π = .big π := by
      show (info π).seq.dom = _
      rw [info_tgt_reg hπt]
      rfl
    obtain ⟨hπU, -⟩ := seqI_dom_big hπF hrd
    have hxF := (hπU.good.1 ξ hξF hξπ).1
    have hxπ := (hπU.good.1 ξ hξF hξπ).2
    have hx'F := (hπU.good.1 η hηF hηπ).1
    have hx'π := (hπU.good.1 η hηF hηπ).2
    have hxx' := hπU.good.2 ξ η hξF hηF hξη hηπ
    obtain ⟨-, -, hπy0, hyF0, -, -⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F0, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hbξ := xi_big_form hπF hπt hseq hξF hξπ
    have hbη := xi_big_form hπF hπt hseq hηF hηπ
    have hyF := hyF0
    have hy'F := hy'F0
    have hπy := hπy0
    rw [hbξ] at hyF hπy
    rw [hbη] at hy'F
    have hge := ge_of_last hN hπF hx'F hx'π
    have hgex := ge_of_last hN hπF hxF hxπ
    have hN' : NFL (Q ++ [(info π).seq.big η]) :=
      nfl_append hQN (nfl_of_wnf_principal hx'F hηp) fun a b ha hb => by
        have hb' : b = (info π).seq.big η := by simpa using hb.symm
        subst hb'
        exact ne_gt_of_le (hge a (List.mem_of_getLast? ha) _
          (by rw [summands_principal hηp]; exact List.mem_singleton.mpr rfl))
    have hgs : ∀ s, s ∈ Q → ∀ u, u ∈ summands (succT ((info π).seq.big ξ)) → Le u s := by
      intro s hs u hu
      rw [summands_succT] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hgex s hs u hu
      · rw [List.mem_singleton.mp hu]
        by_cases e : s = .one
        · exact Or.inl e.symm
        · exact Or.inr (one_lt_of_prin (hQN.1 s hs).1 (hQN.1 s hs).2 e)
    have hηy : Lt η (.Xi n (oadd (ofSummands Q) (succT ((info π).seq.big ξ)))) :=
      lt_transY hηF hπF hyF hηπ hπy
    rw [hbξ, hbη] at hReg' ⊢
    refine lbi_xi_level hyF hy'F hN' hxF hxx'
      (fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv hx'F hL0 h2)) (fun f hf => ?_) hReg'
    rcases mem_fr_oadd hQF (succT_WNF hx'F) hf with h | h
    · exact Or.inr (FWOrder.k2x hyF f (fr_oadd_of_pre hQN (succT_WNF hxF) hgs h))
    · rw [fr_succT, hηb] at h
      exact Or.inr (lt_of_le_of_ltY (hηF.of_mem_subs (fr_spec h).1) hηF hyF (fr_leY hKnF hηF h) hηy)

/-- 一般の背骨の内側の梯子（`inner_spine_gen` の一般化） -/
theorem inner_ispine {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)
    {R'' : Tm} (hsp : ISpine π R'') (hR''s : R'' ∈ subs (.Psi .zero π X)) (hR''F : WNF R'')
    (hfr'' : ∀ f, f ∈ fr π R'' → Lt f (gamT .zero π pre (info R).seq .zero .zero 1)) :
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R'').seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R'').seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) := by
  obtain ⟨hnat, hγF, hγπ, hT, habs⟩ := tower_in_facts ht hsum hdR hRπ j he
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  -- 外側の隙間と単調性
  have hI := seqI_all _ ht
  unfold SeqI at hI
  rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
  have hgap := hI.2
  have hgood := hI.1.good
  have hγ0 : gamT .zero π pre (info R).seq .zero .zero 0 = .zero := rfl
  have hγ1 : gamT .zero π pre (info R).seq .zero .zero 1 ≠ .zero := by rw [hT 0]; intro e; cases e
  have hmono : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact zero_lt hγ1
    | succ k =>
      have h := (hgood k).2.2
      rw [hnat k, hnat (k + 1)] at h
      exact h
  have hle1 : ∀ k, Le (gamT .zero π pre (info R).seq .zero .zero 1)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono (k + 1)))
  have hlt_t : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero (k + 1)) (.Psi .zero π X) := by
    intro k
    rw [← hnat k]
    exact (hgood k).2.1
  -- `R` の `π` についての前線は `γ_1` 未満
  have hfrR : ∀ f, f ∈ fr π R → Lt f (gamT .zero π pre (info R).seq .zero .zero 1) := by
    intro f hf
    have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨R, hRm, hf⟩
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have h := hgap 0 f (subs_psi_a (fr_spec hfX).1) hft.ne hft
    rw [hnat 0] at h
    exact h
  have hcl : ∀ k, Cl π (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := fun k => by
    have h := hγF (k + 1)
    rw [hT k] at h ⊢
    exact Cl.of_psi h
  have hsh : ∀ k, ∃ s p a, gamT .zero π pre (info R).seq .zero .zero (k + 1) = .Psi s p a :=
    fun k => ⟨_, _, _, hT k⟩
  have hpr : ∀ k, isPrincipal ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) = true :=
    fun k => by rw [habs k, hT k]; rfl
  intro k hL
  cases k with
  | zero =>
    -- `ξ = 0`：正則項の性質は `BigGap` から
    obtain ⟨B, hbe, -, -⟩ := base_psi_form hπF hπt
    have hb0 : isPrincipal ((info π).seq.big .zero) = true := by
      rw [info_tgt_reg hπt]
      show isPrincipal (oadd (base π) .zero) = true
      rw [oadd_zero, hbe]
      rfl
    refine ispine_lbi (fun _ => True) (fun _ _ _ _ => trivial) hπF hπt WNF.zero (hγF 1) (hmono 0) (hγπ 1)
      (habs 0) (hcl 0) (hsh 0) hb0 (hpr 0) hL ?_ R'' hsp trivial hR''F hfr''
    intro τ Y hsp' _ hRF' _
    have hdom' := hsp'.domBig hπt
    obtain ⟨-, -, -, hyF, -, hRG'⟩ := psi_level_lo hπt hRF' hdom' WNF.zero (zero_lt hπt.ne_zero)
    obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_lo hπt hRF' hdom' (hγF 1) (hγπ 1)
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs .zero) (tgtInv_big _ _)
      fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
      exact Lt.asymmY hyF hρF h1 (hRG' .zero WNF.zero (zero_lt hπt.ne_zero) ρ hρ hρR.ne hρR)
    · rw [subs_zero_eq hρ] at hreg
      exact not_xm_zero hreg
  | succ k =>
    -- `ξ = γ_{k+1}`：段の隙間から
    have hξF := hγF (k + 1)
    have hηF := hγF (k + 1 + 1)
    have hξη := hmono (k + 1)
    have hηπ := hγπ (k + 1 + 1)
    have hG0 : ∀ v, v ∈ subs (.Psi .zero π X) → Le (gamT .zero π pre (info R).seq .zero .zero (k + 1)) v →
        Le v (gamT .zero π pre (info R).seq .zero .zero (k + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := ht.of_mem_subs hv
      have hvt : Lt v (.Psi .zero π X) := lt_of_le_of_ltY hvF hηF ht h2 (hlt_t (k + 1))
      have h := hgap 0 v hv hvt.ne hvt
      rw [hnat 0] at h
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) hξF hvF (hle1 k) h1) h
    have hξp : isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1)) = true := by
      rw [hT k]; rfl
    have hηp : isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1 + 1)) = true := by
      rw [hT (k + 1)]; rfl
    have SG := ispine_gap (fun v => v ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv)
      (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF hξη hηπ (habs k) (habs (k + 1)) hξp hηp hG0
    refine ispine_lbi (fun v => v ∈ subs (.Psi .zero π X)) (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF
      hξη hηπ (habs (k + 1)) (hcl (k + 1)) (hsh (k + 1)) (hpr k) (hpr (k + 1)) hL ?_ R'' hsp hR''s hR''F
      fun f hf => lt_of_lt_of_leY (hR''F.of_mem_subs (fr_spec hf).1) (hγF 1) hηF (hfr'' f hf) (hle1 (k + 1))
    intro τ Y hsp' hS' hRF' _
    have hG := (SG _ hsp' hS' hRF').1
    have hdom' := hsp'.domBig hπt
    obtain ⟨-, -, -, hyF, -, -⟩ := psi_level_lo hπt hRF' hdom' hξF (hγπ (k + 1))
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF' hdom' hηF hηπ
    have hγt : TgtOK (· ∈ subs (.Psi .zero π X)) (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
      rw [← hnat k]
      exact tgtInv_nat _ k
    exact regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero π X))
      ((seqOK_val ((info_OK (.Psi .zero τ Y)).1.mono fun _ h => subs_trans hS' h)).2 _ hγt)
      fun ρ hρ _ _ h1 h2 => hG ρ hρ (Or.inr h1) h2

/-- 内側の梯子の残り（一般の背骨でない場合） -/
def InnerLadRest5 : Prop :=
  ∀ π X (pre : List Tm) R j, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → summands X = pre ++ [R] →
    dom R = .big π → R ≠ π →
    (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero →
    SubLad (.Psi .zero π X) → ¬ ISpine π R →
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)))

theorem innerLadRest_of5 (h : InnerLadRest5) : InnerLadRest := by
  intro π X pre R j ht hd hsum hdR hRπ he hsub _
  by_cases hsp : ISpine π R
  · obtain ⟨hnat, -, -, -, -⟩ := tower_in_facts ht hsum hdR hRπ j he
    have hXF := ht.psi.aF
    have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
    have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
    have hI := seqI_all _ ht
    unfold SeqI at hI
    rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
    have hfrR : ∀ f, f ∈ fr π R → Lt f (gamT .zero π pre (info R).seq .zero .zero 1) := by
      intro f hf
      have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨R, hRm, hf⟩
      have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
      have h := hI.2 0 f (subs_psi_a (fr_spec hfX).1) hft.ne hft
      rw [hnat 0] at h
      exact h
    exact inner_ispine ht hd hsum hdR hRπ j he hsp hRs hRF hfrR
  · exact h π X pre R j ht hd hsum hdR hRπ he hsub hsp

theorem ladderLB_of_leaves233 (hI : InnerLadRest5) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14) (hFL : FloorXiLimRest14)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves229 (innerLadRest_of5 hI) hD hS hSA hSD hSI hFL hFM

end RTKA.Fund
