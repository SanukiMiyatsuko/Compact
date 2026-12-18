import Compact.FS.LadIdx3

/-! 後者の引数の種つきの、外側の型の非正則な対角化（`R` は素の背骨、`X - 1 = pre ⊕ R`、`mi π = 1`）。

列は `t[n] = Ψ^0_π(pre ⊕ (R[γ_n] # P))`（`P = Ψ^0_π(X - 1)`、`γ_n` は仮想的な `T = Ψ^0_σ(X - 1)` の塔）。
* `spine_fr_low'`：背骨の列の項 `R[η]` の、`σ` より小さい `π` についての前線は `R` か `σ[η]` の前線。
* `spine_base_le`：背骨の列の項は `base σ` 以上。
* `lbi_seed_out_nonreg`：塔の梯子は種なしの場合（`inner_lad_tower` と `lbi_coll`）と同じ。種つきの区間は
  `lbi_seed_hgt`（塔の項の前線は種未満、塔の項は `π < base σ` から種より大きい、降下列、種の戻り `seed_return_mi1`）。 -/

namespace RTKA.Fund

open Tm W

/-- 背骨の列の項 `R[η]` の、`σ` より小さい `π` についての前線は、`R` の前線か `σ[η]` の前線 -/
theorem spine_fr_low' {π σ η : Tm} (hπF : WNF π) (hσF : WNF σ) (hσt : IsTgt σ) (hπσ : Lt π σ) (hηF : WNF η)
    (hησ : Lt η σ) (hηp : isPrincipal ((info σ).seq.big η) = true) :
    ∀ R, PSpine σ R → WNF R → ∀ f, f ∈ fr π ((info R).seq.big η) → f ∈ fr π R ∨ f ∈ fr π ((info σ).seq.big η) := by
  intro R hR
  induction hR with
  | base =>
    intro _ f hf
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

/-- 背骨の列の項は `base σ` 以上 -/
theorem spine_base_le {σ η : Tm} (hσF : WNF σ) (hσt : IsTgt σ) (hηF : WNF η) (hησ : Lt η σ)
    (hηp : isPrincipal ((info σ).seq.big η) = true) :
    ∀ R, PSpine σ R → WNF R → Le (base σ) ((info R).seq.big η) := by
  have hbF : WNF (base σ) := by
    obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
    rw [hbe]
    exact hbF
  have hbσ : Lt (base σ) σ := by
    obtain ⟨B, hbe, hbF', -⟩ := base_psi_form hσF hσt
    rw [hbe]
    exact lt_psi_targetY hbF'
  intro R hR
  induction hR with
  | base =>
    intro _
    rw [info_tgt_reg hσt]
    exact le_oadd_left hbF hηF
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF
    obtain ⟨-, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hηF hησ
    exact Or.inr (lt_transY hbF hσF hyF hbσ hσy)
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF
    obtain ⟨-, -, hσy, hyF, -, -⟩ := psi_level_lo hσt hRF hdom hηF hησ
    exact Or.inr (lt_transY hbF hσF hyF hbσ hσy)
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, -, hlev⟩ := level_facts hσt hcF hsum hc
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hησ (hc.prin hηp)
    have hQF := wnf_ofSummands (nfl_append_left hN)
    have hA'F := wnf_oadd hQF hx'F
    have hsA'F : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := succT_WNF hA'F
    have hb1 : Le (base σ) ((info c').seq.big η) := ih hc'F
    have hb2 : Le ((info c').seq.big η) (oadd (ofSummands Qc) ((info c').seq.big η)) := le_oadd_right hQF hx'F
    have hb3 : Lt (oadd (ofSummands Qc) ((info c').seq.big η)) (sc (oadd (ofSummands Qc) ((info c').seq.big η))) :=
      lt_succT _
    obtain ⟨hRU', -⟩ := seqI_dom_big hRF hdom
    have hyF : WNF ((info (.Om c)).seq.big η) := (hRU'.good.1 η hηF hησ).1
    rw [hbig η] at hyF ⊢
    have hb4 : Lt (sc (oadd (ofSummands Qc) ((info c').seq.big η))) (.Om (sc (oadd (ofSummands Qc) ((info c').seq.big η)))) :=
      hyF.om.2.2
    exact Or.inr (lt_of_le_of_ltY hbF hx'F hyF hb1
      (lt_of_le_of_ltY hx'F hA'F hyF hb2 (lt_transY hA'F hsA'F hyF hb3 hb4)))


/-- 後者の引数の種つきの、外側の型の非正則な対角化の区間の下界（`X - 1 = pre ⊕ R`、`R` は `σ` を底に持つ素の背骨、
    `π < base σ`、塔の始点 0、調整なし、`mi π = 1`） -/
theorem lbi_seed_out_nonreg {π X σ : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ [R]) (hdR : dom R = .big σ) (hσt : IsTgt σ)
    (hπσ : Lt π σ) (hRσ : R ≠ σ) (hsp : PSpine σ R) (hπb : Lt π (base σ))
    (hG : Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN : NFL (pre ++ [R]) := hsumY ▸ nfl_summands hYF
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
  -- 仮想的な `T = Ψ^0_σ(X - 1)`
  have hYC : inC (pred X) (pred X) π = true := hP.psi.Ca
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRC : inC R (pred X) π = true := inC_of_mem_summands hYF hYC hRm
  have hσC : inC σ (pred X) π = true := hRU.hσC (pred X) π hYF hπF hRC
  have htσ : WNF (.Psi .zero σ (pred X)) :=
    wnf_psi0 hσF hσt hYF (inC_mono_d hπF hσF (Or.inr hπσ) hYF hYC)
      (fun q hq => (arg_of_inC hq hσC (Lt.asymmY hπF hσF hπσ)).2)
  have H : DiagHyp .zero σ (pred X) .zero .zero pre [] R (info R).seq :=
    { ht := htσ, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := zero_lt hR0, hQσ := hσ0,
      hI := IdxHyp.zero htσ, hξ := zero_le _ }
  obtain ⟨hxe, hT, habs, hγp⟩ := tower_H_facts H hσt hdR' hRσ
  have hγF : ∀ k, WNF (gamT .zero σ pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero k) σ := fun k => (H.tower k).2.1
  have hmono := H.gamT_mono
  have hltT := tower_lt_nonreg H hσt hdR' hRσ hsp
  have hgapT := tower_gap_nonreg H hσt hdR' hRσ hsp
  have hσs : σ ∈ subs (.Psi .zero σ (pred X)) := subs_psi_p (self_mem_subs σ)
  have hRs : R ∈ subs (.Psi .zero σ (pred X)) := subs_psi_a (mem_subs_of_mem_summands hRm)
  have hfrX : ∀ k f, f ∈ fr σ (pred X) → Lt f (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
    intro k f hfX
    have hfT : Lt f (.Psi .zero σ (pred X)) := FWOrder.k2 htσ f hfX
    exact hgapT k f (subs_psi_a (fr_spec hfX).1) hfT.ne hfT
  have hfrRσ : ∀ f, f ∈ fr σ R → Lt f (gamT .zero σ pre (info R).seq .zero .zero 1) := fun f hf =>
    hfrX 0 f ((mem_fr_iff hYF).mpr ⟨R, hRm, hf⟩)
  have hIL := inner_lad_tower htσ hsumY hsp hT habs hγF hγσ hmono hltT (hgapT 0) hfrRσ
  have htw := tower_xm_subs_gen hσt hsumY hsp hT
  have hxF : ∀ k, WNF ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) := fun k =>
    (hRU.good.1 _ (hγF k) (hγσ k)).1
  have hxR : ∀ k, Lt ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) R := fun k =>
    (hRU.good.1 _ (hγF k) (hγσ k)).2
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
      have hR : RegLB (gamT .zero σ pre (info R).seq .zero .zero (k + 1))
          (gamT .zero σ pre (info R).seq .zero .zero (k + 1 + 1)) := by
        have hS0 := tgtOK_self (.Psi .zero σ (pred X))
        have htg : TgtOK (fun ρ => ρ ∈ subs (.Psi .zero σ (pred X)) ∨
            ρ ∈ subs (gamT .zero σ pre (info R).seq .zero .zero k))
            (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
          rw [hT k]
          refine tgtOK_psi (Or.inl (Or.inl hσs)) (tgtOK_zero _) ((hS0.sub hσs).mono fun _ h => Or.inl h)
            (tgtOK_oadd (tgtOK_ofSummands fun s hs => (hS0.sub (subs_psi_a (mem_subs_of_mem_summands
              (by rw [hsumY]; exact List.mem_append_left _ hs)))).mono fun _ h => Or.inl h)
              ((tgtInv_big R _).mono fun ρ h => h.elim (fun h => Or.inl (subs_trans hRs h)) Or.inr))
        refine regLB_of_tgt (hγF (k + 1)) (hγF (k + 1 + 1)) _ htg fun ρ hρ hρF hreg h1 h2 => ?_
        have hρT : Lt ρ (.Psi .zero σ (pred X)) := lt_of_le_of_ltY hρF (hγF (k + 1 + 1)) htσ h2 (hltT (k + 1))
        have hne : ρ ≠ .Psi .zero σ (pred X) := by
          rcases hreg with ⟨m, q, rfl⟩ | ⟨s, κ, a, rfl, hs⟩
          · intro e
            cases e
          · intro e
            cases e
            exact hs rfl
        have hρs : ρ ∈ subs (.Psi .zero σ (pred X)) := hρ.elim id fun h => htw k ρ h hreg
        exact Lt.asymmY (hγF (k + 1)) hρF h1 (hgapT k ρ hρs hne hρT)
      have hfr' : ∀ f, f ∈ fr σ (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero
          (k + 1)))) → Le f (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
        intro f hf
        rcases mem_fr_oadd hpreF (hxF (k + 1)) hf with h | h
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
          rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
          exact Or.inr (hfrX k f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hs, hfs⟩))
        · have hbη : Lt ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) σ := by
            rw [habs k]; exact hγσ (k + 1)
          have hsh : ∃ s p a, (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) = .Psi s p a :=
            ⟨_, _, _, by rw [habs k, hT k]⟩
          have hp : isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) = true := by
            rw [habs k]; exact hγp k
          rcases spine_fr_bot hσF hσt (hγF (k + 1)) (hγσ (k + 1)) hbη hsh hp R hsp hRN.1 f h with h | h | h
          · exact Or.inr (hfrX k f ((mem_fr_iff hYF).mpr ⟨R, hRm, h⟩))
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
  have hLx : ∀ k, LBI ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))
      ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) := fun k => hIL k (hTL k)
  -- 種つきの列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (nsum ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero n))
        (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_out (genPsi0 π) H hσπ hG hdR' hlt n (Or.inl rfl)]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (H.tower n).2.2.hx, hxe n]
  -- 前線
  have hbF : WNF (base σ) := by
    obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
    rw [hbe]
    exact hbF
  have hfrY : ∀ f, f ∈ fr π (pred X) → Lt f (.Psi .zero π (pred X)) := fun f hf => FWOrder.k2 hP f hf
  have hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π (pred X)) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hs', hfs⟩)
  have hfrR : ∀ f, f ∈ fr π R → Lt f (.Psi .zero π (pred X)) := fun f hf =>
    hfrY f ((mem_fr_iff hYF).mpr ⟨R, hRm, hf⟩)
  have hfrσ : ∀ f, f ∈ fr π σ → Lt f (.Psi .zero π (pred X)) := fun f hf =>
    hfrR f (spine_fr_low_base hπF hσF hσt hπσ R hsp hRN.1 f hf)
  have hσb : ∀ γ, (info σ).seq.big γ = oadd (base σ) γ := fun γ => by rw [info_tgt_reg hσt]; rfl
  have hπγ : ∀ k, Lt π (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    rw [← habs k, hσb]
    exact lt_of_lt_of_leY hπF hbF (wnf_oadd hbF (hγF (k + 1))) hπb (le_oadd_left hbF (hγF (k + 1)))
  have hηp : ∀ k, isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) = true := by
    intro k
    cases k with
    | zero =>
      show isPrincipal ((info σ).seq.big .zero) = true
      rw [hσb, oadd_zero]
      obtain ⟨B, hbe, -, -⟩ := base_psi_form hσF hσt
      rw [hbe]
      rfl
    | succ k => rw [habs k]; exact hγp k
  have hfrx : ∀ k f, f ∈ fr π ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) →
      Lt f (.Psi .zero π (pred X)) := by
    intro k
    induction k with
    | zero =>
      intro f hf
      rcases spine_fr_low' hπF hσF hσt hπσ (hγF 0) (hγσ 0) (hηp 0) R hsp hRN.1 f hf with h | h
      · exact hfrR f h
      · have h' : f ∈ fr π (base σ) := by
          have e : (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero 0) = base σ := by
            show (info σ).seq.big .zero = base σ
            rw [hσb, oadd_zero]
          rwa [e] at h
        exact hfrσ f (fr_base_sub hπF hσF hbF hσt hπσ hπb h')
    | succ k ih =>
      intro f hf
      rcases spine_fr_low' hπF hσF hσt hπσ (hγF (k + 1)) (hγσ (k + 1)) (hηp (k + 1)) R hsp hRN.1 f hf with h | h
      · exact hfrR f h
      · rw [habs k] at h
        have hq := hγF (k + 1)
        have hπq := hπγ k
        rw [hT k] at h hq hπq
        rcases mem_fr_psi_big hπF hq hπq h with h | h
        · exact hfrσ f h
        · rcases mem_fr_oadd hpreF (hxF k) h with h | h
          · exact hfrH f h
          · exact ih f h
  -- 塔の項は種より大きい
  have hPx : ∀ k, Lt (.Psi .zero π (pred X)) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) :=
    fun k => lt_of_lt_of_leY hP hbF (hxF k) (lt_transY hP hπF hbF (lt_psi_targetY hP) hπb)
      (spine_base_le hσF hσt (hγF k) (hγσ k) (hηp k) R hsp hRN.1)
  have hP0x : ∀ k u, u ∈ summands ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) →
      Lt (.Psi .zero π (pred X)) u := by
    intro k u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    exact hPx k
  have hPR : Lt (.Psi .zero π (pred X)) R := lt_transY hP (hxF 0) hRN.1 (hPx 0) (hxR 0)
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  have hyt := (hG' n).2.1
  rw [hnat n] at hy hyt
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)]
  refine lbi_seed_hgt hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hPx n)) (hxR n) (hxR (n + 1)) hPR
    (top_le hYF hsumY) hfrH (hfrx n) (hfrx (n + 1)) (hP0x n) ?_ hy hy' ?_ hmi
  · -- 降下列の仮定
    intro W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1))) (.Psi .zero π (pred X)) =
        oadd ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1))) (.Psi .zero π (pred X)) := by
      rw [nsum_comm (hxF (n + 1)) hP]
      exact nsum_eq_oadd_of_lt hP (hxF (n + 1)) (hxp (n + 1)) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]
        exact hPx (n + 1)
    have hle2 : Le W₁ ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1 + 1))) := by
      refine Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF (n + 1)) hP) (hxF (n + 1 + 1)) h2 ?_)
      rw [hns]
      exact oadd_lt_prin (hxF (n + 1)) hP (hxp (n + 1 + 1)) (hxlt (n + 1)) (hPx (n + 1 + 1))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (hxF (n + 1 + 1)) hLL hle2)
  · -- 種の厳密な戻り
    intro u hu hup h1 h2
    exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hy ht h2 hyt)


/-- `SuccAppRest6` のうち、外側の型の種つきの非正則な対角化（`X - 1 = pre ⊕ R`、`R` は素の背骨、`π < base σ`、塔の始点 0、
    調整なし、`mi π = 1`）の場合を除いたもの -/
def SuccAppRest7 : Prop :=
  ∀ π X ξ (pre : List Tm) R r s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = false →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = some s →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → ¬ (mi π = .one ∧ R = π) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ ((∃ c, π = .Om c) ∧ dom R = .omega) →
    ¬ (mi π = .one ∧ dom R = .omega ∧ s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))) →
    ¬ (mi π = .one ∧ ∃ σ, summands (pred X) = pre ++ [R] ∧ dom R = .big σ ∧ IsTgt σ ∧ Lt π σ ∧ R ≠ σ ∧
      PSpine σ R ∧ Lt π (base σ) ∧ Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    LadL s

theorem succAppRest6_of (h : SuccAppRest7) : SuccAppRest6 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5
  by_cases hc : mi π = .one ∧ ∃ σ, summands (pred X) = pre ++ [R] ∧ dom R = .big σ ∧ IsTgt σ ∧ Lt π σ ∧ R ≠ σ ∧
      PSpine σ R ∧ Lt π (base σ) ∧ Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · obtain ⟨hmi, σ, hsumY, hdR, hσt, hπσ, hRσ, hsp', hπb, hG, hse⟩ := hc
    have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h'⟩ | ⟨h', -, -⟩
      · exact h'
      · exact absurd hmi h'
    subst hξ0
    have C := mctx_succ ht hs hval
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := by
      show (info (.Psi .zero π X)).seq.dom = _
      rw [he]
      exact hd
    rw [← he]
    exact lbi_seed_out_nonreg ht hd' hs C.hw0 hmi hsumY hdR hσt hπσ hRσ hsp' hπb hG (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hc

/-- 全体の帰着（外側の型の種つきの非正則な対角化を証明した後の葉） -/
theorem ladderLB_of_leaves22 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest2)
    (hSA : SuccAppRest7) (hSD : SuccDeadRest) (hSI : SuccIdxRest3) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves21 hI hD hS (succAppRest6_of hSA) hSD hSI hSM hFS hFL hFM


/-! ### `X - 1` に後ろの加数がある場合 -/

/-- 部分項で大きさが元以上なら元そのもの -/
theorem eq_of_mem_subs_of_size : ∀ {t s : Tm}, s ∈ subs t → t.size ≤ s.size → s = t
  | .zero, s, h, _ | .one, s, h, _ | .K _, s, h, _ => by simp [subs] at h; exact h
  | .plus a b, s, h, hs => by
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact h
    · have := size_le_of_mem_subs h
      simp only [Tm.size] at hs
      omega
    · have := size_le_of_mem_subs h
      simp only [Tm.size] at hs
      omega
  | .Om a, s, h, hs => by
    simp only [subs, List.mem_cons] at h
    rcases h with h | h
    · exact h
    · have := size_le_of_mem_subs h
      simp only [Tm.size] at hs
      omega
  | .Xi _ a, s, h, hs => by
    simp only [subs, List.mem_cons] at h
    rcases h with h | h
    · exact h
    · have := size_le_of_mem_subs h
      simp only [Tm.size] at hs
      omega
  | .Psi x p a, s, h, hs => by
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with h | (h | h) | h
    · exact h
    all_goals
      have := size_le_of_mem_subs h
      simp only [Tm.size] at hs
      omega

/-- 引数の上限の取り替え（真の部分項についてだけ仮定） -/
theorem inC_mono_g : ∀ w g g' d : Tm, inC w g d = true →
    (∀ v, v ∈ subs w → v ≠ w → Lt v g → Lt v g') → inC w g' d = true := by
  intro w
  induction w with
  | zero => intros; exact inC_zero _ _
  | one => intros; exact inC_one _ _
  | K n => intros; exact inC_K n _ _
  | plus a b iha ihb =>
    intro g g' d h hg
    rw [inC_plus, Bool.and_eq_true] at h ⊢
    refine ⟨iha g g' d h.1 fun v hv hne => hg v (by simp [subs, hv]) (ne_of_size_lt (by
        have := size_le_of_mem_subs hv; simp only [Tm.size]; omega)),
      ihb g g' d h.2 fun v hv hne => hg v (by simp [subs, hv]) (ne_of_size_lt (by
        have := size_le_of_mem_subs hv; simp only [Tm.size]; omega))⟩
  | Om e ihe =>
    intro g g' d h hg
    rw [inC_om] at h ⊢
    exact ihe g g' d h fun v hv hne => hg v (by simp [subs, hv]) (ne_of_size_lt (by
      have := size_le_of_mem_subs hv; simp only [Tm.size]; omega))
  | Xi n a iha =>
    intro g g' d h hg
    rw [inC_xi] at h ⊢
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨iha g g' d h1 fun v hv hne => hg v (by simp [subs, hv]) (ne_of_size_lt (by
          have := size_le_of_mem_subs hv; simp only [Tm.size]; omega)), ?_⟩
      exact hg a (by simp [subs, self_mem_subs]) (ne_of_size_lt (by simp only [Tm.size]; omega)) h2
  | Psi s k δ ihs ihk ihδ =>
    intro g g' d h hg
    rcases inC_psi_iff.mp h with h | ⟨hk, hs, hδ, hlt⟩
    · exact inC_psi_iff.mpr (Or.inl h)
    · refine inC_psi_iff.mpr (Or.inr ⟨?_, ?_, ?_, hg δ (by simp [subs, self_mem_subs])
        (ne_of_size_lt (by simp only [Tm.size]; omega)) hlt⟩)
      · exact ihk g g' d hk fun v hv hne => hg v (by simp [subs, hv]) (ne_of_size_lt (by
          have := size_le_of_mem_subs hv; simp only [Tm.size]; omega))
      · exact ihs g g' d hs fun v hv hne => hg v (by simp [subs, hv]) (ne_of_size_lt (by
          have := size_le_of_mem_subs hv; simp only [Tm.size]; omega))
      · exact ihδ g g' d hδ fun v hv hne => hg v (by simp [subs, hv]) (ne_of_size_lt (by
          have := size_le_of_mem_subs hv; simp only [Tm.size]; omega))

/-- `Y = pre ⊕ R ⊕ rest` が `C(Y, d)` に入れば、`X' = pre ⊕ R` は `C(X', d)` に入る（大きさの議論） -/
theorem inC_prefix {Y d R : Tm} {pre rest : List Tm} (hY : WNF Y) (hsum : summands Y = pre ++ R :: rest)
    (h : inC Y Y d = true) : inC (oadd (ofSummands pre) R) (oadd (ofSummands pre) R) d = true := by
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hY
  have hN' : NFL ((pre ++ [R]) ++ rest) := by simpa using hN
  have hNQ : NFL (pre ++ [R]) := nfl_append_left hN'
  have hpreN := nfl_append_left hNQ
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRN := (nfl_summands hY).1 R hRm
  have hRF := hRN.1
  have hX'F : WNF (oadd (ofSummands pre) R) := wnf_oadd hpreF hRF
  have hsX : summands (oadd (ofSummands pre) R) = pre ++ [R] := by
    rw [summands_oadd_le hpreN hRF (fun s hs u hu => by
      rw [summands_principal hRN.2, List.mem_singleton] at hu
      rw [hu]
      exact le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hNQ s hs)),
      summands_principal hRN.2]
  have hsY : summands Y = (pre ++ [R]) ++ rest := by rw [hsum]; simp
  -- `[X', Y)` の項は `pre ++ [R]` を加数の先頭に持つ
  have hbtw : ∀ v, WNF v → Le (oadd (ofSummands pre) R) v → Lt v Y → ∃ Z, summands v = (pre ++ [R]) ++ Z := by
    intro v hvF hle hvY
    rcases hle with e | hlt
    · exact ⟨[], by rw [← e, hsX]; simp⟩
    · unfold Lt at hlt hvY
      rw [cmp_eq, hsX] at hlt
      rw [cmp_eq, hsY] at hvY
      have hall : ∀ s', s' ∈ (pre ++ [R]) ++ summands v → WNF s' ∧ isPrincipal s' = true := by
        intro s' hs'
        rcases List.mem_append.mp hs' with hs' | hs'
        · exact hNQ.1 s' hs'
        · exact ⟨hvF.of_mem_subs (mem_subs_of_mem_summands hs'), ((nfl_summands hvF).1 s' hs').2⟩
      obtain ⟨Z, hZ, -, -⟩ := cmpList_sandwich (pre ++ [R]) (Z₁ := []) hall (by simpa using hlt) hvY
      exact ⟨Z, hZ⟩
  rw [inC_iff_summands hX'F, hsX]
  intro s hs
  have hsYm : s ∈ summands Y := by
    rcases List.mem_append.mp hs with hs | hs
    · rw [hsum]; exact List.mem_append_left _ hs
    · rw [List.mem_singleton.mp hs]; exact hRm
  have hC := inC_of_mem_summands hY h hsYm
  rcases List.mem_append.mp hs with hs | hs
  · have hsF := (hpreN.1 s hs).1
    have hpre1 : 1 ≤ pre.length := List.length_pos_of_mem hs
    refine inC_mono s Y d (oadd (ofSummands pre) R) d hC (fun v _ hv => hv) fun v hv hvY => ?_
    have hvF := hsF.of_mem_subs hv
    refine Classical.byContradiction fun hn => ?_
    have hle : Le (oadd (ofSummands pre) R) v := le_of_not_ltY hvF hX'F hn
    have hvs : v.size ≤ s.size := size_le_of_mem_subs hv
    obtain ⟨Z, hZ⟩ := hbtw v hvF hle hvY
    have hsv : s ∈ summands v := by rw [hZ]; exact List.mem_append_left _ (List.mem_append_left _ hs)
    have := size_lt_of_mem_summands_two hsv (by rw [hZ]; simp; omega)
    omega
  · rw [List.mem_singleton.mp hs] at hC ⊢
    refine inC_mono_g R Y (oadd (ofSummands pre) R) d hC fun v hv hne hvY => ?_
    have hvF := hRF.of_mem_subs hv
    refine Classical.byContradiction fun hn => ?_
    have hle : Le (oadd (ofSummands pre) R) v := le_of_not_ltY hvF hX'F hn
    obtain ⟨Z, hZ⟩ := hbtw v hvF hle hvY
    have hRv : R ∈ summands v := by rw [hZ]; simp
    have h1 := size_le_of_mem_summands v R hRv
    exact hne (eq_of_mem_subs_of_size hv h1)


/-- 後者の引数の種つきの、外側の型の非正則な対角化の区間の下界（`X - 1 = pre ⊕ R ⊕ rest`、`R` は `σ` を底に持つ素の背骨、
    `π < base σ`、塔の始点 0、調整なし、`mi π = 1`） -/
theorem lbi_seed_out_nonreg2 {π X σ : Tm} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big σ) (hσt : IsTgt σ)
    (hπσ : Lt π σ) (hRσ : R ≠ σ) (hsp : PSpine σ R) (hπb : Lt π (base σ))
    (hG : Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := by
    have : NFL ((pre ++ [R]) ++ rest) := by simpa using hN0
    exact nfl_append_left this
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
  -- 仮想的な `T = Ψ^0_σ(pre ⊕ R)`（`X - 1` の後ろの加数を落とす）
  have hYC : inC (pred X) (pred X) π = true := hP.psi.Ca
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = oadd (ofSummands pre) R := ⟨_, rfl⟩
  have hX0F : WNF X0 := by rw [hX0]; exact wnf_oadd hpreF hRN.1
  have hsum0 : summands X0 = pre ++ [R] := by
    rw [hX0, summands_oadd_le hpreN hRN.1 (fun s hs u hu => by
      rw [summands_principal hRN.2, List.mem_singleton] at hu
      rw [hu]
      exact le_of_ne_gtY hRN.1 (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)),
      summands_principal hRN.2]
  have hX0C : inC X0 X0 π = true := by rw [hX0]; exact inC_prefix hYF hsumY hYC
  have hRm0 : R ∈ summands X0 := by rw [hsum0]; exact List.mem_append_right _ List.mem_cons_self
  have hRC : inC R X0 π = true := inC_of_mem_summands hX0F hX0C hRm0
  have hσC : inC σ X0 π = true := hRU.hσC X0 π hX0F hπF hRC
  have htσ : WNF (.Psi .zero σ X0) :=
    wnf_psi0 hσF hσt hX0F (inC_mono_d hπF hσF (Or.inr hπσ) hX0F hX0C)
      (fun q hq => (arg_of_inC hq hσC (Lt.asymmY hπF hσF hπσ)).2)
  have H : DiagHyp .zero σ X0 .zero .zero pre [] R (info R).seq :=
    { ht := htσ, hsum := hsum0, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := zero_lt hR0, hQσ := hσ0,
      hI := IdxHyp.zero htσ, hξ := zero_le _ }
  obtain ⟨hxe, hT, habs, hγp⟩ := tower_H_facts H hσt hdR' hRσ
  have hγF : ∀ k, WNF (gamT .zero σ pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ pre (info R).seq .zero .zero k) σ := fun k => (H.tower k).2.1
  have hmono := H.gamT_mono
  have hltT := tower_lt_nonreg H hσt hdR' hRσ hsp
  have hgapT := tower_gap_nonreg H hσt hdR' hRσ hsp
  have hσs : σ ∈ subs (.Psi .zero σ X0) := subs_psi_p (self_mem_subs σ)
  have hRs : R ∈ subs (.Psi .zero σ X0) := subs_psi_a (mem_subs_of_mem_summands hRm0)
  have hfrX : ∀ k f, f ∈ fr σ X0 → Lt f (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
    intro k f hfX
    have hfT : Lt f (.Psi .zero σ X0) := FWOrder.k2 htσ f hfX
    exact hgapT k f (subs_psi_a (fr_spec hfX).1) hfT.ne hfT
  have hfrRσ : ∀ f, f ∈ fr σ R → Lt f (gamT .zero σ pre (info R).seq .zero .zero 1) := fun f hf =>
    hfrX 0 f ((mem_fr_iff hX0F).mpr ⟨R, hRm0, hf⟩)
  have hIL := inner_lad_tower htσ hsum0 hsp hT habs hγF hγσ hmono hltT (hgapT 0) hfrRσ
  have htw := tower_xm_subs_gen hσt hsum0 hsp hT
  have hxF : ∀ k, WNF ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) := fun k =>
    (hRU.good.1 _ (hγF k) (hγσ k)).1
  have hxR : ∀ k, Lt ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) R := fun k =>
    (hRU.good.1 _ (hγF k) (hγσ k)).2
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
      have hR : RegLB (gamT .zero σ pre (info R).seq .zero .zero (k + 1))
          (gamT .zero σ pre (info R).seq .zero .zero (k + 1 + 1)) := by
        have hS0 := tgtOK_self (.Psi .zero σ X0)
        have htg : TgtOK (fun ρ => ρ ∈ subs (.Psi .zero σ X0) ∨
            ρ ∈ subs (gamT .zero σ pre (info R).seq .zero .zero k))
            (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
          rw [hT k]
          refine tgtOK_psi (Or.inl (Or.inl hσs)) (tgtOK_zero _) ((hS0.sub hσs).mono fun _ h => Or.inl h)
            (tgtOK_oadd (tgtOK_ofSummands fun s hs => (hS0.sub (subs_psi_a (mem_subs_of_mem_summands
              (by rw [hsum0]; exact List.mem_append_left _ hs)))).mono fun _ h => Or.inl h)
              ((tgtInv_big R _).mono fun ρ h => h.elim (fun h => Or.inl (subs_trans hRs h)) Or.inr))
        refine regLB_of_tgt (hγF (k + 1)) (hγF (k + 1 + 1)) _ htg fun ρ hρ hρF hreg h1 h2 => ?_
        have hρT : Lt ρ (.Psi .zero σ X0) := lt_of_le_of_ltY hρF (hγF (k + 1 + 1)) htσ h2 (hltT (k + 1))
        have hne : ρ ≠ .Psi .zero σ X0 := by
          rcases hreg with ⟨m, q, rfl⟩ | ⟨s, κ, a, rfl, hs⟩
          · intro e
            cases e
          · intro e
            cases e
            exact hs rfl
        have hρs : ρ ∈ subs (.Psi .zero σ X0) := hρ.elim id fun h => htw k ρ h hreg
        exact Lt.asymmY (hγF (k + 1)) hρF h1 (hgapT k ρ hρs hne hρT)
      have hfr' : ∀ f, f ∈ fr σ (oadd (ofSummands pre) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero
          (k + 1)))) → Le f (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
        intro f hf
        rcases mem_fr_oadd hpreF (hxF (k + 1)) hf with h | h
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
          rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
          exact Or.inr (hfrX k f ((mem_fr_iff hX0F).mpr ⟨s, by rw [hsum0]; exact List.mem_append_left _ hs, hfs⟩))
        · have hbη : Lt ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) σ := by
            rw [habs k]; exact hγσ (k + 1)
          have hsh : ∃ s p a, (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) = .Psi s p a :=
            ⟨_, _, _, by rw [habs k, hT k]⟩
          have hp : isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) = true := by
            rw [habs k]; exact hγp k
          rcases spine_fr_bot hσF hσt (hγF (k + 1)) (hγσ (k + 1)) hbη hsh hp R hsp hRN.1 f h with h | h | h
          · exact Or.inr (hfrX k f ((mem_fr_iff hX0F).mpr ⟨R, hRm0, h⟩))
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
  have hLx : ∀ k, LBI ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k))
      ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (k + 1))) := fun k => hIL k (hTL k)
  -- 種つきの列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (nsum ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero n))
        (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_out (genPsi0 π) H hσπ hG hdR' hlt n (Or.inl rfl)]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (H.tower n).2.2.hx, hxe n]
  -- 前線
  have hbF : WNF (base σ) := by
    obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
    rw [hbe]
    exact hbF
  have hfrY : ∀ f, f ∈ fr π (pred X) → Lt f (.Psi .zero π (pred X)) := fun f hf => FWOrder.k2 hP f hf
  have hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π (pred X)) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hs', hfs⟩)
  have hfrR : ∀ f, f ∈ fr π R → Lt f (.Psi .zero π (pred X)) := fun f hf =>
    hfrY f ((mem_fr_iff hYF).mpr ⟨R, hRm, hf⟩)
  have hfrσ : ∀ f, f ∈ fr π σ → Lt f (.Psi .zero π (pred X)) := fun f hf =>
    hfrR f (spine_fr_low_base hπF hσF hσt hπσ R hsp hRN.1 f hf)
  have hσb : ∀ γ, (info σ).seq.big γ = oadd (base σ) γ := fun γ => by rw [info_tgt_reg hσt]; rfl
  have hπγ : ∀ k, Lt π (gamT .zero σ pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    rw [← habs k, hσb]
    exact lt_of_lt_of_leY hπF hbF (wnf_oadd hbF (hγF (k + 1))) hπb (le_oadd_left hbF (hγF (k + 1)))
  have hηp : ∀ k, isPrincipal ((info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) = true := by
    intro k
    cases k with
    | zero =>
      show isPrincipal ((info σ).seq.big .zero) = true
      rw [hσb, oadd_zero]
      obtain ⟨B, hbe, -, -⟩ := base_psi_form hσF hσt
      rw [hbe]
      rfl
    | succ k => rw [habs k]; exact hγp k
  have hfrx : ∀ k f, f ∈ fr π ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) →
      Lt f (.Psi .zero π (pred X)) := by
    intro k
    induction k with
    | zero =>
      intro f hf
      rcases spine_fr_low' hπF hσF hσt hπσ (hγF 0) (hγσ 0) (hηp 0) R hsp hRN.1 f hf with h | h
      · exact hfrR f h
      · have h' : f ∈ fr π (base σ) := by
          have e : (info σ).seq.big (gamT .zero σ pre (info R).seq .zero .zero 0) = base σ := by
            show (info σ).seq.big .zero = base σ
            rw [hσb, oadd_zero]
          rwa [e] at h
        exact hfrσ f (fr_base_sub hπF hσF hbF hσt hπσ hπb h')
    | succ k ih =>
      intro f hf
      rcases spine_fr_low' hπF hσF hσt hπσ (hγF (k + 1)) (hγσ (k + 1)) (hηp (k + 1)) R hsp hRN.1 f hf with h | h
      · exact hfrR f h
      · rw [habs k] at h
        have hq := hγF (k + 1)
        have hπq := hπγ k
        rw [hT k] at h hq hπq
        rcases mem_fr_psi_big hπF hq hπq h with h | h
        · exact hfrσ f h
        · rcases mem_fr_oadd hpreF (hxF k) h with h | h
          · exact hfrH f h
          · exact ih f h
  -- 塔の項は種より大きい
  have hPx : ∀ k, Lt (.Psi .zero π (pred X)) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) :=
    fun k => lt_of_lt_of_leY hP hbF (hxF k) (lt_transY hP hπF hbF (lt_psi_targetY hP) hπb)
      (spine_base_le hσF hσt (hγF k) (hγσ k) (hηp k) R hsp hRN.1)
  have hP0x : ∀ k u, u ∈ summands ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) →
      Lt (.Psi .zero π (pred X)) u := by
    intro k u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    exact hPx k
  have hPR : Lt (.Psi .zero π (pred X)) R := lt_transY hP (hxF 0) hRN.1 (hPx 0) (hxR 0)
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  have hyt := (hG' n).2.1
  rw [hnat n] at hy hyt
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)]
  refine lbi_seed_hgt hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hPx n)) (hxR n) (hxR (n + 1)) hPR
    (top_le hYF hsumY) hfrH (hfrx n) (hfrx (n + 1)) (hP0x n) ?_ hy hy' ?_ hmi
  · -- 降下列の仮定
    intro W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1))) (.Psi .zero π (pred X)) =
        oadd ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1))) (.Psi .zero π (pred X)) := by
      rw [nsum_comm (hxF (n + 1)) hP]
      exact nsum_eq_oadd_of_lt hP (hxF (n + 1)) (hxp (n + 1)) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]
        exact hPx (n + 1)
    have hle2 : Le W₁ ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1 + 1))) := by
      refine Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF (n + 1)) hP) (hxF (n + 1 + 1)) h2 ?_)
      rw [hns]
      exact oadd_lt_prin (hxF (n + 1)) hP (hxp (n + 1 + 1)) (hxlt (n + 1)) (hPx (n + 1 + 1))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (hxF (n + 1 + 1)) hLL hle2)
  · -- 種の厳密な戻り
    intro u hu hup h1 h2
    exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hy ht h2 hyt)


/-- `SuccAppRest7` のうち、外側の型の種つきの非正則な対角化で `X - 1` に後ろの加数がある場合も除いたもの -/
def SuccAppRest8 : Prop :=
  ∀ π X ξ (pre : List Tm) R r s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = false →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = some s →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → ¬ (mi π = .one ∧ R = π) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ ((∃ c, π = .Om c) ∧ dom R = .omega) →
    ¬ (mi π = .one ∧ dom R = .omega ∧ s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))) →
    ¬ (mi π = .one ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big σ ∧ IsTgt σ ∧
      Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    LadL s

theorem succAppRest7_of (h : SuccAppRest8) : SuccAppRest7 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6
  by_cases hc : mi π = .one ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big σ ∧
      IsTgt σ ∧ Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · obtain ⟨hmi, σ, rest, hsumY, hdR, hσt, hπσ, hRσ, hsp', hπb, hG, hse⟩ := hc
    have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h'⟩ | ⟨h', -, -⟩
      · exact h'
      · exact absurd hmi h'
    subst hξ0
    have C := mctx_succ ht hs hval
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := by
      show (info (.Psi .zero π X)).seq.dom = _
      rw [he]
      exact hd
    rw [← he]
    exact lbi_seed_out_nonreg2 ht hd' hs C.hw0 hmi hsumY hdR hσt hπσ hRσ hsp' hπb hG (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hc

/-- 全体の帰着（外側の型の種つきの非正則な対角化を全て証明した後の葉） -/
theorem ladderLB_of_leaves23 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest2)
    (hSA : SuccAppRest8) (hSD : SuccDeadRest) (hSI : SuccIdxRest3) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves22 hI hD hS (succAppRest7_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
