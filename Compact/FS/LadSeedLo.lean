import Compact.FS.LadKTowDiagA

/-! 外の塔の種つきの対角化で、目標の底が種より小さく、塔の 1 番目の元が `π` より大きい場合。 -/

namespace RTKA.Fund

open Tm W

/-- `lbi_seed_out` の変形：`base σ < P`、`π < x_1 = Ψ^0_σ(H ⊕ base σ)`。0 番目は `lbi_seed_gen`、以降は `lbi_seed_hgt` -/
theorem lbi_seed_out_lo {π X σ : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X))) (hmi : mi π = .one)
    {rest : List Tm} (hsumY : summands (pred X) = H ++ σ :: rest)
    (hrest : ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base σ)) (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
    (hbP : Lt (base σ) (.Psi .zero π (pred X)))
    (hx1 : Lt π (.Psi .zero σ (oadd (ofSummands H) (base σ))))
    (hG : Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero (.Psi .zero π (pred X)))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq (.Psi .zero π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (H ++ σ :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (H ++ [σ]) := by
    have : NFL ((H ++ [σ]) ++ rest) := by simpa using hN0
    exact nfl_append_left this
  have hHN := nfl_append_left hN
  have hHF := wnf_ofSummands hHN
  have hσN := hN.1 σ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hσF := hσN.1
  have hr := info_tgt_reg hσt
  have hdσ : (info σ).seq.dom = .big σ := by rw [hr]; rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hσF hdσ
  have hRG : BigGap σ σ (info σ).seq := by
    have h := seqI_all σ hσF
    unfold SeqI at h
    rw [hdσ] at h
    exact h.2.1 hσt.principal
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  have hπσ : Lt π σ := by
    rcases triY hπF hσF with h | h | h
    · exact h
    · exact absurd h.symm hσπ
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  -- 仮想的な `Ψ^0_σ(X - 1)` と塔
  have hYC : inC (pred X) (pred X) π = true := hP.psi.Ca
  have hRm : σ ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRC' : inC σ (pred X) π = true := inC_of_mem_summands hYF hYC hRm
  have htσ : WNF (.Psi .zero σ (pred X)) :=
    wnf_psi0 hσF hσt hYF (inC_mono_d hπF hσF (Or.inr hπσ) hYF hYC)
      (fun q hq => (arg_of_inC hq hRC' (Lt.asymmY hπF hσF hπσ)).2)
  have Hd : DiagHyp .zero σ (pred X) .zero .zero H rest σ (info σ).seq :=
    { ht := htσ, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := hσ0, hQσ := hσ0,
      hI := IdxHyp.zero htσ, hξ := zero_le _ }
  obtain ⟨hx0, hT, hxs, hbγ⟩ := tower_self_shape Hd hσt
  have hγF : ∀ k, WNF (gamT .zero σ H (info σ).seq .zero .zero k) := fun k => (Hd.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ H (info σ).seq .zero .zero k) σ := fun k => (Hd.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero σ H (info σ).seq .zero .zero k) := fun k => (Hd.tower k).2.2.hx
  have hxσ : ∀ k, Lt (xT .zero σ H (info σ).seq .zero .zero k) σ := fun k => (Hd.tower k).2.2.hxR
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
  have hbF' : WNF (base σ) := by rw [hbe]; exact hbF
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_out (genPsi0 π) Hd hσπ hG hdσ hlt n (Or.inl rfl)]
    show Tm.Psi .zero π (oadd (ofSummands H) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF n)]
  -- 塔の区間の下界
  have hLx : ∀ k, LBI (xT .zero σ H (info σ).seq .zero .zero k) (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact lbi_base hσF hσt (hγF (0 + 1)) (hγσ (0 + 1))
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact tower_self_lbi Hd hσt hrest k
  have hxlt : ∀ k, Lt (xT .zero σ H (info σ).seq .zero .zero k) (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact hbγ 0
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact Hd.gamT_mono (k + 1)
  have hbπ : Lt (base σ) π := lt_transY hbF' hP hπF hbP (lt_psi_targetY hP)
  -- 1 番目以降の塔の元は `π` より大きい主要項
  have hxπ : ∀ k, Lt π (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => rw [hxs 0, hT 0, hx0]; exact hx1
    | succ k ih => exact lt_transY hπF (hxF (k + 1)) (hxF (k + 1 + 1)) ih (hxlt (k + 1))
  have hxp : ∀ k, isPrincipal (xT .zero σ H (info σ).seq .zero .zero k) = true := by
    intro k
    cases k with
    | zero => rw [hx0, hbe]; rfl
    | succ k => rw [hxs k, hT k]; rfl
  -- 前線
  have hPσ : Lt (.Psi .zero π (pred X)) σ := lt_transY hP hπF hσF (lt_psi_targetY hP) hπσ
  have hfrY : ∀ f, f ∈ fr π (pred X) → Lt f (.Psi .zero π (pred X)) := fun f hf => FWOrder.k2 hP f hf
  have hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π (pred X)) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hHF).mp hf
    rw [summands_ofSummands _ (nfl_principal hHN)] at hs'
    exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hs', hfs⟩)
  have hfrσ : ∀ f, f ∈ fr π σ → Lt f (.Psi .zero π (pred X)) := fun f hf =>
    hfrY f ((mem_fr_iff hYF).mpr ⟨σ, hRm, hf⟩)
  have hfrx : ∀ k f, f ∈ fr π (xT .zero σ H (info σ).seq .zero .zero k) → Lt f (.Psi .zero π (pred X)) := by
    intro k
    induction k with
    | zero =>
      intro f hf
      rw [hx0, hbe] at hf
      rw [hbe] at hbπ
      simp only [fr, if_pos hbπ, List.mem_singleton] at hf
      rw [hf, ← hbe]
      exact hbP
    | succ k ih =>
      intro f hf
      have hq := hγF (k + 1)
      rw [hxs k, hT k] at hf
      rw [hT k] at hq
      have hπq : Lt π (.Psi .zero σ (oadd (ofSummands H) (xT .zero σ H (info σ).seq .zero .zero k))) := by
        have := hxπ k
        rwa [hxs k, hT k] at this
      rcases mem_fr_psi_big hπF hq hπq hf with h | h
      · exact hfrσ f h
      · rcases mem_fr_oadd hHF (hxF k) h with h | h
        · exact hfrH f h
        · exact ih f h
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  have hP0x : ∀ k u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero (k + 1)) → Lt (.Psi .zero π (pred X)) u := by
    intro k u hu
    rw [summands_principal (hxp (k + 1)), List.mem_singleton] at hu
    rw [hu]
    exact lt_transY hP hπF (hxF (k + 1)) (lt_psi_targetY hP) (hxπ k)
  -- 降下列の仮定：`(x_n, x_{n+2})` の元は `x_n` を降下列に持つ
  have hDall : ∀ n W₁, WNF W₁ → Lt (xT .zero σ H (info σ).seq .zero .zero n) W₁ →
      Le W₁ (nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π (pred X))) →
      DescT (xT .zero σ H (info σ).seq .zero .zero n) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π (pred X)) =
        oadd (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π (pred X)) := by
      rw [nsum_comm (hxF (n + 1)) hP]
      exact nsum_eq_oadd_of_lt hP (hxF (n + 1)) (hxp (n + 1)) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]
        exact lt_transY hP hπF (hxF (n + 1)) (lt_psi_targetY hP) (hxπ n)
    have hle2 : Le W₁ (xT .zero σ H (info σ).seq .zero .zero (n + 1 + 1)) := by
      refine Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF (n + 1)) hP) (hxF (n + 1 + 1)) h2 ?_)
      rw [hns]
      exact oadd_lt_prin (hxF (n + 1)) hP (hxp (n + 1 + 1)) (hxlt (n + 1))
        (lt_transY hP hπF (hxF (n + 1 + 1)) (lt_psi_targetY hP) (hxπ (n + 1)))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (hxF (n + 1 + 1)) hLL hle2)
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  have hyt := (hG' n).2.1
  rw [hnat n] at hy hyt
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)]
  have hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π (pred X)) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi .zero π (pred X))))) →
      Lt (.Psi .zero π (pred X)) (fund u .zero) := by
    intro u hu hup h1 h2
    exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hy ht h2 hyt)
  cases n with
  | zero =>
    refine lbi_seed_gen hP hN (hxF 0) (hxF (0 + 1)) (ne_zero_of_lt (hxπ 0)) (hxσ 0) (hxσ (0 + 1)) hPσ
      (Or.inr hπσ) (top_le hYF hsumY) hfrH (hfrx 0) (hfrx (0 + 1)) (Or.inr ?_) (Or.inl (hP0x 0)) (hLx 0)
      (hDall 0) hy hy' hret hmi
    intro u hu
    rw [summands_principal (hxp 0), List.mem_singleton] at hu
    rw [hu, hx0]
    exact hbP
  | succ n =>
    exact lbi_seed_hgt hP hN (hxF (n + 1)) (hxF (n + 1 + 1)) (ne_zero_of_lt (hxπ n)) (hxσ (n + 1))
      (hxσ (n + 1 + 1)) hPσ (top_le hYF hsumY) hfrH (hfrx (n + 1)) (hfrx (n + 1 + 1)) (hP0x n) (hDall (n + 1))
      hy hy' hret hmi

/-- `lbi_seedM_out` の変形（Mahlo 添字の種）：`base σ < P`、`π < x_1` -/
theorem lbi_seedM_out_lo {π X σ ξ : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X))) (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c)
    {rest : List Tm} (hsumY : summands (pred X) = H ++ σ :: rest)
    (hrest : ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base σ)) (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
    (hbP : Lt (base σ) (.Psi ξ π (pred X)))
    (hx1 : Lt π (.Psi .zero σ (oadd (ofSummands H) (base σ))))
    (hG : Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero (.Psi ξ π (pred X)))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq (.Psi ξ π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (H ++ σ :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (H ++ [σ]) := by
    have : NFL ((H ++ [σ]) ++ rest) := by simpa using hN0
    exact nfl_append_left this
  have hHN := nfl_append_left hN
  have hHF := wnf_ofSummands hHN
  have hσN := hN.1 σ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hσF := hσN.1
  have hr := info_tgt_reg hσt
  have hdσ : (info σ).seq.dom = .big σ := by rw [hr]; rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hσF hdσ
  have hRG : BigGap σ σ (info σ).seq := by
    have h := seqI_all σ hσF
    unfold SeqI at h
    rw [hdσ] at h
    exact h.2.1 hσt.principal
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  have hπσ : Lt π σ := by
    rcases triY hπF hσF with h | h | h
    · exact h
    · exact absurd h.symm hσπ
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  -- 仮想的な `Ψ^0_σ(X - 1)` と塔
  have hYC : inC (pred X) (pred X) π = true := hP.psi.Ca
  have hRm : σ ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRC' : inC σ (pred X) π = true := inC_of_mem_summands hYF hYC hRm
  have htσ : WNF (.Psi .zero σ (pred X)) :=
    wnf_psi0 hσF hσt hYF (inC_mono_d hπF hσF (Or.inr hπσ) hYF hYC)
      (fun q hq => (arg_of_inC hq hRC' (Lt.asymmY hπF hσF hπσ)).2)
  have Hd : DiagHyp .zero σ (pred X) .zero .zero H rest σ (info σ).seq :=
    { ht := htσ, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := hσ0, hQσ := hσ0,
      hI := IdxHyp.zero htσ, hξ := zero_le _ }
  obtain ⟨hx0, hT, hxs, hbγ⟩ := tower_self_shape Hd hσt
  have hγF : ∀ k, WNF (gamT .zero σ H (info σ).seq .zero .zero k) := fun k => (Hd.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ H (info σ).seq .zero .zero k) σ := fun k => (Hd.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero σ H (info σ).seq .zero .zero k) := fun k => (Hd.tower k).2.2.hx
  have hxσ : ∀ k, Lt (xT .zero σ H (info σ).seq .zero .zero k) σ := fun k => (Hd.tower k).2.2.hxR
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
  have hbF' : WNF (base σ) := by rw [hbe]; exact hbF
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_out (genPsi0 π) Hd hσπ hG hdσ hlt n (Or.inl rfl)]
    show Tm.Psi .zero π (oadd (ofSummands H) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF n)]
  -- 塔の区間の下界
  have hLx : ∀ k, LBI (xT .zero σ H (info σ).seq .zero .zero k) (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact lbi_base hσF hσt (hγF (0 + 1)) (hγσ (0 + 1))
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact tower_self_lbi Hd hσt hrest k
  have hxlt : ∀ k, Lt (xT .zero σ H (info σ).seq .zero .zero k) (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact hbγ 0
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact Hd.gamT_mono (k + 1)
  have hbπ : Lt (base σ) π := lt_transY hbF' hP hπF hbP (lt_psi_targetY hP)
  -- 1 番目以降の塔の元は `π` より大きい主要項
  have hxπ : ∀ k, Lt π (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => rw [hxs 0, hT 0, hx0]; exact hx1
    | succ k ih => exact lt_transY hπF (hxF (k + 1)) (hxF (k + 1 + 1)) ih (hxlt (k + 1))
  have hxp : ∀ k, isPrincipal (xT .zero σ H (info σ).seq .zero .zero k) = true := by
    intro k
    cases k with
    | zero => rw [hx0, hbe]; rfl
    | succ k => rw [hxs k, hT k]; rfl
  -- 前線
  have hPσ : Lt (.Psi ξ π (pred X)) σ := lt_transY hP hπF hσF (lt_psi_targetY hP) hπσ
  have hfrY : ∀ f, f ∈ fr π (pred X) → Lt f (.Psi ξ π (pred X)) := fun f hf => FWOrder.k2 hP f hf
  have hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi ξ π (pred X)) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hHF).mp hf
    rw [summands_ofSummands _ (nfl_principal hHN)] at hs'
    exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hs', hfs⟩)
  have hfrσ : ∀ f, f ∈ fr π σ → Lt f (.Psi ξ π (pred X)) := fun f hf =>
    hfrY f ((mem_fr_iff hYF).mpr ⟨σ, hRm, hf⟩)
  have hfrx : ∀ k f, f ∈ fr π (xT .zero σ H (info σ).seq .zero .zero k) → Lt f (.Psi ξ π (pred X)) := by
    intro k
    induction k with
    | zero =>
      intro f hf
      rw [hx0, hbe] at hf
      rw [hbe] at hbπ
      simp only [fr, if_pos hbπ, List.mem_singleton] at hf
      rw [hf, ← hbe]
      exact hbP
    | succ k ih =>
      intro f hf
      have hq := hγF (k + 1)
      rw [hxs k, hT k] at hf
      rw [hT k] at hq
      have hπq : Lt π (.Psi .zero σ (oadd (ofSummands H) (xT .zero σ H (info σ).seq .zero .zero k))) := by
        have := hxπ k
        rwa [hxs k, hT k] at this
      rcases mem_fr_psi_big hπF hq hπq hf with h | h
      · exact hfrσ f h
      · rcases mem_fr_oadd hHF (hxF k) h with h | h
        · exact hfrH f h
        · exact ih f h
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  have hc4 := idxC4_of_lt hP hξπ
  have hmiP := mi_lt_seed hP hξπ hmiξ
  have hfrP : fr π (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, lt_psi_targetY hP]
  have hP0x : ∀ k u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero (k + 1)) → Lt (.Psi ξ π (pred X)) u := by
    intro k u hu
    rw [summands_principal (hxp (k + 1)), List.mem_singleton] at hu
    rw [hu]
    exact lt_transY hP hπF (hxF (k + 1)) (lt_psi_targetY hP) (hxπ k)
  have hspl : ∀ k, (∀ u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero k) → Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero k) → Lt u (.Psi ξ π (pred X)) := by
    intro k
    cases k with
    | zero =>
      refine Or.inr fun u hu => ?_
      rw [summands_principal (hxp 0), List.mem_singleton] at hu
      rw [hu, hx0]
      exact hbP
    | succ k => exact Or.inl (hP0x k)
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  have hyt := (hG' n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hnat n] at hy hyt
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)] at hR
  have hxP := wnf_nsum (hxF n) hP
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H)
      (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi ξ π (pred X)))) → Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hHF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands H)
      (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hy _ (fr_oadd_of_right hHF hxP (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n (hnat n) fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hy hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF hs]) hfrc
  rw [hnat (n + 1)] at hO
  rw [hnat n, hnat (n + 1)]
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hxπ n)) (hxσ n) (hxσ (n + 1)) hPσ
    (Or.inr hπσ) (top_le hYF hsumY) hfrH (hfrx n) (hfrx (n + 1)) (hspl n) (Or.inl (hP0x n))
    (hLx n) ?_ hy hy' ?_ hmiP hR hO
  · -- 降下列の仮定：`(x_n, x_{n+2})` の元は `x_n` を降下列に持つ
    intro W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi ξ π (pred X)) =
        oadd (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi ξ π (pred X)) := by
      rw [nsum_comm (hxF (n + 1)) hP]
      exact nsum_eq_oadd_of_lt hP (hxF (n + 1)) (hxp (n + 1)) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]
        exact lt_transY hP hπF (hxF (n + 1)) (lt_psi_targetY hP) (hxπ n)
    have hle2 : Le W₁ (xT .zero σ H (info σ).seq .zero .zero (n + 1 + 1)) := by
      refine Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF (n + 1)) hP) (hxF (n + 1 + 1)) h2 ?_)
      rw [hns]
      exact oadd_lt_prin (hxF (n + 1)) hP (hxp (n + 1 + 1)) (hxlt (n + 1))
        (lt_transY hP hπF (hxF (n + 1 + 1)) (lt_psi_targetY hP) (hxπ (n + 1)))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (hxF (n + 1 + 1)) hLL hle2)
  · -- 種の厳密な戻り
    intro u hu hup h1 h2
    exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hy ht h2 hyt)


/-- `SuccAppRest23` のうち、外の塔の種つきの対角化で目標の底が種より小さく `π < x_1` の場合を除いたもの -/
def SuccAppRest24 : Prop :=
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
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π = .one ∧ ∃ (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big π ∧ R ≠ π ∧
      PSpine π R ∧ Lt (.Psi .zero π (pred X)) R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), R = .K m ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ R = π ∧
      s = .app π (.psi0 π) pre π (info π).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ dom R = .omega ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big σ ∧ IsTgt σ ∧ Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ PSpine (.K m) R ∧ (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ KOldLad m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ KOldLad m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big π ∧ R ≠ π ∧
      PSpine π R ∧ Lt (.Psi ξ π (pred X)) R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm) (w : Tm), R = .K m ∧
      summands (pred X) = pre ++ .K m :: rest ∧ (∀ q, q ∈ pre → q = .K m) ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) (.Xi m w) ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) (.Psi ξ π (pred X)) = .Xi m w ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧ inC (.Xi m w) (pred X) (.Psi ξ π (pred X)) = true ∧
      adjCut (.psi0 π) pre (.Psi ξ π (pred X)) ((info (.K m)).seq.big .zero) (.Xi m w) = .zero ∧
      ∃ N, Lt (.Psi ξ π (pred X)) (kTow m pre (info (.K m)).seq (.Xi m w) (N + 1))) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm) (w : Tm), R = .K m ∧
      summands (pred X) = pre ++ .K m :: rest ∧ (∀ q, q ∈ pre → q = .K m) ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) (.Xi m w) ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) (.Psi .zero π (pred X)) = .Xi m w ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧ inC (.Xi m w) (pred X) (.Psi .zero π (pred X)) = true ∧
      adjCut (.psi0 π) pre (.Psi .zero π (pred X)) ((info (.K m)).seq.big .zero) (.Xi m w) = .zero ∧
      ∃ N, Lt (.Psi .zero π (pred X)) (kTow m pre (info (.K m)).seq (.Xi m w) (N + 1))) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt (base R) (.Psi .zero π (pred X)) ∧ Lt π (.Psi .zero R (oadd (ofSummands pre) (base R))) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt (base R) (.Psi ξ π (pred X)) ∧ Lt π (.Psi .zero R (oadd (ofSummands pre) (base R))) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    LadL s

theorem succAppRest23_of (h : SuccAppRest24) : SuccAppRest23 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH
  have h' := h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH
  by_cases hc1 : mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt (base R) (.Psi .zero π (pred X)) ∧ Lt π (.Psi .zero R (oadd (ofSummands pre) (base R))) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · intros
    obtain ⟨hmi, hRt, hRπ, hlt, hrestR, hbP, hx1, hG, hse⟩ := hc1
    have C := mctx_succ ht hs hval
    have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd hmi h
    subst hξ0
    obtain ⟨-, ⟨rest, hsumY⟩, -⟩ := splitGtD_sums (wnf_pred ht.psi.aF) ⟨[], by simp⟩ hsp
    have hdR : (info R).seq.dom = .big R := by rw [info_tgt_reg hRt]; rfl
    have hd : dom (.Psi .zero π X) = .omega := by
      show (info (.Psi .zero π X)).seq.dom = .omega
      rw [he, hse]
      simp only [SeqD.dom, hdR, hlt]
      rfl
    refine ladL_of_nat fun _ n => ?_
    rw [← he]
    exact lbi_seed_out_lo ht hd hs C.hw0 hmi hsumY (hrestR rest hsumY) hRt hRπ hlt hbP hx1 hG (he.trans hse) n
  by_cases hc2 : mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt (base R) (.Psi ξ π (pred X)) ∧ Lt π (.Psi .zero R (oadd (ofSummands pre) (base R))) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero
  · intros
    obtain ⟨hmi, hξπ, hRt, hRπ, hlt, hrestR, hbP, hx1, hG, hse⟩ := hc2
    obtain ⟨hmiξ, hξ0, hπ, hy₁⟩ := seedM_facts ht hs hval hξ hmi
    obtain ⟨-, ⟨rest, hsumY⟩, -⟩ := splitGtD_sums (wnf_pred ht.psi.aF) ⟨[], by simp⟩ hsp
    have hdR : (info R).seq.dom = .big R := by rw [info_tgt_reg hRt]; rfl
    have hd : dom (.Psi .zero π X) = .omega := by
      show (info (.Psi .zero π X)).seq.dom = .omega
      rw [he, hse]
      simp only [SeqD.dom, hdR, hlt]
      rfl
    refine ladL_of_nat fun _ n => ?_
    rw [← he]
    exact lbi_seedM_out_lo ht hd hs hy₁ hξ0 hmiξ hξπ hπ hsumY (hrestR rest hsumY) hRt hRπ hlt hbP hx1 hG
      (he.trans hse) n
  intros
  apply h' <;> assumption

/-- 全体の帰着（目標の底が種より小さい外の塔の種つきの対角化を証明した後の葉） -/
theorem ladderLB_of_leaves72 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest3) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves71 hI hD hS (succAppRest23_of hSA) hSD hSI hFS hFL hFM

end RTKA.Fund
