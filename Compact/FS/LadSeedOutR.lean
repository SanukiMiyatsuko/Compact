import Compact.FS.LadIdx3M

/-! 外の塔の種つきの対角化（`X - 1 = H ⊕ σ ⊕ rest`、`σ` は `π` より大きい正則な目標、調整なし、塔の始点 0、
`π < base σ`）で、後ろの加数 `rest` に条件を付けない形（`LadSeedHgt` の `lbi_seed_out`・`LadSeedM` の
`lbi_seedM_out` の一般化）。仮想的な頂点を `Ψ^0_σ(X - 1)` でなく接頭辞への崩壊 `Ψ^0_σ(H ⊕ σ)` にとれば
（`inC_prefix` で標準形）、隙間に `rest` の部分項は現れない。`SuccAppRest19`・`ladderLB_of_leaves40`。 -/

namespace RTKA.Fund

open Tm W

/-- 外の塔の種つきの対角化（`X - 1 = H ⊕ σ ⊕ rest`（`rest` は任意）、`σ` は `π` より大きい正則な目標、調整なし、塔の始点 0、
    `π < base σ`、`mi π = 1`）の列の区間の下界。`t[n] = Ψ^0_π(H ⊕ (x_n + P))` に `lbi_seed_hgt` を使う -/
theorem lbi_seed_outR {π X σ : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X))) (hmi : mi π = .one)
    {rest : List Tm} (hsumY : summands (pred X) = H ++ σ :: rest)
    (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
    (hπb : Lt π (base σ))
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
  -- 仮想的な頂点は接頭辞 `X' = H ⊕ σ` への崩壊（`rest` は使わない）
  have hX'F : WNF (oadd (ofSummands H) σ) := wnf_oadd hHF hσF
  have hsX' : summands (oadd (ofSummands H) σ) = H ++ [σ] := by
    rw [summands_oadd_pre hHN hσF (fun s h' r hs e => ?_), summands_principal hσN.2]
    rw [summands_principal hσN.2] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hX'C : inC (oadd (ofSummands H) σ) (oadd (ofSummands H) σ) π = true := inC_prefix hYF hsumY hYC
  have hσX' : inC σ (oadd (ofSummands H) σ) π = true :=
    inC_of_mem_summands hX'F hX'C (by rw [hsX']; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have htσ : WNF (.Psi .zero σ (oadd (ofSummands H) σ)) :=
    wnf_psi0 hσF hσt hX'F (inC_mono_d hπF hσF (Or.inr hπσ) hX'F hX'C)
      (fun q hq => (arg_of_inC hq hσX' (Lt.asymmY hπF hσF hπσ)).2)
  have Hd : DiagHyp .zero σ (oadd (ofSummands H) σ) .zero .zero H [] σ (info σ).seq :=
    { ht := htσ, hsum := hsX', hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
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
      exact tower_self_lbi Hd hσt (fun s hs => by cases hs) k
  have hxlt : ∀ k, Lt (xT .zero σ H (info σ).seq .zero .zero k) (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact hbγ 0
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact Hd.gamT_mono (k + 1)
  -- 塔の元は `π` より大きい主要項
  have hxπ : ∀ k, Lt π (xT .zero σ H (info σ).seq .zero .zero k) := by
    intro k
    cases k with
    | zero => rw [hx0]; exact hπb
    | succ k =>
      rw [hxs k]
      exact lt_transY hπF hbF' (hγF (k + 1)) hπb (hbγ k)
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
      rw [hx0] at hf
      exact hfrσ f (fr_base_sub hπF hσF hbF' hσt hπσ hπb hf)
    | succ k ih =>
      intro f hf
      have hq := hγF (k + 1)
      rw [hxs k, hT k] at hf
      rw [hT k] at hq
      have hπq : Lt π (.Psi .zero σ (oadd (ofSummands H) (xT .zero σ H (info σ).seq .zero .zero k))) := by
        have := hxπ (k + 1)
        rwa [hxs k, hT k] at this
      rcases mem_fr_psi_big hπF hq hπq hf with h | h
      · exact hfrσ f h
      · rcases mem_fr_oadd hHF (hxF k) h with h | h
        · exact hfrH f h
        · exact ih f h
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  have hyt := (hG' n).2.1
  rw [hnat n] at hy hyt
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)]
  have hP0x : ∀ k u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero k) → Lt (.Psi .zero π (pred X)) u := by
    intro k u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    exact lt_transY hP hπF (hxF k) (lt_psi_targetY hP) (hxπ k)
  refine lbi_seed_hgt hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hxπ n)) (hxσ n) (hxσ (n + 1)) hPσ
    (top_le hYF hsumY) hfrH (hfrx n) (hfrx (n + 1)) (hP0x n) ?_ hy hy' ?_ hmi
  · -- 降下列の仮定：`(x_n, x_{n+2})` の元は `x_n` を降下列に持つ
    intro W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π (pred X)) =
        oadd (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π (pred X)) := by
      rw [nsum_comm (hxF (n + 1)) hP]
      exact nsum_eq_oadd_of_lt hP (hxF (n + 1)) (hxp (n + 1)) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]
        exact lt_transY hP hπF (hxF (n + 1)) (lt_psi_targetY hP) (hxπ (n + 1))
    have hle2 : Le W₁ (xT .zero σ H (info σ).seq .zero .zero (n + 1 + 1)) := by
      refine Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF (n + 1)) hP) (hxF (n + 1 + 1)) h2 ?_)
      rw [hns]
      exact oadd_lt_prin (hxF (n + 1)) hP (hxp (n + 1 + 1)) (hxlt (n + 1))
        (lt_transY hP hπF (hxF (n + 1 + 1)) (lt_psi_targetY hP) (hxπ (n + 1 + 1)))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (hxF (n + 1 + 1)) hLL hle2)
  · -- 種の厳密な戻り
    intro u hu hup h1 h2
    exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hy ht h2 hyt)

/-- Mahlo 型の種つきの外の塔の対角化（後ろの加数 `rest` は任意）の列の区間の下界 -/
theorem lbi_seedM_outR {π X σ ξ : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X))) (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c)
    {rest : List Tm} (hsumY : summands (pred X) = H ++ σ :: rest)
    (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
    (hπb : Lt π (base σ))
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
  -- 仮想的な頂点は接頭辞 `X' = H ⊕ σ` への崩壊（`rest` は使わない）
  have hX'F : WNF (oadd (ofSummands H) σ) := wnf_oadd hHF hσF
  have hsX' : summands (oadd (ofSummands H) σ) = H ++ [σ] := by
    rw [summands_oadd_pre hHN hσF (fun s h' r hs e => ?_), summands_principal hσN.2]
    rw [summands_principal hσN.2] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hX'C : inC (oadd (ofSummands H) σ) (oadd (ofSummands H) σ) π = true := inC_prefix hYF hsumY hYC
  have hσX' : inC σ (oadd (ofSummands H) σ) π = true :=
    inC_of_mem_summands hX'F hX'C (by rw [hsX']; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have htσ : WNF (.Psi .zero σ (oadd (ofSummands H) σ)) :=
    wnf_psi0 hσF hσt hX'F (inC_mono_d hπF hσF (Or.inr hπσ) hX'F hX'C)
      (fun q hq => (arg_of_inC hq hσX' (Lt.asymmY hπF hσF hπσ)).2)
  have Hd : DiagHyp .zero σ (oadd (ofSummands H) σ) .zero .zero H [] σ (info σ).seq :=
    { ht := htσ, hsum := hsX', hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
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
      exact tower_self_lbi Hd hσt (fun s hs => by cases hs) k
  have hxlt : ∀ k, Lt (xT .zero σ H (info σ).seq .zero .zero k) (xT .zero σ H (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact hbγ 0
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact Hd.gamT_mono (k + 1)
  -- 塔の元は `π` より大きい主要項
  have hxπ : ∀ k, Lt π (xT .zero σ H (info σ).seq .zero .zero k) := by
    intro k
    cases k with
    | zero => rw [hx0]; exact hπb
    | succ k =>
      rw [hxs k]
      exact lt_transY hπF hbF' (hγF (k + 1)) hπb (hbγ k)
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
      rw [hx0] at hf
      exact hfrσ f (fr_base_sub hπF hσF hbF' hσt hπσ hπb hf)
    | succ k ih =>
      intro f hf
      have hq := hγF (k + 1)
      rw [hxs k, hT k] at hf
      rw [hT k] at hq
      have hπq : Lt π (.Psi .zero σ (oadd (ofSummands H) (xT .zero σ H (info σ).seq .zero .zero k))) := by
        have := hxπ (k + 1)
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
  have hP0x : ∀ k u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero k) → Lt (.Psi ξ π (pred X)) u := by
    intro k u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    exact lt_transY hP hπF (hxF k) (lt_psi_targetY hP) (hxπ k)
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
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hxπ (n + 1))) (hxσ n) (hxσ (n + 1)) hPσ
    (Or.inr hπσ) (top_le hYF hsumY) hfrH (hfrx n) (hfrx (n + 1)) (Or.inl (hP0x n)) (Or.inl (hP0x (n + 1)))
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
        exact lt_transY hP hπF (hxF (n + 1)) (lt_psi_targetY hP) (hxπ (n + 1))
    have hle2 : Le W₁ (xT .zero σ H (info σ).seq .zero .zero (n + 1 + 1)) := by
      refine Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF (n + 1)) hP) (hxF (n + 1 + 1)) h2 ?_)
      rw [hns]
      exact oadd_lt_prin (hxF (n + 1)) hP (hxp (n + 1 + 1)) (hxlt (n + 1))
        (lt_transY hP hπF (hxF (n + 1 + 1)) (lt_psi_targetY hP) (hxπ (n + 1 + 1)))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (hxF (n + 1 + 1)) hLL hle2)
  · -- 種の厳密な戻り
    intro u hu hup h1 h2
    exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hy ht h2 hyt)

/-- `SuccAppRest18` のうち、外の正則な目標の種つきの対角化（後ろの加数 `rest` の条件なし）の場合も除いたもの -/
def SuccAppRest19 : Prop :=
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
    LadL s

theorem succAppRest18_of (h : SuccAppRest19) : SuccAppRest18 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
    hn14 hn15 hn16 hn17 hn18
  by_cases hc : mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · obtain ⟨hmi, hRt, hRπ, hlt, hπb, hG, hse⟩ := hc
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
    exact lbi_seed_outR ht hd hs C.hw0 hmi hsumY hRt hRπ hlt hπb hG (he.trans hse) n
  by_cases hc' : mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero
  · obtain ⟨hmi, hξπ, hRt, hRπ, hlt, hπb, hG, hse⟩ := hc'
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
    exact lbi_seedM_outR ht hd hs hy₁ hξ0 hmiξ hξπ hπ hsumY hRt hRπ hlt hπb hG (he.trans hse) n
  exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
    hn14 hn15 hn16 hn17 hn18 hc hc'

/-- 全体の帰着（外の正則な目標の種つきの対角化で後ろの加数に条件を付けない場合を証明した後の葉） -/
theorem ladderLB_of_leaves40 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest19) (hSD : SuccDeadRest) (hSI : SuccIdxRest6) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves39 hI hD hS (succAppRest18_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
