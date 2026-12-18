import Compact.FS.LadKOld

/-! 内側の型（`σ = π`）の種つきの非正則な対角化（後者の引数、`mi π = 1`、`R` は素の背骨、調整なし）。

`t = Ψ^0_π(X)`、`X - 1 = pre ⊕ R ⊕ rest`、種 `P = Ψ^0_π(X - 1)`。列は塔 `t[n] = γ_{n+1}`：
`γ_0 = 0`、`γ_1 = Ψ^0_π(pre ⊕ (R[0] # P))`、`γ_{k+2} = Ψ^0_π(pre ⊕ R[γ_{k+1}])`（種は 0 段目だけ、`gamT` の `Q = P`）。

* `zle_seed_top`・`lbi_seed_top`：`zle_seed_hgt` の上の項を種のない `Ψ^0_π(H ⊕ r')` にしたもの（`r'` の前線は `y` 以下で
  よい）。0 段目の `LBI t[0] t[1]` に使う（引数の梯子 `LBI(R[0] # P, R[t[0]])` は一般に成り立たないが、`r = R[0]` から
  `r' = R[t[0]]` への梯子と種の厳密な戻りで足りる）。
* `inner_tower`：塔を抽象化した内側の梯子（`inner_plain` の一般形）。
* `lbi_seed_in_nonreg`：`n ≥ 1` は `lbi_seq_coll`（内側の梯子の底は前の段 `LBI t[n-1] t[n]`）。 -/

namespace RTKA.Fund

open Tm W

/-- 自然な和の `Ξ`・Mahlo 型の部分項は和の項の部分項 -/
theorem xm_subs_nsum {x y u : Tm} (h : u ∈ subs (nsum x y)) (hX : IsXM u) : u ∈ subs x ∨ u ∈ subs y := by
  unfold nsum at h
  obtain ⟨z, hz, hu⟩ := xm_subs_ofSummands _ h hX
  rcases List.mem_append.mp ((merge_perm _ _).mem_iff.mp hz) with hz | hz
  · exact Or.inl (subs_trans (mem_subs_of_mem_summands hz) hu)
  · exact Or.inr (subs_trans (mem_subs_of_mem_summands hz) hu)

/-- `X - 1` の `Ξ`・Mahlo 型の部分項は `X` の部分項 -/
theorem xm_subs_pred {X u : Tm} (h : u ∈ subs (pred X)) (hX : IsXM u) : u ∈ subs X := by
  unfold pred at h
  obtain ⟨x, hx, hu⟩ := xm_subs_ofSummands _ h hX
  exact subs_trans (mem_subs_of_mem_summands (List.dropLast_subset _ hx)) hu

/-- `X - 1` の加数は `X` の加数 -/
theorem mem_summands_of_pred {X s : Tm} (hXF : WNF X) (h : s ∈ summands (pred X)) : s ∈ summands X := by
  unfold pred at h
  rw [summands_ofSummands _ (fun x hx => nfl_principal (nfl_summands hXF) x (List.dropLast_subset _ hx))] at h
  exact List.dropLast_subset _ h

/-- 目標 `π` を部分項に持つ加数 `R` があれば、`Y` は `π` の引数の後者でないので `BigOK π Y d` -/
theorem bigOK_of_summand {π Y d R : Tm} (hπF : WNF π) (hYF : WNF Y) (hRm : R ∈ summands Y)
    (hπR : π ∈ subs R) (hR1 : R ≠ .one) : BigOK π Y d := by
  refine Or.inr fun q hq hqY => ?_
  have hqF := wnf_of_argR hπF hq
  rcases triY (succT_WNF hqF) hYF with h | h | h
  · exact h
  · exfalso
    rw [← h, summands_succT] at hRm
    rcases List.mem_append.mp hRm with hRm | hRm
    · have h1 := size_le_of_mem_subs (subs_trans (mem_subs_of_mem_summands hRm) hπR)
      have h2 := size_arg_lt hq
      omega
    · exact hR1 (List.mem_singleton.mp hRm)
  · exact absurd hqY (not_lt_of_leY hYF hqF (le_of_lt_succT hYF hqF h))

/-- 種つきの近似から種のない近似への区間の極小な崩壊の z 側（`zle_seed_hgt` の上の項に種がない形） -/
theorem zle_seed_top {π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi .zero π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr0 : r ≠ .zero ∨ H ≠ []) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi .zero π Vp) R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi .zero π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Le f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hgt : ∀ u, u ∈ summands r → Lt (.Psi .zero π Vp) u)
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ r' → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) r')))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) →
      Lt (.Psi .zero π Vp) (fund u .zero))
    (hmi : mi π = .one)
    {W : Tm} (hw : WNF (.Psi .zero π W))
    (h1 : Lt (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (.Psi .zero π W))
    (h2 : Le (.Psi .zero π W) (.Psi .zero π (oadd (ofSummands H) r')))
    (hmin : MinOver (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (.Psi .zero π W)) :
    Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (fund (.Psi .zero π W) .zero) := by
  -- 記号
  have hπF := hq.psi.piF
  have hπt := hq.psi.tgt
  have hVpF := hq.psi.aF
  have hWF := hw.psi.aF
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi .zero π Vp) = true := rfl
  have hPπ : Lt (.Psi .zero π Vp) π := lt_psi_targetY hq
  have hP0 : Tm.Psi .zero π Vp ≠ .zero := fun e => by cases e
  have hPn : (∃ m a, Tm.Psi .zero π Vp = .Xi m a) ∨ ∃ s q a, Tm.Psi .zero π Vp = .Psi s q a :=
    Or.inr ⟨_, _, _, rfl⟩
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hRN := hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hrPF := wnf_nsum hrF hPF
  have hr'PF := wnf_nsum hr'F hPF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hrPR : Lt (nsum r (.Psi .zero π Vp)) R := nsum_lt_prin hrF hPF hRN.2 hrR hPR
  have hr'PR : Lt (nsum r' (.Psi .zero π Vp)) R := nsum_lt_prin hr'F hPF hRN.2 hr'R hPR
  have hw0F := fund_wnf hw WNF.zero
  -- 区間の崩壊の前線は `y` 未満
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) :=
    fun f hf => hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
      (FWOrder.k2 hw f hf)
  -- `A`・`A'` の前線は `P` 以下
  have hfrP : fr π (Tm.Psi .zero π Vp) = [Tm.Psi .zero π Vp] := by simp [fr, lt_psi_targetY hq]
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) → Le f (.Psi .zero π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hrPF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hrF hPF hf with hf | hf
      · exact Or.inr (hfrr f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  -- `P < y < w`
  have hPfrA : Tm.Psi .zero π Vp ∈ fr π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands H) r') →
      Le f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) := by
    intro f hf
    rcases mem_fr_oadd hHF hr'F hf with hf | hf
    · exact Or.inr (lt_transY (hHF.of_mem_subs (fr_spec hf).1) hPF hy (hfrH f hf) hPy)
    · exact hfrr' f hf
  -- `A < W ≤ A'`
  have hAW : Lt (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWA' : Le W (oadd (ofSummands H) r') := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hy hw (hfrA' f hf) h1
  have hA'HR : Lt (oadd (ofSummands H) r') (oadd (ofSummands H) R) :=
    oadd_lt_oadd hHF hr'F hRN.1 hr'R
  have hWHR : Lt W (oadd (ofSummands H) R) := lt_of_le_of_ltY hWF hA'F (wnf_oadd hHF hRN.1) hWA' hA'HR
  have hWVp : Lt W Vp := lt_of_lt_of_leY hWF (wnf_oadd hHF hRN.1) hVpF hWHR hVp
  -- 保護
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr π W ∧ Le (.Psi .zero π Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP' : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π Vp) := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    exact Lt.asymmY hPF hw hPw (psi_lt_psi_of_arg hw hq hWVp hfrP')
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  -- `W = H ⊕ W₁`、`r ∈ D(W₁)`
  obtain ⟨W₁, hW₁F, hrW₁', hW₁R, hWe, hge⟩ := between_pre hNR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW₁ : Lt (nsum r (.Psi .zero π Vp)) W₁ := by
    rcases hrW₁' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hrW₁ : Lt r W₁ := lt_transY hrF hrPF hW₁F (lt_nsum_left hrF hPF hP0) hrPW₁
  have hW₁le : Le W₁ r' := by
    rw [hWe] at hWA'
    exact le_of_oadd_le hHF hW₁F hr'F hWA'
  have hDr := hD W₁ hW₁F hrW₁ hW₁le
  -- `B = H ⊕ r`
  have hRs : ∀ s, s ∈ H → Le R s := fun s hs =>
    le_of_ne_gtY hRN.1 (hHN.1 s hs).1 (le_of_nfl_append (rest := []) hNR s hs)
  have hgeR : ∀ s, s ∈ H → ∀ u, u ∈ summands r → Le u s := fun s hs u hu =>
    summands_le_of_le (hHN.1 s hs).1 (hHN.1 s hs).2 hRN.1 hrF (fun v hv => by
      rw [summands_principal hRN.2, List.mem_singleton] at hv; rw [hv]; exact hRs s hs) (Or.inr hrR) u hu
  have hPH : ∀ s, s ∈ H → Le (.Psi .zero π Vp) s := fun s hs =>
    le_transY hPF hRN.1 (hHN.1 s hs).1 (Or.inr hPR) (hRs s hs)
  have hBF := wnf_oadd hHF hrF
  have hNs : nsum (oadd (ofSummands H) r) (.Psi .zero π Vp) =
      oadd (ofSummands H) (nsum r (.Psi .zero π Vp)) :=
    nsum_oadd_pre hHN hrF hPF hPp hgeR hPH
  have hDB : DescT (oadd (ofSummands H) r) W := by
    rw [hWe]
    exact desc_oadd_pre hHN hDr hW₁F hge
  have hBA : Le (oadd (ofSummands H) r) (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) := by
    rw [← hNs]
    exact le_nsum_left hBF hPF
  have hBW : Lt (oadd (ofSummands H) r) W := lt_of_le_of_ltY hBF hAF hWF hBA hAW
  have hDB0 := hDB.of_ne (fun e => by rw [e] at hBW; exact Lt.irrefl _ hBW)
  have hW0F := fund_wnf hWF WNF.zero
  have hBW0 : Le (oadd (ofSummands H) r) (fund W .zero) := DescT.le hBF hW0F hDB0
  -- `B` の加数は全て `P` より大きく、`π` 以上
  have hsB : summands (oadd (ofSummands H) r) = H ++ summands r := summands_oadd_le hHN hrF hgeR
  have hBbig : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Lt (.Psi .zero π Vp) u := by
    intro u hu
    rw [hsB] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact lt_of_lt_of_leY hPF hRN.1 (hHN.1 u hu).1 hPR (hRs u hu)
    · exact hgt u hu
  have hfrB : ∀ f, f ∈ fr π (oadd (ofSummands H) r) → Lt f (.Psi .zero π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hrF hf with hf | hf
    · exact hfrH f hf
    · exact hfrr f hf
  have hBπ : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Le π u := fun u hu =>
    summand_ge_gen hπF hPF hBF hPn hPπ (seed_hΩ hq) (seed_hK hq) hfrB hu (hBbig u hu)
  have hBPN : NFL (summands (oadd (ofSummands H) r) ++ [.Psi .zero π Vp]) :=
    nfl_append (nfl_summands hBF) (nfl_of_wnf_principal hq rfl) fun a b ha hb => by
      have hb' : b = .Psi .zero π Vp := by simpa using hb.symm
      rw [hb']
      exact ne_gt_of_le (Or.inr (hBbig a (List.mem_of_getLast? ha)))
  have hBPe : nsum (oadd (ofSummands H) r) (.Psi .zero π Vp) = oadd (oadd (ofSummands H) r) (.Psi .zero π Vp) := by
    have h1 := nsum_insert (lo := []) (P := .Psi .zero π Vp) hBPN
    rw [List.append_nil, ofSummands_summands _ hBF] at h1
    rw [h1, eq_oadd_last (wnf_ofSummands hBPN) (summands_ofSummands _ (nfl_principal hBPN)),
      ofSummands_summands _ hBF]
  have hBPA : oadd (oadd (ofSummands H) r) (.Psi .zero π Vp) = oadd (ofSummands H) (nsum r (.Psi .zero π Vp)) :=
    hBPe.symm.trans hNs
  have hW0 : W ≠ .zero := ne_zero_of_lt hAW
  -- 鍵：`A ≤ V` で `P < Ψ^0_π(V)` なら `y ≤ Ψ^0_π(V)`
  have key : ∀ V, WNF (.Psi .zero π V) → Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) V →
      Lt (.Psi .zero π Vp) (.Psi .zero π V) →
      Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (.Psi .zero π V) :=
    fun V hqV hAV hPV => le_psi_of_fr hy hqV hAV fun f hf =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hPF hqV (hfrA f hf) hPV
  by_cases hs : isSucc W = true
  · -- 後者の引数
    have hpWF := wnf_pred hWF
    have hAp : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) (pred W) :=
      le_of_lt_succT hAF hpWF (by rw [succT_pred hWF hs]; exact hAW)
    have hv : validR π (pred W) = true := by
      unfold validR
      cases hra : argR? π with
      | none => rfl
      | some q0 =>
        simp only
        exact ltB_iff.mpr (lt_of_lt_of_leY (wnf_of_argR hπF hra) hAF hpWF (arg_lt_of_psi hy hra) hAp)
    obtain ⟨hq', hle'⟩ := zside_succ_gen hw hs hv
    have hf₀p : f₀ ∈ fr π (pred W) := by
      rw [← fr_succT π (pred W), succT_pred hWF hs]
      exact hf₀
    have hPq' : Lt (.Psi .zero π Vp) (.Psi .zero π (pred W)) :=
      lt_of_le_of_ltY hPF hf₀F hq' hPf₀ (FWOrder.k2 hq' f₀ hf₀p)
    exact le_transY hy hq' hw0F (key _ hq' hAp hPq') hle'
  -- 極限の引数
  obtain ⟨V, hqV, hW0V, hVW, ⟨k, x, hVe, hkF, hxF, hRx, hkxR⟩, hcase⟩ := zcase_gen_lim hw hW0 hs
  have hVF := hqV.psi.aF
  have hVVp : Lt V Vp := lt_transY hVF hWF hVpF hVW hWVp
  have hPneq : Tm.Psi .zero π Vp ≠ .Psi .zero π V := fun e => by
    injection e with _ _ e
    rw [e] at hVVp
    exact Lt.irrefl _ hVVp
  rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
  · -- 素の近似
    have hPV : Lt (.Psi .zero π Vp) (.Psi .zero π V) := by
      rcases le_transY hPF hf₀F hqV hPf₀ (hfrV f₀ hf₀) with e | h
      · exact absurd e hPneq
      · exact h
    have hBV : Le (oadd (ofSummands H) r) V := le_transY hBF hW0F hVF hBW0 hW0V
    have hAV : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) V := by
      rw [← hNs]
      exact seed_gt_plain_gen hBF hq hBbig hfrB hqV hVVp hPV hBV
    exact le_transY hy hqV hw0F (key V hqV hAV hPV) hle
  -- 種の挿入
  have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
  have hpn := fr_node hpm
  have hpp : isPrincipal p = true := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
  have hp0 : p ≠ .zero := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> intro e <;> cases e
  have hps : ¬ isSucc p = true := by
    rw [isSucc_principal hpp]
    rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> simp
  have hpπ : Lt p π := (fr_spec hpm).2
  have hPp' : Le (.Psi .zero π Vp) p := le_transY hPF hf₀F hpF hPf₀ (hfp f₀ hf₀)
  have hpy : Lt p (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) := hfrW p hpm
  rcases ins_form_gen hw hpF hp0 hps hpπ with hall | ⟨HW, RW, LW, hsum, hpR, hLW, hform⟩
  · -- 全ての加数が `p` 以下：起こらない
    exfalso
    obtain ⟨b, bs, hsb⟩ : ∃ b bs, summands (oadd (ofSummands H) r) = b :: bs := by
      cases e : summands (oadd (ofSummands H) r) with
      | nil =>
        exfalso
        rcases hr0 with hr0 | hH0
        · have := le_oadd_right hHF hrF
          rw [eq_zero_of_summands_nil e] at this
          rcases this with e' | h'
          · exact hr0 e'
          · exact not_lt_zero _ h'
        · rw [hsB] at e
          exact hH0 (List.append_eq_nil_iff.mp e).1
      | cons a l => exact ⟨a, l, rfl⟩
    have hbm : b ∈ summands (oadd (ofSummands H) r) := by rw [hsb]; exact List.mem_cons_self
    have hbN := (nfl_summands hBF).1 b hbm
    have hWb : Lt W b := lt_prin_of_summands_le hWF hpF hpp hbN.1 hbN.2
      (lt_of_lt_of_leY hpF hπF hbN.1 hpπ (hBπ b hbm)) hall
    exact Lt.asymmY hBF hWF hBW (lt_of_lt_of_leY hWF hbN.1 hBF hWb (summand_le hBF hbm))
  have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
  have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
  have hHRN := nfl_append_left hN2
  have hLWN := nfl_append_right hN2
  have hHWN := nfl_append_left hHRN
  have hHWF := wnf_ofSummands hHWN
  have hRWN := hN.1 RW (List.mem_append_right _ List.mem_cons_self)
  have hhiF := wnf_ofSummands hHRN
  by_cases hlt : Lt (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) (ofSummands (HW ++ [RW]))
  · rcases hform with hidx | ⟨q0, hra, hHRq⟩ | ⟨k', x', Q', hQ', hz, hk'F, hx'F, hRx', hkxR'⟩
    · exfalso
      rw [idxOK_mi1 hπt hmi hpF hp0] at hidx
      cases hidx
    · -- `A < HW ⊕ RW ≤` 目標の引数の下限：`y` の有効性に反する
      exfalso
      have hq0F := wnf_of_argR hπF hra
      have hHR' : ofSummands (HW ++ [RW]) = oadd (ofSummands HW) RW :=
        eq_oadd_last hhiF (summands_ofSummands _ (nfl_principal hHRN))
      rw [hHR'] at hlt
      exact not_lt_of_leY hq0F hAF (Or.inr (arg_lt_of_psi hy hra))
        (lt_of_lt_of_leY hAF (wnf_oadd hHWF hRWN.1) hq0F hlt hHRq)
    · -- 挿入の近似：`A ≤ V_ins`
      have hkx := wnf_oadd hk'F hx'F
      have hWe2 : W = oadd (ofSummands (HW ++ [RW])) (ofSummands LW) :=
        eq_oadd_of_summands hWF (by rw [hsum]; simp)
      have hDhi : DescT (ofSummands (HW ++ [RW])) W := by
        rw [hWe2]
        exact desc_prefix hHRN (wnf_ofSummands hLWN) fun s hs u hu => by
          rw [summands_ofSummands _ (nfl_principal hLWN)] at hu
          exact nfl_split_ge hN2 s hs u hu
      have hBlt : Lt (oadd (ofSummands H) r) (ofSummands (HW ++ [RW])) :=
        lt_of_le_of_ltY hBF hAF hhiF hBA hlt
      have hDB' := desc_lin hhiF hBlt hDhi hWF hDB
      have hDB0' := hDB'.of_ne (fun e => by rw [e] at hBlt; exact Lt.irrefl _ hBlt)
      have hsHR : summands (ofSummands (HW ++ [RW])) = HW ++ [RW] := summands_ofSummands _ (nfl_principal hHRN)
      have hfhi : fund (ofSummands (HW ++ [RW])) .zero = oadd (ofSummands HW) (fund RW .zero) :=
        fund_of_summands_last HW hhiF hsHR
      have hR0F := fund_wnf hRWN.1 WNF.zero
      have hhi0F := fund_wnf hhiF WNF.zero
      have hle1 : Le (fund (ofSummands (HW ++ [RW])) .zero) (oadd (ofSummands HW) (oadd k' x')) := by
        rw [hfhi]
        exact oadd_le_oadd hHWF hR0F hkx (le_transY hR0F hx'F hkx hRx' (le_oadd_right hk'F hx'F))
      have hBle := DescT.le hBF hhi0F hDB0'
      rcases hQ' with hQp | ⟨hQp, hRx0, Hz, z, hsz, hpz⟩ <;> rw [hQp] at hz
      rotate_left
      · have hAle : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))
            (oadd (ofSummands HW) (nsum (oadd k' x') .zero)) := by
          rw [← hNs]
          exact seed0_ins_le hBF hPF rfl hpF hHWF hk'F hx'F hR0F (hfhi ▸ hBle) hRx0 hsz hPp' hpz
        have hqI : WNF (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          rw [← hz, ← hins]
          exact hw0F
        have hPI : Lt (.Psi .zero π Vp) (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          refine lt_of_le_of_ltY hPF hpF hqI hPp' ?_
          rw [← hz, ← hins]
          exact hpw
        rw [hins, hz]
        exact key _ hqI hAle hPI
      have hgeH : ∀ s, s ∈ HW → ∀ u, u ∈ summands (oadd k' x') → Le u s := fun s hs u hu => by
        have hsN := hHWN.1 s hs
        have hRs' : Le RW s := le_of_ne_gtY hRWN.1 hsN.1 (le_of_nfl_append hN s hs)
        exact summands_le_of_le hsN.1 hsN.2 hRWN.1 hkx (fun v hv => by
          rw [summands_principal hRWN.2, List.mem_singleton] at hv; rw [hv]; exact hRs') (Or.inr hkxR') u hu
      have hpH : ∀ s, s ∈ HW → Le p s := fun s hs => by
        have hsN := hHWN.1 s hs
        exact le_transY hpF hRWN.1 hsN.1 (Or.inr hpR) (le_of_ne_gtY hRWN.1 hsN.1 (le_of_nfl_append hN s hs))
      have hAle : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) (oadd (ofSummands HW) (nsum (oadd k' x') p)) := by
        have h1 := nsum_mono hBF (wnf_oadd hHWF hkx) hPF hpF
          (le_transY hBF hhi0F (wnf_oadd hHWF hkx) hBle hle1) hPp'
        rwa [nsum_oadd_pre hHWN hkx hpF hpp hgeH hpH, hNs] at h1
      have hqI : WNF (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        rw [← hz, ← hins]
        exact hw0F
      have hPI : Lt (.Psi .zero π Vp) (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        refine lt_of_le_of_ltY hPF hpF hqI hPp' ?_
        rw [← hz, ← hins]
        exact hpw
      rw [hins, hz]
      exact key _ hqI hAle hPI
  · -- `A ≥ HW ⊕ RW`：`W = B ⊕ L`、`P < L` から矛盾
    exfalso
    have hBbigp : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Lt p u := fun u hu =>
      lt_of_lt_of_leY hpF hπF (summands_WNF _ hBF u hu).1 hpπ (hBπ u hu)
    obtain ⟨hWe2, hPL⟩ := seed_gt_ins_split hWF hBF hPF hpF hBbigp hBPN hsum hpR hLW hPp'
      (by rw [hBPA]; exact hAW) (by rw [hBPA]; exact hlt)
    have hLF := wnf_ofSummands hLWN
    have hsL : summands (ofSummands LW) = LW := summands_ofSummands _ (nfl_principal hLWN)
    have hgeBL : ∀ s, s ∈ summands (oadd (ofSummands H) r) → ∀ u, u ∈ summands (ofSummands LW) → Le u s :=
      fun s hs u hu => by
        rw [hsL] at hu
        exact Or.inr (lt_of_le_of_ltY (hLWN.1 u hu).1 hpF (summands_WNF _ hBF s hs).1 (hLW u hu) (hBbigp s hs))
    have hsW : summands W = summands (oadd (ofSummands H) r) ++ LW := by
      have := summands_oadd_le (nfl_summands hBF) hLF hgeBL
      rw [ofSummands_summands _ hBF, hsL] at this
      rw [hWe2]
      exact this
    have hL0 : ofSummands LW ≠ .zero := ne_zero_of_lt hPL
    have hW0e : fund W .zero = oadd (oadd (ofSummands H) r) (fund (ofSummands LW) .zero) := by
      have := fund_oadd_pre (nfl_summands hBF) hLF hL0 hgeBL
      rw [ofSummands_summands _ hBF] at this
      rw [hWe2]
      exact this
    obtain ⟨μ, rest, hLWe⟩ : ∃ μ rest, LW = μ :: rest := by
      cases LW with
      | nil => exact absurd rfl hL0
      | cons a l => exact ⟨a, l, rfl⟩
    have hμm : μ ∈ LW := by rw [hLWe]; exact List.mem_cons_self
    have hμN := hLWN.1 μ hμm
    have hLWN' : NFL (μ :: rest) := hLWe ▸ hLWN
    have hμp : Le μ p := hLW μ hμm
    have hμπ : Lt μ π := lt_of_le_of_ltY hμN.1 hpF hπF hμp hpπ
    have hμy : Lt μ (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) :=
      lt_of_le_of_ltY hμN.1 hpF hy hμp hpy
    have hPμ : Le (.Psi .zero π Vp) μ := le_head_of_prin_lt hPF hPp hLF (by rw [hsL, hLWe]) hPL
    -- `P ≤ L[0]` と、素の近似の引数 `V` の `P` 以上の前線
    have hPL0 : Le (.Psi .zero π Vp) (fund (ofSummands LW) .zero) ∧
        ∃ f, f ∈ fr π V ∧ Le (.Psi .zero π Vp) f := by
      by_cases hrest : rest = []
      · subst hrest
        have hLμ : ofSummands LW = μ := by rw [hLWe]; rfl
        have hμP : Lt (.Psi .zero π Vp) μ := by
          rcases hPμ with e | h
          · exfalso
            rw [hLμ, ← e, hBPA] at hWe2
            rw [hWe2] at hAW
            exact Lt.irrefl _ hAW
          · exact h
        have hμ0 := hret μ hμN.1 hμN.2 hμP hμy
        refine ⟨by rw [hLμ]; exact Or.inr hμ0, ?_⟩
        have hpre : preT (info W).sums = summands (oadd (ofSummands H) r) := by
          rw [preT_info, hsW, hLWe]
          simp
        have hlast : lastT (info W).sums = μ := by
          rw [lastT_info, hsW, hLWe]
          simp
        rw [hpre, ofSummands_summands _ hBF] at hVe
        rw [hlast] at hRx hkxR
        have hkx := wnf_oadd hkF hxF
        have hμ0F := fund_wnf hμN.1 WNF.zero
        have hPkx : Le (.Psi .zero π Vp) (oadd k x) :=
          le_transY hPF hμ0F hkx (Or.inr hμ0) (le_transY hμ0F hxF hkx hRx (le_oadd_right hkF hxF))
        have hkxπ : Lt (oadd k x) π := lt_transY hkx hμN.1 hπF hkxR hμπ
        obtain ⟨f, hf, hPf⟩ := front_of_ge_gen hq hkx hkxπ hPkx
        exact ⟨f, by rw [hVe]; exact fr_oadd_of_right hBF hkx hf, hPf⟩
      · have hrN := nfl_tail hLWN'
        have hRF' := wnf_ofSummands hrN
        have hR0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hrest (nfl_principal hrN)
        have hLe : ofSummands LW = oadd μ (ofSummands rest) := by
          rw [hLWe]
          exact eq_oadd_of_summands (pre := [μ]) (rest := rest) (wnf_ofSummands hLWN') (by
            rw [summands_ofSummands _ (nfl_principal hLWN')]; rfl)
        have hgeμ : ∀ s, s ∈ [μ] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
          intro s hs u hu
          rw [List.mem_singleton] at hs
          rw [summands_ofSummands _ (nfl_principal hrN)] at hu
          rw [hs]
          exact le_head_mem hLWN' (List.mem_cons_of_mem _ hu)
        refine ⟨?_, ?_⟩
        · rw [hLe, show oadd μ (ofSummands rest) = oadd (ofSummands [μ]) (ofSummands rest) from rfl,
            fund_oadd_pre (nfl_of_wnf_principal hμN.1 hμN.2) hRF' hR0 hgeμ]
          exact le_transY hPF hμN.1 (wnf_oadd hμN.1 (fund_wnf hRF' WNF.zero)) hPμ
            (le_oadd_left hμN.1 (fund_wnf hRF' WNF.zero))
        · obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr π μ ∧ Le (.Psi .zero π Vp) f := by
            rcases hPμ with e | h
            · exact ⟨_, by rw [← e]; exact mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ, Or.inl rfl⟩
            · exact front_ge_of_between hπF hPF hPn hPπ (seed_hΩ hq) (seed_hK hq) μ hμN.1 hμN.2 h hμπ
          have hμpre : μ ∈ preT (info W).sums := by
            rw [preT_info, hsW, hLWe]
            obtain ⟨μ₂, rest₂, rfl⟩ : ∃ a l, rest = a :: l := by
              cases rest with
              | nil => exact absurd rfl hrest
              | cons a l => exact ⟨a, l, rfl⟩
            rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp)]
            simp
          have hsumW := summands_pre_last hW0
          have hNW : NFL (preT (info W).sums ++ [lastT (info W).sums]) := hsumW ▸ nfl_summands hWF
          have hpreN := nfl_append_left hNW
          have hRWN' := hNW.1 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          have hfpre : f ∈ fr π (ofSummands (preT (info W).sums)) :=
            (mem_fr_iff (wnf_ofSummands hpreN)).mpr
              ⟨μ, by rw [summands_ofSummands _ (nfl_principal hpreN)]; exact hμpre, hf⟩
          have hkx := wnf_oadd hkF hxF
          have hfV : f ∈ fr π V := by
            rw [hVe]
            refine fr_oadd_of_left (wnf_ofSummands hpreN) hkx (fun s hd r'' hs hsd => ?_) hfpre
            rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
            have hsF := (hpreN.1 s hs).1
            have hdm : hd ∈ summands (oadd k x) := by rw [hsd]; exact List.mem_cons_self
            have hdle : Le hd (oadd k x) := summand_le hkx hdm
            have hRs : Le (lastT (info W).sums) s :=
              le_of_ne_gtY hRWN'.1 hsF (le_of_nfl_append (rest := []) hNW s hs)
            exact le_leB (Or.inr (lt_of_le_of_ltY (summands_WNF _ hkx hd hdm).1 hkx hsF hdle
              (lt_of_lt_of_leY hkx hRWN'.1 hsF hkxR hRs)))
          exact ⟨f, hfV, hPf⟩
    obtain ⟨hPL0', f, hfV, hPf⟩ := hPL0
    have hPq : Lt (.Psi .zero π Vp) (.Psi .zero π V) :=
      lt_of_le_of_ltY hPF (hVF.of_mem_subs (fr_spec hfV).1) hqV hPf (FWOrder.k2 hqV f hfV)
    have hAW0 : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) (fund W .zero) := by
      rw [hW0e, ← hBPA]
      exact oadd_le_oadd hBF hPF (fund_wnf hLF WNF.zero) hPL0'
    have hAV : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) V := le_transY hAF hW0F hVF hAW0 hW0V
    have hyq := key V hqV hAV hPq
    exact not_lt_of_leY hy hqV hyq (lt_transY hqV hpF hy hqp hpy)

/-- 種つきの近似から種のない近似への区間の下界（`lbi_seed_hgt` の上の項に種がない形。`r'` の前線は `y` 以下） -/
theorem lbi_seed_top {π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi .zero π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr0 : r ≠ .zero ∨ H ≠ []) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi .zero π Vp) R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi .zero π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Le f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hgt : ∀ u, u ∈ summands r → Lt (.Psi .zero π Vp) u)
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ r' → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) r')))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) →
      Lt (.Psi .zero π Vp) (fund u .zero))
    (hmi : mi π = .one) :
    LBI (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))))
      (.Psi .zero π (oadd (ofSummands H) r')) := by
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy' hy'.psi.piF h2 (lt_psi_targetY hy')
  obtain ⟨W, rfl⟩ := min_band hy hmi hw hwp h1 hwπ hmin
  exact zle_seed_top hq hNR hrF hr'F hr0 hrR hr'R hPR hVp hfrH hfrr hfrr' hgt hD hy hy' hret hmi hw h1 h2 hmin

/-- 塔を抽象化した内側の梯子：`γ_0 = 0`、`γ_{k+1} = t[k]`（`π` への崩壊）、底の吸収、`R` の前線は `γ_1` 未満、
    塔の元の `Ξ`・Mahlo 型の部分項は `t` の部分項なら、`π` の列の梯子から `R` の列の梯子（`inner_plain` の一般形） -/
theorem inner_tower {π X R : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hRs : R ∈ subs (.Psi .zero π X)) (hRF : WNF R) (hsp : PSpine π R)
    (γ : Nat → Tm) (hγ0 : γ 0 = .zero)
    (hnat : ∀ m, (info (.Psi .zero π X)).seq.nat m = γ (m + 1))
    (hγF : ∀ k, WNF (γ k)) (hγπ : ∀ k, Lt (γ k) π)
    (hT : ∀ k, ∃ A, γ (k + 1) = .Psi .zero π A)
    (habs : ∀ k, (info π).seq.big (γ (k + 1)) = γ (k + 1))
    (hfrR : ∀ f, f ∈ fr π R → Lt f (γ 1))
    (htw : ∀ n u, u ∈ subs (γ n) → IsXM u → u ∈ subs (.Psi .zero π X)) :
    ∀ k, LBI ((info π).seq.big (γ k)) ((info π).seq.big (γ (k + 1))) →
      LBI ((info R).seq.big (γ k)) ((info R).seq.big (γ (k + 1))) := by
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hI := seqI_all _ ht
  unfold SeqI at hI
  rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
  have hgap := hI.2
  have hgood := hI.1.good
  have hγ1 : γ 1 ≠ .zero := by
    obtain ⟨A, e⟩ := hT 0
    rw [e]
    intro e'
    cases e'
  have hmono : ∀ k, Lt (γ (k + 1)) (γ (k + 1 + 1)) := by
    intro k
    have h := (hgood k).2.2
    rw [hnat k, hnat (k + 1)] at h
    exact h
  have hle1 : ∀ k, Le (γ 1) (γ (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono k))
  have hlt_t : ∀ k, Lt (γ (k + 1)) (.Psi .zero π X) := by
    intro k
    rw [← hnat k]
    exact (hgood k).2.1
  have hcl : ∀ k, Cl π (γ (k + 1)) := fun k => by
    obtain ⟨A, e⟩ := hT k
    have h := hγF (k + 1)
    rw [e] at h ⊢
    exact Cl.of_psi h
  have hsh : ∀ k, ∃ s p a, γ (k + 1) = .Psi s p a := fun k => by
    obtain ⟨A, e⟩ := hT k
    exact ⟨_, _, _, e⟩
  have hpr0 : ∀ k, isPrincipal (γ (k + 1)) = true := fun k => by
    obtain ⟨A, e⟩ := hT k
    rw [e]
    rfl
  have hpr : ∀ k, isPrincipal ((info π).seq.big (γ (k + 1))) = true := fun k => by
    rw [habs k]
    exact hpr0 k
  intro k hL
  cases k with
  | zero =>
    obtain ⟨B, hbe, -, -⟩ := base_psi_form hπF hπt
    have hb0 : isPrincipal ((info π).seq.big .zero) = true := by
      rw [info_tgt_reg hπt]
      show isPrincipal (oadd (base π) .zero) = true
      rw [oadd_zero, hbe]
      rfl
    rw [hγ0] at hL ⊢
    refine spine_lbi (fun _ => True) (fun _ _ _ _ => trivial) hπF hπt WNF.zero (hγF 1) (zero_lt hγ1) (hγπ 1)
      (habs 0) (hcl 0) (hsh 0) hb0 (hpr 0) hL ?_ R hsp trivial hRF hfrR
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
    have hξF := hγF (k + 1)
    have hηF := hγF (k + 1 + 1)
    have hξη := hmono k
    have hηπ := hγπ (k + 1 + 1)
    have hG0 : ∀ v, v ∈ subs (.Psi .zero π X) → Le (γ (k + 1)) v → Le v (γ (k + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := ht.of_mem_subs hv
      have hvt : Lt v (.Psi .zero π X) := lt_of_le_of_ltY hvF hηF ht h2 (hlt_t (k + 1))
      have h := hgap 0 v hv hvt.ne hvt
      rw [hnat 0] at h
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) hξF hvF (hle1 k) h1) h
    have SG := spine_gap (fun v => v ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv)
      (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF hξη hηπ (habs k) (habs (k + 1)) (hpr0 k)
      (hpr0 (k + 1)) hG0
    refine spine_lbi (fun v => v ∈ subs (.Psi .zero π X)) (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF
      hξη hηπ (habs (k + 1)) (hcl (k + 1)) (hsh (k + 1)) (hpr k) (hpr (k + 1)) hL ?_ R hsp hRs hRF
      fun f hf => lt_of_lt_of_leY (hRF.of_mem_subs (fr_spec hf).1) (hγF 1) hηF (hfrR f hf) (hle1 (k + 1))
    intro τ Y hsp' hS' hRF' _
    have hG := (SG _ hsp' hS' hRF').1
    have hdom' := hsp'.domBig hπt
    obtain ⟨-, -, -, hyF, -, -⟩ := psi_level_lo hπt hRF' hdom' hξF (hγπ (k + 1))
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF' hdom' hηF hηπ
    refine regLB_of_tgt hyF hy'F
      (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (γ (k + 1)))
      (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · exact hG ρ (subs_trans hS' hρ) (Or.inr h1) h2
    · exact hG ρ (htw (k + 1) ρ hρ hreg) (Or.inr h1) h2

/-- 内側の型の種つきの非正則な対角化（後者の引数、`mi π = 1`、`R` は素の背骨、調整なし）の列の区間の下界 -/
theorem lbi_seed_in_nonreg {π X R : Tm} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (hsp : PSpine π R) (hPR : Lt (.Psi .zero π (pred X)) R)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [R]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRN := hN0.1 R (List.mem_append_right _ List.mem_cons_self)
  have hRF : WNF R := hRN.1
  have hRs : R ∈ subs (.Psi .zero π X) :=
    subs_psi_a (mem_subs_of_mem_summands (mem_summands_of_pred hXF hRm))
  have hdR' : (info R).seq.dom = .big π := hdR
  have hlt : ltB π π = false := by
    cases e : ltB π π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.irrefl _)
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hRG : BigGap R π (info R).seq := by
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hdR'] at h
    exact h.2.1 hRN.2
  have hπ0 : Lt .zero π := zero_lt hπt.ne_zero
  have hPπ : Lt (.Psi .zero π (pred X)) π := lt_psi_targetY hP
  have H : DiagHyp .zero π (pred X) .zero (.Psi .zero π (pred X)) pre rest R (info R).seq :=
    { ht := hP, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := hP, hQR := hPR, hQσ := hPπ,
      hI := IdxHyp.zero hP, hξ := zero_le _ }
  -- 列は塔
  have hnat : ∀ m, (info (.Psi .zero π X)).seq.nat m =
      gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (m + 1) := by
    intro m
    rw [he]
    exact app_nat_in (genPsi0 π) H hdR' hlt m
  have hγF : ∀ k, WNF (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) k) :=
    fun k => (H.tower k).1
  have hγπ : ∀ k, Lt (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) k) π :=
    fun k => (H.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) k) :=
    fun k => (H.tower k).2.2.hx
  have hT : ∀ k, gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1) =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) k)) := by
    intro k
    rw [gamT_succ]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF k)]
  have hT1 : gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1 =
      .Psi .zero π (oadd (ofSummands pre) (nsum ((info R).seq.big .zero) (.Psi .zero π (pred X)))) := hT 0
  -- 列の良さと隙間
  have hI := seqI_dom_nat ht hd
  have hgood := hI.1.good
  have hγt : ∀ k, Lt (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)) (.Psi .zero π X) :=
    fun k => by
      have h := (hgood k).2.1
      rw [hnat k] at h
      exact h
  -- `R` の列
  have hπR : Lt π R := by
    rcases hRU.hσle with e | h
    · exact absurd e.symm hRπ
    · exact h
  have hRlo : ∀ ζ, WNF ζ → Lt ζ π → Lt π ((info R).seq.big ζ) := fun ζ hζF hζπ =>
    hRG ζ hζF hζπ π hRU.hσs (fun e => hRπ e.symm) hπR
  have hRp : ∀ ζ, isPrincipal ((info R).seq.big ζ) = true := fun ζ => big_prin_of_ne hRN.2 hdR' hRπ ζ
  have hR0F := (hRU.good.1 .zero WNF.zero hπ0).1
  have hPR0 : Lt (.Psi .zero π (pred X)) ((info R).seq.big .zero) :=
    lt_transY hP hπF hR0F hPπ (hRlo _ WNF.zero hπ0)
  -- `P < γ_1`
  have hPγ1 : Lt (.Psi .zero π (pred X)) (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1) := by
    have h := hγF 1
    rw [hT1] at h ⊢
    exact FWOrder.k2 h _ (fr_oadd_of_right hpreF (wnf_nsum hR0F hP)
      (fr_nsum_of_right hR0F hP (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ)))
  have hmonoγ : ∀ k, Lt (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1))
      (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1 + 1)) := by
    intro k
    have h := (hgood k).2.2
    rw [hnat k, hnat (k + 1)] at h
    exact h
  have hle1 : ∀ k, Le (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1)
      (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmonoγ k))
  have hPγ : ∀ k, Lt (.Psi .zero π (pred X)) (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)) :=
    fun k => lt_of_lt_of_leY hP (hγF 1) (hγF (k + 1)) hPγ1 (hle1 k)
  -- 底は塔の元に吸収される
  obtain ⟨B, hbe, hbF, hfl⟩ := base_psi_form hπF hπt
  have hbp : isPrincipal (base π) = true := by rw [hbe]; rfl
  have hbF' : WNF (base π) := by rw [hbe]; exact hbF
  have hbP : Le (base π) (.Psi .zero π (pred X)) := by rw [hbe]; exact hfl _ hP
  have hbig : ∀ ξ, (info π).seq.big ξ = oadd (base π) ξ := fun ξ => by rw [info_tgt_reg hπt]; rfl
  have habs : ∀ k, (info π).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)) =
      gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1) := by
    intro k
    rw [hbig]
    have hpk : isPrincipal (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)) = true := by
      rw [hT k]; rfl
    exact oadd_absorb hbp hbF' (hγF (k + 1)) hpk (lt_of_le_of_ltY hbF' hP (hγF (k + 1)) hbP (hPγ k))
  -- 前線
  have hCY := inC_arg_psi hP
  have hRC : inC R (pred X) (.Psi .zero π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hfrRP : ∀ f, f ∈ fr π R → Lt f (.Psi .zero π (pred X)) := fr_lt_of_inC_psi hP hRF hRC
  have hfrR1 : ∀ f, f ∈ fr π R → Lt f (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1) :=
    fun f hf => lt_transY (hRF.of_mem_subs (fr_spec hf).1) hP (hγF 1) (hfrRP f hf) hPγ1
  have hHC : inC (ofSummands pre) (pred X) (.Psi .zero π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psi hP hpreF hHC
  have hfrπ : ∀ f, f ∈ fr π π → Lt f (.Psi .zero π (pred X)) := fun f hf => FWOrder.k2t hP f hf
  have hY0 : Lt .zero (pred X) :=
    lt_of_lt_of_leY WNF.zero hRF hYF (lt_transY WNF.zero hπF hRF hπ0 hπR) (summand_le hYF hRm)
  have hR1 : R ≠ .one := fun e => by
    rw [e] at hπR
    exact hπt.ne_zero (lt_oneY hπF hπR)
  have hC0 : inC ((info R).seq.big .zero) (pred X) (.Psi .zero π (pred X)) = true :=
    hRU.ub _ _ _ hYF hP WNF.zero hπ0 hY0 (bigOK_of_summand hπF hYF hRm hRU.hσs hR1) hRC (inC_zero _ _)
  have hfr0 : ∀ f, f ∈ fr π ((info R).seq.big .zero) → Lt f (.Psi .zero π (pred X)) :=
    fr_lt_of_inC_psi hP hR0F hC0
  have hfrbot : ∀ k f, f ∈ fr π ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1))) →
      Le f (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)) := by
    intro k f hf
    have hbη : Lt ((info π).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1))) π := by
      rw [habs k]
      exact hγπ (k + 1)
    have hηsh : ∃ s p a, (info π).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)) =
        .Psi s p a := ⟨.zero, π, _, by rw [habs k, hT k]⟩
    have hηp : isPrincipal ((info π).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1))) =
        true := by
      rw [habs k, hT k]
      rfl
    rcases spine_fr_bot hπF hπt (hγF (k + 1)) (hγπ (k + 1)) hbη hηsh hηp R hsp hRF f hf with h | h | h
    · exact Or.inr (lt_transY (hRF.of_mem_subs (fr_spec h).1) hP (hγF (k + 1)) (hfrRP f h) (hPγ k))
    · exact Or.inr (lt_transY (hπF.of_mem_subs (fr_spec h).1) hP (hγF (k + 1)) (hfrπ f h) (hPγ k))
    · rw [h, habs k]
      exact Or.inl rfl
  -- 塔の元の `Ξ`・Mahlo 型の部分項は `t` の部分項
  have hPsub : ∀ u, u ∈ subs (.Psi .zero π (pred X)) → IsXM u → u ∈ subs (.Psi .zero π X) := by
    intro u hu hX
    rcases mem_subs_psi_iff.mp hu with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact subs_psi_p h
    · exact subs_psi_a (xm_subs_pred h hX)
  have htw : ∀ n u, u ∈ subs (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) n) → IsXM u →
      u ∈ subs (.Psi .zero π X) := by
    intro n
    induction n with
    | zero =>
      intro u hu hX
      have e : gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 0 = .zero := rfl
      rw [e] at hu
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
          have hxX : x ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_left _ hx
          exact subs_psi_a (xm_subs_pred (subs_trans (mem_subs_of_mem_summands hxX) hux) hX)
        · cases n with
          | zero =>
            rcases xm_subs_nsum h hX with h | h
            · rcases spine_xm_subs hπt R hsp _ u WNF.zero h hX with h | h
              · exact subs_trans hRs h
              · rw [subs_zero_eq h] at hX
                exact absurd hX not_xm_zero
            · exact hPsub u h hX
          | succ n =>
            rcases spine_xm_subs hπt R hsp _ u (hγF _) h hX with h | h
            · exact subs_trans hRs h
            · exact ih u h hX
  -- 内側の梯子
  have hInner := inner_tower ht hd hRs hRF hsp (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)))
    rfl hnat hγF hγπ (fun k => ⟨_, hT k⟩) habs hfrR1 htw
  -- 帰納法
  have main : ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
    intro n
    induction n with
    | zero =>
      -- 0 段目：種のある項から種のない項へ（`lbi_seed_top`）
      have hL0 : LBI ((info R).seq.big .zero)
          ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1)) := by
        have h := hInner 0 (by
          show LBI ((info π).seq.big .zero)
            ((info π).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (0 + 1)))
          rw [habs 0, hbig, oadd_zero]
          exact lbi_base hπF hπt (hγF (0 + 1)) (hγπ (0 + 1)))
        exact h
      have hr' := hRU.good.1 _ (hγF 1) (hγπ 1)
      have hT2 : gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 2 =
          .Psi .zero π (oadd (ofSummands pre)
            ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1))) := hT 1
      have hy : WNF (.Psi .zero π (oadd (ofSummands pre)
          (nsum ((info R).seq.big .zero) (.Psi .zero π (pred X))))) := by
        rw [← hT1]
        exact hγF 1
      have hy' : WNF (.Psi .zero π (oadd (ofSummands pre)
          ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1)))) := by
        rw [← hT2]
        exact hγF 2
      have hyt : Lt (.Psi .zero π (oadd (ofSummands pre) (nsum ((info R).seq.big .zero) (.Psi .zero π (pred X)))))
          (.Psi .zero π X) := by
        rw [← hT1]
        exact hγt 0
      have e0 : (info (.Psi .zero π X)).seq.nat 0 =
          .Psi .zero π (oadd (ofSummands pre) (nsum ((info R).seq.big .zero) (.Psi .zero π (pred X)))) := by
        rw [hnat 0]
        exact hT 0
      have e1 : (info (.Psi .zero π X)).seq.nat 1 =
          .Psi .zero π (oadd (ofSummands pre)
            ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) 1))) := by
        rw [hnat 1]
        exact hT 1
      show LBI ((info (.Psi .zero π X)).seq.nat 0) ((info (.Psi .zero π X)).seq.nat 1)
      rw [e0, e1]
      refine lbi_seed_top hP hN hR0F hr'.1 (Or.inl (ne_zero_of_lt hPR0)) (hRU.good.1 .zero WNF.zero hπ0).2 hr'.2 hPR
        (top_le hYF hsumY) hfrH hfr0 ?_ ?_ ?_ hy hy' ?_ hmi
      · intro f hf
        rw [← hT1]
        exact hfrbot 0 f hf
      · intro u hu
        rw [summands_principal (hRp _), List.mem_singleton] at hu
        rw [hu]
        exact hPR0
      · intro W₁ hW₁F h1 h2
        exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F hr'.1 hL0 h2)
      · intro u hu hup h1 h2
        exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hy ht h2 hyt)
    | succ k ih =>
      -- `k + 1` 段目：`lbi_seq_coll`（内側の梯子の底は前の段）
      have hyk : (info (.Psi .zero π X)).seq.nat (k + 1) =
          .Psi .zero π (oadd (ofSummands pre)
            ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)))) := by
        rw [hnat (k + 1)]
        exact hT (k + 1)
      have hyk' : (info (.Psi .zero π X)).seq.nat (k + 1 + 1) =
          .Psi .zero π (oadd (ofSummands pre)
            ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1 + 1)))) := by
        rw [hnat (k + 1 + 1)]
        exact hT (k + 1 + 1)
      have hγe : gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1 + 1) =
          .Psi .zero π (oadd (ofSummands pre)
            ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)))) := hT (k + 1)
      have hxk := hRU.good.1 _ (hγF (k + 1)) (hγπ (k + 1))
      have hxk' := hRU.good.1 _ (hγF (k + 1 + 1)) (hγπ (k + 1 + 1))
      have hxx : Lt ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)))
          ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1 + 1))) :=
        hRU.good.2 _ _ (hγF _) (hγF _) (hmonoγ k) (hγπ _)
      have hLin : LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1)))
          ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1 + 1))) := by
        refine hInner (k + 1) ?_
        rw [habs k, habs (k + 1)]
        have h := ih
        rw [hnat k, hnat (k + 1)] at h
        exact h
      have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands
          ((info R).seq.big (gamT .zero π pre (info R).seq .zero (.Psi .zero π (pred X)) (k + 1 + 1))) → Le u s := by
        intro s hs u hu
        rw [summands_principal (hRp _), List.mem_singleton] at hu
        rw [hu]
        exact le_transY hxk'.1 hRF (hpreN.1 s hs).1 (Or.inr hxk'.2)
          (le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs))
      refine lbi_seq_coll ht hd (k + 1) hyk hyk' (oadd_lt_oadd hpreF hxk.1 hxk'.1 hxx) ?_
        (lbi_oadd_pre hpreN hxk.1 hxk'.1 (Or.inr hxx) hge hLin)
      intro f hf
      rw [← hγe]
      rcases mem_fr_oadd hpreF hxk'.1 hf with h | h
      · exact Or.inr (lt_transY (hpreF.of_mem_subs (fr_spec h).1) hP (hγF _) (hfrH f h) (hPγ (k + 1)))
      · exact hfrbot (k + 1) f h
  exact main

/-- `SuccAppRest9` のうち、内側の型の種つきの非正則な対角化（`R` は素の背骨、調整なし）の場合も除いたもの -/
def SuccAppRest10 : Prop :=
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
    LadL s

theorem succAppRest9_of (h : SuccAppRest10) : SuccAppRest9 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7
  by_cases hc : mi π = .one ∧ ∃ (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big π ∧
      R ≠ π ∧ PSpine π R ∧ Lt (.Psi .zero π (pred X)) R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · obtain ⟨hmi, rest, hsumY, hdR, hRπ, hpsp, hPR, hse⟩ := hc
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
    exact lbi_seed_in_nonreg ht hd' hs C.hw0 hmi hsumY hdR hRπ hpsp hPR (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hc

/-- 全体の帰着（内側の型の種つきの非正則な対角化を証明した後の葉） -/
theorem ladderLB_of_leaves27 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest10) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves26 hI hD hS (succAppRest9_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
