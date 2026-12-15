import Compact.FS.LadSeedIn

/-! Mahlo 型の種（`mi π ≠ 1`、後者の `mi π = ξ + 1`、種 `P = Ψ^ξ_π(X - 1)`）つきの列の道具。

`mi π = 1` の種つきの道具（`zle_seed_hgt`・`zle_seed_hlo`・`seed_lt_noskip_gen`・`seed_gt_plain_gen`・`front_of_ge_gen`）を、
種を `P = Ψ^ξ_π(V_p)` に一般化したもの（名前の末尾に `M`）。変更点：
* 「保護」（区間の極小な崩壊の引数に `P` 以上の前線がある）の比較を `psi0_lt_psi_of_arg`（添字の異なる比較）に。
* 挿入の Mahlo 添字の生成の分岐（`idxOK`）は、種 `p ≥ P > mi π` なので起きない（`idxOK_ge`）。仮定 `mi π = 1` を
  `mi π < P` に置き換える。
* 種の厳密な戻り（`hret`）と区間の極小な元の帯（`min_band`）はここでは使わない（`hret` は仮定のまま）。 -/

namespace RTKA.Fund

open Tm W

/-- `mi π ≤ p` なら挿入の Mahlo 添字の生成の分岐（`idxOK`）は起きない -/
theorem idxOK_ge {π p : Tm} (hπt : IsTgt π) (hpF : WNF p) (hmF : WNF (mi π)) (h : Le (mi π) p) :
    idxOK π p = false := by
  unfold idxOK
  rw [mOfT_of_tgt hπt]
  cases e : ltB p (mi π) with
  | false => rfl
  | true => exact absurd (ltB_iff.mp e) (not_lt_of_leY hmF hpF h)

theorem seed_gt_plain_genM {ξ π B Vp V : Tm} (hBF : WNF B) (hq : WNF (.Psi ξ π Vp))
    (hBP : ∀ u, u ∈ summands B → Lt (.Psi ξ π Vp) u)
    (hfrB : ∀ f, f ∈ fr π B → Lt f (.Psi ξ π Vp))
    (hqV : WNF (.Psi .zero π V)) (hVVp : Lt V Vp)
    (hPV : Lt (.Psi ξ π Vp) (.Psi .zero π V)) (hBV : Le B V) :
    Le (nsum B (.Psi ξ π Vp)) V := by
  have hVF := hqV.psi.aF
  have hPF := hq
  have hBN := nfl_summands hBF
  have hN : NFL (summands B ++ [.Psi ξ π Vp]) :=
    nfl_append hBN (nfl_of_wnf_principal hq rfl) fun a b ha hb => by
      have hb' : b = .Psi ξ π Vp := by simpa using hb.symm
      have ha' : a ∈ summands B := List.mem_of_getLast? ha
      rw [hb']
      exact ne_gt_of_le (Or.inr (hBP a ha'))
  have hns : nsum B (.Psi ξ π Vp) = oadd (ofSummands (summands B)) (.Psi ξ π Vp) := by
    have h1 := nsum_insert (hi := summands B) (lo := []) (P := .Psi ξ π Vp) hN
    rw [List.append_nil, ofSummands_summands B hBF] at h1
    rw [h1]
    exact eq_oadd_last (wnf_ofSummands hN) (summands_ofSummands _ (nfl_principal hN))
  refine le_of_not_ltY hVF (wnf_nsum hBF hPF) fun hlt => ?_
  rw [hns] at hlt
  obtain ⟨δ, hδF, -, hδP, hVe, -⟩ := between_pre hN WNF.zero (zero_lt (fun e => by cases e)) hVF
    (by rw [oadd_zero, ofSummands_summands B hBF]; exact hBV) hlt
  have hfrV : ∀ f, f ∈ fr π V → Lt f (.Psi ξ π Vp) := by
    intro f hf
    rw [hVe] at hf
    rcases mem_fr_oadd (wnf_ofSummands hBN) hδF hf with hf | hf
    · rw [ofSummands_summands B hBF] at hf
      exact hfrB f hf
    · exact lt_of_le_of_ltY (hδF.of_mem_subs (fr_spec hf).1) hδF hPF (fr_leY hq.psi.piF hδF hf) hδP
  exact Lt.asymmY hq hqV hPV (psi0_lt_psi_of_arg hqV hq hVVp hfrV)

/-- `P ≤ x < π`（`P = Ψ^0_π(Vp)`）なら `x` に `P` 以上の前線がある -/
theorem front_of_ge_genM {ξ π Vp x : Tm} (hq : WNF (.Psi ξ π Vp)) (hx : WNF x) (hxπ : Lt x π)
    (hPx : Le (.Psi ξ π Vp) x) : ∃ f, f ∈ fr π x ∧ Le (.Psi ξ π Vp) f := by
  have hπ := hq.psi.piF
  have hPp : isPrincipal (Tm.Psi ξ π Vp) = true := rfl
  have hPn : (∃ m a, Tm.Psi ξ π Vp = .Xi m a) ∨ ∃ s q a, Tm.Psi ξ π Vp = .Psi s q a :=
    Or.inr ⟨_, _, _, rfl⟩
  have hPπ : Lt (.Psi ξ π Vp) π := lt_psi_targetY hq
  have hN := nfl_summands hx
  have hx0 : x ≠ .zero := fun e => by
    rw [e] at hPx
    rcases hPx with e' | h
    · cases e'
    · exact not_lt_zero _ h
  obtain ⟨h, l, hs⟩ : ∃ h l, summands x = h :: l := by
    cases e : summands x with
    | nil => exact absurd (eq_zero_of_summands_nil e) hx0
    | cons a l => exact ⟨a, l, rfl⟩
  have hhm : h ∈ summands x := by rw [hs]; exact List.mem_cons_self
  have hhN := hN.1 h hhm
  rw [hs] at hN
  have hPh : Le (.Psi ξ π Vp) h := by
    refine le_of_not_ltY hhN.1 hq fun hlt => ?_
    have h1 := lt_prin_of_summands_le hx hhN.1 hhN.2 hq hPp hlt fun u hu => le_head_mem hN (hs ▸ hu)
    exact not_lt_of_leY hq hx hPx h1
  have hhπ : Lt h π := lt_of_le_of_ltY hhN.1 hx hπ (summand_le hx hhm) hxπ
  rcases hPh with e | hlt
  · refine ⟨h, (mem_fr_iff hx).mpr ⟨h, hhm, ?_⟩, Or.inl e⟩
    rw [← e]
    exact mem_fr_self hPn hPπ
  · obtain ⟨f, hf, hPf⟩ := front_ge_of_between hπ hq hPn hPπ (seed_hΩ hq) (seed_hK hq) h hhN.1 hhN.2 hlt hhπ
    exact ⟨f, (mem_fr_iff hx).mpr ⟨h, hhm, hf⟩, hPf⟩

/-- 種より大きい加数だけの種つきの近似の区間の極小な崩壊の z 側 -/
theorem zle_seedM_hgt {ξ π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi ξ π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr0 : r ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi ξ π Vp) R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi ξ π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi ξ π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Lt f (.Psi ξ π Vp))
    (hgt : ∀ u, u ∈ summands r → Lt (.Psi ξ π Vp) u)
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' (.Psi ξ π Vp)) → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ξ π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) →
      Lt (.Psi ξ π Vp) (fund u .zero))
    (hmiP : Lt (mi π) (.Psi ξ π Vp))
    {W : Tm} (hw : WNF (.Psi .zero π W))
    (h1 : Lt (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (.Psi .zero π W))
    (h2 : Le (.Psi .zero π W) (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))))
    (hmin : MinOver (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (.Psi .zero π W)) :
    Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (fund (.Psi .zero π W) .zero) := by
  -- 記号
  have hπF := hq.psi.piF
  have hπt := hq.psi.tgt
  have hVpF := hq.psi.aF
  have hWF := hw.psi.aF
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi ξ π Vp) = true := rfl
  have hPπ : Lt (.Psi ξ π Vp) π := lt_psi_targetY hq
  have hP0 : Tm.Psi ξ π Vp ≠ .zero := fun e => by cases e
  have hPn : (∃ m a, Tm.Psi ξ π Vp = .Xi m a) ∨ ∃ s q a, Tm.Psi ξ π Vp = .Psi s q a :=
    Or.inr ⟨_, _, _, rfl⟩
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hRN := hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hrPF := wnf_nsum hrF hPF
  have hr'PF := wnf_nsum hr'F hPF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hrPR : Lt (nsum r (.Psi ξ π Vp)) R := nsum_lt_prin hrF hPF hRN.2 hrR hPR
  have hr'PR : Lt (nsum r' (.Psi ξ π Vp)) R := nsum_lt_prin hr'F hPF hRN.2 hr'R hPR
  have hw0F := fund_wnf hw WNF.zero
  -- 区間の崩壊の前線は `y` 未満
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) :=
    fun f hf => hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
      (FWOrder.k2 hw f hf)
  -- `A`・`A'` の前線は `P` 以下
  have hfrP : fr π (Tm.Psi ξ π Vp) = [Tm.Psi ξ π Vp] := by simp [fr, lt_psi_targetY hq]
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) → Le f (.Psi ξ π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hrPF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hrF hPF hf with hf | hf
      · exact Or.inr (hfrr f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp))) → Le f (.Psi ξ π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hr'PF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hr'F hPF hf with hf | hf
      · exact Or.inr (hfrr' f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  -- `P < y < w`
  have hPfrA : Tm.Psi ξ π Vp ∈ fr π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  -- `A < W ≤ A'`
  have hAW : Lt (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWA' : Le W (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp))) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hPF hw (hfrA' f hf) hPw
  have hA'HR : Lt (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp))) (oadd (ofSummands H) R) :=
    oadd_lt_oadd hHF hr'PF hRN.1 hr'PR
  have hWHR : Lt W (oadd (ofSummands H) R) := lt_of_le_of_ltY hWF hA'F (wnf_oadd hHF hRN.1) hWA' hA'HR
  have hWVp : Lt W Vp := lt_of_lt_of_leY hWF (wnf_oadd hHF hRN.1) hVpF hWHR hVp
  -- 保護
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr π W ∧ Le (.Psi ξ π Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP' : ∀ f, f ∈ fr π W → Lt f (.Psi ξ π Vp) := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    exact Lt.asymmY hPF hw hPw (psi0_lt_psi_of_arg hw hq hWVp hfrP')
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  -- `W = H ⊕ W₁`、`r ∈ D(W₁)`
  obtain ⟨W₁, hW₁F, hrW₁', hW₁R, hWe, hge⟩ := between_pre hNR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW₁ : Lt (nsum r (.Psi ξ π Vp)) W₁ := by
    rcases hrW₁' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hrW₁ : Lt r W₁ := lt_transY hrF hrPF hW₁F (lt_nsum_left hrF hPF hP0) hrPW₁
  have hW₁le : Le W₁ (nsum r' (.Psi ξ π Vp)) := by
    rw [hWe] at hWA'
    exact le_of_oadd_le hHF hW₁F hr'PF hWA'
  have hDr := hD W₁ hW₁F hrW₁ hW₁le
  -- `B = H ⊕ r`
  have hRs : ∀ s, s ∈ H → Le R s := fun s hs =>
    le_of_ne_gtY hRN.1 (hHN.1 s hs).1 (le_of_nfl_append (rest := []) hNR s hs)
  have hgeR : ∀ s, s ∈ H → ∀ u, u ∈ summands r → Le u s := fun s hs u hu =>
    summands_le_of_le (hHN.1 s hs).1 (hHN.1 s hs).2 hRN.1 hrF (fun v hv => by
      rw [summands_principal hRN.2, List.mem_singleton] at hv; rw [hv]; exact hRs s hs) (Or.inr hrR) u hu
  have hPH : ∀ s, s ∈ H → Le (.Psi ξ π Vp) s := fun s hs =>
    le_transY hPF hRN.1 (hHN.1 s hs).1 (Or.inr hPR) (hRs s hs)
  have hBF := wnf_oadd hHF hrF
  have hNs : nsum (oadd (ofSummands H) r) (.Psi ξ π Vp) =
      oadd (ofSummands H) (nsum r (.Psi ξ π Vp)) :=
    nsum_oadd_pre hHN hrF hPF hPp hgeR hPH
  have hDB : DescT (oadd (ofSummands H) r) W := by
    rw [hWe]
    exact desc_oadd_pre hHN hDr hW₁F hge
  have hBA : Le (oadd (ofSummands H) r) (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) := by
    rw [← hNs]
    exact le_nsum_left hBF hPF
  have hBW : Lt (oadd (ofSummands H) r) W := lt_of_le_of_ltY hBF hAF hWF hBA hAW
  have hDB0 := hDB.of_ne (fun e => by rw [e] at hBW; exact Lt.irrefl _ hBW)
  have hW0F := fund_wnf hWF WNF.zero
  have hBW0 : Le (oadd (ofSummands H) r) (fund W .zero) := DescT.le hBF hW0F hDB0
  -- `B` の加数は全て `P` より大きく、`π` 以上
  have hsB : summands (oadd (ofSummands H) r) = H ++ summands r := summands_oadd_le hHN hrF hgeR
  have hBbig : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Lt (.Psi ξ π Vp) u := by
    intro u hu
    rw [hsB] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact lt_of_lt_of_leY hPF hRN.1 (hHN.1 u hu).1 hPR (hRs u hu)
    · exact hgt u hu
  have hfrB : ∀ f, f ∈ fr π (oadd (ofSummands H) r) → Lt f (.Psi ξ π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hrF hf with hf | hf
    · exact hfrH f hf
    · exact hfrr f hf
  have hBπ : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Le π u := fun u hu =>
    summand_ge_gen hπF hPF hBF hPn hPπ (seed_hΩ hq) (seed_hK hq) hfrB hu (hBbig u hu)
  have hBPN : NFL (summands (oadd (ofSummands H) r) ++ [.Psi ξ π Vp]) :=
    nfl_append (nfl_summands hBF) (nfl_of_wnf_principal hq rfl) fun a b ha hb => by
      have hb' : b = .Psi ξ π Vp := by simpa using hb.symm
      rw [hb']
      exact ne_gt_of_le (Or.inr (hBbig a (List.mem_of_getLast? ha)))
  have hBPe : nsum (oadd (ofSummands H) r) (.Psi ξ π Vp) = oadd (oadd (ofSummands H) r) (.Psi ξ π Vp) := by
    have h1 := nsum_insert (lo := []) (P := .Psi ξ π Vp) hBPN
    rw [List.append_nil, ofSummands_summands _ hBF] at h1
    rw [h1, eq_oadd_last (wnf_ofSummands hBPN) (summands_ofSummands _ (nfl_principal hBPN)),
      ofSummands_summands _ hBF]
  have hBPA : oadd (oadd (ofSummands H) r) (.Psi ξ π Vp) = oadd (ofSummands H) (nsum r (.Psi ξ π Vp)) :=
    hBPe.symm.trans hNs
  have hW0 : W ≠ .zero := ne_zero_of_lt hAW
  -- 鍵：`A ≤ V` で `P < Ψ^0_π(V)` なら `y ≤ Ψ^0_π(V)`
  have key : ∀ V, WNF (.Psi .zero π V) → Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) V →
      Lt (.Psi ξ π Vp) (.Psi .zero π V) →
      Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (.Psi .zero π V) :=
    fun V hqV hAV hPV => le_psi_of_fr hy hqV hAV fun f hf =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hPF hqV (hfrA f hf) hPV
  by_cases hs : isSucc W = true
  · -- 後者の引数
    have hpWF := wnf_pred hWF
    have hAp : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (pred W) :=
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
    have hPq' : Lt (.Psi ξ π Vp) (.Psi .zero π (pred W)) :=
      lt_of_le_of_ltY hPF hf₀F hq' hPf₀ (FWOrder.k2 hq' f₀ hf₀p)
    exact le_transY hy hq' hw0F (key _ hq' hAp hPq') hle'
  -- 極限の引数
  obtain ⟨V, hqV, hW0V, hVW, ⟨k, x, hVe, hkF, hxF, hRx, hkxR⟩, hcase⟩ := zcase_gen_lim hw hW0 hs
  have hVF := hqV.psi.aF
  have hVVp : Lt V Vp := lt_transY hVF hWF hVpF hVW hWVp
  have hPneq : Tm.Psi ξ π Vp ≠ .Psi .zero π V := fun e => by
    injection e with _ _ e
    rw [e] at hVVp
    exact Lt.irrefl _ hVVp
  rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
  · -- 素の近似
    have hPV : Lt (.Psi ξ π Vp) (.Psi .zero π V) := by
      rcases le_transY hPF hf₀F hqV hPf₀ (hfrV f₀ hf₀) with e | h
      · exact absurd e hPneq
      · exact h
    have hBV : Le (oadd (ofSummands H) r) V := le_transY hBF hW0F hVF hBW0 hW0V
    have hAV : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) V := by
      rw [← hNs]
      exact seed_gt_plain_genM hBF hq hBbig hfrB hqV hVVp hPV hBV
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
  have hPp' : Le (.Psi ξ π Vp) p := le_transY hPF hf₀F hpF hPf₀ (hfp f₀ hf₀)
  have hpy : Lt p (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) := hfrW p hpm
  rcases ins_form_gen hw hpF hp0 hps hpπ with hall | ⟨HW, RW, LW, hsum, hpR, hLW, hform⟩
  · -- 全ての加数が `p` 以下：起こらない
    exfalso
    obtain ⟨b, bs, hsb⟩ : ∃ b bs, summands (oadd (ofSummands H) r) = b :: bs := by
      cases e : summands (oadd (ofSummands H) r) with
      | nil =>
        exfalso
        have := le_oadd_right hHF hrF
        rw [eq_zero_of_summands_nil e] at this
        rcases this with e' | h'
        · exact hr0 e'
        · exact not_lt_zero _ h'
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
  by_cases hlt : Lt (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (ofSummands (HW ++ [RW]))
  · rcases hform with hidx | ⟨q0, hra, hHRq⟩ | ⟨k', x', Q', hQ', hz, hk'F, hx'F, hRx', hkxR'⟩
    · exfalso
      rw [idxOK_ge hπt hpF (wnf_mi hπF hπt) (le_transY (wnf_mi hπF hπt) hPF hpF (Or.inr hmiP) hPp')] at hidx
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
      · have hAle : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))
            (oadd (ofSummands HW) (nsum (oadd k' x') .zero)) := by
          rw [← hNs]
          exact seed0_ins_le hBF hPF rfl hpF hHWF hk'F hx'F hR0F (hfhi ▸ hBle) hRx0 hsz hPp' hpz
        have hqI : WNF (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          rw [← hz, ← hins]
          exact hw0F
        have hPI : Lt (.Psi ξ π Vp) (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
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
      have hAle : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (oadd (ofSummands HW) (nsum (oadd k' x') p)) := by
        have h1 := nsum_mono hBF (wnf_oadd hHWF hkx) hPF hpF
          (le_transY hBF hhi0F (wnf_oadd hHWF hkx) hBle hle1) hPp'
        rwa [nsum_oadd_pre hHWN hkx hpF hpp hgeH hpH, hNs] at h1
      have hqI : WNF (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        rw [← hz, ← hins]
        exact hw0F
      have hPI : Lt (.Psi ξ π Vp) (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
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
    have hμy : Lt μ (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) :=
      lt_of_le_of_ltY hμN.1 hpF hy hμp hpy
    have hPμ : Le (.Psi ξ π Vp) μ := le_head_of_prin_lt hPF hPp hLF (by rw [hsL, hLWe]) hPL
    -- `P ≤ L[0]` と、素の近似の引数 `V` の `P` 以上の前線
    have hPL0 : Le (.Psi ξ π Vp) (fund (ofSummands LW) .zero) ∧
        ∃ f, f ∈ fr π V ∧ Le (.Psi ξ π Vp) f := by
      by_cases hrest : rest = []
      · subst hrest
        have hLμ : ofSummands LW = μ := by rw [hLWe]; rfl
        have hμP : Lt (.Psi ξ π Vp) μ := by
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
        have hPkx : Le (.Psi ξ π Vp) (oadd k x) :=
          le_transY hPF hμ0F hkx (Or.inr hμ0) (le_transY hμ0F hxF hkx hRx (le_oadd_right hkF hxF))
        have hkxπ : Lt (oadd k x) π := lt_transY hkx hμN.1 hπF hkxR hμπ
        obtain ⟨f, hf, hPf⟩ := front_of_ge_genM hq hkx hkxπ hPkx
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
        · obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr π μ ∧ Le (.Psi ξ π Vp) f := by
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
    have hPq : Lt (.Psi ξ π Vp) (.Psi .zero π V) :=
      lt_of_le_of_ltY hPF (hVF.of_mem_subs (fr_spec hfV).1) hqV hPf (FWOrder.k2 hqV f hfV)
    have hAW0 : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (fund W .zero) := by
      rw [hW0e, ← hBPA]
      exact oadd_le_oadd hBF hPF (fund_wnf hLF WNF.zero) hPL0'
    have hAV : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) V := le_transY hAF hW0F hVF hAW0 hW0V
    have hyq := key V hqV hAV hPq
    exact not_lt_of_leY hy hqV hyq (lt_transY hqV hpF hy hqp hpy)

/-- 種より小さい加数だけの場合（`A = H ⊕ P ⊕ r`）の跳び越しのなさ（一般の目標）：`A ≤ W[0]`。
    `Ω_c` の帯の分類の代わりに、種の厳密な戻り（`(P, y)` の主要項 `u` は `P < u[0]`）と前線・隙間を使う -/
theorem seed_lt_noskip_genM {ξ π Vp W W₁ r r' : Tm} {H : List Tm}
    (hHN : NFL H) (hrF : WNF r) (hr'F : WNF r') (hq : WNF (.Psi ξ π Vp))
    (hlo : ∀ u, u ∈ summands r → Lt u (.Psi ξ π Vp))
    (hr'split : (∀ u, u ∈ summands r' → Lt (.Psi ξ π Vp) u) ∨
      ∀ u, u ∈ summands r' → Lt u (.Psi ξ π Vp))
    (hr'0 : r' ≠ .zero) (hLBI : LBI r r')
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))))
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi ξ π Vp))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ξ π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) →
      Lt (.Psi ξ π Vp) (fund u .zero))
    (hw : WNF (.Psi .zero π W))
    (hfr : ∀ f, f ∈ fr π W →
      Lt f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))))
    (hprot : ∃ f, f ∈ fr π W ∧ Le (.Psi ξ π Vp) f)
    (hW₁F : WNF W₁) (hWe : W = oadd (ofSummands H) W₁) (hrW₁ : Lt (nsum r (.Psi ξ π Vp)) W₁)
    (hge : ∀ s, s ∈ H → ∀ u, u ∈ summands W₁ → Le u s)
    (hW₁le : Le W₁ (nsum r' (.Psi ξ π Vp))) :
    Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (fund W .zero) := by
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi ξ π Vp) = true := rfl
  have hπ := hq.psi.piF
  have hPπ : Lt (.Psi ξ π Vp) π := lt_psi_targetY hq
  have hPn : (∃ m a, Tm.Psi ξ π Vp = .Xi m a) ∨ ∃ s q a, Tm.Psi ξ π Vp = .Psi s q a :=
    Or.inr ⟨_, _, _, rfl⟩
  have hHF := wnf_ofSummands hHN
  have hns := nsum_eq_oadd_of_lt hrF hPF hPp hlo
  have hrP := lt_of_summands_lt hrF hPF hPp hlo
  have hW₁0 : W₁ ≠ .zero := ne_zero_of_lt hrW₁
  rw [hWe, fund_oadd_pre hHN hW₁F hW₁0 hge]
  refine oadd_le_oadd hHF (wnf_nsum hrF hPF) (fund_wnf hW₁F WNF.zero) ?_
  rw [hns]
  obtain ⟨ν, rest, hsW₁⟩ : ∃ ν rest, summands W₁ = ν :: rest := by
    cases h : summands W₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hW₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hW₁N := nfl_summands hW₁F
  rw [hsW₁] at hW₁N
  have hνN := hW₁N.1 ν List.mem_cons_self
  have hνle : ∀ u, u ∈ summands W₁ → Le u ν := fun u hu => le_head_mem hW₁N (hsW₁ ▸ hu)
  have hrestN := nfl_tail hW₁N
  have hW₂F := wnf_ofSummands hrestN
  have hW₁e : W₁ = oadd ν (ofSummands rest) :=
    eq_oadd_of_summands hW₁F (show summands W₁ = [ν] ++ rest from hsW₁)
  have hgeν : ∀ s, s ∈ [ν] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
    intro s hs u hu
    rw [List.mem_singleton] at hs
    rw [summands_ofSummands _ (nfl_principal hrestN)] at hu
    rw [hs]
    exact hνle u (by rw [hsW₁]; exact List.mem_cons_of_mem _ hu)
  rcases triY hνN.1 hPF with hνP | hνP | hνP
  · exfalso
    have h1 := lt_prin_of_summands_le hW₁F hνN.1 hνN.2 hPF hPp hνP hνle
    rw [hns] at hrW₁
    exact not_lt_of_leY hPF (wnf_oadd hPF hrF) (le_oadd_left hPF hrF)
      (lt_transY (wnf_oadd hPF hrF) hW₁F hPF hrW₁ h1)
  · subst hνP
    have hrW₂ : Lt r (ofSummands rest) := by
      rw [hW₁e, hns] at hrW₁
      exact lt_of_oadd_lt hPF hrF hW₂F hrW₁
    have hW₂0 : ofSummands rest ≠ .zero := ne_zero_of_lt hrW₂
    have hW₂r' : Le (ofSummands rest) r' := by
      rcases hr'split with hgt | hlt
      · obtain ⟨b, l, hsr'⟩ : ∃ b l, summands r' = b :: l := by
          cases h : summands r' with
          | nil => exact absurd (eq_zero_of_summands_nil h) hr'0
          | cons a l => exact ⟨a, l, rfl⟩
        have hbm : b ∈ summands r' := by rw [hsr']; exact List.mem_cons_self
        have hbN := (nfl_summands hr'F).1 b hbm
        have h1 : Lt (ofSummands rest) b := lt_prin_of_summands_le hW₂F hPF hPp hbN.1 hbN.2 (hgt b hbm)
          fun u hu => hgeν _ (List.mem_singleton.mpr rfl) u hu
        exact Or.inr (lt_of_lt_of_leY hW₂F hbN.1 hr'F h1 (summand_le hr'F hbm))
      · rw [hW₁e, nsum_eq_oadd_of_lt hr'F hPF hPp hlt] at hW₁le
        exact le_of_oadd_le hPF hW₂F hr'F hW₁le
    have h1 := hLBI (ofSummands rest) hW₂F hrW₂ hW₂r'
    rw [hW₁e, show oadd (Tm.Psi ξ π Vp) (ofSummands rest) =
        oadd (ofSummands [.Psi ξ π Vp]) (ofSummands rest) from rfl,
      fund_oadd_pre (nfl_of_wnf_principal hPF hPp) hW₂F hW₂0 hgeν]
    exact oadd_le_oadd hPF hrF (fund_wnf hW₂F WNF.zero) h1
  · have hν1 : ν ≠ .one := fun e => by
      rw [e] at hνP
      exact absurd (lt_oneY hPF hνP) (by intro e'; cases e')
    by_cases hrest : rest = []
    · subst hrest
      have hW₁ν : W₁ = ν := by rw [hW₁e]; rfl
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hνN.1 hνN.2 hν1
      have hPν0 : Lt (.Psi ξ π Vp) (fund ν .zero) := by
        by_cases hνπ : Lt ν π
        · obtain ⟨f, hf, hPf⟩ :=
            front_ge_of_between hπ hPF hPn hPπ (seed_hΩ hq) (seed_hK hq) ν hνN.1 hνN.2 hνP hνπ
          have hfF := hνN.1.of_mem_subs (fr_spec hf).1
          have hfW : f ∈ fr π W := by
            rw [hWe, hW₁ν]
            exact fr_oadd_of_right hHF hνN.1 hf
          rcases fr_leY hπ hνN.1 hf with e | hfν
          · -- `ν` 自身が前線：`ν < y` で種の厳密な戻り
            rw [e] at hfW
            exact hret ν hνN.1 hνN.2 hνP (hfr ν hfW)
          · have hfne : f ≠ ν := fun e => by rw [e] at hfν; exact Lt.irrefl _ hfν
            exact lt_of_le_of_ltY hPF hfF (fund_wnf hνN.1 WNF.zero) hPf
              (gap_first hνN.1 hνN.2 hd0 hd1 (fr_spec hf).1 hfne hfν)
        · obtain ⟨f, hf, hPf⟩ := hprot
          have hfF := hw.psi.aF.of_mem_subs (fr_spec hf).1
          rw [hWe] at hf
          rcases mem_fr_oadd hHF hW₁F hf with hf | hf
          · exact absurd (hfrH f hf) (not_lt_of_leY hPF hfF hPf)
          · rw [hW₁ν] at hf
            have hfπ := (fr_spec hf).2
            have hfν : Lt f ν := lt_of_lt_of_leY hfF hπ hνN.1 hfπ (le_of_not_ltY hνN.1 hπ hνπ)
            have hfne : f ≠ ν := fun e => by rw [e] at hfν; exact Lt.irrefl _ hfν
            exact lt_of_le_of_ltY hPF hfF (fund_wnf hνN.1 WNF.zero) hPf
              (gap_first hνN.1 hνN.2 hd0 hd1 (fr_spec hf).1 hfne hfν)
      rw [hW₁ν]
      exact Or.inr (homog_gt (homog_first hνN.1 hνN.2) (fund_wnf hνN.1 WNF.zero) hPF hPp hrF hrP hPν0)
    · have hW₂0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hrest (nfl_principal hrestN)
      rw [hW₁e, show oadd ν (ofSummands rest) = oadd (ofSummands [ν]) (ofSummands rest) from rfl,
        fund_oadd_pre (nfl_of_wnf_principal hνN.1 hνN.2) hW₂F hW₂0 hgeν]
      refine Or.inr (lt_of_lt_of_leY (wnf_oadd hPF hrF) hνN.1 (wnf_oadd hνN.1 (fund_wnf hW₂F WNF.zero)) ?_
        (le_oadd_left hνN.1 (fund_wnf hW₂F WNF.zero)))
      exact oadd_lt_prin hPF hrF hνN.2 hνP (lt_transY hrF hPF hνN.1 hrP hνP)

/-- 種より小さい加数だけの種つきの近似（`A = H ⊕ P ⊕ r`）の区間の極小な崩壊の z 側 -/
theorem zle_seedM_hlo {ξ π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi ξ π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr'0 : r' ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi ξ π Vp) R) (hRπ : Le π R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi ξ π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi ξ π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Lt f (.Psi ξ π Vp))
    (hlo : ∀ u, u ∈ summands r → Lt u (.Psi ξ π Vp))
    (hr'split : (∀ u, u ∈ summands r' → Lt (.Psi ξ π Vp) u) ∨
      ∀ u, u ∈ summands r' → Lt u (.Psi ξ π Vp))
    (hLBI : LBI r r')
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' (.Psi ξ π Vp)) → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ξ π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) →
      Lt (.Psi ξ π Vp) (fund u .zero))
    (hmiP : Lt (mi π) (.Psi ξ π Vp))
    {W : Tm} (hw : WNF (.Psi .zero π W))
    (h1 : Lt (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (.Psi .zero π W))
    (h2 : Le (.Psi .zero π W) (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))))
    (hmin : MinOver (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (.Psi .zero π W)) :
    Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (fund (.Psi .zero π W) .zero) := by
  have hπF := hq.psi.piF
  have hπt := hq.psi.tgt
  have hVpF := hq.psi.aF
  have hWF := hw.psi.aF
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi ξ π Vp) = true := rfl
  have hPπ : Lt (.Psi ξ π Vp) π := lt_psi_targetY hq
  have hP0 : Tm.Psi ξ π Vp ≠ .zero := fun e => by cases e
  have hPn : (∃ m a, Tm.Psi ξ π Vp = .Xi m a) ∨ ∃ s q a, Tm.Psi ξ π Vp = .Psi s q a :=
    Or.inr ⟨_, _, _, rfl⟩
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hRN := hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hrPF := wnf_nsum hrF hPF
  have hr'PF := wnf_nsum hr'F hPF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hrPR : Lt (nsum r (.Psi ξ π Vp)) R := nsum_lt_prin hrF hPF hRN.2 hrR hPR
  have hr'PR : Lt (nsum r' (.Psi ξ π Vp)) R := nsum_lt_prin hr'F hPF hRN.2 hr'R hPR
  have hw0F := fund_wnf hw WNF.zero
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) :=
    fun f hf => hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
      (FWOrder.k2 hw f hf)
  have hfrP : fr π (Tm.Psi ξ π Vp) = [Tm.Psi ξ π Vp] := by simp [fr, lt_psi_targetY hq]
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) → Le f (.Psi ξ π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hrPF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hrF hPF hf with hf | hf
      · exact Or.inr (hfrr f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp))) → Le f (.Psi ξ π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hr'PF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hr'F hPF hf with hf | hf
      · exact Or.inr (hfrr' f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPfrA : Tm.Psi ξ π Vp ∈ fr π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  have hAW : Lt (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWA' : Le W (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp))) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hPF hw (hfrA' f hf) hPw
  have hA'HR : Lt (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp))) (oadd (ofSummands H) R) :=
    oadd_lt_oadd hHF hr'PF hRN.1 hr'PR
  have hWHR : Lt W (oadd (ofSummands H) R) := lt_of_le_of_ltY hWF hA'F (wnf_oadd hHF hRN.1) hWA' hA'HR
  have hWVp : Lt W Vp := lt_of_lt_of_leY hWF (wnf_oadd hHF hRN.1) hVpF hWHR hVp
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr π W ∧ Le (.Psi ξ π Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP' : ∀ f, f ∈ fr π W → Lt f (.Psi ξ π Vp) := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    exact Lt.asymmY hPF hw hPw (psi0_lt_psi_of_arg hw hq hWVp hfrP')
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  obtain ⟨W₁, hW₁F, hrW₁', hW₁R, hWe, hge⟩ := between_pre hNR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW₁ : Lt (nsum r (.Psi ξ π Vp)) W₁ := by
    rcases hrW₁' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hrW₁ : Lt r W₁ := lt_transY hrF hrPF hW₁F (lt_nsum_left hrF hPF hP0) hrPW₁
  have hW₁le : Le W₁ (nsum r' (.Psi ξ π Vp)) := by
    rw [hWe] at hWA'
    exact le_of_oadd_le hHF hW₁F hr'PF hWA'
  have hDr := hD W₁ hW₁F hrW₁ hW₁le
  have hRs : ∀ s, s ∈ H → Le R s := fun s hs =>
    le_of_ne_gtY hRN.1 (hHN.1 s hs).1 (le_of_nfl_append (rest := []) hNR s hs)
  have hgeR : ∀ s, s ∈ H → ∀ u, u ∈ summands r → Le u s := fun s hs u hu =>
    summands_le_of_le (hHN.1 s hs).1 (hHN.1 s hs).2 hRN.1 hrF (fun v hv => by
      rw [summands_principal hRN.2, List.mem_singleton] at hv; rw [hv]; exact hRs s hs) (Or.inr hrR) u hu
  have hPH : ∀ s, s ∈ H → Le (.Psi ξ π Vp) s := fun s hs =>
    le_transY hPF hRN.1 (hHN.1 s hs).1 (Or.inr hPR) (hRs s hs)
  have hBF := wnf_oadd hHF hrF
  have hNs : nsum (oadd (ofSummands H) r) (.Psi ξ π Vp) =
      oadd (ofSummands H) (nsum r (.Psi ξ π Vp)) :=
    nsum_oadd_pre hHN hrF hPF hPp hgeR hPH
  have hDB : DescT (oadd (ofSummands H) r) W := by
    rw [hWe]
    exact desc_oadd_pre hHN hDr hW₁F hge
  have hBA : Le (oadd (ofSummands H) r) (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) := by
    rw [← hNs]
    exact le_nsum_left hBF hPF
  have hBW : Lt (oadd (ofSummands H) r) W := lt_of_le_of_ltY hBF hAF hWF hBA hAW
  have hW0F := fund_wnf hWF WNF.zero
  have hW0 : W ≠ .zero := ne_zero_of_lt hAW
  -- 跳び越しのなさ：`A ≤ W[0]`
  have hAW0 : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (fund W .zero) :=
    seed_lt_noskip_genM hHN hrF hr'F hq hlo hr'split hr'0 hLBI hy hfrH hret hw hfrW ⟨f₀, hf₀, hPf₀⟩
      hW₁F hWe hrPW₁ hge hW₁le
  have key : ∀ V, WNF (.Psi .zero π V) → Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) V →
      Lt (.Psi ξ π Vp) (.Psi .zero π V) →
      Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (.Psi .zero π V) :=
    fun V hqV hAV hPV => le_psi_of_fr hy hqV hAV fun f hf =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hPF hqV (hfrA f hf) hPV
  by_cases hs : isSucc W = true
  · have hpWF := wnf_pred hWF
    have hAp : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (pred W) :=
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
    have hPq' : Lt (.Psi ξ π Vp) (.Psi .zero π (pred W)) :=
      lt_of_le_of_ltY hPF hf₀F hq' hPf₀ (FWOrder.k2 hq' f₀ hf₀p)
    exact le_transY hy hq' hw0F (key _ hq' hAp hPq') hle'
  obtain ⟨V, hqV, hW0V, hVW, -, hcase⟩ := zcase_gen_lim hw hW0 hs
  have hVF := hqV.psi.aF
  have hVVp : Lt V Vp := lt_transY hVF hWF hVpF hVW hWVp
  have hAV : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) V := le_transY hAF hW0F hVF hAW0 hW0V
  have hPneq : Tm.Psi ξ π Vp ≠ .Psi .zero π V := fun e => by
    injection e with _ _ e
    rw [e] at hVVp
    exact Lt.irrefl _ hVVp
  rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
  · have hPV : Lt (.Psi ξ π Vp) (.Psi .zero π V) := by
      rcases le_transY hPF hf₀F hqV hPf₀ (hfrV f₀ hf₀) with e | h
      · exact absurd e hPneq
      · exact h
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
  have hPp' : Le (.Psi ξ π Vp) p := le_transY hPF hf₀F hpF hPf₀ (hfp f₀ hf₀)
  have hpy : Lt p (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) := hfrW p hpm
  -- `P < q` なら矛盾
  have hcontra : Lt (.Psi ξ π Vp) (.Psi .zero π V) → False := fun hPV =>
    not_lt_of_leY hy hqV (key V hqV hAV hPV) (lt_transY hqV hpF hy hqp hpy)
  -- `V` に `P` 以上の前線があれば `P < q`
  have hfrq : ∀ f, f ∈ fr π V → Le (.Psi ξ π Vp) f → Lt (.Psi ξ π Vp) (.Psi .zero π V) :=
    fun f hf hPf => lt_of_le_of_ltY hPF (hVF.of_mem_subs (fr_spec hf).1) hqV hPf (FWOrder.k2 hqV f hf)
  -- `V = H ⊕ V₁`
  obtain ⟨V₁, hV₁F, hrPV₁, hV₁R, hVe1, hgeV⟩ :=
    between_pre hNR hrPF hrPR hVF hAV (lt_transY hVF hWF (wnf_oadd hHF hRN.1) hVW hWHR)
  have hPV₁ : Le (.Psi ξ π Vp) V₁ := le_transY hPF hrPF hV₁F (le_nsum_right hrF hPF) hrPV₁
  have hV₁0 : V₁ ≠ .zero := ne_zero_of_lt (lt_of_lt_of_leY WNF.zero hPF hV₁F (zero_lt hP0) hPV₁)
  obtain ⟨v, vs, hsV₁⟩ : ∃ v vs, summands V₁ = v :: vs := by
    cases h : summands V₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hV₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hvm : v ∈ summands V₁ := by rw [hsV₁]; exact List.mem_cons_self
  have hvN := (nfl_summands hV₁F).1 v hvm
  have hPv : Le (.Psi ξ π Vp) v := by
    rcases hPV₁ with e | h
    · rw [← e, summands_principal hPp] at hsV₁
      injection hsV₁ with hv _
      exact Or.inl hv
    · exact le_head_of_prin_lt hPF hPp hV₁F hsV₁ h
  by_cases hvπ : Lt v π
  · -- `v < π`：`V` に `P` 以上の前線
    exfalso
    obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr π v ∧ Le (.Psi ξ π Vp) f := by
      rcases hPv with e | h
      · exact ⟨_, by rw [← e]; exact mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ, Or.inl rfl⟩
      · exact front_ge_of_between hπF hPF hPn hPπ (seed_hΩ hq) (seed_hK hq) v hvN.1 hvN.2 h hvπ
    have hfV : f ∈ fr π V := by
      rw [hVe1]
      exact fr_oadd_of_right hHF hV₁F ((mem_fr_iff hV₁F).mpr ⟨v, hvm, hf⟩)
    exact hcontra (hfrq f hfV hPf)
  -- `v ≥ π`
  have hπv : Le π v := le_of_not_ltY hvN.1 hπF hvπ
  have hvV : Le v V := by
    rw [hVe1]
    exact le_transY hvN.1 hV₁F (wnf_oadd hHF hV₁F) (summand_le hV₁F hvm) (le_oadd_right hHF hV₁F)
  have hV₁W₁ : Lt V₁ W₁ := by
    rw [hVe1, hWe] at hVW
    exact lt_of_oadd_lt hHF hV₁F hW₁F hVW
  have hW₁0 : W₁ ≠ .zero := ne_zero_of_lt hV₁W₁
  obtain ⟨w₁, ws, hsW₁⟩ : ∃ w₁ ws, summands W₁ = w₁ :: ws := by
    cases h : summands W₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hW₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hw₁m : w₁ ∈ summands W₁ := by rw [hsW₁]; exact List.mem_cons_self
  have hw₁N := (nfl_summands hW₁F).1 w₁ hw₁m
  have hvw₁ : Le v w₁ := by
    refine le_of_not_ltY hw₁N.1 hvN.1 fun h => ?_
    have hW₁v : Lt W₁ v := lt_prin_of_summands_le hW₁F hw₁N.1 hw₁N.2 hvN.1 hvN.2 h fun u hu => by
      rw [hsW₁] at hu
      have hN' := nfl_summands hW₁F
      rw [hsW₁] at hN'
      exact le_head_mem hN' hu
    exact Lt.asymmY hV₁F hW₁F hV₁W₁ (lt_of_lt_of_leY hW₁F hvN.1 hV₁F hW₁v (summand_le hV₁F hvm))
  have hpw₁ : Lt p w₁ := lt_of_lt_of_leY hpF hπF hw₁N.1 hpπ (le_transY hπF hvN.1 hw₁N.1 hπv hvw₁)
  rcases ins_form_gen hw hpF hp0 hps hpπ with hall | ⟨HW, RW, LW, hsum, hpR, hLW, hform⟩
  · -- 全ての加数が `p` 以下：`W < π ≤ v ≤ V < W`
    exfalso
    have hWπ : Lt W π := lt_prin_of_summands_le hWF hpF hpp hπF hπt.principal hpπ hall
    exact Lt.asymmY hVF hWF hVW (lt_of_lt_of_leY hWF hπF hVF hWπ (le_transY hπF hvN.1 hVF hπv hvV))
  ·     -- `HW ⊕ RW` は `H ⊕ w₁` で始まるので `A < HW ⊕ RW`
    have hsW : summands W = H ++ w₁ :: ws := by
      rw [hWe, summands_oadd_le hHN hW₁F hge, hsW₁]
    obtain ⟨M, hM⟩ := ins_prefix (hsum.symm.trans hsW) hLW hw₁N.1 hpF hpw₁
    have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
    have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
    have hHRN := nfl_append_left hN2
    have hLWN := nfl_append_right hN2
    have hHWN := nfl_append_left hHRN
    have hHWF := wnf_ofSummands hHWN
    have hRWN := hN.1 RW (List.mem_append_right _ List.mem_cons_self)
    have hhiF := wnf_ofSummands hHRN
    have hHRN' : NFL (H ++ w₁ :: M) := hM ▸ hHRN
    have hwMN : NFL (w₁ :: M) := nfl_append_right hHRN'
    have hwMF := wnf_ofSummands hwMN
    have hhie : ofSummands (HW ++ [RW]) = oadd (ofSummands H) (ofSummands (w₁ :: M)) := by
      rw [hM]
      exact eq_oadd_of_summands (wnf_ofSummands hHRN') (summands_ofSummands _ (nfl_principal hHRN'))
    have hrP := lt_of_summands_lt hrF hPF hPp hlo
    have hπw₁ : Le π w₁ := le_transY hπF hvN.1 hw₁N.1 hπv hvw₁
    have hPw₁ : Lt (.Psi ξ π Vp) w₁ := lt_of_lt_of_leY hPF hπF hw₁N.1 hPπ hπw₁
    have hrPw : Lt (nsum r (.Psi ξ π Vp)) (ofSummands (w₁ :: M)) :=
      lt_of_lt_of_leY hrPF hw₁N.1 hwMF (nsum_lt_prin hrF hPF hw₁N.2 (lt_transY hrF hPF hw₁N.1 hrP hPw₁) hPw₁)
        (le_ofSummands_of_mem hwMN List.mem_cons_self)
    have hlt : Lt (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (ofSummands (HW ++ [RW])) := by
      rw [hhie]
      exact oadd_lt_oadd hHF hrPF hwMF hrPw
    rcases hform with hidx | ⟨q0, hra, hHRq⟩ | ⟨k', x', Q', hQ', hz, hk'F, hx'F, hRx', hkxR'⟩
    · exfalso
      rw [idxOK_ge hπt hpF (wnf_mi hπF hπt) (le_transY (wnf_mi hπF hπt) hPF hpF (Or.inr hmiP) hPp')] at hidx
      cases hidx
    · exfalso
      have hq0F := wnf_of_argR hπF hra
      have hHR' : ofSummands (HW ++ [RW]) = oadd (ofSummands HW) RW :=
        eq_oadd_last hhiF (summands_ofSummands _ (nfl_principal hHRN))
      rw [hHR'] at hlt
      exact not_lt_of_leY hq0F hAF (Or.inr (arg_lt_of_psi hy hra))
        (lt_of_lt_of_leY hAF (wnf_oadd hHWF hRWN.1) hq0F hlt hHRq)
    · have hkx := wnf_oadd hk'F hx'F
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
      · have hAle : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))
            (oadd (ofSummands HW) (nsum (oadd k' x') .zero)) := by
          rw [← hNs]
          exact seed0_ins_le hBF hPF rfl hpF hHWF hk'F hx'F hR0F (hfhi ▸ hBle) hRx0 hsz hPp' hpz
        have hqI : WNF (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          rw [← hz, ← hins]
          exact hw0F
        have hPI : Lt (.Psi ξ π Vp) (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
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
      have hAle : Le (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))) (oadd (ofSummands HW) (nsum (oadd k' x') p)) := by
        have h1 := nsum_mono hBF (wnf_oadd hHWF hkx) hPF hpF
          (le_transY hBF hhi0F (wnf_oadd hHWF hkx) hBle hle1) hPp'
        rwa [nsum_oadd_pre hHWN hkx hpF hpp hgeH hpH, hNs] at h1
      have hqI : WNF (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        rw [← hz, ← hins]
        exact hw0F
      have hPI : Lt (.Psi ξ π Vp) (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        refine lt_of_le_of_ltY hPF hpF hqI hPp' ?_
        rw [← hz, ← hins]
        exact hpw
      rw [hins, hz]
      exact key _ hqI hAle hPI



/-! ### 種の添字の大きさ -/

/-- 種の添字 `ξ < π` は種 `Ψ^ξ_π(Y)` 未満 -/
theorem xi_lt_seed {ξ π Y : Tm} (hP : WNF (.Psi ξ π Y)) (hξπ : Lt ξ π) : Lt ξ (.Psi ξ π Y) := by
  have hπF := hP.psi.piF
  have hYF := hP.psi.aF
  have hξF := hP.psi.xiF
  have hξC : inC ξ Y (.Psi ξ π Y) = true :=
    inC_of_fr_lt hξF hπF hP hYF hYF hP.psi.Cxi (Or.inr (lt_psi_targetY hP)) (Or.inl rfl)
      fun w hw => FWOrder.k2s hP w hw
  exact coll_psiY hP ξ hξF hξC hξπ

/-- `mi π = ξ + 1`、`ξ < π` なら `mi π` は種 `Ψ^ξ_π(Y)` 未満 -/
theorem mi_lt_seed {ξ π Y : Tm} (hP : WNF (.Psi ξ π Y)) (hξπ : Lt ξ π) (hmiξ : mi π = succT ξ) :
    Lt (mi π) (.Psi ξ π Y) := by
  have hξF := hP.psi.xiF
  rw [hmiξ]
  rcases succT_le_of_lt hξF hP (xi_lt_seed hP hξπ) with e | h
  · exfalso
    have h1 : isSucc (succT ξ) = true := isSucc_succT ξ
    rw [e, isSucc_principal rfl] at h1
    cases h1
  · exact h

/-! ### Mahlo 型の種の厳密な戻り -/

/-- Mahlo 型の種 `P = Ψ^ξ_π(X - 1)`（`mi π = ξ + 1`、`ξ ≠ 0`）と `t = Ψ^0_π(X)` の間の主要項 `u` は `P < u[0]`。
    `u` に `[P, u)` の真の部分項があれば隙間で、なければ極小な元の分類（`min_shape_gen`）：同じ目標の崩壊は引数で
    `u ≤ P` か `t ≤ u`、`Ξ` は鎖が作れず、Mahlo 型の崩壊・別の目標の崩壊は鎖の端の引数が `X` 以上になり
    （端の添字は `mi π` 未満）、押し込みで `t < u` -/
theorem seed_return_M {π X ξ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hP : WNF (.Psi ξ π (pred X))) (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hπ : ∀ c, π ≠ .Om c)
    (hc4 : IdxC4 π ξ (.Psi ξ π (pred X))) :
    ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ξ π (pred X)) u → Lt u (.Psi .zero π X) →
      Lt (.Psi ξ π (pred X)) (fund u .zero) := by
  intro u hu hup h1 h2
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hpF := wnf_pred hXF
  have hξF := hP.psi.xiF
  have hu1 : u ≠ .one := fun e => by
    rw [e] at h1
    have := lt_oneY hP h1
    cases this
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
  by_cases hmin : MinOver (.Psi ξ π (pred X)) u
  · exfalso
    have huπ : Lt u π := lt_transY hu ht hπF h2 (lt_psi_targetY ht)
    have hfrX : ∀ f, f ∈ fr π X → Lt f (.Psi ξ π (pred X)) := fun f hf => by
      have hf' : f ∈ fr π (pred X) := by
        rw [← fr_succT π (pred X), succT_pred hXF hs]
        exact hf
      exact FWOrder.k2 hP f hf'
    -- `t` の押し込み
    have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi ξ π (pred X)) (.Psi s κ g) →
        Lt (.Psi s κ g) π → inC (.Psi .zero π X) g (.Psi s κ g) = true := by
      intro s κ g hdF hXg hPd hdπ
      have hgF := hdF.psi.aF
      have hπC : inC π g (.Psi s κ g) = true :=
        inC_of_fr_lt hπF hπF hdF hpF hgF hP.psi.Cpi (Or.inr hdπ)
          (Or.inr (lt_transY hpF hXF hgF (pred_lt hXF hs) hXg))
          fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hdF (FWOrder.k2t hP f hf) hPd
      have hXC : inC X g (.Psi s κ g) = true :=
        inC_of_fr_lt hXF hπF hdF hXF hgF ht.psi.Ca (Or.inr hdπ) (Or.inr hXg)
          fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hP hdF (hfrX f hf) hPd
      exact inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hXC, hXg⟩)
    have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt (.Psi .zero π X) (.Psi ζ π X) :=
      fun ζ hζ hζF => psi0_lt_idx ht hζF hζ
    -- 鎖の端の引数は `X` 以上で、`t` は鎖の元未満
    have hnoc : ∀ ζ₀ c₀ τ, MChainZ π (pred X) ξ (.Psi ξ π (pred X)) ζ₀ c₀ τ → WNF τ →
        Lt (.Psi ξ π (pred X)) τ → Lt τ π → Le X c₀ ∧ Lt (.Psi .zero π X) τ := by
      intro ζ₀ c₀ τ hch hτF hPτ hτπ
      obtain ⟨-, htopF, -, hc, -⟩ := hch.top_info
      have hXc : Le X c₀ := by
        rcases hc with hlt | ⟨-, hξζ⟩
        · have := succT_le_of_lt hpF htopF.psi.aF hlt
          rwa [succT_pred hXF hs] at this
        · exfalso
          have h3 := htopF.psi.mlt
          rw [hmiξ] at h3
          exact not_lt_of_leY htopF.psi.xiF hξF (le_of_lt_succT htopF.psi.xiF hξF h3) hξζ
      exact ⟨hXc, chain_push hP hXF ht (lt_psi_targetY ht) hz htop hch.toM hτF hPτ hτπ hXc⟩
    rcases min_shape_gen hP hu hup h1 huπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs0⟩ | ⟨ρ, a, rfl⟩
    · obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ _ (Nat.le_refl _) hu (Or.inr (Or.inl ⟨m, q, rfl⟩))
        h1 huπ hmin
      cases hch
    · obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ _ (Nat.le_refl _) hu
        (Or.inr (Or.inr ⟨s, ρ, a, rfl, hs0⟩)) h1 huπ hmin
      exact Lt.asymmY hu ht h2 (hnoc ζ₀ c₀ _ hch hu h1 huπ).2
    · by_cases hρ : ρ = π
      · subst hρ
        have haF := hu.psi.aF
        have hfra : ∀ f, f ∈ fr ρ a → Lt f (.Psi ξ ρ (pred X)) := fun f hf =>
          hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hu f hf)
        rcases triY haF hpF with h | h | h
        · exact Lt.asymmY hP hu h1 (psi0_lt_psi_of_arg hu hP h hfra)
        · subst h
          exact Lt.asymmY hP hu h1 (psi0_lt_idx hu hP hξ0)
        · have hXa : Le X a := by
            have := succT_le_of_lt hpF haF h
            rwa [succT_pred hXF hs] at this
          have hXC : inC X a (.Psi .zero ρ a) = true :=
            inC_of_fr_lt hXF hπF hu hXF haF ht.psi.Ca (Or.inr (lt_psi_targetY hu)) hXa fun f hf =>
              lt_transY (hXF.of_mem_subs (fr_spec hf).1) hP hu (hfrX f hf) h1
          exact not_lt_of_leY ht hu (le_psi_of_inC ht hu hXa hXC) h2
      · have hρF := hu.psi.piF
        obtain ⟨hPρ, hρπ', hminρ⟩ := min_tgt_gen hP hu hρ h1 huπ hmin
        obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ ρ (Nat.le_refl _) hρF hu.psi.tgt hPρ hρπ' hminρ
        obtain ⟨hXc, htρ⟩ := hnoc ζ₀ c₀ ρ hch hρF hPρ hρπ'
        obtain ⟨hc0F, hc0a⟩ := chain_arg hch.toM _ _ hu
        have hXa : Lt X a := lt_of_le_of_ltY hXF hc0F hu.psi.aF hXc hc0a
        exact Lt.asymmY hu ht h2 (coll_psiY hu _ ht (hz .zero ρ a hu hXa h1 huπ) htρ)
  · obtain ⟨v, hv, hne, hlt, hPv⟩ : ∃ v, v ∈ subs u ∧ v ≠ u ∧ Lt v u ∧ ¬ Lt v (.Psi ξ π (pred X)) :=
      Classical.byContradiction fun hn => hmin fun v hv hne hlt =>
        Classical.byContradiction fun h' => hn ⟨v, hv, hne, hlt, h'⟩
    have hvF := hu.of_mem_subs hv
    exact lt_of_le_of_ltY hP hvF (fund_wnf hu WNF.zero) (le_of_not_ltY hvF hP hPv)
      (gap_first hu hup hd0 hd1 hv hne hlt)

/-! ### 別の目標の極小な崩壊（鎖の端が `y` より大きい版） -/

/-- 区間の極小な別の目標の崩壊の 0 番目の下界：鎖（`MChainZ`、端は `y` より大きい）の端の節点 `Ψ^ζ_π(c)`
    （`c ∈ [A, X)`）について `y ≤ mcanon` なら `y ≤ w[0]` -/
theorem other_lbZ {π A ρ a X z : Tm} (hy : WNF (.Psi .zero π A)) (hπ : ∀ c, π ≠ .Om c)
    (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi .zero π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi .zero π A) (.Psi .zero ρ a))
    (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π) (hwz : Le (.Psi .zero ρ a) z)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X))
    (hM : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Lt (.Psi .zero π A) (.Psi ζ π c) → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ)) :
    Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hρF := hw.psi.piF
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt hy hw hρπ h1 h2 hmin
  obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hy hπ (fun _ _ _ _ _ h _ => absurd h (not_lt_zero _)) _ ρ
    (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨hζ₀, hk, hytop, hc, hfr⟩ := hch.top_info
  have hAc : Le A c₀ := by
    rcases hc with h | ⟨e, -⟩
    · exact Or.inr h
    · exact Or.inl e.symm
  obtain ⟨-, hcanF, hle⟩ := chain_canon_z hch a hw
  obtain ⟨hc0F, hc0a⟩ := chain_arg hch.toM _ _ hw
  have hf := fund_wnf hw WNF.zero
  have hc0X : Lt c₀ X := by
    refine Classical.byContradiction fun hn => ?_
    have hXc : Le X c₀ := le_of_not_ltY hc0F hXF hn
    have hzρ := chain_push hy hXF hzF hzπ hz htop hch.toM hρF hyρ hρπ' hXc
    have hXa : Lt X a := lt_of_le_of_ltY hXF hc0F hw.psi.aF hXc hc0a
    have hzw : Lt z (.Psi .zero ρ a) := coll_psiY hw z hzF (hz .zero ρ a hw hXa h1 h2) hzρ
    exact not_lt_of_leY hw hzF hwz hzw
  exact le_transY hy hcanF hf (hM ζ₀ c₀ hk hζ₀ hytop hAc hc0X hfr) hle

/-- 列の文脈での別の目標の極小な崩壊の下界（鎖の端が `y` より大きい版） -/
theorem other_of_hMZ {π X A : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hπ : ∀ c, π ≠ .Om c) (n : Nat) (hy : (info (.Psi .zero π X)).seq.nat n = .Psi .zero π A)
    (hM : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Lt (.Psi .zero π A) (.Psi ζ π c) → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ)) :
    ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ π → Lt (.Psi .zero π A) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) ((info (.Psi .zero π X)).seq.nat (n + 1)) →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero π A)) →
      Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hG n).1
  have hyt : Lt (.Psi .zero π A) (.Psi .zero π X) := hy ▸ (hG n).2.1
  have hy'F := (hG (n + 1)).1
  have hy't := (hG (n + 1)).2.1
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hAF := hyF.psi.aF
  have htπ := lt_psi_targetY ht
  have hy'π : Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) π := lt_transY hy'F ht hπF hy't htπ
  have hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A) := fun f hf => by
    have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hy] at this
  have hAX : Lt A X := by
    rcases triY hAF hXF with h | h | h
    · exact h
    · rw [h] at hyt; exact absurd hyt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hyF h hgapX) (Lt.asymmY hyF ht hyt)
  have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC ((info (.Psi .zero π X)).seq.nat (n + 1)) g (.Psi s κ g) = true := by
    intro s κ g hdF hXg hyd hdπ
    have hgF := hdF.psi.aF
    have hπC : inC π g (.Psi s κ g) = true :=
      inC_of_fr_lt hπF hπF hdF hAF hgF hyF.psi.Cpi (Or.inr hdπ) (Or.inr (lt_transY hAF hXF hgF hAX hXg))
        fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2t hyF f hf) hyd
    have hXC : inC X g (.Psi s κ g) = true :=
      inC_of_fr_lt hXF hπF hdF hXF hgF ht.psi.Ca (Or.inr hdπ) (Or.inr hXg)
        fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hdF (hgapX f hf) hyd
    have htC : inC (.Psi .zero π X) g (.Psi s κ g) = true :=
      inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hXC, hXg⟩)
    exact hI.1.ub g (.Psi s κ g) (n + 1) hgF hdF htC
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) (.Psi ζ π X) := by
    intro ζ _ hζF
    by_cases hζ : ζ = .zero
    · subst hζ
      exact hy't
    · exact lt_transY hy'F ht hζF hy't (psi0_lt_idx ht hζF hζ)
  exact fun ρ a hw hρπ h1 h2 hmin =>
    other_lbZ hyF hπ hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hXF hy'F hy'π h2 hz htop hM

/-- Mahlo 型の種つきの列の鎖の端の下界：`y = Ψ^0_π(A)`（`A` の前線は `P = Ψ^ξ_π(Y)` 以下、`P < y`）、端
    `T = Ψ^ζ_π(c)` が `y` より大きく `A ≤ c < Y + 1`、`mi π` 未満の添字は `C(Y, P)` に入るなら `y ≤ mcanon(T)`。
    `c = Y` なら `T ≤ P`、`c < Y` なら `c` に `P` 以上の前線があり（なければ `T < P`）`y ≤ Ψ^0_π(c) ≤ mcanon(T)` -/
theorem seedM_hM {π Y ξ A : Tm} (hP : WNF (.Psi ξ π Y)) (hy : WNF (.Psi .zero π A))
    (hξπ : Lt ξ π) (hmiξ : mi π = succT ξ)
    (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi ξ π Y)) (hPy : Lt (.Psi ξ π Y) (.Psi .zero π A)) :
    ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Lt (.Psi .zero π A) (.Psi ζ π c) → Le A c → Lt c (succT Y) →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ) := by
  intro ζ c hk hζ hyk hAc hcX _
  have hπF := hP.psi.piF
  have hYF := hP.psi.aF
  have hcF := hk.psi.aF
  have hζF := hk.psi.xiF
  have hξF := hP.psi.xiF
  have hcY : Le c Y := le_of_lt_succT hcF hYF hcX
  have hζξ : Le ζ ξ := le_of_lt_succT hζF hξF (by rw [← hmiξ]; exact hk.psi.mlt)
  have hPk : Lt (.Psi ξ π Y) (.Psi ζ π c) := lt_transY hP hy hk hPy hyk
  have hcY' : Lt c Y := by
    rcases hcY with e | h
    · exfalso
      subst e
      exact not_lt_of_leY hk hP (le_psi_idx hk hP hζξ hξπ) hPk
    · exact h
  obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr π c ∧ Le (.Psi ξ π Y) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP : ∀ f, f ∈ fr π c → Lt f (.Psi ξ π Y) := fun f hf =>
      Classical.byContradiction fun h' => hn ⟨f, hf, le_of_not_ltY (hcF.of_mem_subs (fr_spec hf).1) hP h'⟩
    have hcC : inC c Y (.Psi ξ π Y) = true :=
      inC_of_fr_lt hcF hπF hP hcF hYF hk.psi.Ca (Or.inr (lt_psi_targetY hP)) (Or.inr hcY') hfrP
    have hπC : inC π Y (.Psi ξ π Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
    have hζP : Lt ζ (.Psi ξ π Y) := lt_of_le_of_ltY hζF hξF hP hζξ (xi_lt_seed hP hξπ)
    have hζC : inC ζ Y (.Psi ξ π Y) = true :=
      inC_of_fr_lt hζF hπF hP hcF hYF hk.psi.Cxi (Or.inr (lt_psi_targetY hP)) (Or.inr hcY') fun w hw =>
        lt_of_le_of_ltY (hζF.of_mem_subs (fr_spec hw).1) hζF hP (fr_leY hπF hζF hw) hζP
    have hne : Tm.Psi ζ π c ≠ .Psi ξ π Y := fun e => by
      cases e
      exact Lt.irrefl _ hcY'
    have hkP : Lt (.Psi ζ π c) (.Psi ξ π Y) := by
      rw [lt_psi_psiY rfl hne]
      exact Or.inr ⟨lt_psi_targetY hP, lt_psi_targetY hk, Or.inl ⟨hcY', hcC, hζC, hπC⟩⟩
    exact Lt.asymmY hP hk hPk hkP
  have hb := wnf_base_psi hk hζ
  obtain ⟨hcanF, h0le, -⟩ := base_canon hb
  have hq : WNF (.Psi .zero π c) := (mctx_chain (X := sc c) hb (.refl _)).hw0
  have hPq : Lt (.Psi ξ π Y) (.Psi .zero π c) :=
    lt_of_le_of_ltY hP (hcF.of_mem_subs (fr_spec hf).1) hq hPf (FWOrder.k2 hq f hf)
  have hyq : Le (.Psi .zero π A) (.Psi .zero π c) :=
    le_psi_of_fr hy hq hAc fun g hg =>
      lt_of_le_of_ltY (hy.psi.aF.of_mem_subs (fr_spec hg).1) hP hq (hfrA g hg) hPq
  exact le_transY hy hq hcanF hyq h0le

/-! ### Mahlo 型の種つきの近似の隣り合う項の区間の下界 -/

/-- 種つきの近似の隣り合う項の区間の下界（Mahlo 型の種 `P = Ψ^ξ_π(V_p)`、加数は全て種より大きいか全て小さい）。
    区間の極小な主要項の分類は `lbi_psi_reduce_abs`：正則項は `RegLB`、別の目標は仮定 `hOther`、同じ目標は z 側
    （`zle_seedM_hgt`・`zle_seedM_hlo`） -/
theorem lbi_seedM_gen {ξ π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi ξ π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr'0 : r' ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi ξ π Vp) R) (hRπ : Le π R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi ξ π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi ξ π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Lt f (.Psi ξ π Vp))
    (hsplit : (∀ u, u ∈ summands r → Lt (.Psi ξ π Vp) u) ∨ ∀ u, u ∈ summands r → Lt u (.Psi ξ π Vp))
    (hr'split : (∀ u, u ∈ summands r' → Lt (.Psi ξ π Vp) u) ∨
      ∀ u, u ∈ summands r' → Lt u (.Psi ξ π Vp))
    (hLBI : LBI r r')
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' (.Psi ξ π Vp)) → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ξ π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) →
      Lt (.Psi ξ π Vp) (fund u .zero))
    (hmiP : Lt (mi π) (.Psi ξ π Vp))
    (hR : RegLB (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))))
      (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))))
    (hOther : ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ π →
      Lt (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))) →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))))) →
      Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp)))) (fund (.Psi .zero ρ a) .zero)) :
    LBI (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi ξ π Vp))))
      (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi ξ π Vp)))) := by
  refine lbi_psi_reduce_abs hy hy' (lt_psi_targetY hy') hR hOther fun W hw h1 h2 hmin => ?_
  by_cases hr0 : r = .zero
  · subst hr0
    exact zle_seedM_hlo hq hNR hrF hr'F hr'0 hrR hr'R hPR hRπ hVp hfrH hfrr hfrr'
      (fun u hu => by simp [summands] at hu) hr'split hLBI hD hy hy' hret hmiP hw h1 h2 hmin
  rcases hsplit with hgt | hlo
  · exact zle_seedM_hgt hq hNR hrF hr'F hr0 hrR hr'R hPR hVp hfrH hfrr hfrr' hgt hD hy hy' hret hmiP hw h1 h2 hmin
  · exact zle_seedM_hlo hq hNR hrF hr'F hr'0 hrR hr'R hPR hRπ hVp hfrH hfrr hfrr' hlo hr'split hLBI hD hy hy'
      hret hmiP hw h1 h2 hmin


/-! ### Mahlo 型の種つきの `K_m` の正準な塔 -/

/-- `x ∈ C(V, Ψ^ξ_π(V))` なら `x` の前線は `Ψ^ξ_π(V)` 未満（`fr_lt_of_inC_psi` の添字が一般の形） -/
theorem fr_lt_of_inC_psiG {ξ π V x : Tm} (hq : WNF (.Psi ξ π V)) (hx : WNF x)
    (h : inC x V (.Psi ξ π V) = true) : ∀ f, f ∈ fr π x → Lt f (.Psi ξ π V) := by
  intro f hf
  have hqπ := lt_psi_targetY hq
  have hfC := fr_of_inC x (fun w hw hn hlt => hn (lt_transY (hx.of_mem_subs hw) hq hq.psi.piF hlt hqπ)) h f hf
  exact coll_psiY hq f (hx.of_mem_subs (fr_spec hf).1) hfC (fr_spec hf).2

/-- 後者の Mahlo 型の種 `P = Ψ^ξ_π(X - 1)`（`mi π = ξ + 1`、`ξ < π`）つきの `K_m` の正準な塔（調整なし、
    `X - 1 = pre ⊕ K_m ⊕ rest`、塔の始点 0、塔の元は種より大きい）の列の区間の下界。`lbi_seed_K` の種を一般にしたもの：
    区間の下界の核は `lbi_seedM_gen`（別の目標は `other_of_hMZ` と `seedM_hM`）、種の厳密な戻りは `seed_return_M` -/
theorem lbi_seedM_K {π X ξ : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X)))
    (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c) (hsumY : summands (pred X) = pre ++ .K m :: rest) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true)
    (hk0 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero)
    (hgtN : ∃ N, Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ .K m :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [.K m]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [.K m]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands (pred X) := by
    rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K m) := hYF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPF := hP
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hXC : inC (pred X) (pred X) (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hYF hP.psi.Ca
  have hT : Lt (oadd (ofSummands pre) (.K m)) (succK m) := by
    have h1 : ¬ leB (succK m) (oadd (ofSummands pre) (.K m)) = true := by
      intro h
      have h2 : kOld m pre (.K m) = true := h
      have h3 : canonK (.K m) (.psi0 π) pre (.K m) = !kOld m pre (.K m) := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hKF) ?_
    rw [leB_iff] at h1
    simpa using h1
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hX'F : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hsX : summands (oadd (ofSummands pre) (.K m)) = pre ++ [.K m] := by
    rw [summands_oadd_pre hpreN hKF (fun s h' r hs e => ?_), summands_principal rfl]
    rw [summands_principal rfl] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hXC' := inC_prefix_K hYF hsumY hXC
  have H : KCanon m (oadd (ofSummands pre) (.K m)) pre [] (.K m) (info (.K m)).seq .zero :=
    ⟨hm, hX'F, hXC', hsX, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  have hLx := ktow_lbi hX'F hsX hXC' hT
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) := H.x_F
  have hx0 : (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero 0) = base (.K m) := by
    show oadd (base (.K m)) .zero = base (.K m)
    exact oadd_zero _
  have hxs : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)) =
      kTow m pre (info (.K m)).seq .zero (k + 1) := by
    intro k
    obtain ⟨D, e, hy, -⟩ := H.form k
    show oadd (base (.K m)) (kTow m pre (info (.K m)).seq .zero (k + 1)) = _
    rw [e]
    exact oadd_base_xi hy
  have hX'le : Le (oadd (ofSummands pre) (.K m)) (pred X) := top_le hYF hsumY
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_big hdK hlt _ (Or.inl (startCut_canon0 hcan hk0)), gam_canon hcan, argOf_canon hcan, hk0]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psiG hP hpreF hHC
  -- 塔の項は `C(pred X, P)` に入るので、前線は種未満
  have hC : ∀ n, inC ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (pred X)
      (.Psi ξ π (pred X)) = true := by
    intro n
    induction n with
    | zero =>
      rw [hx0]
      by_cases hm1 : m ≤ 1
      · have e : base (.K m) = .zero := by simp [base, hm1]
        rw [e]; exact inC_zero _ _
      · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
        rw [e]; exact inC_K _ _ _
    | succ n ih =>
      rw [hxs n]
      obtain ⟨D, eD, hyD, hDc⟩ := H.form n
      rw [eD]
      have hDY : Lt D (pred X) := by
        rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact lt_of_lt_of_leY WNF.one hKF hYF (lt_of_lev_lt' (by simp only [lev]; omega))
            (summand_le hYF hKm)
        · exact lt_of_lt_of_leY (wnf_oadd hpreF (hxF n)) hX'F hYF
            (oadd_lt_oadd hpreF (hxF n) hKF (H.hxR (hγF n) (hγK n))) hX'le
      have hDC : inC D (pred X) (.Psi ξ π (pred X)) = true := by
        rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact inC_one _ _
        · exact inC_oadd hpreF (hxF n) hHC ih
      exact inC_xi_iff.mpr (Or.inr ⟨hDC, hDY⟩)
  have hfrx : ∀ n f, f ∈ fr π ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt f (.Psi ξ π (pred X)) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  -- 加数の均質性
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
        Lt u (.Psi ξ π (pred X)) := by
    intro n
    cases n with
    | zero =>
      rw [hx0]
      by_cases hm1 : m ≤ 1
      · have e : base (.K m) = .zero := by simp [base, hm1]
        rw [e]
        exact Or.inl fun u hu => by simp [summands] at hu
      · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
        rw [e]
        exact split_single (WNF.K' (by omega)) hP (Or.inr rfl) (by intro e'; cases e')
    | succ n =>
      rw [hxs n]
      obtain ⟨D, eD, -, -⟩ := H.form n
      rw [eD]
      exact split_single (by rw [← eD]; exact hγF _) hP (Or.inr rfl) (by intro e'; cases e')
  -- 降下列の仮定：塔の梯子の連鎖で、種を越える塔の元まで
  obtain ⟨N, hPN⟩ := hgtN
  have hxp : ∀ k, isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) = true := by
    intro k
    rw [hxs k]
    obtain ⟨D, eD, -, -⟩ := H.form k
    rw [eD]; rfl
  have hx0' : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)) ≠ .zero := by
    intro k
    rw [hxs k]
    obtain ⟨D, eD, -, -⟩ := H.form k
    rw [eD]
    intro e
    cases e
  have hPx : ∀ j, N ≤ j → Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero j)) :=
    fun j hj => lt_of_lt_of_leY hP (hxF N) (hxF j) hPN (mono_le_seq hxF H.x_mono hj)
  have hD : ∀ n W₁, WNF W₁ → Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ →
      Le W₁ (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi ξ π (pred X))) →
      DescT ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hL := lbi_chain_seq hxF H.x_mono hLx (N + 1) n
    have hlt : Lt (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi ξ π (pred X)))
        ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + (N + 1) + 1))) :=
      nsum_lt_prin (hxF _) hP (hxp _) (H.x_lt (by omega)) (hPx _ (by omega))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1)
      (LBI.mono hW₁F (hxF _) hL (Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF _) hP) (hxF _) h2 hlt)))
  -- 本体
  have hI := seqI_dom_nat ht hd
  have hXF' := ht.psi.aF
  have hc4 := idxC4_of_lt hP hξπ
  have hmiP := mi_lt_seed hP hξπ hmiξ
  have hfrP : fr π (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, lt_psi_targetY hP]
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy'] at hR
  have hxP := wnf_nsum (hxF n) hP
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre)
      (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hpreF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hxP (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hyF hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF' hs]) hfrc
  rw [hy'] at hO
  rw [hy, hy']
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (hx0' n) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPK (Or.inr hπK) hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmiP hR hO
  intro u hu hup h1 h2
  exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- `SuccAppRest10` のうち、Mahlo 型の種（`mi π ≠ 1`、`ξ < π`）つきの `K_m` の正準な塔（調整なし、始点 0、塔の元は
    種より大きい）の場合も除いたもの -/
def SuccAppRest11 : Prop :=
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
    LadL s

theorem succAppRest10_of (h : SuccAppRest11) : SuccAppRest10 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8
  by_cases hc : mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), R = .K m ∧
      summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))
  · obtain ⟨hmi, hξπ, m, rest, rfl, hsumY, hse, hcan, hk0, hgt⟩ := hc
    obtain ⟨hμs, hξe⟩ : isSucc (mi π) = true ∧ ξ = pred (mi π) := by
      rcases hξ with ⟨h', -⟩ | ⟨-, h1', h2'⟩
      · exact absurd h' hmi
      · exact ⟨h1', h2'⟩
    have C := mctx_succ ht hs hval
    have hμF := C.hμF
    have hmiξ : mi π = succT ξ := by rw [hξe, succT_pred hμF hμs]
    have hξ0 : ξ ≠ .zero := by
      intro e
      apply hmi
      rw [hmiξ, e]
      rfl
    have hπ : ∀ c, π ≠ .Om c := fun c e => hmi (by rw [e]; rfl)
    have hy₁ : WNF (.Psi ξ π (pred X)) := by
      rw [hξe]
      exact C.nfI (wnf_pred hμF) (pred_lt hμF hμs) hmi (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
    by_cases hlt : ltB (.K m) π = false
    · refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero π X) = .omega := by
        show (info (.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      rw [← he]
      exact lbi_seedM_K ht hd' hs hy₁ hξ0 hmiξ hξπ hπ hsumY hlt hcan hk0 (he.trans hse) hgt n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info (Tm.K m)).seq.dom = .big (.K m) from rfl, hlt', ↓reduceIte] at hd
      cases hd
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hc

/-- 全体の帰着（Mahlo 型の種つきの `K_m` の正準な塔を証明した後の葉） -/
theorem ladderLB_of_leaves28 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest11) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves27 hI hD hS (succAppRest10_of hSA) hSD hSI hSM hFS hFL hFM


/-! ### Mahlo 型の種つきの外の塔の対角化 -/

/-- 後者の Mahlo 型の種 `P = Ψ^ξ_π(X - 1)` つきの外の塔の対角化（`X - 1 = H ⊕ σ ⊕ rest`、`σ` は `π` より大きい正則な目標）
    の列の区間の下界。`lbi_seed_out` の種を一般にしたもの -/
theorem lbi_seedM_out {π X σ ξ : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X))) (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c)
    {rest : List Tm} (hsumY : summands (pred X) = H ++ σ :: rest)
    (hrest : ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base σ)) (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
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

def SuccAppRest12 : Prop :=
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
    LadL s

/-- Mahlo 型の種の分岐の共通の事実：`mi π = ξ + 1`、`ξ ≠ 0`、`π` は `Ω` でなく、種は標準形 -/
theorem seedM_facts {π X ξ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hξ : SeedIdx π ξ) (hmi : mi π ≠ .one) :
    mi π = succT ξ ∧ ξ ≠ .zero ∧ (∀ c, π ≠ .Om c) ∧ WNF (.Psi ξ π (pred X)) := by
  obtain ⟨hμs, hξe⟩ : isSucc (mi π) = true ∧ ξ = pred (mi π) := by
    rcases hξ with ⟨h', -⟩ | ⟨-, h1', h2'⟩
    · exact absurd h' hmi
    · exact ⟨h1', h2'⟩
  have C := mctx_succ ht hs hval
  have hμF := C.hμF
  have hmiξ : mi π = succT ξ := by rw [hξe, succT_pred hμF hμs]
  refine ⟨hmiξ, fun e => hmi (by rw [hmiξ, e]; rfl), fun c e => hmi (by rw [e]; rfl), ?_⟩
  rw [hξe]
  exact C.nfI (wnf_pred hμF) (pred_lt hμF hμs) hmi (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)

theorem succAppRest11_of (h : SuccAppRest12) : SuccAppRest11 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9
  by_cases hc : mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero
  · obtain ⟨hmi, hξπ, hRt, hRπ, hlt, hrestR, hπb, hG, hse⟩ := hc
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
    exact lbi_seedM_out ht hd hs hy₁ hξ0 hmiξ hξπ hπ hsumY (hrestR rest hsumY) hRt hRπ hlt hπb hG
      (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hc

/-- 全体の帰着（Mahlo 型の種つきの外の塔の対角化を証明した後の葉） -/
theorem ladderLB_of_leaves29 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest12) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves28 hI hD hS (succAppRest11_of hSA) hSD hSI hSM hFS hFL hFM


/-! ### Mahlo 型の種つきの旧方式の K の対角化 -/

/-- 後者の Mahlo 型の種つきの旧方式の K の対角化（`R` は `K_m` か `Ω` だけの背骨、塔の元は種より大きい）。
    `lbi_seed_Kold_osp` の種を一般にしたもの -/
theorem lbi_seedM_Kold_osp {π X ξ : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X)))
    (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hsp : OSp m R)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero)
    (hgt : ∀ n, Lt (.Psi ξ π (pred X))
      ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [R]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hYF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hKR : Le (.K m) R := hRU.hσle
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hPR : Lt (.Psi ξ π (pred X)) R := lt_of_lt_of_leY hP hKF hRF hPK hKR
  have hπR : Le π R := Or.inr (lt_of_lt_of_leY hπF hKF hRF hπK hKR)
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN0.1 R (List.mem_append_right _ List.mem_cons_self)).2
  have H : KOld m (pred X) .zero (.Psi ξ π (pred X)) pre rest R (info R).seq :=
    ⟨hm, hYF, hsumY, hB, WNF.zero, hP,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) (.K m) := fun k => (H.tower k).2
  obtain ⟨hbx, hγp, hLx⟩ := H.osp_facts hsp
  have hxF := H.x_F
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  have hSY : Lt (succK m) (pred X) :=
    lt_of_lt_of_leY (WNF.succK hm) (wnf_oadd hpreF hRF) hYF H.hTgt hX'le
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)), gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psiG hP hpreF hHC
  -- 列の項は `C(pred X, P)` に入るので、前線は種未満
  have hRC : inC R (pred X) (.Psi ξ π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hY0 : Lt .zero (pred X) := lt_of_le_of_ltY WNF.zero (WNF.succK hm) hYF (zero_le _) hSY
  have hγC : ∀ k, inC (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) (pred X)
      (.Psi ξ π (pred X)) = true := by
    intro k
    cases k with
    | zero => exact inC_zero _ _
    | succ k => exact H.inC_step hYF k hSY
  have hC : ∀ n, inC ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (pred X)
      (.Psi ξ π (pred X)) = true := fun n =>
    hB.1.ub _ _ _ hYF hP (hγF n) (hγK n) hY0 (bigOK_none rfl) hRC (hγC n)
  have hfrx : ∀ n f, f ∈ fr π ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
      Lt f (.Psi ξ π (pred X)) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  -- 加数の均質性
  have hr'p : ∀ n, isPrincipal ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1))) =
      true := fun n => hsp.prin (by rw [hbx n]; exact hγp n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
      Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
        Lt u (.Psi ξ π (pred X)) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := osp_zero_facts hsp
      exact split_single (hxF 0) hP h1 (h2 _ _ _)
    | succ n =>
      exact split_single (hxF _) hP (Or.inr (hr'p n)) fun e => by
        have := hgt n
        rw [e] at this
        exact Lt.irrefl _ this
  -- 降下列の仮定
  have hD : ∀ n W₁, WNF W₁ → Lt ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) W₁ →
      Le W₁ (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
        (.Psi ξ π (pred X))) →
      DescT ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hr'F := hxF (n + 1)
    have hPr' := hgt n
    have hns : nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
        (.Psi ξ π (pred X)) =
        oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1))) (.Psi ξ π (pred X)) := by
      rw [nsum_comm hr'F hP]
      exact nsum_eq_oadd_of_lt hP hr'F (hr'p n) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]; exact hPr'
    rw [hns] at h2
    have hLrP : LBI ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n))
        (oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
          (.Psi ξ π (pred X))) := by
      intro w hw hw1 hw2
      by_cases hwr : Le w ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
      · exact hLx n w hw hw1 hwr
      · have h3 := lbi_oadd hr'F (hr'p n) WNF.zero hP (fun s hs => by
            rw [summands_principal rfl, List.mem_singleton] at hs
            rw [hs]; exact Or.inr hPr') (lbi_zero _) w hw (by
              rw [oadd_zero]
              exact (le_of_not_ltY hw hr'F fun h => hwr (Or.inr h)).resolve_left fun e => hwr (Or.inl e.symm)) hw2
        rw [oadd_zero] at h3
        exact le_transY (hxF n) hr'F (fund_wnf hw WNF.zero) (Or.inr (H.x_mono n)) h3
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (wnf_oadd hr'F hP) hLrP h2)
  -- 本体
  have hI := seqI_dom_nat ht hd
  have hXF' := ht.psi.aF
  have hc4 := idxC4_of_lt hP hξπ
  have hmiP := mi_lt_seed hP hξπ hmiξ
  have hfrP : fr π (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, lt_psi_targetY hP]
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy'] at hR
  have hxP := wnf_nsum (hxF n) hP
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hpreF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hxP (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hyF hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF' hs]) hfrc
  rw [hy'] at hO
  rw [hy, hy']
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hgt n)) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPR hπR hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmiP hR hO
  intro u hu hup h1 h2
  exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hyF ht h2 hyt)

def SuccAppRest13 : Prop :=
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
    LadL s

theorem succAppRest12_of (h : SuccAppRest13) : SuccAppRest12 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10
  by_cases hc : mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
  · obtain ⟨hmi, hξπ, m, rest, hsumY, hdR, hold, hosp, hse, hgt⟩ := hc
    obtain ⟨hmiξ, hξ0, hπ, hy₁⟩ := seedM_facts ht hs hval hξ hmi
    by_cases hlt : ltB (.K m) π = false
    · refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero π X) = .omega := by
        show (info (.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      rw [← he]
      exact lbi_seedM_Kold_osp ht hd' hs hy₁ hξ0 hmiξ hξπ hπ hsumY hdR hlt hold hosp (he.trans hse) hgt n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info R).seq.dom = .big (.K m) from hdR, hlt', ↓reduceIte] at hd
      cases hd
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hc

/-- 全体の帰着（Mahlo 型の種つきの旧方式の K の対角化を証明した後の葉） -/
theorem ladderLB_of_leaves30 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest13) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves29 hI hD hS (succAppRest12_of hSA) hSD hSI hSM hFS hFL hFM


/-! ### Mahlo 型の種つきの目標そのものへの対角化 -/

/-- 後者の Mahlo 型の種つきの目標そのものへの対角化（`X - 1 = pre ⊕ π ⊕ rest`、調整なし）。`lbi_diag_seed_in` の
    種を一般にしたもの -/
theorem lbi_diag_seedM_in {π X ξ : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X))) (hP0 : WNF (.Psi .zero π (pred X))) (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π)
    (hπ : ∀ c, π ≠ .Om c)
    {pre rest : List Tm} (hsumY : summands (pred X) = pre ++ π :: rest)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq (.Psi ξ π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hπp : isPrincipal π = true := hπt.principal
  have hr := info_tgt_reg hπt
  have hdπ : (info π).seq.dom = .big π := by rw [hr]; rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hπF hdπ
  have hRG : BigGap π π (info π).seq := by
    have h := seqI_all π hπF
    unfold SeqI at h
    rw [hdπ] at h
    exact h.2.1 hπp
  have hπ0 : Lt .zero π := zero_lt hπt.ne_zero
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have H : DiagHyp .zero π (pred X) .zero (.Psi ξ π (pred X)) pre rest π (info π).seq :=
    { ht := hP0, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := hP, hQR := hPπ, hQσ := hPπ,
      hI := IdxHyp.zero hP0, hξ := zero_le _ }
  have hlt : ltB π π = false := by simp [ltB, cmp_self]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      gamT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) (n + 1) := by
    intro n
    rw [he]
    exact app_nat_in (genPsi0 π) H hdπ hlt n
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hN : NFL (pre ++ π :: rest) := hsumY ▸ nfl_summands hYF
  have hpreN := nfl_append_left hN
  have hxF : ∀ n, WNF (xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) n) :=
    fun n => (H.tower n).2.2.hx
  have hT : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) n)) := by
    intro n
    rw [hnat, gamT_succ]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF n)]
  have htF : ∀ n, WNF ((info (.Psi .zero π X)).seq.nat n) := fun n => (hG n).1
  have htπ : ∀ n, Lt ((info (.Psi .zero π X)).seq.nat n) π := fun n =>
    lt_transY (htF n) ht hπF (hG n).2.1 (lt_psi_targetY ht)
  have htp : ∀ n, isPrincipal ((info (.Psi .zero π X)).seq.nat n) = true := fun n => by rw [hT n]; rfl
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
  have hbp : isPrincipal (base π) = true := by rw [hbe]; rfl
  have hbF' : WNF (base π) := by rw [hbe]; exact hbF
  have hpreπ : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u π → Le u s := fun s hs' u huF hu => by
    have hsF := (hpreN.1 s hs').1
    have h1 : Le π s := le_of_ne_gtY hπF hsF (le_of_nfl_append hN s hs')
    exact Or.inr (lt_of_lt_of_leY huF hπF hsF hu h1)
  have hbP : Lt (base π) (.Psi ξ π (pred X)) :=
    lt_transY hbF' hP0 hP (base_lt_psi_of_mem hP0 (by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self))
      (psi0_lt_idx hP0 hP hξ0)
  have hns : nsum (base π) (.Psi ξ π (pred X)) = oadd (.Psi ξ π (pred X)) (base π) :=
    nsum_eq_oadd_of_lt hbF' hP rfl fun u hu => by
      rw [summands_principal hbp, List.mem_singleton] at hu
      rw [hu]
      exact hbP
  have hbig : ∀ ξ, (info π).seq.big ξ = oadd (base π) ξ := fun ξ => by rw [hr]; rfl
  have hx0 : xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) 0 =
      oadd (.Psi ξ π (pred X)) (base π) := by
    show nsum ((info π).seq.big .zero) (.Psi ξ π (pred X)) = _
    rw [hbig, oadd_zero, hns]
  have hPbF := wnf_oadd hP hbF'
  -- `P < t[0]`
  have hPt0 : Lt (.Psi ξ π (pred X)) ((info (.Psi .zero π X)).seq.nat 0) := by
    have hy := htF 0
    rw [hT 0, hx0] at hy ⊢
    refine FWOrder.k2 hy _ (fr_oadd_of_right (wnf_ofSummands hpreN) hPbF ?_)
    refine (mem_fr_iff hPbF).mpr ⟨_, ?_, mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ⟩
    rw [show oadd (Tm.Psi ξ π (pred X)) (base π) = oadd (ofSummands [.Psi ξ π (pred X)]) (base π) from rfl,
      summands_oadd_le (nfl_of_wnf_principal hP rfl) hbF' fun s hs' u hu => by
        rw [List.mem_singleton] at hs'
        rw [summands_principal hbp, List.mem_singleton] at hu
        rw [hs', hu]
        exact Or.inr hbP]
    simp
  have hPt : ∀ k, Lt (.Psi ξ π (pred X)) ((info (.Psi .zero π X)).seq.nat k) := by
    intro k
    induction k with
    | zero => exact hPt0
    | succ k ih => exact lt_transY hP (htF k) (htF (k + 1)) ih (hG k).2.2
  have hxs : ∀ k, xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) (k + 1) =
      (info (.Psi .zero π X)).seq.nat k := by
    intro k
    show (info π).seq.big (gamT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) (k + 1)) = _
    rw [← hnat k, hbig]
    exact oadd_absorb hbp hbF' (htF k) (htp k) (lt_transY hbF' hP (htF k) hbP (hPt k))
  -- 一段
  have step : ∀ k, LBI (xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) k)
      (xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) (k + 1)) →
      Lt (xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) k)
        (xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) (k + 1)) →
      LBI ((info (.Psi .zero π X)).seq.nat k) ((info (.Psi .zero π X)).seq.nat (k + 1)) := by
    intro k hL hxlt
    have hge : ∀ s, s ∈ pre → ∀ u,
        u ∈ summands (xT .zero π pre (info π).seq .zero (.Psi ξ π (pred X)) (k + 1)) → Le u s := by
      intro s hs' u hu
      rw [hxs k, summands_principal (htp k), List.mem_singleton] at hu
      rw [hu]
      exact hpreπ s hs' _ (htF k) (htπ k)
    refine lbi_seq_coll ht hd k (hT k) (hT (k + 1))
      (oadd_lt_oadd (wnf_ofSummands hpreN) (hxF k) (hxF (k + 1)) hxlt) ?_
      (lbi_oadd_pre hpreN (hxF k) (hxF (k + 1)) (Or.inr hxlt) hge hL)
    intro f hf
    rw [← hT k]
    rcases mem_fr_oadd (wnf_ofSummands hpreN) (hxF (k + 1)) hf with h | h
    · obtain ⟨s, hsm, hfs⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hsm
      have hfY : f ∈ fr π (pred X) :=
        (mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hsm, hfs⟩
      have hfX : f ∈ fr π X := by
        rw [← succT_pred hXF hs, fr_succT]
        exact hfY
      have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
      have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
      have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
      exact Or.inr (hI.2 k f hfs' hne hft)
    · rw [hxs k] at h
      have hn : (∃ m a, (info (.Psi .zero π X)).seq.nat k = .Xi m a) ∨
          ∃ s q a, (info (.Psi .zero π X)).seq.nat k = .Psi s q a := by
        rw [hT k]
        exact Or.inr ⟨_, _, _, rfl⟩
      rw [eq_of_mem_fr_node hn (htπ k) h]
      exact Or.inl rfl
  intro n
  induction n with
  | zero =>
    refine step 0 ?_ ?_
    · rw [hx0, hxs 0]
      refine lbi_seed_head hπF hπt hP rfl rfl hbP (htF 0) (htπ 0) fun u hu hup h1 h2 => ?_
      exact seed_return_M ht hs hP hξ0 hmiξ hπ (idxC4_of_lt hP hξπ) u hu hup h1 (lt_of_le_of_ltY hu (htF 0) ht h2 (hG 0).2.1)
    · rw [hx0, hxs 0]
      exact oadd_lt_prin hP hbF' (htp 0) hPt0 (lt_transY hbF' hP (htF 0) hbP hPt0)
  | succ n ih =>
    refine step (n + 1) ?_ ?_
    · rw [hxs n, hxs (n + 1)]
      exact ih
    · rw [hxs n, hxs (n + 1)]
      exact (hG n).2.2


def SuccAppRest14 : Prop :=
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
    LadL s

theorem succAppRest13_of (h : SuccAppRest14) : SuccAppRest13 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11
  by_cases hc : mi π ≠ .one ∧ Lt ξ π ∧ R = π ∧
      s = .app π (.psi0 π) pre π (info π).seq (.Psi ξ π (pred X)) .zero
  · obtain ⟨hmi, hξπ, hRπ, hse⟩ := hc
    subst hRπ
    obtain ⟨hmiξ, hξ0, hπ, hy₁⟩ := seedM_facts ht hs hval hξ hmi
    have C := mctx_succ ht hs hval
    obtain ⟨-, ⟨rest, hsumY⟩, -⟩ := splitGtD_sums (wnf_pred ht.psi.aF) ⟨[], by simp⟩ hsp
    have hdπ : (info R).seq.dom = .big R := by rw [info_tgt_reg ht.psi.tgt]; rfl
    have hd : dom (.Psi .zero R X) = .omega := by
      show (info (.Psi .zero R X)).seq.dom = .omega
      rw [he, hse]
      simp only [SeqD.dom, hdπ, ltB_self]
      rfl
    refine ladL_of_nat fun _ n => ?_
    rw [← he]
    exact lbi_diag_seedM_in ht hd hs hy₁ C.hw0 hξ0 hmiξ hξπ hπ hsumY (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hc

/-- 全体の帰着（Mahlo 型の種つきの目標そのものへの対角化を証明した後の葉） -/
theorem ladderLB_of_leaves31 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest14) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves30 hI hD hS (succAppRest13_of hSA) hSD hSI hSM hFS hFL hFM


/-! ### Mahlo 型の種つきの ω 型の最後の加数 -/

/-- `R ∈ C(V, q)`（`q = Ψ^ξ_π(V)`）なら、`R` の列（ω 型）の全ての項の前線は `q` 未満（`seq_fr_lt` の添字が一般の形） -/
theorem seq_fr_ltG {ξ π V R : Tm} (hq : WNF (.Psi ξ π V)) (hR : WNF R) (hd : dom R = .omega)
    (hRC : inC R V (.Psi ξ π V) = true) (n : Nat) :
    ∀ f, f ∈ fr π ((info R).seq.nat n) → Lt f (.Psi ξ π V) :=
  fr_lt_of_inC_psiG hq ((seqI_dom_nat hR hd).1.good n).1 ((seqI_dom_nat hR hd).1.ub _ _ n hq.psi.aF hq hRC)

/-- 後者の Mahlo 型の種つきの近似（`R` は ω 型、調整なし）の列の区間の下界。`lbi_seed_nat` の種を一般にしたもの -/
theorem lbi_seedM_nat {π X R ξ : Tm} {H L : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X))) (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c)
    (hsumY : summands (pred X) = H ++ R :: L) (hPR : Lt (.Psi ξ π (pred X)) R) (hdR : dom R = .omega)
    (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) H R (info R).seq (.Psi ξ π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (H ++ R :: L) := hsumY ▸ nfl_summands hYF
  have hNR : NFL (H ++ [R]) := by
    have : NFL ((H ++ [R]) ++ L) := by simpa using hN0
    exact nfl_append_left this
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hRN := hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
    rw [show (info R).seq.dom = dom R from rfl, hdR] at e
    cases e
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_of_not_big hnb n]
    have hxF := (hU.good n).1
    show Tm.Psi .zero π (oadd (ofSummands H) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd hxF]
  -- 大域的な仮定
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands H) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hHF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hHN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRC : inC R (pred X) (.Psi ξ π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hfrH := fr_lt_of_inC_psiG hP hHF hHC
  have hfrR := seq_fr_ltG hP hRN.1 hdR hRC
  have hfrR0 : ∀ f, f ∈ fr π R → Lt f (.Psi ξ π (pred X)) := fun f hf =>
    FWOrder.k2 hP f ((mem_fr_iff hYF).mpr ⟨R, hRm, hf⟩)
  have hRπ : Le π R := summand_ge_gen hπF hP hRN.1
    (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP) (seed_hΩ hP) (seed_hK hP)
    (by rw [show R = ofSummands [R] from rfl] at hfrR0 ⊢; exact hfrR0)
    (by rw [summands_principal hRN.2]; exact List.mem_singleton.mpr rfl) hPR
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  have hmiP := mi_lt_seed hP hξπ hmiξ
  have hfrP : fr π (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, lt_psi_targetY hP]
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  have hyt := (hG' n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hnat n] at hy hyt
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)] at hR
  have hxP := wnf_nsum (hU.good n).1 hP
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hHF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hU.good n).1 hP hf with hf | hf
      · exact Or.inr (hfrR n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hy _ (fr_oadd_of_right hHF hxP (fr_nsum_of_right (hU.good n).1 hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n (hnat n) fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hy hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF hs]) hfrc
  rw [hnat (n + 1)] at hO
  rw [hnat n, hnat (n + 1)]
  refine lbi_seedM_gen hP hNR (hU.good n).1 (hU.good (n + 1)).1 (hU.pos (n + 1)) (hU.good n).2.1
    (hU.good (n + 1)).2.1 hPR hRπ (top_le hYF hsumY) hfrH (hfrR n) (hfrR (n + 1))
    (seed_split_gen hRN.1 hRN.2 hdR n hP (hfrR n)) (seed_split_gen hRN.1 hRN.2 hdR (n + 1) hP (hfrR (n + 1)))
    (hLR n) ?_ hy hy' ?_ hmiP hR hO
  · -- 降下列の仮定：`R` の梯子
    intro W' hW'F hrW h2
    have hW'R : Lt W' R := lt_of_le_of_ltY hW'F (wnf_nsum (hU.good (n + 1)).1 hP) hRN.1 h2
      (nsum_lt_prin (hU.good (n + 1)).1 hP hRN.2 (hU.good (n + 1)).2.1 hPR)
    have hC := seqC_all R hRN.1
    unfold SeqC at hC
    rw [show (info R).seq.dom = dom R from rfl, hdR] at hC
    obtain ⟨M, hM⟩ := hC W' hW'F hW'R
    have hmM : n < M := by
      rcases Nat.lt_or_ge n M with h | h
      · exact h
      · exact absurd (lt_transY (hU.good n).1 hW'F (hU.good n).1 hrW (lt_of_lt_of_leY hW'F (hU.good M).1
          (hU.good n).1 hM (nat_mono_le hRN.1 hdR h))) (Lt.irrefl _)
    obtain ⟨j, rfl⟩ : ∃ j, M = n + j + 1 := ⟨M - n - 1, by omega⟩
    have hL : LBI ((info R).seq.nat n) W' := fun z hz hz1 hz2 =>
      lbi_chain hRN.1 hdR hLR hz j n hz1 (Or.inr (lt_of_le_of_ltY hz hW'F (hU.good _).1 hz2 hM))
    exact descT_of_LBI ⟨W', hW'F⟩ (Or.inr hrW) hL
  · intro u hu hup h1 h2
    exact seed_return_M ht hs hP hξ0 hmiξ hπ (idxC4_of_lt hP hξπ) u hu hup h1 (lt_transY hu hy ht h2 hyt)

def SuccAppRest15 : Prop :=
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
    LadL s

theorem succAppRest14_of (h : SuccAppRest15) : SuccAppRest14 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12
  by_cases hc : mi π ≠ .one ∧ Lt ξ π ∧ dom R = .omega ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero
  · obtain ⟨hmi, hξπ, hdR, hse⟩ := hc
    obtain ⟨hmiξ, hξ0, hπ, hy₁⟩ := seedM_facts ht hs hval hξ hmi
    have hXF := ht.psi.aF
    obtain ⟨-, ⟨rest, hsumY⟩, hPR⟩ := splitGtD_sums (wnf_pred hXF) ⟨[], by simp⟩ hsp
    have hdR' : (info R).seq.dom = .omega := hdR
    have hd : dom (.Psi .zero π X) = .omega := by
      show (info (.Psi .zero π X)).seq.dom = .omega
      rw [he, hse]
      simp only [SeqD.dom, hdR']
    have hRmX : R ∈ summands X := by
      have h2 : summands (pred X) = (summands X).dropLast := by
        rw [summands_pred_sums hXF, List.map_dropLast, info_sums_fst]
      have : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
      rw [h2] at this
      exact List.dropLast_subset _ this
    have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRmX)
    have hRne : R ≠ .Psi .zero π X := ne_of_size_lt (by
      have := size_le_of_mem_subs (mem_subs_of_mem_summands hRmX)
      simp only [Tm.size]
      omega)
    have hLR := (hIH R hRs hRne).nat hdR
    refine ladL_of_nat fun _ n => ?_
    rw [← he]
    exact lbi_seedM_nat ht hd hs hy₁ hξ0 hmiξ hξπ hπ hsumY hPR hdR hLR (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hc

/-- 全体の帰着（Mahlo 型の種つきの ω 型の最後の加数を証明した後の葉） -/
theorem ladderLB_of_leaves32 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest15) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves31 hI hD hS (succAppRest14_of hSA) hSD hSI hSM hFS hFL hFM


/-! ### Mahlo 型の種つきの外側の非正則な対角化 -/

/-- 後者の Mahlo 型の種つきの外側の型の非正則な対角化（`R` は `σ > π` を底にした素の背骨、`π < base σ`、始点 0）。
    `lbi_seed_out_nonreg2` の種を一般にしたもの -/
theorem lbi_seedM_out_nonreg2 {π X σ ξ : Tm} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X)))
    (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big σ) (hσt : IsTgt σ)
    (hπσ : Lt π σ) (hRσ : R ≠ σ) (hsp : PSpine σ R) (hπb : Lt π (base σ))
    (hG : Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) :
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
        (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_out (genPsi0 π) H hσπ hG hdR' hlt n (Or.inl rfl)]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (H.tower n).2.2.hx, hxe n]
  -- 前線
  have hbF : WNF (base σ) := by
    obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
    rw [hbe]
    exact hbF
  have hfrY : ∀ f, f ∈ fr π (pred X) → Lt f (.Psi ξ π (pred X)) := fun f hf => FWOrder.k2 hP f hf
  have hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi ξ π (pred X)) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hs', hfs⟩)
  have hfrR : ∀ f, f ∈ fr π R → Lt f (.Psi ξ π (pred X)) := fun f hf =>
    hfrY f ((mem_fr_iff hYF).mpr ⟨R, hRm, hf⟩)
  have hfrσ : ∀ f, f ∈ fr π σ → Lt f (.Psi ξ π (pred X)) := fun f hf =>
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
      Lt f (.Psi ξ π (pred X)) := by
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
  have hPx : ∀ k, Lt (.Psi ξ π (pred X)) ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) :=
    fun k => lt_of_lt_of_leY hP hbF (hxF k) (lt_transY hP hπF hbF (lt_psi_targetY hP) hπb)
      (spine_base_le hσF hσt (hγF k) (hγσ k) (hηp k) R hsp hRN.1)
  have hP0x : ∀ k u, u ∈ summands ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero k)) →
      Lt (.Psi ξ π (pred X)) u := by
    intro k u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    exact hPx k
  have hPR : Lt (.Psi ξ π (pred X)) R := lt_transY hP (hxF 0) hRN.1 (hPx 0) (hxR 0)
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  have hc4 := idxC4_of_lt hP hξπ
  have hmiP := mi_lt_seed hP hξπ hmiξ
  have hfrP : fr π (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, lt_psi_targetY hP]
  have hπR : Le π R := Or.inr (lt_of_lt_of_leY hπF hσF hRN.1 hπσ (seqI_dom_big hRN.1 hdR).1.hσle)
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
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero n)) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hpreF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero n)) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hy _ (fr_oadd_of_right hpreF hxP (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n (hnat n) fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hy hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF hs]) hfrc
  rw [hnat (n + 1)] at hO
  rw [hnat n, hnat (n + 1)]
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hPx (n + 1))) (hxR n) (hxR (n + 1)) hPR
    hπR (top_le hYF hsumY) hfrH (hfrx n) (hfrx (n + 1)) (Or.inl (hP0x n)) (Or.inl (hP0x (n + 1)))
    (hLx n) ?_ hy hy' ?_ hmiP hR hO
  · -- 降下列の仮定
    intro W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1))) (.Psi ξ π (pred X)) =
        oadd ((info R).seq.big (gamT .zero σ pre (info R).seq .zero .zero (n + 1))) (.Psi ξ π (pred X)) := by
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
    exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hy ht h2 hyt)

def SuccAppRest16 : Prop :=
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
    LadL s

theorem succAppRest15_of (h : SuccAppRest16) : SuccAppRest15 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
  by_cases hc : mi π ≠ .one ∧ Lt ξ π ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big σ ∧ IsTgt σ ∧ Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero
  · obtain ⟨hmi, hξπ, σ, rest, hsumY, hdR, hσt, hπσ, hRσ, hsp', hπb, hG, hse⟩ := hc
    obtain ⟨hmiξ, hξ0, hπ, hy₁⟩ := seedM_facts ht hs hval hξ hmi
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := by
      show (info (.Psi .zero π X)).seq.dom = _
      rw [he]
      exact hd
    rw [← he]
    exact lbi_seedM_out_nonreg2 ht hd' hs hy₁ hξ0 hmiξ hξπ hπ hsumY hdR hσt hπσ hRσ hsp' hπb hG (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hc

/-- 全体の帰着（Mahlo 型の種つきの外側の非正則な対角化を証明した後の葉） -/
theorem ladderLB_of_leaves33 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest16) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves32 hI hD hS (succAppRest15_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
