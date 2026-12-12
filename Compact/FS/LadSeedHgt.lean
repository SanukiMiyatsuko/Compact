import Compact.FS.LadZAll

/-! 種つきの近似の列（種より大きい加数だけ、Mahlo 添字のない目標）の区間の下界（抽象的な形）。

`y = Ψ^0_π(H ⊕ (r # P))`・`y' = Ψ^0_π(H ⊕ (r' # P))`、種 `P = Ψ^0_π(Vp)`（`H ⊕ R ≤ Vp`、`r, r' < R`）で、`r` の
加数は全て `P` より大きい（`A = B + P`、`B = H ⊕ r`）。仮定は「`(r, r' # P]` の元は `r` を降下列に持つ」と
「`(P, y)` の主要項 `u` は `P < u[0]`（種の厳密な戻り）」。

区間の極小な崩壊 `w = Ψ^0_π(W)` について、`W` が後者なら `Ψ^0_π(W - 1)`、極限なら z 側の場合分け
（`zcase_gen_lim`）：素の近似 `Ψ^0_π(V)` なら `A ≤ V`（`seed_gt_plain_gen`）、挿入なら挿入の近似 `V_ins` で
`A ≤ V_ins`（`A < HW ⊕ RW` のとき）。どちらも `A` の前線は `P` 以下なので `le_psi_of_fr` で `y ≤ w[0]`。
`A ≥ HW ⊕ RW` なら `W = B ⊕ L`（`P < L`）となり、素の近似の引数に `P` 以上の前線があって `y ≤ q < p < y` で矛盾。

* `lbi_seed_out`：外の塔の種つきの対角化（`X - 1 = H ⊕ σ`、`σ > π` は正則な目標、調整なし、塔の始点 0、
  `π < base σ`）。塔の区間の下界の連鎖（`lbi_base`・`tower_self_lbi`・`LBI.trans`）で降下列の仮定、
  `seed_return_mi1` で種の厳密な戻り。
* `succAppRest_of`：`SuccAppRest` からこの場合を除いて `SuccAppRest2` とする。 -/

namespace RTKA.Fund

open Tm W

theorem mOfT_of_tgt {π : Tm} (hπt : IsTgt π) : mOfT π = mi π := by
  rcases hπt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩ <;> rfl

theorem idxOK_mi1 {π p : Tm} (hπt : IsTgt π) (hmi : mi π = .one) (hpF : WNF p) (hp0 : p ≠ .zero) :
    idxOK π p = false := by
  unfold idxOK
  rw [mOfT_of_tgt hπt, hmi]
  cases h : ltB p .one with
  | false => rfl
  | true => exact absurd (lt_oneY hpF (ltB_iff.mp h)) hp0

/-- 種より大きい加数だけの種つきの近似の区間の極小な崩壊の z 側 -/
theorem zle_seed_hgt {π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi .zero π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr0 : r ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi .zero π Vp) R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi .zero π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Lt f (.Psi .zero π Vp))
    (hgt : ∀ u, u ∈ summands r → Lt (.Psi .zero π Vp) u)
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' (.Psi .zero π Vp)) → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) →
      Lt (.Psi .zero π Vp) (fund u .zero))
    (hmi : mi π = .one)
    {W : Tm} (hw : WNF (.Psi .zero π W))
    (h1 : Lt (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (.Psi .zero π W))
    (h2 : Le (.Psi .zero π W) (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))))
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
  have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp))) → Le f (.Psi .zero π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hr'PF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hr'F hPF hf with hf | hf
      · exact Or.inr (hfrr' f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  -- `P < y < w`
  have hPfrA : Tm.Psi .zero π Vp ∈ fr π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  -- `A < W ≤ A'`
  have hAW : Lt (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWA' : Le W (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp))) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hPF hw (hfrA' f hf) hPw
  have hA'HR : Lt (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp))) (oadd (ofSummands H) R) :=
    oadd_lt_oadd hHF hr'PF hRN.1 hr'PR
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
  have hW₁le : Le W₁ (nsum r' (.Psi .zero π Vp)) := by
    rw [hWe] at hWA'
    exact le_of_oadd_le hHF hW₁F hr'PF hWA'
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

/-- 種より大きい加数だけの種つきの近似の隣り合う項の区間の下界（Mahlo 添字のない目標）。
    区間の極小な主要項は `min_band` で `π` への崩壊になり、`zle_seed_hgt` で `y ≤ w[0]` -/
theorem lbi_seed_hgt {π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi .zero π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr0 : r ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi .zero π Vp) R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi .zero π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Lt f (.Psi .zero π Vp))
    (hgt : ∀ u, u ∈ summands r → Lt (.Psi .zero π Vp) u)
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' (.Psi .zero π Vp)) → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) →
      Lt (.Psi .zero π Vp) (fund u .zero))
    (hmi : mi π = .one) :
    LBI (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))))
      (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))) := by
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy' hy'.psi.piF h2 (lt_psi_targetY hy')
  obtain ⟨W, rfl⟩ := min_band hy hmi hw hwp h1 hwπ hmin
  exact zle_seed_hgt hq hNR hrF hr'F hr0 hrR hr'R hPR hVp hfrH hfrr hfrr' hgt hD hy hy' hret hmi hw h1 h2 hmin

/-- `π` より大きい崩壊 `Ψ^0_σ(A)` の前線（`π` について）は `σ` か `A` の前線 -/
theorem mem_fr_psi_big {π σ A f : Tm} (hπF : WNF π) (hqF : WNF (.Psi .zero σ A)) (h : Lt π (.Psi .zero σ A)) (hf : f ∈ fr π (.Psi .zero σ A)) :
    f ∈ fr π σ ∨ f ∈ fr π A := by
  rw [← frB_eq_fr] at hf
  rw [← frB_eq_fr, ← frB_eq_fr]
  have hn : ltB (.Psi .zero σ A) π = false := by
    cases e : ltB (.Psi .zero σ A) π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hπF hqF h)
  simp only [frB, hn, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · simp [frB] at hf
  · exact Or.inl hf
  · exact Or.inr hf

/-- 目標 `σ`（`π` より大きい）の底の前線は `σ` の前線 -/
theorem fr_base_sub {π σ f : Tm} (hπF : WNF π) (hσF : WNF σ) (hbF : WNF (base σ)) (hσt : IsTgt σ) (hπσ : Lt π σ) (hπb : Lt π (base σ))
    (hf : f ∈ fr π (base σ)) : f ∈ fr π σ := by
  rcases hσt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
  · simp only [base] at hπb hf
    rcases mem_fr_psi_big hπF hbF hπb hf with h | h
    · exact h
    · simp [fr] at h
  · simp only [base] at hπb hf
    rcases mem_fr_psi_big hπF hbF hπb hf with h | h
    · exact h
    · rw [← frB_eq_fr] at h ⊢
      have hn : ltB (.Xi m q) π = false := by
        cases e : ltB (.Xi m q) π with
        | false => rfl
        | true =>
          exact absurd (ltB_iff.mp e) (Lt.asymmY hπF hσF hπσ)
      simp only [frB, hn, Bool.false_eq_true, ↓reduceIte]
      unfold sc at h
      rw [frB_eq_fr, fr_succT, ← frB_eq_fr] at h
      exact h
  · simp only [base] at hπb hf
    rcases mem_fr_psi_big hπF hbF hπb hf with h | h
    · exact h
    · rw [← frB_eq_fr] at h ⊢
      have hn : ltB (.Psi ζ κ b) π = false := by
        cases e : ltB (.Psi ζ κ b) π with
        | false => rfl
        | true =>
          exact absurd (ltB_iff.mp e) (Lt.asymmY hπF hσF hπσ)
      simp only [frB, hn, Bool.false_eq_true, ↓reduceIte, List.mem_append]
      unfold sc at h
      rw [frB_eq_fr, fr_succT, ← frB_eq_fr] at h
      exact Or.inr h

/-- 外の塔の種つきの対角化（`X - 1 = H ⊕ σ`、`σ` は `π` より大きい正則な目標、調整なし、塔の始点 0、
    `π < base σ`、`mi π = 1`）の列の区間の下界。`t[n] = Ψ^0_π(H ⊕ (x_n + P))` に `lbi_seed_hgt` を使う -/
theorem lbi_seed_out {π X σ : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X))) (hmi : mi π = .one)
    {rest : List Tm} (hsumY : summands (pred X) = H ++ σ :: rest)
    (hrest : ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base σ)) (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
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

/-- `SuccAppRest` のうち、外の塔の種つきの対角化（`mi π = 1`、`R` は `π` より大きい正則な目標で `X - 1` の
    加数（後ろの加数の部分項は `base R` 未満）、`π < base R`、塔の始点 0、調整なし）を除いたもの -/
def SuccAppRest2 : Prop :=
  ∀ π X ξ (pre : List Tm) R r s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = false →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = some s →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → ¬ (mi π = .one ∧ R = π) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) → LadL s

theorem succAppRest_of (h : SuccAppRest2) : SuccAppRest := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hnot
  by_cases hc : mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · obtain ⟨hmi, hRt, hRπ, hlt, hrestR, hπb, hG, hse⟩ := hc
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
    exact lbi_seed_out ht hd hs C.hw0 hmi hsumY (hrestR rest hsumY) hRt hRπ hlt hπb hG (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hnot hc

/-- 目標 `Ω_c`、後者の引数、種より大きい最後の加数 `R` が ω 型：`seed_global_succ` と `lbi_seed_om` -/
theorem succApp_om_nat {c X R : Tm} {H L : List Tm} (ht : WNF (.Psi .zero (.Om c) X)) (hs : isSucc X = true)
    (hsumY : summands (pred X) = H ++ R :: L) (hPR : Lt (.Psi .zero (.Om c) (pred X)) R) (hdR : dom R = .omega)
    (he : (info (.Psi .zero (.Om c) X)).seq =
      .app (.Om c) (.psi0 (.Om c)) H R (info R).seq (.Psi .zero (.Om c) (pred X)) .zero)
    (hIH : SubLad (.Psi .zero (.Om c) X)) : LadL (info (.Psi .zero (.Om c) X)).seq := by
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN : NFL (H ++ R :: L) := hsumY ▸ nfl_summands hYF
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
    rw [show (info R).seq.dom = dom R from rfl, hdR] at e
    cases e
  have hRmX : R ∈ summands X := by
    have h2 : summands (pred X) = (summands X).dropLast := by
      rw [summands_pred_sums hXF, List.map_dropLast, info_sums_fst]
    have : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
    rw [h2] at this
    exact List.dropLast_subset _ this
  have hRs : R ∈ subs (.Psi .zero (.Om c) X) := subs_psi_a (mem_subs_of_mem_summands hRmX)
  have hRne : R ≠ .Psi .zero (.Om c) X := ne_of_size_lt (by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hRmX)
    simp only [Tm.size]
    omega)
  have hLR := hIH R hRs hRne
  obtain ⟨hq, hsX, hVp, hfrH, hfrR⟩ := seed_global_succ ht hs hsumY hdR
  refine ladL_of_nat fun hdt n => ?_
  have hdt' : dom (.Psi .zero (.Om c) X) = .omega := hdt
  have hseq : ∀ m, (info (.Psi .zero (.Om c) X)).seq.nat m =
      .Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat m) (.Psi .zero (.Om c) (pred X)))) := by
    intro m
    rw [he, app_nat_of_not_big hnb m]
    have hxF := ((seqI_dom_nat hRN.1 hdR).1.good m).1
    show Tm.Psi .zero (.Om c) (oadd (ofSummands H) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd hxF]
  exact lbi_seed_om ht hsX hdR (hLR.nat hdR) hq hPR hVp hfrH hfrR hdt' hseq n

/-- `SuccAppRest2` のうち、目標が `Ω_c` で `R` が ω 型の場合を除いたもの -/
def SuccAppRest3 : Prop :=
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
    ¬ ((∃ c, π = .Om c) ∧ dom R = .omega) → LadL s

theorem succAppRest2_of (h : SuccAppRest3) : SuccAppRest2 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2
  by_cases hc : (∃ c, π = .Om c) ∧ dom R = .omega
  · obtain ⟨⟨c, rfl⟩, hdR⟩ := hc
    have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd rfl h
    subst hξ0
    obtain ⟨hr, ⟨rest, hsumY⟩, hPR⟩ := splitGtD_sums (wnf_pred ht.psi.aF) ⟨[], by simp⟩ hsp
    subst hr
    have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
      rw [show (info R).seq.dom = dom R from rfl, hdR] at e
      cases e
    rw [mkApp_noArg rfl (Or.inr (ltB_iff.mpr hPR)), kAdj_nat hnb] at hm
    injection hm with hse
    rw [← he]
    exact succApp_om_nat ht hs hsumY hPR hdR (he.trans hse.symm) hIH
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hc

/-- 種より小さい加数だけの場合（`A = H ⊕ P ⊕ r`）の跳び越しのなさ（一般の目標）：`A ≤ W[0]`。
    `Ω_c` の帯の分類の代わりに、種の厳密な戻り（`(P, y)` の主要項 `u` は `P < u[0]`）と前線・隙間を使う -/
theorem seed_lt_noskip_gen {π Vp W W₁ r r' : Tm} {H : List Tm}
    (hHN : NFL H) (hrF : WNF r) (hr'F : WNF r') (hq : WNF (.Psi .zero π Vp))
    (hlo : ∀ u, u ∈ summands r → Lt u (.Psi .zero π Vp))
    (hr'split : (∀ u, u ∈ summands r' → Lt (.Psi .zero π Vp) u) ∨
      ∀ u, u ∈ summands r' → Lt u (.Psi .zero π Vp))
    (hr'0 : r' ≠ .zero) (hLBI : LBI r r')
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) →
      Lt (.Psi .zero π Vp) (fund u .zero))
    (hw : WNF (.Psi .zero π W))
    (hfr : ∀ f, f ∈ fr π W →
      Lt f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hprot : ∃ f, f ∈ fr π W ∧ Le (.Psi .zero π Vp) f)
    (hW₁F : WNF W₁) (hWe : W = oadd (ofSummands H) W₁) (hrW₁ : Lt (nsum r (.Psi .zero π Vp)) W₁)
    (hge : ∀ s, s ∈ H → ∀ u, u ∈ summands W₁ → Le u s)
    (hW₁le : Le W₁ (nsum r' (.Psi .zero π Vp))) :
    Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) (fund W .zero) := by
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi .zero π Vp) = true := rfl
  have hπ := hq.psi.piF
  have hPπ : Lt (.Psi .zero π Vp) π := lt_psi_targetY hq
  have hPn : (∃ m a, Tm.Psi .zero π Vp = .Xi m a) ∨ ∃ s q a, Tm.Psi .zero π Vp = .Psi s q a :=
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
    rw [hW₁e, show oadd (Tm.Psi .zero π Vp) (ofSummands rest) =
        oadd (ofSummands [.Psi .zero π Vp]) (ofSummands rest) from rfl,
      fund_oadd_pre (nfl_of_wnf_principal hPF hPp) hW₂F hW₂0 hgeν]
    exact oadd_le_oadd hPF hrF (fund_wnf hW₂F WNF.zero) h1
  · have hν1 : ν ≠ .one := fun e => by
      rw [e] at hνP
      exact absurd (lt_oneY hPF hνP) (by intro e'; cases e')
    by_cases hrest : rest = []
    · subst hrest
      have hW₁ν : W₁ = ν := by rw [hW₁e]; rfl
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hνN.1 hνN.2 hν1
      have hPν0 : Lt (.Psi .zero π Vp) (fund ν .zero) := by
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

/-- 加数の並びの比較：`HW ++ RW :: LW = H ++ w₁ :: rest` で `LW` の加数が全て `p` 以下、`p < w₁` なら
    `HW ++ [RW]` は `H ++ [w₁]` で始まる -/
theorem ins_prefix {H HW LW rest : List Tm} {RW w₁ p : Tm} (h : HW ++ RW :: LW = H ++ w₁ :: rest)
    (hLW : ∀ s, s ∈ LW → Le s p) (hw₁F : WNF w₁) (hpF : WNF p) (hpw : Lt p w₁) :
    ∃ M, HW ++ [RW] = H ++ w₁ :: M := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hH, hR⟩ | ⟨c', hHW, hR⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      simp only [List.append_nil] at hH
      exact ⟨[], by rw [hH]⟩
    | cons b a'' =>
      exfalso
      simp only [List.cons_append, List.cons.injEq] at hR
      have hm : w₁ ∈ LW := by rw [hR.2]; simp
      exact not_lt_of_leY hw₁F hpF (hLW w₁ hm) hpw
  · cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      simp only [List.append_nil] at hHW
      exact ⟨[], by rw [hHW]⟩
    | cons b c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      exact ⟨c'' ++ [RW], by rw [hHW]; simp⟩

/-- 種より小さい加数だけの種つきの近似（`A = H ⊕ P ⊕ r`）の区間の極小な崩壊の z 側 -/
theorem zle_seed_hlo {π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi .zero π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr'0 : r' ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi .zero π Vp) R) (hRπ : Le π R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi .zero π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Lt f (.Psi .zero π Vp))
    (hlo : ∀ u, u ∈ summands r → Lt u (.Psi .zero π Vp))
    (hr'split : (∀ u, u ∈ summands r' → Lt (.Psi .zero π Vp) u) ∨
      ∀ u, u ∈ summands r' → Lt u (.Psi .zero π Vp))
    (hLBI : LBI r r')
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' (.Psi .zero π Vp)) → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) →
      Lt (.Psi .zero π Vp) (fund u .zero))
    (hmi : mi π = .one)
    {W : Tm} (hw : WNF (.Psi .zero π W))
    (h1 : Lt (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (.Psi .zero π W))
    (h2 : Le (.Psi .zero π W) (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))))
    (hmin : MinOver (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (.Psi .zero π W)) :
    Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (fund (.Psi .zero π W) .zero) := by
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
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) :=
    fun f hf => hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
      (FWOrder.k2 hw f hf)
  have hfrP : fr π (Tm.Psi .zero π Vp) = [Tm.Psi .zero π Vp] := by simp [fr, lt_psi_targetY hq]
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) → Le f (.Psi .zero π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hrPF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hrF hPF hf with hf | hf
      · exact Or.inr (hfrr f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp))) → Le f (.Psi .zero π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hr'PF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hr'F hPF hf with hf | hf
      · exact Or.inr (hfrr' f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPfrA : Tm.Psi .zero π Vp ∈ fr π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  have hAW : Lt (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWA' : Le W (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp))) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hPF hw (hfrA' f hf) hPw
  have hA'HR : Lt (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp))) (oadd (ofSummands H) R) :=
    oadd_lt_oadd hHF hr'PF hRN.1 hr'PR
  have hWHR : Lt W (oadd (ofSummands H) R) := lt_of_le_of_ltY hWF hA'F (wnf_oadd hHF hRN.1) hWA' hA'HR
  have hWVp : Lt W Vp := lt_of_lt_of_leY hWF (wnf_oadd hHF hRN.1) hVpF hWHR hVp
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr π W ∧ Le (.Psi .zero π Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP' : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π Vp) := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    exact Lt.asymmY hPF hw hPw (psi_lt_psi_of_arg hw hq hWVp hfrP')
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  obtain ⟨W₁, hW₁F, hrW₁', hW₁R, hWe, hge⟩ := between_pre hNR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW₁ : Lt (nsum r (.Psi .zero π Vp)) W₁ := by
    rcases hrW₁' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hrW₁ : Lt r W₁ := lt_transY hrF hrPF hW₁F (lt_nsum_left hrF hPF hP0) hrPW₁
  have hW₁le : Le W₁ (nsum r' (.Psi .zero π Vp)) := by
    rw [hWe] at hWA'
    exact le_of_oadd_le hHF hW₁F hr'PF hWA'
  have hDr := hD W₁ hW₁F hrW₁ hW₁le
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
  have hW0F := fund_wnf hWF WNF.zero
  have hW0 : W ≠ .zero := ne_zero_of_lt hAW
  -- 跳び越しのなさ：`A ≤ W[0]`
  have hAW0 : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) (fund W .zero) :=
    seed_lt_noskip_gen hHN hrF hr'F hq hlo hr'split hr'0 hLBI hy hfrH hret hw hfrW ⟨f₀, hf₀, hPf₀⟩
      hW₁F hWe hrPW₁ hge hW₁le
  have key : ∀ V, WNF (.Psi .zero π V) → Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) V →
      Lt (.Psi .zero π Vp) (.Psi .zero π V) →
      Le (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) (.Psi .zero π V) :=
    fun V hqV hAV hPV => le_psi_of_fr hy hqV hAV fun f hf =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hPF hqV (hfrA f hf) hPV
  by_cases hs : isSucc W = true
  · have hpWF := wnf_pred hWF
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
  obtain ⟨V, hqV, hW0V, hVW, -, hcase⟩ := zcase_gen_lim hw hW0 hs
  have hVF := hqV.psi.aF
  have hVVp : Lt V Vp := lt_transY hVF hWF hVpF hVW hWVp
  have hAV : Le (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) V := le_transY hAF hW0F hVF hAW0 hW0V
  have hPneq : Tm.Psi .zero π Vp ≠ .Psi .zero π V := fun e => by
    injection e with _ _ e
    rw [e] at hVVp
    exact Lt.irrefl _ hVVp
  rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
  · have hPV : Lt (.Psi .zero π Vp) (.Psi .zero π V) := by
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
  have hPp' : Le (.Psi .zero π Vp) p := le_transY hPF hf₀F hpF hPf₀ (hfp f₀ hf₀)
  have hpy : Lt p (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) := hfrW p hpm
  -- `P < q` なら矛盾
  have hcontra : Lt (.Psi .zero π Vp) (.Psi .zero π V) → False := fun hPV =>
    not_lt_of_leY hy hqV (key V hqV hAV hPV) (lt_transY hqV hpF hy hqp hpy)
  -- `V` に `P` 以上の前線があれば `P < q`
  have hfrq : ∀ f, f ∈ fr π V → Le (.Psi .zero π Vp) f → Lt (.Psi .zero π Vp) (.Psi .zero π V) :=
    fun f hf hPf => lt_of_le_of_ltY hPF (hVF.of_mem_subs (fr_spec hf).1) hqV hPf (FWOrder.k2 hqV f hf)
  -- `V = H ⊕ V₁`
  obtain ⟨V₁, hV₁F, hrPV₁, hV₁R, hVe1, hgeV⟩ :=
    between_pre hNR hrPF hrPR hVF hAV (lt_transY hVF hWF (wnf_oadd hHF hRN.1) hVW hWHR)
  have hPV₁ : Le (.Psi .zero π Vp) V₁ := le_transY hPF hrPF hV₁F (le_nsum_right hrF hPF) hrPV₁
  have hV₁0 : V₁ ≠ .zero := ne_zero_of_lt (lt_of_lt_of_leY WNF.zero hPF hV₁F (zero_lt hP0) hPV₁)
  obtain ⟨v, vs, hsV₁⟩ : ∃ v vs, summands V₁ = v :: vs := by
    cases h : summands V₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hV₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hvm : v ∈ summands V₁ := by rw [hsV₁]; exact List.mem_cons_self
  have hvN := (nfl_summands hV₁F).1 v hvm
  have hPv : Le (.Psi .zero π Vp) v := by
    rcases hPV₁ with e | h
    · rw [← e, summands_principal hPp] at hsV₁
      injection hsV₁ with hv _
      exact Or.inl hv
    · exact le_head_of_prin_lt hPF hPp hV₁F hsV₁ h
  by_cases hvπ : Lt v π
  · -- `v < π`：`V` に `P` 以上の前線
    exfalso
    obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr π v ∧ Le (.Psi .zero π Vp) f := by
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
    have hPw₁ : Lt (.Psi .zero π Vp) w₁ := lt_of_lt_of_leY hPF hπF hw₁N.1 hPπ hπw₁
    have hrPw : Lt (nsum r (.Psi .zero π Vp)) (ofSummands (w₁ :: M)) :=
      lt_of_lt_of_leY hrPF hw₁N.1 hwMF (nsum_lt_prin hrF hPF hw₁N.2 (lt_transY hrF hPF hw₁N.1 hrP hPw₁) hPw₁)
        (le_ofSummands_of_mem hwMN List.mem_cons_self)
    have hlt : Lt (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))) (ofSummands (HW ++ [RW])) := by
      rw [hhie]
      exact oadd_lt_oadd hHF hrPF hwMF hrPw
    rcases hform with hidx | ⟨q0, hra, hHRq⟩ | ⟨k', x', Q', hQ', hz, hk'F, hx'F, hRx', hkxR'⟩
    · exfalso
      rw [idxOK_mi1 hπt hmi hpF hp0] at hidx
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

/-- 種つきの近似の隣り合う項の区間の下界（Mahlo 添字のない目標、加数は全て種より大きいか全て小さい） -/
theorem lbi_seed_gen {π Vp R r r' : Tm} {H : List Tm}
    (hq : WNF (.Psi .zero π Vp)) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr'0 : r' ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt (.Psi .zero π Vp) R) (hRπ : Le π R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrr : ∀ f, f ∈ fr π r → Lt f (.Psi .zero π Vp))
    (hfrr' : ∀ f, f ∈ fr π r' → Lt f (.Psi .zero π Vp))
    (hsplit : (∀ u, u ∈ summands r → Lt (.Psi .zero π Vp) u) ∨ ∀ u, u ∈ summands r → Lt u (.Psi .zero π Vp))
    (hr'split : (∀ u, u ∈ summands r' → Lt (.Psi .zero π Vp) u) ∨
      ∀ u, u ∈ summands r' → Lt u (.Psi .zero π Vp))
    (hLBI : LBI r r')
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' (.Psi .zero π Vp)) → DescT r W₁)
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u →
      Lt u (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp)))) →
      Lt (.Psi .zero π Vp) (fund u .zero))
    (hmi : mi π = .one) :
    LBI (.Psi .zero π (oadd (ofSummands H) (nsum r (.Psi .zero π Vp))))
      (.Psi .zero π (oadd (ofSummands H) (nsum r' (.Psi .zero π Vp)))) := by
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy' hy'.psi.piF h2 (lt_psi_targetY hy')
  obtain ⟨W, rfl⟩ := min_band hy hmi hw hwp h1 hwπ hmin
  by_cases hr0 : r = .zero
  · subst hr0
    exact zle_seed_hlo hq hNR hrF hr'F hr'0 hrR hr'R hPR hRπ hVp hfrH hfrr hfrr'
      (fun u hu => by simp [summands] at hu) hr'split hLBI hD hy hy' hret hmi hw h1 h2 hmin
  rcases hsplit with hgt | hlo
  · exact zle_seed_hgt hq hNR hrF hr'F hr0 hrR hr'R hPR hVp hfrH hfrr hfrr' hgt hD hy hy' hret hmi hw h1 h2 hmin
  · exact zle_seed_hlo hq hNR hrF hr'F hr'0 hrR hr'R hPR hRπ hVp hfrH hfrr hfrr' hlo hr'split hLBI hD hy hy'
      hret hmi hw h1 h2 hmin

/-- 後者の引数の種つきの素の近似（`R` は ω 型、調整なし、`mi π = 1`）の列の区間の下界 -/
theorem lbi_seed_nat {π X R : Tm} {H L : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X))) (hmi : mi π = .one)
    (hsumY : summands (pred X) = H ++ R :: L) (hPR : Lt (.Psi .zero π (pred X)) R) (hdR : dom R = .omega)
    (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) H R (info R).seq (.Psi .zero π (pred X)) .zero) :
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
      .Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_of_not_big hnb n]
    have hxF := (hU.good n).1
    show Tm.Psi .zero π (oadd (ofSummands H) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd hxF]
  -- 大域的な仮定
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands H) (pred X) (.Psi .zero π (pred X)) = true :=
    (inC_iff_summands hHF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hHN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRC : inC R (pred X) (.Psi .zero π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hfrH := fr_lt_of_inC_psi hP hHF hHC
  have hfrR := seq_fr_lt hP hRN.1 hdR hRC
  have hfrR0 : ∀ f, f ∈ fr π R → Lt f (.Psi .zero π (pred X)) := fun f hf =>
    FWOrder.k2 hP f ((mem_fr_iff hYF).mpr ⟨R, hRm, hf⟩)
  have hRπ : Le π R := summand_ge_gen hπF hP hRN.1
    (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP) (seed_hΩ hP) (seed_hK hP)
    (by rw [show R = ofSummands [R] from rfl] at hfrR0 ⊢; exact hfrR0)
    (by rw [summands_principal hRN.2]; exact List.mem_singleton.mpr rfl) hPR
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  have hyt := (hG' n).2.1
  rw [hnat n] at hy hyt
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)]
  refine lbi_seed_gen hP hNR (hU.good n).1 (hU.good (n + 1)).1 (hU.pos (n + 1)) (hU.good n).2.1
    (hU.good (n + 1)).2.1 hPR hRπ (top_le hYF hsumY) hfrH (hfrR n) (hfrR (n + 1))
    (seed_split_gen hRN.1 hRN.2 hdR n hP (hfrR n)) (seed_split_gen hRN.1 hRN.2 hdR (n + 1) hP (hfrR (n + 1)))
    (hLR n) ?_ hy hy' ?_ hmi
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
    exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hy ht h2 hyt)

/-- `SuccAppRest3` のうち、`mi π = 1` で `R` が ω 型・調整なしの場合を除いたもの -/
def SuccAppRest4 : Prop :=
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
    LadL s

theorem succAppRest3_of (h : SuccAppRest4) : SuccAppRest3 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3
  by_cases hc : mi π = .one ∧ dom R = .omega ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · obtain ⟨hmi, hdR, hse⟩ := hc
    have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd hmi h
    subst hξ0
    have C := mctx_succ ht hs hval
    have hXF := ht.psi.aF
    obtain ⟨-, ⟨rest, hsumY⟩, hPR⟩ := splitGtD_sums (wnf_pred hXF) ⟨[], by simp⟩ hsp
    have hdR' : (info R).seq.dom = .omega := hdR
    have hd : dom (.Psi .zero π X) = .omega := by
      show (info (.Psi .zero π X)).seq.dom = .omega
      rw [he, hse]
      simp only [SeqD.dom, hdR']
    -- `R` は `t` の部分項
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
    exact lbi_seed_nat ht hd hs C.hw0 hmi hsumY hPR hdR hLR (he.trans hse) n
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hc

/-- 底の場合のうち、目標が `Ξ_m(1)` の場合を除いたもの -/
def FloorRest : Prop :=
  ∀ π X, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = false →
    SubLad (.Psi .zero π X) → ¬ (∃ m, π = .Xi m .one) → LadL (info (.Psi .zero π X)).seq

/-- 目標 `Ξ_m(1)` の底の列は `Ω` の塔 `tower(K_{m-1})` -/
theorem floorCaseGen_of (h : FloorRest) : FloorCaseGen := by
  intro π X ht hs hval hIH
  by_cases hc : ∃ m, π = .Xi m .one
  · obtain ⟨m, rfl⟩ := hc
    rw [info_seq_psi0, cs_floor ht hs hval]
    have hfr : frB (.Xi m .one) (.Xi m .one) = [] := by
      have hn : ltB (.Xi m .one) (.Xi m .one) = false := ltB_self _
      simp [frB, hn]
    rw [hfr]
    show LadL (famSeq (.xi m .one (info .one).sums) (.Xi m .one) none)
    unfold famSeq
    show LadL (mahloVK m .one (info .one).sums (.Xi m .one) none)
    unfold mahloVK
    rw [ite_eq_left rfl]
    exact ladL_tower (wnf_floorLev m) (fixZ_floorLev m)
  · exact h π X ht hs hval hIH hc

/-- 現時点の全体の帰着：残りの葉の仮定から `Ψ^0_π(X)` の場合（`PsiCase`） -/
theorem psiCase_of_leaves (hA : AdjCaseGen) (hD : DiagRestGen) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadCase) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase) (hF : FloorRest) :
    PsiCase :=
  psiCase_of hA (diagCaseGen_of hD) hS
    (succCaseGen_of (succAppCase_of (succAppRest_of (succAppRest2_of (succAppRest3_of hSA)))) hSD hSI hSX hSM)
    (floorCaseGen_of hF)

/-- 残りの葉の仮定から不等式版の梯子（Bachmann 性） -/
theorem ladderLB_of_leaves (hA : AdjCaseGen) (hD : DiagRestGen) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadCase) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase) (hF : FloorRest) :
    LadderLB :=
  ladderLB_of omLimCase (psiCase_of_leaves hA hD hS hSA hSD hSI hSX hSM hF)

/-- 塞がる挿入の場合のうち、目標が `Ω_c`・`Ξ_m(1)` の場合を除いたもの -/
def SuccDeadRest : Prop :=
  ∀ π X ξ, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → SeedIdx π ξ →
    SeedRoute π X → DeadRoute π X ξ → (info (.Psi .zero π X)).seq = deadSeqM π (info π).fam π (.Psi ξ π (pred X)) (pred X) (info (pred X)).sums →
    SubLad (.Psi .zero π X) → ¬ ((∃ c, π = .Om c) ∨ ∃ m, π = .Xi m .one) → LadL (info (.Psi .zero π X)).seq

/-- 目標が `Ω_c`・`Ξ_m(1)` なら Mahlo 添字に種を持てないので、塞がる挿入は族の閉包（種の倍数・`Ω` の塔） -/
theorem succDeadCase_of (h : SuccDeadRest) : SuccDeadCase := by
  intro π X ξ ht hs hval hξ hro hdr he hIH
  by_cases hc : (∃ c, π = .Om c) ∨ ∃ m, π = .Xi m .one
  · have hmi : mi π = .one := by rcases hc with ⟨c, rfl⟩ | ⟨m, rfl⟩ <;> rfl
    have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd hmi h
    subst hξ0
    have C := mctx_succ ht hs hval
    have hpF : WNF (.Psi .zero π (pred X)) := C.hw0
    have hπt := ht.psi.tgt
    have hp0 : Tm.Psi .zero π (pred X) ≠ .zero := fun e => by cases e
    rw [he]
    unfold deadSeqM
    rw [idxOK_mi1 hπt hmi hpF hp0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hc with ⟨c, rfl⟩ | ⟨m, rfl⟩
    · show LadL (famSeq .om _ _)
      rw [famSeq]
      exact ladL_mul hpF rfl 2
    · have e1 : famSeq (info (.Xi m .one)).fam (.Xi m .one) (some (.Psi .zero (.Xi m .one) (pred X))) =
          mahloVK m .one (info .one).sums (.Xi m .one) (some (.Psi .zero (.Xi m .one) (pred X))) := by
        show famSeq (.xi m .one (info .one).sums) _ _ = _
        unfold famSeq
        rfl
      rw [e1]
      unfold mahloVK
      rw [ite_eq_left rfl]
      exact ladL_tower (wnf_maxO hpF (wnf_floorLev m))
        (fixZ_maxO (Or.inr (Or.inr (Or.inr ⟨.zero, .Xi m .one, pred X, rfl, hpF, fun c e => by cases e⟩)))
          (fixZ_floorLev m))
  · exact h π X ξ ht hs hval hξ hro hdr he hIH hc

/-- 全体の帰着（塞がる挿入を `SuccDeadRest` に狭めたもの） -/
theorem ladderLB_of_leaves2 (hA : AdjCaseGen) (hD : DiagRestGen) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase) (hF : FloorRest) :
    LadderLB :=
  ladderLB_of_leaves hA hD hS hSA (succDeadCase_of hSD) hSI hSX hSM hF

end RTKA.Fund
