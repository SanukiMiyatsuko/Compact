import Compact.FS.LadAdj

/-! 対角化で最後の加数 `R` が正則項でない場合（`R ≠ σ`）の、内側の型（`σ = π`）・調整なし。

`t = Ψ^0_π(X)`、`X = pre ⊕ R`、`dom R = big π`、`R ≠ π`。列は塔そのもの：`t[n] = γ_{n+1}`、`γ_0 = 0`、
`γ_{k+1} = Ψ^0_π(pre ⊕ x_k)`、`x_k = R[γ_k]`。

* 列の側：`(A_n, X)` の元 `c = pre ⊕ u`（前線は `t[n]` 未満）は、`R` の列の共終性（`SeqC`。`β = γ_{n+1} = t[n]` は
  閉じた点）で `u < R[γ_{n+1}] = x_{n+1}`。内側の梯子 `LBI x_n x_{n+1}` で `A_n ∈ D(c)`。全体は `lbi_psi_of_tside`。
* 内側の梯子は仮定 `hInner`（`π` の列の梯子 `LBI π[γ_n] π[γ_{n+1}]` から）。`π[ξ] = base π ⊕ ξ` なので、
  `n = 0` は `lbi_base`、`n ≥ 1` は前の段の `LBI t[n-1] t[n]`（底は塔の元に吸収される）。 -/

namespace RTKA.Fund

open Tm W

/-- 共終数が `σ` の主要項 `R ≠ σ` の big 型の列の項は主要項 -/
theorem big_prin_of_ne {R σ : Tm} (hRp : isPrincipal R = true) (hd : (info R).seq.dom = .big σ)
    (hne : R ≠ σ) (ξ : Tm) : isPrincipal ((info R).seq.big ξ) = true := by
  cases R with
  | zero => cases hRp
  | one => simp [info, SeqD.dom] at hd
  | plus a b => cases hRp
  | K m =>
    have e : σ = .K m := by simp [info, SeqD.dom] at hd; exact hd.symm
    exact absurd e.symm hne
  | Om c =>
    by_cases hc : isSucc c = true
    · have e : (info (.Om c)).seq = .reg (.Om c) (base (.Om c)) := by simp [info, hc]
      rw [e] at hd
      simp only [SeqD.dom, Cof.big.injEq] at hd
      exact absurd hd hne
    · have e : (info (.Om c)).seq = .om (info c).seq := by simp [info, hc]
      rw [e]
      rfl
  | Xi m q =>
    have e : σ = .Xi m q := by simp [info, SeqD.dom] at hd; exact hd.symm
    exact absurd e.symm hne
  | Psi ζ π X =>
    by_cases hζ : ζ = .zero
    · subst hζ
      exact prin_big_psi0 (σ := σ) hd
    · have e : (info (.Psi ζ π X)).seq = .reg (.Psi ζ π X) (base (.Psi ζ π X)) := by simp [info, hζ]
      rw [e] at hd
      simp only [SeqD.dom, Cof.big.injEq] at hd
      exact absurd hd hne

/-- 内側の型の対角化（`R` は正則項でない、調整なし）の列の区間の下界（内側の梯子を仮定） -/
theorem lbi_diag_in_nonreg {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)
    (hInner : ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hπt := ht.psi.tgt
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hdR' : (info R).seq.dom = .big π := hdR
  have hlt : ltB π π = false := by
    cases e : ltB π π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.irrefl _)
  obtain ⟨hRU, -⟩ := seqI_dom_big hRN.1 hdR
  have hRG : BigGap R π (info R).seq := by
    have h := seqI_all R hRN.1
    unfold SeqI at h
    rw [hdR'] at h
    exact h.2.1 hRN.2
  have hπ0 : Lt .zero π := zero_lt hπt.ne_zero
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have H : DiagHyp .zero π X .zero .zero pre [] R (info R).seq :=
    { ht := ht, hsum := hsum, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := zero_lt hR0, hQσ := hπ0,
      hI := IdxHyp.zero ht, hξ := zero_le _ }
  -- 列は塔
  have hnat : ∀ m, (info (.Psi .zero π X)).seq.nat m = gamT .zero π pre (info R).seq .zero .zero (m + 1) := by
    intro m
    rw [he, app_shiftN_nat j _ hdR' hlt]
    exact app_nat_in (genPsi0 π) H hdR' hlt m
  have hγF : ∀ k, WNF (gamT .zero π pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγπ : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k) π := fun k => (H.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero π pre (info R).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
  have hxR : ∀ k, Lt (xT .zero π pre (info R).seq .zero .zero k) R := fun k => (H.tower k).2.2.hxR
  have hxe : ∀ k, xT .zero π pre (info R).seq .zero .zero k =
      (info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k) := by
    intro k
    cases k with
    | zero =>
      show nsum ((info R).seq.big .zero) .zero = (info R).seq.big .zero
      exact nsum_zero _ (hRU.good.1 .zero WNF.zero hπ0).1
    | succ k => rfl
  have hT : ∀ k, gamT .zero π pre (info R).seq .zero .zero (k + 1) =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info R).seq .zero .zero k)) := by
    intro k
    rw [gamT_succ]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF k)]
  -- 底は塔の元に吸収される
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
  have hbp : isPrincipal (base π) = true := by rw [hbe]; rfl
  have hbF' : WNF (base π) := by rw [hbe]; exact hbF
  have hγp : ∀ k, isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1)) = true := fun k => by
    rw [hT k]
    rfl
  have hxp : ∀ k, isPrincipal (xT .zero π pre (info R).seq .zero .zero k) = true ∧
      xT .zero π pre (info R).seq .zero .zero k ≠ .one := by
    intro k
    have hπR : Lt π R := by
      rcases hRU.hσle with e | h
      · exact absurd e.symm hRπ
      · exact h
    have hlo : Lt π (xT .zero π pre (info R).seq .zero .zero k) := by
      rw [hxe k]
      exact hRG _ (hγF k) (hγπ k) π hRU.hσs (fun e => hRπ e.symm) hπR
    refine ⟨by rw [hxe k]; exact big_prin_of_ne hRN.2 hdR' hRπ _, fun e => ?_⟩
    rw [e] at hlo
    exact hπt.ne_zero (lt_oneY hπF hlo)
  have hbγ : ∀ k, Lt (base π) (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    have hy := hγF (k + 1)
    rw [hT k] at hy ⊢
    have hsA : summands (oadd (ofSummands pre) (xT .zero π pre (info R).seq .zero .zero k)) =
        pre ++ [xT .zero π pre (info R).seq .zero .zero k] := by
      rw [summands_oadd_pre hpreN (hxF k) (head_le_pre (rest := []) hN (hxF k) (hxR k)),
        summands_principal (hxp k).1]
    obtain ⟨h0, hs⟩ := lim_of_last hsA (hxp k).2
    exact base_lt_psi_lim hy hπt h0 hs
  have hbig : ∀ ξ, (info π).seq.big ξ = oadd (base π) ξ := fun ξ => by rw [info_tgt_reg hπt]; rfl
  have habs : ∀ k, (info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)) =
      gamT .zero π pre (info R).seq .zero .zero (k + 1) := fun k => by
    rw [hbig]
    exact oadd_absorb hbp hbF' (hγF (k + 1)) (hγp k) (hbγ k)
  -- 一段：内側の梯子から列の区間の下界
  have step : ∀ k, LBI (xT .zero π pre (info R).seq .zero .zero k) (xT .zero π pre (info R).seq .zero .zero (k + 1)) →
      LBI ((info (.Psi .zero π X)).seq.nat k) ((info (.Psi .zero π X)).seq.nat (k + 1)) := by
    intro k hL
    have hy : (info (.Psi .zero π X)).seq.nat k =
        .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info R).seq .zero .zero k)) := by
      rw [hnat k, hT k]
    refine lbi_psi_of_tside ht hd k hy fun c hcF hAc hcX hfr => ?_
    have hXe := eq_oadd_last hXF hsum
    rw [hXe] at hcX
    obtain ⟨u, huF, hxu, huR, hce, hge⟩ := between_pre hN (hxF k) (hxR k) hcF (Or.inr hAc) hcX
    -- `R` の列の共終性で `u < x_{k+1}`
    have hfru : ∀ f, f ∈ fr π u → Lt f (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
      intro f hf
      rw [hT k]
      exact hfr f (by rw [hce]; exact fr_oadd_of_right hpreF huF hf)
    have hC := seqC_all R hRN.1
    unfold SeqC at hC
    rw [hdR'] at hC
    have hux : Lt u (xT .zero π pre (info R).seq .zero .zero (k + 1)) := by
      rw [hxe (k + 1)]
      exact hC u _ huF huR (hγF (k + 1)) (hγπ (k + 1)) (by rw [hT k]; exact Cl.of_psi (by rw [← hT k]; exact hγF (k + 1)))
        hfru
    have hD : DescT (xT .zero π pre (info R).seq .zero .zero k) u :=
      descT_of_LBI ⟨u, huF⟩ hxu (LBI.mono huF (hxF (k + 1)) hL (Or.inr hux))
    rw [hce]
    exact desc_oadd_pre hpreN hD huF hge
  -- 帰納法
  have main : ∀ k, LBI ((info (.Psi .zero π X)).seq.nat k) ((info (.Psi .zero π X)).seq.nat (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine step 0 ?_
      rw [hxe 0, hxe 1]
      refine hInner 0 ?_
      show LBI ((info π).seq.big .zero) ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (0 + 1)))
      rw [habs 0, hbig, oadd_zero]
      exact lbi_base hπF hπt (hγF (0 + 1)) (hγπ (0 + 1))
    | succ k ih =>
      refine step (k + 1) ?_
      rw [hxe (k + 1), hxe (k + 1 + 1)]
      refine hInner (k + 1) ?_
      rw [habs k, habs (k + 1)]
      rw [hnat k, hnat (k + 1)] at ih
      exact ih
  exact main

/-- 内側の型の対角化（`R` は正則項でない、調整なし）の内側の梯子：`π` の列の塔の梯子から `R` の列の塔の梯子 -/
def InnerLadIn : Prop :=
  ∀ π X (pre : List Tm) R j, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → summands X = pre ++ [R] →
    dom R = .big π → R ≠ π →
    (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero →
    SubLad (.Psi .zero π X) →
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)))

/-- 対角化の残り（内側の型で `R` が正則項でない、調整なし、ずらしなしの場合を除く） -/
def DiagRestGen4 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true) →
    ¬ (σ = π ∧ R ≠ π ∧ c = .zero ∧ i = 0) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen3_of (hI : InnerLadIn) (h : DiagRestGen4) : DiagRestGen3 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hIH
  by_cases hin : σ = π ∧ R ≠ π ∧ c = .zero ∧ i = 0
  · obtain ⟨hσπ, hRπ, hc, hi⟩ := hin
    subst hσπ hc hi
    have he' : (info (.Psi .zero σ X)).seq = .app σ (.psi0 σ) pre R (shiftN j (info R).seq) .zero .zero := he
    exact ladL_of_nat fun hd n => lbi_diag_in_nonreg ht hd hsum hdR hRπ j he'
      (hI σ X pre R j ht hd hsum hdR hRπ he' hIH) n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hIH

/-- 全体の帰着（内側の型の非正則な対角化は内側の梯子に帰着） -/
theorem ladderLB_of_leaves12 (hI : InnerLadIn) (hD : DiagRestGen4) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves11 (diagRestGen3_of hI hD) hS hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
