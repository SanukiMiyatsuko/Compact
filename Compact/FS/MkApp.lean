import Compact.FS.OmInv

/-! `mkApp`（有効性の調整つきの `app` の組み立て）の仕様。

`Ψ^ξ_π` への近似 `A = pre ⊕ ((c + x) # P)` について：

* `π` に引数の下限 `q` がなければ、または `pre` が `q` の接頭辞でなければ、調整なし（`q < pre`）。
* `q = pre ⊕ rt` のとき：`R ≤ rt` なら塞がる（`none`）。そうでなければ、調整なしで有効なら調整なし、K の対角化の特別な場合は
  一つずらす、それ以外は `rt` の先頭部分か `rt + 1`（`adjC`）。

調整 `c` はどの場合も `R` 未満で、`π` の成分（`AdjHyp`）。 -/

namespace RTKA.Fund

open Tm W

/-- `ψ`・Mahlo 型の生成の `mkApp` の仕様 -/
theorem mkApp_psi {ξ π X P ceil : Tm} {g : Gen} {pre rest : List Tm} {R : Tm} {r s : SeqD}
    (hg : GenPsi g ξ π) (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ R :: rest)
    (S : SeedHyp π X P R) (hR1 : R ≠ .one) (hx0 : WNF (r.first))
    (hx0R : Lt (r.first) R) (hk : AdjHyp π R (kAdj π ceil g pre R r))
    (h : mkApp ceil g pre R r P .zero = some s) :
    ∃ c, AdjHyp π R c ∧
      (kAdj π ceil g pre R r = .zero → validR π (combine g pre .zero P r.first) = true → c = .zero) ∧
      (c = kAdj π ceil g pre R r ∨ ∃ d, WNF d ∧ c = oadd d (kAdj π ceil g pre R r)) ∧
      ((s = .app ceil g pre R r P c ∧
          ∀ q, argR? π = some q → Lt q (approx pre P (oadd c (r.first)))) ∨
        (s = .shift (.app ceil g pre R r P c) ∧ canonSecondValid π ceil g pre R r P c = true)) := by
  have hπF := ht.psi.piF
  have hX := ht.psi.aF
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hX
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hR0 : R ≠ .zero := fun e => by
    have h1 := hRN.2
    rw [e] at h1
    cases h1
  have hPlt : ltB P R = true := ltB_iff.mpr S.hPR
  have hA : ∀ c, WNF c → WNF (approx pre P (oadd c (r.first))) := fun c hc =>
    wnf_oadd hpreF (wnf_nsum (wnf_oadd hc hx0) S.hPF)
  unfold mkApp at h
  rw [hg.tgt] at h
  dsimp only at h
  rw [ite_eq_right (by simp [hPlt])] at h
  generalize hkd : kAdj π ceil g pre R r = k at h hk
  have hk0 : k = .zero → k = .zero := id
  cases htl : tailRaw (argR? π) pre with
  | none =>
    rw [htl] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨k, hk, fun hn _ => hk0 hn, Or.inl rfl, Or.inl ⟨rfl, fun q hq => ?_⟩⟩
    have h1 := lt_pre_of_tail_none hπF hq htl hX hsum (arg_lt_of_psi ht hq)
    exact lt_of_lt_of_leY (wnf_of_argR hπF hq) hpreF (hA _ hk.hF) h1
      (le_oadd_left hpreF (wnf_nsum (wnf_oadd hk.hF hx0) S.hPF))
  | some rt =>
    rw [htl] at h
    dsimp only at h
    obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hπF htl
    by_cases hle : leB R rt = true
    · rw [ite_eq_left hle] at h
      cases h
    rw [ite_eq_right hle] at h
    have hrtR : Lt rt R := by
      apply lt_of_gtY hRN.1 hrtF
      rw [leB_iff] at hle
      simpa using hle
    by_cases hv0 : validR π (combine g pre k P (r.first)) = true
    · rw [ite_eq_left hv0] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨k, hk, fun hn _ => hk0 hn, Or.inl rfl, Or.inl ⟨rfl, fun q' hq' => ?_⟩⟩
      rw [← hg.comb]
      exact validR_lt hv0 hq'
    rw [ite_eq_right hv0] at h
    by_cases hs2 : canonSecondValid π ceil g pre R r P k = true
    · rw [ite_eq_left hs2] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨k, hk, fun hn _ => hk0 hn, Or.inl rfl, Or.inr ⟨rfl, hs2⟩⟩
    rw [ite_eq_right hs2] at h
    simp only [Option.some.injEq] at h
    subst h
    have hqC : ∀ g' d, WNF d → Le d π → inC π g' d = true → ∀ u, u ∈ summands rt → inC u g' d = true :=
      fun g' d hd hle' hC u hu =>
        inC_of_mem_summands (wnf_of_argR hπF hq) (arg_of_inC hq hC (not_lt_of_leY hd hπF hle')).1
          (by rw [hsq]; exact List.mem_append_right _ hu)
    have hrtN := nfl_summands hrtF
    have hkn : k = .zero → validR π (combine g pre .zero P (r.first)) = true → False :=
      fun hn e => hv0 (by rw [hk0 hn]; exact e)
    rcases adjC_spec π (fun c => combine g pre (oadd c k) P (r.first)) rt with ⟨j, hj, hv⟩ | hj
    · obtain ⟨hT, hle'⟩ := ofSummands_take_le hrtN j
      rw [ofSummands_summands rt hrtF] at hle'
      generalize adjC π (fun c => combine g pre (oadd c k) P (r.first)) rt = c at hj hv
      have hcF : WNF c := by
        rw [hj]
        exact wnf_ofSummands hT
      refine ⟨oadd c k, ⟨wnf_oadd hcF hk.hF, ?_, fun g' d hd hdπ hC => ?_⟩, fun hn e => absurd e (hkn hn),
        Or.inr ⟨c, hcF, rfl⟩, Or.inl ⟨rfl, fun q' hq' => ?_⟩⟩
      · refine oadd_lt_prin hcF hk.hF hRN.2 ?_ hk.hR
        rw [hj]
        exact lt_of_le_of_ltY (wnf_ofSummands hT) hrtF hRN.1 hle' hrtR
      · refine inC_oadd hcF hk.hF ?_ (hk.hU g' d hd hdπ hC)
        rw [hj, inC_ofSummands]
        intro u hu
        exact hqC g' d hd hdπ hC u (List.mem_of_mem_take hu)
      · have := validR_lt hv hq'
        rwa [hg.comb] at this
    · generalize adjC π (fun c => combine g pre (oadd c k) P (r.first)) rt = c at hj
      subst hj
      have hsF : WNF (sc rt) := succT_WNF hrtF
      have hRns : ¬ isSucc R = true := by
        rw [isSucc_principal hRN.2]
        simpa using hR1
      have hsR : Lt (sc rt) R := succT_lt_of_not_succ hrtF hRN.1 hRns hrtR
      have hcF := wnf_oadd hsF hk.hF
      have hcR : Lt (oadd (sc rt) k) R := oadd_lt_prin hsF hk.hF hRN.2 hsR hk.hR
      refine ⟨oadd (sc rt) k, ⟨hcF, hcR, fun g' d hd hdπ hC => ?_⟩, fun hn e => absurd e (hkn hn),
        Or.inr ⟨sc rt, hsF, rfl⟩, Or.inl ⟨rfl, fun q' hq' => ?_⟩⟩
      · exact inC_oadd hsF hk.hF (inC_succT ((inC_iff_summands hrtF).mpr (hqC g' d hd hdπ hC)))
          (hk.hU g' d hd hdπ hC)
      · rw [hq] at hq'
        simp only [Option.some.injEq] at hq'
        subst hq'
        have hxF := wnf_oadd hcF hx0
        have hyF := wnf_nsum hxF S.hPF
        have hxR : Lt (oadd (oadd (sc rt) k) (r.first)) R := oadd_lt_prin hcF hx0 hRN.2 hcR hx0R
        have hyR := nsum_lt_prin hxF S.hPF hRN.2 hxR S.hPR
        have h1 : Lt rt (sc rt) := lt_succT rt
        have h2 : Le (sc rt) (nsum (oadd (oadd (sc rt) k) (r.first)) P) :=
          le_transY hsF hcF hyF (le_oadd_left hsF hk.hF)
            (le_transY hcF hxF hyF (le_oadd_left hcF hx0) (le_nsum_left hxF S.hPF))
        exact lt_oadd_of_tail hN hsq hyF hyR (lt_of_lt_of_leY hrtF hsF hyF h1 h2)

end RTKA.Fund
