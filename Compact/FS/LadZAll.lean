import Compact.FS.LadSeedDiag

/-! 一般の目標の z 側：崩壊 `w = Ψ^0_π(W)`（`W` は極限）の 0 番目の場合分け。

* `le_psi_of_fr`：`A ≤ V` で `A` の前線が全て `Ψ^0_π(V)` 未満なら `Ψ^0_π(A) ≤ Ψ^0_π(V)`（閉包の所属を降下列で
  なく前線の評価から出す。種つきの列では `A` の前線は種以下なので、こちらが使いやすい）。
* `plain_V_gen`：素の近似（調整 `c`・K の対角化の一つずらしを含む）の 0 番目 `Ψ^0_π(V)` は `W[0] ≤ V < W`。
* `limit_first_cases`・`zcase_gen_lim`：前線の最大 `p` が素の近似の 0 番目未満なら `w[0]` はそれ、等しければ
  `w[0]` は `p` より大きい（隙間）、大きければ `w[0]` は種 `p` の挿入（`insertAtL`）の 0 番目。 -/

namespace RTKA.Fund

open Tm W

/-- 前線による崩壊の比較 -/
theorem le_psi_of_fr {π A V : Tm} (hy : WNF (.Psi .zero π A)) (hq : WNF (.Psi .zero π V))
    (hAV : Le A V) (hfr : ∀ f, f ∈ fr π A → Lt f (.Psi .zero π V)) :
    Le (.Psi .zero π A) (.Psi .zero π V) := by
  have hAF := hy.psi.aF
  have hπF := hy.psi.piF
  have hVF := hq.psi.aF
  refine le_psi_of_inC hy hq hAV ?_
  exact inC_of_fr_lt hAF hπF hq hAF hVF hy.psi.Ca (Or.inr (lt_psi_targetY hq)) hAV hfr

/-- 素の近似の 0 番目の引数 `V`：`W[0] ≤ V < W` -/
theorem plain_V_gen {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true) :
    ∃ V, ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V ∧ WNF (.Psi .zero π V) ∧ Le (fund W .zero) V ∧ Lt V W := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info W).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info W).sums := ⟨_, rfl⟩
  have hr : lastS (info W).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums W)
  have hsum : summands W = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hW0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreN := nfl_append_left hNs
  have hpreF := wnf_ofSummands hpreN
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands W).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have hW0e := fund_of_summands_last pre hWF hsum
  have hfRF := fund_wnf hRN.1 WNF.zero
  cases h0 : mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero .zero with
  | none => exact absurd h0 (mkApp_plain_ne_none hWF hW0 hw.psi π _)
  | some s0 =>
    have hfw := plain_first_wnf hw hW0 hs h0
    rw [← hpre_def, ← hR_def, hr] at h0
    simp only [Option.getD_some]
    have hRI := seqI_all R hRN.1
    obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
    have hk := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
      fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
    have hsum' : summands W = pre ++ R :: [] := hsum
    obtain ⟨c, adj, -, -, ⟨rfl, hval⟩ | ⟨rfl, hcsv⟩⟩ :=
      mkApp_psi (genPsi0 π) hw hsum' (seed_zero hw.psi.tgt.ne_zero hR0) hR1 hx0F hx0R hk h0
    · -- 素の近似そのもの（0 番目の調整 `k'` は `c` か `adjCut`）
      obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 π π pre R (info R).seq .zero c
      obtain ⟨hxF, hRx, -⟩ := first_x_spec hRN.1 hd0 hd1 adj.hF WNF.zero hxd
      obtain ⟨adj', -⟩ := first_adj hw hsum' (seed_zero hw.psi.tgt.ne_zero hR0) hR1 adj
        (fun σ hd q hq => by have := hval q hq; rwa [first_of_big hd] at this) hk'
      have hxR : Lt x R := first_x_lt hRN.1 hd0 hd1 adj.hF WNF.zero hxd
      have hkx : WNF (oadd k' x) := wnf_oadd adj'.hF hxF
      have hVe : combine (.psi0 π) pre k' .zero x = oadd (ofSummands pre) (oadd k' x) := by
        show oadd (ofSummands pre) (nsum (oadd k' x) .zero) = _
        rw [nsum_zero _ hkx]
      refine ⟨_, hx, hx ▸ hfw.1, ?_, ?_⟩
      · rw [hW0e, hVe]
        exact oadd_le_oadd hpreF hfRF hkx (le_transY hfRF hxF hkx hRx (le_oadd_right adj'.hF hxF))
      · rw [hVe, eq_oadd_last hWF hsum]
        exact oadd_lt_oadd hpreF hkx hRN.1 (oadd_lt_prin adj'.hF hxF hRN.2 adj'.hR hxR)
    · -- K の対角化を一つずらしたもの
      obtain ⟨m, hd, hlt, hcan, -⟩ := canonSecond_spec hcsv
      obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
      have hRG : BigGap R (.K m) (info R).seq := by
        have h := seqI_all R hRN.1
        unfold SeqI at h
        rw [hd] at h
        exact h.2.1 hRN.2
      have hm : 1 ≤ m := hU.hσF.k
      have hKF := WNF.K' hm
      have hπK : Lt π (.K m) := by
        have hle : Le π (.K m) := le_of_not_ltY hKF hπ fun h => by rw [ltB_iff.mpr h] at hlt; cases hlt
        rcases hle with e | h
        · exfalso
          have ht := hw.psi.tgt
          rw [e] at ht
          rcases ht with ⟨c', h', -⟩ | ⟨m', q, h'⟩ | ⟨ζ, κ, b, h', -⟩ <;> cases h'
        · exact h
      obtain ⟨hGF, hGK, -⟩ := start_spec hm adj.hF WNF.zero
      have hT : Lt (oadd (ofSummands pre) R) (succK m) := by
        rw [canonK_psi (genPsi0 π)] at hcan
        have h1 : ¬ leB (succK m) (oadd (ofSummands pre) R) = true := by
          intro h
          have h2 : kOld m pre R = true := h
          rw [h2] at hcan
          cases hcan
        refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hRN.1) ?_
        rw [leB_iff] at h1
        simpa using h1
      have H : KCanon m W pre [] R (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) :=
        ⟨hm, hWF, inC_mono_d hπ hKF (Or.inr hπK) hWF hw.psi.Ca, hsum', ⟨hU, hRG⟩, hT, hGF, hGK⟩
      have hx1F := H.x_F 1
      have hx1R : Lt ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) R :=
        H.hxR (H.tower 1).1 (H.tower 1).2
      have hkx : WNF (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1))) :=
        wnf_oadd adj.hF hx1F
      have hfirst : (SeqD.shift (.app π (.psi0 π) pre R (info R).seq .zero c)).first =
          .Psi .zero π (oadd (ofSummands pre)
            (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)))) := by
        have hdt : (SeqD.shift (.app π (.psi0 π) pre R (info R).seq .zero c)).dom = .omega := by
          show (SeqD.app π (.psi0 π) pre R (info R).seq .zero c).dom = .omega
          simp only [SeqD.dom, hd, hlt]
          rfl
        unfold SeqD.first
        rw [hdt]
        show (SeqD.app π (.psi0 π) pre R (info R).seq .zero c).nat (0 + 1) = _
        rw [app_nat_bigS hd hlt (0 + 1) (Or.inr (Nat.succ_ne_zero 0)), gam_canon hcan, argOf_canon hcan,
          seedN_zero]
        show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c _) .zero)) = _
        rw [nsum_zero _ hkx]
      have hfw1 := hfw.1
      rw [hfirst] at hfw1
      refine ⟨_, hfirst, hfw1, ?_, ?_⟩
      · -- `R[0] ≤ R[γ_0] < R[γ_1]`
        have hR0e : fund R .zero = (info R).seq.big .zero := by
          rw [fund_zero_first hd0 hd1, first_of_big hd]
        have h01 : Le ((info R).seq.big .zero) ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) := by
          refine le_transY (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 (H.x_F 0) hx1F ?_
            (Or.inr (H.x_mono 0))
          show Le ((info R).seq.big .zero) ((info R).seq.big (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero))
          rcases zero_le (kStart m (oadd (ofSummands pre) R) (.psi0 π) c .zero) with e | h
          · rw [← e]
            exact Or.inl rfl
          · exact Or.inr (hU.good.2 _ _ WNF.zero hGF h hGK)
        rw [hW0e, hR0e]
        exact oadd_le_oadd hpreF (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 hkx
          (le_transY (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 hx1F hkx h01 (le_oadd_right adj.hF hx1F))
      · rw [eq_oadd_last hWF hsum]
        exact oadd_lt_oadd hpreF hkx hRN.1 (oadd_lt_prin adj.hF hx1F hRN.2 adj.hR hx1R)

/-- `ψ` の生成の `mkApp` の出力の 0 番目：`Ψ^0_π(pre ⊕ ((k ⊕ x) # P))`、`R[0] ≤ x`、`k ⊕ x < R` -/
theorem app_first_gen {π X P : Tm} {pre rest : List Tm} {R : Tm} {s : SeqD}
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ R :: rest) (S : SeedHyp π X P R) (hR1 : R ≠ .one)
    (h : mkApp π (.psi0 π) pre R (info R).seq P .zero = some s) :
    ∃ k x Q, (Q = P ∨ (Q = .zero ∧ Lt (fund R .zero) x ∧ ∃ H z, summands (oadd k x) = H ++ [z] ∧ Lt P z)) ∧
      s.first = .Psi .zero π (oadd (ofSummands pre) (nsum (oadd k x) Q)) ∧
      WNF k ∧ WNF x ∧ Le (fund R .zero) x ∧ Lt (oadd k x) R := by
  have hXF := ht.psi.aF
  have hπ := ht.psi.piF
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hRI := seqI_all R hRN.1
  obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
  have hk := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  obtain ⟨c, adj, -, -, ⟨rfl, hval⟩ | ⟨rfl, hcsv⟩⟩ := mkApp_psi (genPsi0 π) ht hsum S hR1 hx0F hx0R hk h
  · obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 π π pre R (info R).seq P c
    obtain ⟨hxF, hRx, -⟩ := first_x_spec hRN.1 hd0 hd1 adj.hF S.hPF hxd
    obtain ⟨adj', -⟩ := first_adj ht hsum S hR1 adj
      (fun σ hd q hq => by have := hval q hq; rwa [first_of_big hd] at this) hk'
    have hxR : Lt x R := first_x_lt hRN.1 hd0 hd1 adj.hF S.hPF hxd
    exact ⟨k', x, P, Or.inl rfl, hx, adj'.hF, hxF, hRx, oadd_lt_prin adj'.hF hxF hRN.2 adj'.hR hxR⟩
  · obtain ⟨m, hd, hlt, hcan, -⟩ := canonSecond_spec hcsv
    obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
    have hRG : BigGap R (.K m) (info R).seq := by
      have h := seqI_all R hRN.1
      unfold SeqI at h
      rw [hd] at h
      exact h.2.1 hRN.2
    have hm : 1 ≤ m := hU.hσF.k
    have hKF := WNF.K' hm
    have hπK : Lt π (.K m) := by
      have hle : Le π (.K m) := le_of_not_ltY hKF hπ fun h => by rw [ltB_iff.mpr h] at hlt; cases hlt
      rcases hle with e | h
      · exfalso
        have ht' := ht.psi.tgt
        rw [e] at ht'
        rcases ht' with ⟨c', h', -⟩ | ⟨m', q, h'⟩ | ⟨ζ, κ, b, h', -⟩ <;> cases h'
      · exact h
    obtain ⟨hGF, hGK, -⟩ := start_spec hm adj.hF S.hPF
    have hT : Lt (oadd (ofSummands pre) R) (succK m) := by
      rw [canonK_psi (genPsi0 π)] at hcan
      have h1 : ¬ leB (succK m) (oadd (ofSummands pre) R) = true := by
        intro h
        have h2 : kOld m pre R = true := h
        rw [h2] at hcan
        cases hcan
      refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hRN.1) ?_
      rw [leB_iff] at h1
      simpa using h1
    have H : KCanon m X pre rest R (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) :=
      ⟨hm, hXF, inC_mono_d hπ hKF (Or.inr hπK) hXF ht.psi.Ca, hsum, ⟨hU, hRG⟩, hT, hGF, hGK⟩
    have hx1F := H.x_F 1
    have hx1R : Lt ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1)) R :=
      H.hxR (H.tower 1).1 (H.tower 1).2
    have hfirst : (SeqD.shift (.app π (.psi0 π) pre R (info R).seq P c)).first =
        .Psi .zero π (oadd (ofSummands pre)
          (nsum (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1)))
            (seedN π (.K m) (.psi0 π) pre R (info R).seq c P))) := by
      have hdt : (SeqD.shift (.app π (.psi0 π) pre R (info R).seq P c)).dom = .omega := by
        show (SeqD.app π (.psi0 π) pre R (info R).seq P c).dom = .omega
        simp only [SeqD.dom, hd, hlt]
        rfl
      unfold SeqD.first
      rw [hdt]
      show (SeqD.app π (.psi0 π) pre R (info R).seq P c).nat (0 + 1) = _
      rw [app_nat_bigS hd hlt (0 + 1) (Or.inr (Nat.succ_ne_zero 0)), gam_canon hcan, argOf_canon hcan]
      rfl
    have hR0e : fund R .zero = (info R).seq.big .zero := by
      rw [fund_zero_first hd0 hd1, first_of_big hd]
    have hQ : seedN π (.K m) (.psi0 π) pre R (info R).seq c P = P ∨
        (seedN π (.K m) (.psi0 π) pre R (info R).seq c P = .zero ∧
          Lt (fund R .zero) ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1)) ∧
          ∃ H z, summands (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1))) = H ++ [z] ∧
            Lt P z) := by
      by_cases hsP : seedN π (.K m) (.psi0 π) pre R (info R).seq c P = P
      · exact Or.inl hsP
      right
      have hs0 : seedN π (.K m) (.psi0 π) pre R (info R).seq c P = .zero := by
        rcases seedN_cases π (.K m) (.psi0 π) pre R (info R).seq c P with h | h
        · exact absurd h hsP
        · exact h
      have hGP : kStart m (oadd (ofSummands pre) R) (.psi0 π) c P = P := by
        have h := (seedN_eq_zero hsP).2
        rwa [gam_canon hcan 0] at h
      have hPG : Le P (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) := by rw [hGP]; exact Or.inl rfl
      obtain ⟨h1F, h1K⟩ := H.tower 1
      have hG1 : Lt (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) := H.mono 0
      obtain ⟨a1, ha1⟩ := kTow_succ_xi m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 0
      have hpr : isPrincipal (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) = true := by rw [ha1]; rfl
      have h0s : inC (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) .zero
          (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) = false := by rw [ha1]; exact inC_self_xi _ _
      obtain ⟨Hl, z, hsz, hηz⟩ := hU.tl _ h1F h1K hpr h0s
      obtain ⟨H', hsz'⟩ := tl_oadd_gen adj.hF hx1F hsz
      have hzF : WNF z := (summands_WNF _ hx1F z (by rw [hsz]; simp)).1
      have h01 : Lt .zero (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) :=
        lt_of_le_of_ltY WNF.zero hGF h1F (zero_le _) hG1
      refine ⟨hs0, ?_, H', z, hsz', ?_⟩
      · rw [hR0e]
        exact hU.good.2 .zero _ WNF.zero h1F h01 h1K
      · exact lt_of_le_of_ltY S.hPF hGF hzF hPG (lt_of_lt_of_leY hGF h1F hzF hG1 hηz)
    refine ⟨c, _, _, hQ, hfirst, adj.hF, hx1F, ?_, oadd_lt_prin adj.hF hx1F hRN.2 adj.hR hx1R⟩
    rw [hR0e]
    refine le_transY (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 (H.x_F 0) hx1F ?_ (Or.inr (H.x_mono 0))
    show Le ((info R).seq.big .zero) ((info R).seq.big (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P))
    rcases zero_le (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) with e | h
    · rw [← e]
      exact Or.inl rfl
    · exact Or.inr (hU.good.2 _ _ WNF.zero hGF h hGK)

/-- `tailRaw` の仕様：`q` の加数は `pre` で始まり、残りが `rt` -/
theorem tailRaw_spec {q rt : Tm} {pre : List Tm} (hq : WNF q) (h : tailRaw (some q) pre = some rt) :
    summands q = pre ++ summands rt := by
  unfold tailRaw at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    have hN := nfl_summands hq
    rw [summands_ofSummands _ fun x hx => (hN.1 x (List.mem_of_mem_drop hx)).2]
    have e := List.take_append_drop pre.length (summands q)
    rw [hc.2] at e
    exact e.symm
  · cases h

/-- 種 `p` の挿入の 0 番目の形（一般の目標）：加数が全て `p` 以下か、`p` より大きい最後の加数 `RW` で
    `W = HW ⊕ RW ⊕ LW` と分けて、Mahlo 添字に `p` を持てる（`idxOK`）か、`HW ⊕ RW` が目標の引数の下限以下か、
    `w[0] = Ψ^0_π(HW ⊕ ((k ⊕ x) # p))`（`RW[0] ≤ x`、`k ⊕ x < RW`） -/
theorem ins_form_gen {π W p : Tm} (hw : WNF (.Psi .zero π W)) (hpF : WNF p) (hp0 : p ≠ .zero)
    (hps : ¬ isSucc p = true) (hpπ : Lt p π) :
    (∀ s, s ∈ summands W → Le s p) ∨
    ∃ HW RW LW, summands W = HW ++ RW :: LW ∧ Lt p RW ∧ (∀ s, s ∈ LW → Le s p) ∧
      (idxOK π p = true ∨
        (∃ q, argR? π = some q ∧ Le (oadd (ofSummands HW) RW) q) ∨
        ∃ k x Q, (Q = p ∨ (Q = .zero ∧ Lt (fund RW .zero) x ∧ ∃ H z, summands (oadd k x) = H ++ [z] ∧ Lt p z)) ∧
          (insertAtL π (info π).fam π p (info W).sums).first =
            .Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) Q)) ∧
          WNF k ∧ WNF x ∧ Le (fund RW .zero) x ∧ Lt (oadd k x) RW) := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  unfold insertAtL
  cases hsp : splitGtD p (info W).sums with
  | none =>
    left
    intro s hs
    have hN := nfl_summands hWF
    rw [← info_sums_fst W] at hs hN
    cases hxs : (info W).sums with
    | nil => rw [hxs] at hs; cases hs
    | cons q ys =>
      rw [hxs] at hsp hs hN
      have h0 := splitGtD_none_head hsp
      have hqF := (hN.1 q.1 List.mem_cons_self).1
      have hqp : Le q.1 p := le_of_not_ltY hpF hqF fun h => by rw [ltB_iff.mpr h] at h0; cases h0
      exact le_transY (hN.1 s hs).1 hqF hpF (le_head_mem hN hs) hqp
  | some q =>
    obtain ⟨HW, RW, rW⟩ := q
    right
    obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hWF ⟨[], by simp⟩ hsp
    subst hr
    have hNs : NFL (HW ++ RW :: rest) := hsum ▸ nfl_summands hWF
    have hRN := hNs.1 RW (List.mem_append_right _ List.mem_cons_self)
    have hHWN := nfl_append_left hNs
    have hR1 : RW ≠ .one := fun e => by
      rw [e] at hpR
      exact hp0 (lt_oneY hpF hpR)
    have hrest : ∀ s, s ∈ rest → Le s p := splitGtD_rest_le hsp hNs (by rw [info_sums_fst W]; exact hsum) hpF
    refine ⟨HW, RW, rest, hsum, hpR, hrest, ?_⟩
    dsimp only
    by_cases hC : (!ltB p (lastT (info W).sums) && idxOK π p) = true
    · left
      simp only [Bool.and_eq_true] at hC
      exact hC.2
    · rw [ite_eq_right hC]
      cases hm : mkApp π (.psi0 π) HW RW (info RW).seq p .zero with
      | none =>
        right; left
        unfold mkApp at hm
        have hpRb : ltB p RW = true := ltB_iff.mpr hpR
        simp only [ne_eq, hp0, not_false_eq_true, hpRb, Bool.true_eq_false, and_false, ↓reduceIte,
          Gen.tgt?] at hm
        cases hra : argR? π with
        | none =>
          rw [hra] at hm
          simp [tailRaw] at hm
        | some q =>
          rw [hra] at hm
          cases htr : tailRaw (some q) HW with
          | none => rw [htr] at hm; simp at hm
          | some rt =>
            rw [htr] at hm
            simp only at hm
            by_cases hle : leB RW rt = true
            · refine ⟨q, rfl, ?_⟩
              have hqF := wnf_of_argR hπ hra
              have hsq := tailRaw_spec hqF htr
              have hsHR : summands (oadd (ofSummands HW) RW) = HW ++ [RW] := by
                rw [summands_oadd_le hHWN hRN.1 fun s hs u hu => by
                  rw [summands_principal hRN.2, List.mem_singleton] at hu
                  rw [hu]
                  exact le_of_ne_gtY hRN.1 (hHWN.1 s hs).1 (le_of_nfl_append hNs s hs), summands_principal hRN.2]
              apply le_of_ne_gtY (wnf_oadd (wnf_ofSummands hHWN) hRN.1) hqF
              rw [cmp_eq, hsHR, hsq, cmpList_append_same]
              have := leB_iff.mp hle
              rwa [cmp_eq, summands_principal hRN.2] at this
            · rw [ite_eq_right hle] at hm
              split at hm <;> (try split at hm) <;> cases hm
      | some s =>
        right; right
        have S : SeedHyp π W p RW := ⟨hpF, hpR, hpπ, hps⟩
        exact app_first_gen hw hsum S hR1 hm

/-- 素の近似の 0 番目の引数の分解：`V = pre ⊕ (k ⊕ x)`、`R[0] ≤ x`、`k ⊕ x < R`（`pre`・`R` は `W` の加数） -/
theorem plain_dec {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true) {V : Tm}
    (hVe : ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V) :
    ∃ k x, V = oadd (ofSummands (preT (info W).sums)) (oadd k x) ∧ WNF k ∧ WNF x ∧
      Le (fund (lastT (info W).sums) .zero) x ∧ Lt (oadd k x) (lastT (info W).sums) := by
  have hWF := hw.psi.aF
  have hsum : summands W = preT (info W).sums ++ [lastT (info W).sums] := summands_pre_last hW0
  have hr : lastS (info W).sums = (info (lastT (info W).sums)).seq := lastS_coh (coh_sums W)
  have hNs : NFL (preT (info W).sums ++ lastT (info W).sums :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 _ (List.mem_append_right _ List.mem_cons_self)
  have hR1 : lastT (info W).sums ≠ .one := by
    intro e
    apply hs
    show (summands W).getLast? == some one
    rw [hsum, e]
    simp
  have hR0 : lastT (info W).sums ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  cases h0 : mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero .zero with
  | none => exact absurd h0 (mkApp_plain_ne_none hWF hW0 hw.psi π _)
  | some s0 =>
    rw [h0] at hVe
    simp only [Option.getD_some] at hVe
    rw [hr] at h0
    obtain ⟨k, x, Q, hQ, hx, hkF, hxF, hRx, hkxR⟩ :=
      app_first_gen hw (rest := []) hsum (seed_zero hw.psi.tgt.ne_zero hR0) hR1 h0
    have hQ0 : Q = .zero := by rcases hQ with h | ⟨h, -⟩ <;> exact h
    rw [hx] at hVe
    injection hVe with _ _ hV
    refine ⟨k, x, ?_, hkF, hxF, hRx, hkxR⟩
    rw [← hV, hQ0, nsum_zero _ (wnf_oadd hkF hxF)]


/-- 極限の引数の z 側の場合分け（一般の目標）：素の近似の 0 番目 `q = Ψ^0_π(V)`（`W[0] ≤ V < W`）について、
    前線が全て `q` 以下で `q ≤ w[0]` か、前線の最大 `p` が `q` より大きく `w[0]` は種 `p` の挿入の 0 番目 -/
theorem zcase_gen_lim {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true) :
    ∃ V, WNF (.Psi .zero π V) ∧ Le (fund W .zero) V ∧ Lt V W ∧
      (∃ k x, V = oadd (ofSummands (preT (info W).sums)) (oadd k x) ∧ WNF k ∧ WNF x ∧
        Le (fund (lastT (info W).sums) .zero) x ∧ Lt (oadd k x) (lastT (info W).sums)) ∧
      ((Le (.Psi .zero π V) (fund (.Psi .zero π W) .zero) ∧ ∀ f, f ∈ fr π W → Le f (.Psi .zero π V)) ∨
        ∃ p, p ∈ fr π W ∧ (∀ f, f ∈ fr π W → Le f p) ∧ Lt (.Psi .zero π V) p ∧
          Lt p (fund (.Psi .zero π W) .zero) ∧
          fund (.Psi .zero π W) .zero = (insertAtL π (info π).fam π p (info W).sums).first) := by
  obtain ⟨V, hVe, hqF, hle, hVW⟩ := plain_V_gen hw hW0 hs
  refine ⟨V, hqF, hle, hVW, plain_dec hw hW0 hs hVe, ?_⟩
  have hWF := hw.psi.aF
  have hfrW : ∀ f, f ∈ frB π W → WNF f := fun f hf => by
    rw [frB_eq_fr] at hf
    exact hWF.of_mem_subs (fr_spec hf).1
  have e0 : fund (.Psi .zero π W) .zero = (limitSeq π (info π).fam π W (info W).sums none).first := by
    rw [fund_psi0_first hw, cs_lim hw hW0 hs]
  generalize hs0 : (mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
    .zero).getD .none = s0 at hVe
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  cases hm : maxL (frB π W) with
  | none =>
    left
    have e1 : fund (.Psi .zero π W) .zero = s0.first := by
      rw [e0]
      unfold limitSeq
      dsimp only
      rw [hs0, hmo, hm]
    rw [e1, hVe]
    refine ⟨Or.inl rfl, fun f hf => ?_⟩
    rw [← frB_eq_fr, maxL_none hm] at hf
    cases hf
  | some p =>
    have hpm : p ∈ fr π W := by
      have := maxL_mem hm
      rwa [frB_eq_fr] at this
    have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
    have hfp : ∀ f, f ∈ fr π W → Le f p := fun f hf =>
      le_maxL hfrW hm (by rw [frB_eq_fr]; exact hf)
    have hpw : Lt p (fund (.Psi .zero π W) .zero) := fr_lt_fund0 hw hpm
    by_cases h1 : ltB p s0.first = true
    · -- 素の近似：前線は全て 0 番目未満
      left
      have e1 : fund (.Psi .zero π W) .zero = s0.first := by
        rw [e0]
        unfold limitSeq
        dsimp only
        rw [hs0, hmo, hm]
        dsimp only
        rw [ite_eq_left h1]
      have hpq : Lt p (.Psi .zero π V) := by
        rw [hVe] at h1
        exact ltB_iff.mp h1
      rw [e1, hVe]
      exact ⟨Or.inl rfl, fun f hf => le_transY (hWF.of_mem_subs (fr_spec hf).1) hpF hqF (hfp f hf) (Or.inr hpq)⟩
    · by_cases h2 : s0.first = p
      · -- 一つずらした素の近似：`w[0]` は前線の最大 `p = q` より大きい
        left
        have hpq : p = .Psi .zero π V := by rw [← h2, hVe]
        refine ⟨Or.inr (hpq ▸ hpw), fun f hf => ?_⟩
        rw [← hpq]
        exact hfp f hf
      · -- 種の挿入
        right
        have hqp : Lt (.Psi .zero π V) p := by
          rw [hVe] at h1 h2
          rcases le_of_not_ltY hpF hqF (fun h => h1 (ltB_iff.mpr h)) with e | h
          · exact absurd e h2
          · exact h
        refine ⟨p, hpm, hfp, hqp, hpw, ?_⟩
        rw [e0]
        unfold limitSeq
        dsimp only
        rw [hs0, hmo, hm]
        dsimp only
        rw [ite_eq_right h1, ite_eq_right h2]


/-- 種を足さない挿入の近似（K の正準な塔で種が始点に吸収される場合）：`B ≤ HW ⊕ RW[0]`、`RW[0] < x`、
    `k ⊕ x` の最後の加数 `z` が種 `p ≥ P` より大きいなら `B # P ≤ HW ⊕ (k ⊕ x)` -/
theorem seed0_ins_le {H HW Hz : List Tm} {r P p k x RW z : Tm}
    (hBF : WNF (oadd (ofSummands H) r)) (hPF : WNF P) (hPp : isPrincipal P = true) (hpF : WNF p)
    (hHWF : WNF (ofSummands HW)) (hkF : WNF k) (hxF : WNF x) (hR0F : WNF (fund RW .zero))
    (hBle : Le (oadd (ofSummands H) r) (oadd (ofSummands HW) (fund RW .zero)))
    (hRx0 : Lt (fund RW .zero) x) (hsz : summands (oadd k x) = Hz ++ [z]) (hPle : Le P p) (hpz : Lt p z) :
    Le (nsum (oadd (ofSummands H) r) P) (oadd (ofSummands HW) (nsum (oadd k x) .zero)) := by
  have hkx := wnf_oadd hkF hxF
  rw [nsum_zero _ hkx]
  have hDF := wnf_oadd hHWF hkx
  obtain ⟨H', hsD⟩ := tl_oadd_gen hHWF hkx hsz
  have hzF : WNF z := (summands_WNF _ hDF z (by rw [hsD]; simp)).1
  have hR0x : Lt (oadd (ofSummands HW) (fund RW .zero)) (oadd (ofSummands HW) (oadd k x)) :=
    lt_of_lt_of_leY (wnf_oadd hHWF hR0F) (wnf_oadd hHWF hxF) hDF (oadd_lt_oadd hHWF hR0F hxF hRx0)
      (oadd_le_oadd hHWF hxF hkx (le_oadd_right hkF hxF))
  refine Or.inr (nsum_lt_last hBF hPF hDF hsD ?_ (lt_of_le_of_ltY hBF (wnf_oadd hHWF hR0F) hDF hBle hR0x))
  intro u hu
  rw [summands_principal hPp, List.mem_singleton] at hu
  rw [hu]
  exact lt_of_le_of_ltY hPF hpF hzF hPle hpz

end RTKA.Fund
