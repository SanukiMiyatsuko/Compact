import Compact.FS.LadIdxG

/-! 塞がった列の床（`DeadFloor`）の `ζ = P`、`c` が後者の場合。

* 底 `Ψ^0_T(c+1)`（`T = Ψ^P_π(c)`）の列は `insertAtM` → `deadSeqM` の後者の分岐 → 添字の閉包
  `.app T (.idx π (pred c)) pre R r P 0`（`m(π)` の `P` より大きい加数での分割）。
* その 0 番目は `Ψ^ι_π(pred c)` で、`ι` は種 `P` を見える形で含む（`ι ∈ C(g, d)` なら `P ∈ C(g, d)`）。
* `P ∉ C(Y, P)` から `ι ∉ C(Y, P)`、したがって `P ≤ ι` と `P < Ψ^ι_π(pred c)`。`A ≤ pred c` と合わせて
  `y = Ψ^P_π(A) ≤ Ψ^ι_π(pred c)`。 -/

namespace RTKA.Fund

open Tm W

/-- 標準形の `Ψ^ξ_π(X)` では、目標の引数 `r` は `X` 未満（`lt_argR` の添字が一般の形） -/
theorem lt_argR_gen {ξ π X r : Tm} (hP : PsiNF ξ π X) (hr : argR? π = some r) : Lt r X := by
  have h := hP.Cpi
  cases π with
  | Xi m q =>
    simp only [argR?, Option.some.injEq] at hr; subst hr
    simp only [inC, cmp_self] at h
    simp at h
    exact h.2
  | Psi ζ κ γ =>
    simp only [argR?, Option.some.injEq] at hr; subst hr
    simp only [inC, cmp_self] at h
    simp at h
    exact h.2
  | _ => simp [argR?] at hr

/-- `π ≤ m(π)`・`P < π` なら、`m(π)` の `P` より大きい加数での分割は必ずある -/
theorem split_mi {π P : Tm} (hπF : WNF π) (hπt : IsTgt π) (hPF : WNF P) (hPπ : Lt P π)
    (hle : Le π (mi π)) :
    ∃ pre R rest, splitGtD P (info (mi π)).sums = some (pre, R, (info R).seq) ∧ Lt P R ∧
      summands (mi π) = pre ++ R :: rest := by
  have hmF : WNF (mi π) := WFY.WNF.mi hπF
  have hτp : isPrincipal π = true := hπt.principal
  have hne : splitGtD P (info (mi π)).sums ≠ none := by
    intro hn
    have hm0 : mi π ≠ .zero := by
      intro e
      rw [e] at hle
      rcases hle with e' | h
      · rw [e'] at hτp
        cases hτp
      · exact not_lt_zero _ h
    obtain ⟨a, l, hsμ⟩ := List.exists_cons_of_ne_nil (summands_ne_nil hm0)
    have e' : (info (mi π)).sums.map Prod.fst = a :: l := by
      rw [info_sums_fst]
      exact hsμ
    have hle2 : Le π a := by
      rcases hle with e | h
      · rw [← e, summands_principal hτp] at hsμ
        simp only [List.cons.injEq] at hsμ
        exact Or.inl hsμ.1
      · exact le_head_of_prin_lt hπF hτp hmF hsμ h
    have haF := ((nfl_summands hmF).1 a (by rw [hsμ]; exact List.mem_cons_self)).1
    have hpa : Lt P a := lt_of_lt_of_leY hPF hπF haF hPπ hle2
    cases hxs : (info (mi π)).sums with
    | nil =>
      rw [hxs] at e'
      cases e'
    | cons q ys =>
      rw [hxs] at e' hn
      simp only [List.map_cons, List.cons.injEq] at e'
      have h0' := splitGtD_none_head hn
      rw [e'.1, ltB_iff.mpr hpa] at h0'
      cases h0'
  obtain ⟨⟨pre, R, r⟩, h⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨L, rest, hys, hL, hpR₂, -, -⟩ := splitGtD_spec h
  have hsum₂ : summands (mi π) = pre ++ R :: rest.map Prod.fst := by
    rw [← info_sums_fst, hys, List.map_append, hL, List.map_cons]
  have hrc : r = (info R).seq := by
    have hm' : (R, r) ∈ (info (mi π)).sums := by
      rw [hys]
      simp
    exact coh_sums (mi π) (R, r) hm'
  rw [hrc] at h
  exact ⟨pre, R, _, h, ltB_iff.mp hpR₂, hsum₂⟩

/-- 塞がった挿入の後者の引数：`deadSeqM` は添字の閉包 -/
theorem deadSeqM_succ {τ ceil p Y' : Tm} {τf : Fam} {ys : DL} {pre : List Tm} {R : Tm} {r : SeqD}
    (hidx : idxOK τ p = true) (hd1 : (lastS ys).dom = .one)
    (h1 : leB τ (mOfT τ) = true) (h2 : leB τ (pred Y') = true) (h3 : validR τ (pred Y') = true)
    (hsp : splitGtD p τf.mdl = some (pre, R, r)) :
    deadSeqM τ τf ceil p Y' ys = .app ceil (.idx τ (pred Y')) pre R r p .zero := by
  unfold deadSeqM
  rw [ite_eq_left hidx]
  simp only [hd1, h1, h2, h3, Bool.and_self, ↓reduceIte, hsp]

/-- 添字の閉包の対角化の 0 番目の近似の引数：種を自然な和で含む形か、列の項 `r[P]` の形 -/
theorem argOf_idx (ceil σ π X P : Tm) (pre : List Tm) (R : Tm) (r : SeqD) :
    argOf ceil σ (.idx π X) pre R r .zero P (gam ceil σ (.idx π X) pre R r .zero P 0) =
        combine (.idx π X) pre .zero P (r.big .zero) ∨
      argOf ceil σ (.idx π X) pre R r .zero P (gam ceil σ (.idx π X) pre R r .zero P 0) =
        combine (.idx π X) pre .zero .zero (r.big P) := by
  have hc : canonK σ (.idx π X) pre R = false := by cases σ <;> rfl
  cases ho : outsideMode ceil σ (.idx π X) pre R with
  | true =>
    left
    have hg : gam ceil σ (.idx π X) pre R r .zero P 0 = .zero := by
      cases σ <;> simp [gam, hc, ho, seedOut]
    rw [hg]
    simp only [argOf, hc, ho, Bool.false_eq_true, ↓reduceIte]
  | false =>
    right
    have hg : gam ceil σ (.idx π X) pre R r .zero P 0 = P := by
      cases σ <;> simp [gam, hc, ho, seedOut]
    rw [hg]
    simp only [argOf, hc, ho, Bool.false_eq_true, ↓reduceIte, seedOut, Bool.false_and]

/-- 添字の閉包 `.app ceil (.idx π X) pre R R.seq P 0` の 0 番目は `Ψ^ι_π(X)` で、`ι ∈ C(g, d)` なら `P ∈ C(g, d)` -/
theorem app_idx_first {ceil π X P R : Tm} {pre : List Tm} (hpreF : WNF (ofSummands pre))
    (hRF : WNF R) (hRp : isPrincipal R = true) (hR1 : R ≠ .one) (hPF : WNF P) (hPc : Lt P ceil)
    (hceilF : WNF ceil) :
    ∃ ι, (SeqD.app ceil (.idx π X) pre R (info R).seq P .zero).first = .Psi ι π X ∧
      ∀ g d, WNF d → inC ι g d = true → inC P g d = true := by
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRF hRp hR1
  -- 種を自然な和で含む形
  have hform : ∀ x, WNF x → ∀ g d, inC (combine (.idx π X) pre .zero P x) g d = true →
      inC P g d = true := by
    intro x hxF g d h
    change inC (oadd (ofSummands pre) (nsum .zero (nsum P x))) g d = true at h
    have h1 := inC_of_oadd_right hpreF (wnf_nsum WNF.zero (wnf_nsum hPF hxF)) h
    rw [zero_nsum _ (wnf_nsum hPF hxF)] at h1
    exact inC_nsum_left hPF hxF h1
  cases hd : (info R).seq.dom with
  | zero => exact absurd hd hd0
  | one => exact absurd hd hd1
  | omega =>
    have hdr : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
      rw [hd] at e
      cases e
    have hRI := seqI_dom_nat hRF hd
    refine ⟨combine (.idx π X) pre .zero P ((info R).seq.nat 0), ?_,
      fun g d _ h => hform _ (hRI.1.good 0).1 g d h⟩
    rw [first_of_nat (app_dom_nat hdr), app_nat_of_not_big hdr]
    rfl
  | big σ =>
    have hRI := seqI_dom_big hRF hd
    have hσF := hRI.1.hσF
    have hσ0 : Lt .zero σ := zero_lt hRI.2.ne_zero
    cases hl : ltB σ ceil with
    | true =>
      have e : (SeqD.app ceil (.idx π X) pre R (info R).seq P .zero).dom = .big σ := by
        simp [SeqD.dom, hd, hl]
      refine ⟨combine (.idx π X) pre .zero P ((info R).seq.big .zero), ?_,
        fun g d _ h => hform _ (hRI.1.good.1 .zero WNF.zero hσ0).1 g d h⟩
      rw [first_of_big e]
      rfl
    | false =>
      have e : (SeqD.app ceil (.idx π X) pre R (info R).seq P .zero).dom = .omega := by
        simp [SeqD.dom, hd, hl]
      have hPσ : Lt P σ := lt_of_lt_of_leY hPF hceilF hσF hPc
        (le_of_not_ltY hσF hceilF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
      have hn0 : (SeqD.app ceil (.idx π X) pre R (info R).seq P .zero).nat 0 =
          .Psi (argOf ceil σ (.idx π X) pre R (info R).seq .zero P
            (gam ceil σ (.idx π X) pre R (info R).seq .zero P 0)) π X := by
        have hsc : startCut ceil σ (.idx π X) pre R (info R).seq .zero P = false := startCut_noseed rfl
        simp only [SeqD.nat, hd, hl, Bool.false_eq_true, ↓reduceIte, hsc, seedN_of_cut hsc, and_false]
        rfl
      rw [first_of_nat e, hn0]
      rcases argOf_idx ceil σ π X P pre R (info R).seq with h | h
      · rw [h]
        exact ⟨_, rfl, fun g d _ h' => hform _ (hRI.1.good.1 .zero WNF.zero hσ0).1 g d h'⟩
      · rw [h]
        refine ⟨_, rfl, fun g d hdF h' => ?_⟩
        have hbF := (hRI.1.good.1 P hPF hPσ).1
        change inC (oadd (ofSummands pre) (nsum .zero (nsum .zero ((info R).seq.big P)))) g d = true at h'
        have h1 := inC_of_oadd_right hpreF (wnf_nsum WNF.zero (wnf_nsum WNF.zero hbF)) h'
        rw [zero_nsum _ (wnf_nsum WNF.zero hbF), zero_nsum _ hbF] at h1
        exact hRI.1.lo g d P hdF hPF hPσ h1

/-- `DeadFloor` の `ζ = P`、`c` が後者の場合：底の列は `insertAtM` → `deadSeqM` の後者の分岐 → 添字の閉包で、
    0 番目は `Ψ^ι_π(pred c)`（`ι` は種 `P` を見える形で含む）。`ι ∉ C(Y, P)` から `P ≤ ι`・`P < Ψ^ι_π(pred c)`、
    `A ≤ pred c` と合わせて `y` 以上 -/
theorem deadFloor_eqS {π Y a a' c : Tm} {pre : List Tm}
    (hP : WNF (.Psi .zero π Y)) (hNR : NFL (pre ++ [.Psi .zero π Y])) (hpreπ : ∀ s, s ∈ pre → Le π s)
    (hπm : Le π (mi π))
    (hidx : idxOK π (.Psi .zero π Y) = true) (hdP : dom (.Psi .zero π Y) = .omega)
    (haF : WNF a) (ha'F : WNF a') (haP : Lt a (.Psi .zero π Y)) (ha'P : Lt a' (.Psi .zero π Y))
    (hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π Y))
    (hy : WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)))
    (hA'Y : Lt (oadd (ofSummands pre) a') Y)
    (hk : WNF (.Psi (.Psi .zero π Y) π c)) (hAc : Lt (oadd (ofSummands pre) a) c)
    (hcA' : Le c (oadd (ofSummands pre) a')) (hcs : isSucc c = true) :
    Le (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (fund (base (.Psi (.Psi .zero π Y) π c)) .zero) := by
  have hπF := hP.psi.piF
  have hπt := hP.psi.tgt
  have hYF := hP.psi.aF
  have hcF := hk.psi.aF
  have hAF := hy.psi.aF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hPT : Lt (.Psi .zero π Y) (.Psi (.Psi .zero π Y) π c) := idx_lt_psi hk hPπ
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hPHF := wnf_oadd hHF hP
  have hA'F : WNF (oadd (ofSummands pre) a') := wnf_oadd hHF ha'F
  -- `pre ⊕ x`（`x < P`）の前線は `P` 未満
  have hfrS : ∀ x, WNF x → Lt x (.Psi .zero π Y) → ∀ f, f ∈ fr π (oadd (ofSummands pre) x) →
      Lt f (.Psi .zero π Y) := by
    intro x hxF hxP f hf
    rcases mem_fr_oadd hHF hxF hf with h | h
    · exact hfrH f h
    · exact lt_of_le_of_ltY (hxF.of_mem_subs (fr_spec h).1) hxF hP (fr_leY hπF hxF h) hxP
  -- `pre` は空でない（`y` の添字は引数以下）
  have hpre0 : pre ≠ [] := by
    rintro rfl
    have hle := hy.psi.le
    have e : oadd (ofSummands []) a = a := zero_oadd haF
    rw [e] at hle
    exact not_lt_of_leY hP haF (le_of_ne_gtY hP haF hle) haP
  -- `c = pre ⊕ c₁`
  have hA'HP : Lt (oadd (ofSummands pre) a') (oadd (ofSummands pre) (.Psi .zero π Y)) :=
    oadd_lt_oadd hHF ha'F hP ha'P
  obtain ⟨c₁, hc₁F, -, hc₁P, hce, hge⟩ :=
    between_pre hNR haF haP hcF (Or.inr hAc) (lt_of_le_of_ltY hcF hA'F hPHF hcA' hA'HP)
  have hc₁0 : c₁ ≠ .zero := by
    rintro rfl
    rw [hce, oadd_zero] at hAc
    exact not_lt_of_leY hHF hAF (le_oadd_left hHF haF) hAc
  have hfrc : ∀ f, f ∈ fr π c → Lt f (.Psi .zero π Y) := by
    rw [hce]
    exact hfrS c₁ hc₁F hc₁P
  have hcY : Lt c Y := lt_of_le_of_ltY hcF hA'F hYF hcA' hA'Y
  -- `π ≤ A`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∈ pre := List.exists_mem_of_ne_nil pre hpre0
  have hs₀F : WNF s₀ := (hHN.1 s₀ hs₀).1
  have hs₀H : Le s₀ (ofSummands pre) :=
    summand_le hHF (by rw [summands_ofSummands _ (nfl_principal hHN)]; exact hs₀)
  have hπA : Le π (oadd (ofSummands pre) a) := le_transY hπF hs₀F hAF (hpreπ s₀ hs₀)
    (le_transY hs₀F hHF hAF hs₀H (le_oadd_left hHF haF))
  have hπc : Le π c := le_transY hπF hAF hcF hπA (Or.inr hAc)
  have hPI := seqI_dom_nat hP hdP
  obtain ⟨ha0F, ha0P⟩ := (hPI.1.good 0).1, (hPI.1.good 0).2.1
  have hP0c : Lt ((info (.Psi .zero π Y)).seq.nat 0) c :=
    lt_of_lt_of_leY ha0F hπF hcF (lt_transY ha0F hP hπF ha0P hPπ) hπc
  -- 底の列
  have hbase := deadT_base_ins hP hk hfrc hdP hcY hP0c
  -- `c` の加数の分け方
  have hc0 : c ≠ .zero := fun e => by
    rw [e] at hπc
    exact not_lt_zero _ (lt_of_lt_of_leY WNF.zero hπF WNF.zero (zero_lt hk.psi.tgt.ne_zero) hπc)
  have hsumc := summands_pre_last hc0
  have hlm : lastT (info c).sums ∈ summands c := by
    rw [hsumc]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hlN := (nfl_summands hcF).1 _ hlm
  -- 最後の加数は `P` 未満（`c₁` の加数 `u` 以下）
  have hsc : summands c = pre ++ summands c₁ := by
    rw [hce]
    exact summands_oadd_pre hHN hc₁F fun s h r hs e => leB_iff.mpr (ne_gt_of_le (hge s hs h (by
      rw [e]; exact List.mem_cons_self)))
  have hlP : Lt (lastT (info c).sums) (.Psi .zero π Y) := by
    obtain ⟨u, hu⟩ : ∃ u, u ∈ summands c₁ := by
      cases e : summands c₁ with
      | nil => exact absurd (by rw [← ofSummands_summands c₁ hc₁F, e]; rfl) hc₁0
      | cons u _ => exact ⟨u, List.mem_cons_self⟩
    have huF := ((nfl_summands hc₁F).1 u hu).1
    have huc : u ∈ summands c := by rw [hsc]; exact List.mem_append_right _ hu
    have hlu : Le (lastT (info c).sums) u := by
      rw [hsumc] at huc
      rcases List.mem_append.mp huc with h | h
      · exact le_of_ne_gtY hlN.1 huF (le_of_nfl_append (rest := []) (by rw [← hsumc]; exact nfl_summands hcF) u h)
      · rw [List.mem_singleton.mp h]
        exact Or.inl rfl
    exact lt_of_le_of_ltY hlN.1 huF hP hlu (lt_of_le_of_ltY huF hc₁F hP (summand_le hc₁F hu) hc₁P)
  -- `insertAtM` は `deadSeqM`
  have hsp : splitGtD (.Psi .zero π Y) (info c).sums ≠ none := by
    intro h
    obtain ⟨q, tl, hq⟩ : ∃ q tl, (info c).sums = q :: tl := by
      cases e : (info c).sums with
      | nil =>
        have := info_sums_fst c
        rw [e] at this
        exact absurd this.symm (by
          intro h'
          have : summands c = [] := h'
          rw [hsumc] at this
          simp at this)
      | cons q tl => exact ⟨q, tl, rfl⟩
    rw [hq] at h
    have h1 := splitGtD_none_head h
    have hq1 : q.1 = s₀ ∨ q.1 ∈ pre := by
      have := info_sums_fst c
      rw [hq] at this
      rw [hsc] at this
      obtain ⟨p0, ptl, hp⟩ : ∃ p0 ptl, pre = p0 :: ptl := by
        cases e : pre with
        | nil => exact absurd e hpre0
        | cons p0 ptl => exact ⟨p0, ptl, rfl⟩
      rw [hp] at this
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at this
      right
      rw [hp, ← this.1]
      exact List.mem_cons_self
    rcases hq1 with e | hmem
    · exact absurd (ltB_iff.mpr (lt_of_lt_of_leY hP hπF ((hHN.1 s₀ hs₀).1) hPπ (hpreπ s₀ hs₀))) (by
        rw [← e, h1]; decide)
    · have hsF := (hHN.1 _ hmem).1
      exact absurd (ltB_iff.mpr (lt_of_lt_of_leY hP hπF hsF hPπ (hpreπ _ hmem))) (by rw [h1]; decide)
  have hlB : ltB (.Psi .zero π Y) (lastT (info c).sums) = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hlN.1 hP hlP (ltB_iff.mp h)
  rw [insertAtM_dead hsp hlB hidx] at hbase
  -- 後者の分岐の条件
  have hd1 : (lastS (info c).sums).dom = .one := by
    rw [lastS_dom hcF hc0]
    exact (dom_eq_one_iff hcF).mpr hcs
  have hXF : WNF (pred c) := wnf_pred hcF
  have hAX : Le (oadd (ofSummands pre) a) (pred c) := le_pred hcF hcs hAF hAc
  have hπX : Le π (pred c) := le_transY hπF hAF hXF hπA hAX
  have h1 : leB π (mOfT π) = true := by
    rw [mOfT_of_tgt hπt]
    exact leB_iff.mpr (ne_gt_of_le hπm)
  have h2 : leB π (pred c) = true := leB_iff.mpr (ne_gt_of_le hπX)
  have h3 : validR π (pred c) = true := validR_of fun q hq =>
    lt_of_lt_of_leY (wnf_argR hπF hq) hAF hXF (lt_argR_gen hy.psi hq) hAX
  obtain ⟨preM, R, rest, hspM, hPR, hsumM⟩ := split_mi hπF hπt hP hPπ hπm
  have hspM' : splitGtD (.Psi .zero π Y) (info π).fam.mdl = some (preM, R, (info R).seq) := by
    rw [fam_mdl hπt]
    exact hspM
  rw [deadSeqM_succ hidx hd1 h1 h2 h3 hspM'] at hbase
  -- `m(π)` の加数 `R`
  have hmF : WNF (mi π) := WFY.WNF.mi hπF
  have hNM : NFL (preM ++ R :: rest) := hsumM ▸ nfl_summands hmF
  have hRN := hNM.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreMF : WNF (ofSummands preM) := wnf_ofSummands (nfl_append_left hNM)
  have hR1 : R ≠ .one := fun e => by
    rw [e] at hPR
    have := lt_oneY hP hPR
    cases this
  obtain ⟨ι, hfirst, hιC⟩ := app_idx_first (ceil := .Psi (.Psi .zero π Y) π c) (π := π) (X := pred c)
    hpreMF hRN.1 hRN.2 hR1 hP hPT hk
  -- `fund (base T) 0 = Ψ^ι_π(pred c)`
  have hbF : WNF (base (.Psi (.Psi .zero π Y) π c)) := wnf_base_psi hk (by intro e; cases e)
  have hb1 : base (.Psi (.Psi .zero π Y) π c) ≠ .one := by intro e; cases e
  obtain ⟨hbd0, hbd1⟩ := dom_ne_of_principal hbF rfl hb1
  have hfe : fund (base (.Psi (.Psi .zero π Y) π c)) .zero = .Psi ι π (pred c) := by
    rw [fund_zero_first hbd0 hbd1]
    show (info (.Psi .zero (.Psi (.Psi .zero π Y) π c) (sc c))).seq.first = _
    rw [hbase, hfirst]
  have hFF : WNF (.Psi ι π (pred c)) := by
    have := fund_wnf hbF WNF.zero
    rw [hfe] at this
    exact this
  have hιF := hFF.psi.xiF
  rw [hfe]
  -- `ι ∉ C(Y, P)`（`P ∉ C(Y, P)`）
  have hιY : ¬ inC ι Y (.Psi .zero π Y) = true := fun h => by
    rcases inC_psi_iff.mp (hιC Y _ hP h) with h' | ⟨-, -, -, h'⟩
    · exact Lt.irrefl _ h'
    · exact Lt.irrefl _ h'
  have hPι : Le (.Psi .zero π Y) ι :=
    le_of_not_ltY hιF hP fun h => hιY (WFY.inC_of_ltY _ hιF hP h)
  -- `P < Ψ^ι_π(pred c)`
  have hXY : Lt (pred c) Y := lt_transY hXF hcF hYF (pred_lt hcF hcs) hcY
  have hneP : Tm.Psi .zero π Y ≠ .Psi ι π (pred c) := fun e => by
    have e3 := (Tm.Psi.inj e).2.2
    rw [e3] at hXY
    exact Lt.irrefl _ hXY
  have hPF' : Lt (.Psi .zero π Y) (.Psi ι π (pred c)) :=
    (lt_psi_psiY rfl hneP).mpr (Or.inr ⟨lt_psi_targetY hFF, hPπ,
      Or.inr (Or.inl ⟨ne_gt_of_le (Or.inr hXY), fun ⟨_, h, _⟩ => hιY h⟩)⟩)
  have hPCF : inC (.Psi .zero π Y) (pred c) (.Psi ι π (pred c)) = true := WFY.inC_of_ltY _ hP hFF hPF'
  rcases hAX with hAe | hAlt
  · -- `A = pred c`：添字の単調性
    rw [hAe]
    rw [hAe] at hy
    exact le_psi_idx' hy hFF hPι hPCF
  · -- `A < pred c`
    have hne : Tm.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a) ≠ .Psi ι π (pred c) := fun e => by
      have e3 := (Tm.Psi.inj e).2.2
      rw [e3] at hAlt
      exact Lt.irrefl _ hAlt
    refine Or.inr ((lt_psi_psiY rfl hne).mpr (Or.inr ⟨lt_psi_targetY hFF, lt_psi_targetY hy,
      Or.inl ⟨hAlt, ?_, hPCF, ?_⟩⟩))
    · exact inC_of_fr_lt hAF hπF hFF hAF hXF hy.psi.Ca (Or.inr (lt_psi_targetY hFF)) (Or.inr hAlt)
        fun f hf => lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hFF (hfrS a haF haP f hf) hPF'
    · exact inC_of_fr_lt hπF hπF hFF hAF hXF hy.psi.Cpi (Or.inr (lt_psi_targetY hFF)) (Or.inr hAlt)
        fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hFF (FWOrder.k2t hP f hf) hPF'

/-- 塞がった列の床の型の義務の残り（`ζ > P` の場合だけ） -/
def DeadFloorRest2 : Prop :=
  ∀ (π Y a a' : Tm) (pre : List Tm), WNF (.Psi .zero π Y) → (∀ c, π ≠ .Om c) →
    NFL (pre ++ [.Psi .zero π Y]) → (∀ s, s ∈ pre → Le π s) → Le π (mi π) →
    idxOK π (.Psi .zero π Y) = true →
    dom (.Psi .zero π Y) = .omega →
    WNF a → WNF a' → Lt a (.Psi .zero π Y) → Lt a' (.Psi .zero π Y) → Lt a a' → LBI a a' →
    (∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π Y)) →
    WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) →
    WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a')) →
    Lt (oadd (ofSummands pre) a') Y →
    ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero →
      Lt (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (.Psi ζ π c) →
      MinOver (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (.Psi ζ π c) →
      (Lt (oadd (ofSummands pre) a) c ∨ (c = oadd (ofSummands pre) a ∧ Lt (.Psi .zero π Y) ζ)) →
      Le c (oadd (ofSummands pre) a') →
      Lt (.Psi .zero π Y) ζ →
      Le (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (fund (base (.Psi ζ π c)) .zero)

theorem deadFloorRest_of (h : DeadFloorRest2) : DeadFloorRest := by
  intro π Y a a' pre hP hπO hNR hpreπ hπm hidx hdP haF ha'F haP ha'P haa' hL hfrH hy hy' hA'Y
    ζ c hk hζ0 hyk hminT hc hcA' hnot hPζ
  rcases hPζ with e | hlt
  · -- `ζ = P`：`c` は後者
    subst e
    have hcs : isSucc c = true := by
      cases e : isSucc c with
      | true => rfl
      | false => exact (hnot ⟨rfl, by rw [e]; decide⟩).elim
    have hAc : Lt (oadd (ofSummands pre) a) c := by
      rcases hc with h' | ⟨-, h'⟩
      · exact h'
      · exact absurd h' (Lt.irrefl _)
    exact deadFloor_eqS hP hNR hpreπ hπm hidx hdP haF ha'F haP ha'P hfrH hy hA'Y hk hAc hcA' hcs
  · exact h π Y a a' pre hP hπO hNR hpreπ hπm hidx hdP haF ha'F haP ha'P haa' hL hfrH hy hy' hA'Y
      ζ c hk hζ0 hyk hminT hc hcA' hlt

/-- 全体の帰着（塞がった列の床の型の義務を `ζ > P` の場合に狭めた後の葉） -/
theorem ladderLB_of_leaves57 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hDF : DeadFloorRest2)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest9) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest) : LadderLB :=
  ladderLB_of_leaves56 hI hD hS (deadFloorRest_of hDF) hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
