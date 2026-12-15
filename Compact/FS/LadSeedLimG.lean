import Compact.FS.LadAdjS

/-! 極限の引数への種の挿入で、目標の Mahlo 添字が一般（`mi π ≠ 1` を含む。`π` は `Ω` でない）の場合。

* `seed_return_gen`：種 `P = Ψ^0_π(V_p)` の厳密な戻り。区間 `(P, y)` の極小な主要項は、`π` への崩壊なら引数が `V_p` を
  越えて `y` 以上になり、別の目標の崩壊・正則項なら目標の鎖（`chain_of_min_z`）の端の引数が `A` を越え、押し込みで
  `y` より大きくなる（どちらも矛盾）。極小でなければ隙間（`gap_first`）。
* `seedlim_hM`：鎖の端 `T = Ψ^ζ_π(c)`（`c < X ≤ V_p`）の下界。`c` の前線が全て種未満なら `T < P` となるので、
  `c` に種以上の前線があり、`y ≤ Ψ^0_π(c) ≤ mcanon(T)`。
* `lbi_seedlim_KG`・`lbi_seedlim_outRG`・`lbi_seedlim_inG`：`lbi_seedlim_K`・`lbi_seedlim_outR`・`lbi_seedlim_in` の
  Mahlo 添字を一般にしたもの（区間の下界の核は種の添字が 0 の `lbi_seedM_gen`、および `lbi_seq_coll`）。 -/

namespace RTKA.Fund

open Tm W

/-- 種の厳密な戻り（目標は `Ω` でない、Mahlo 添字は一般）：種 `P = Ψ^0_π(V_p)` と `y = Ψ^0_π(A)`（`A < V_p`、
    `A` の前線は `P` 以下）の間の主要項 `u` は `P < u[0]` -/
theorem seed_return_gen {π Vp A : Tm} (hP : WNF (.Psi .zero π Vp)) (hy : WNF (.Psi .zero π A))
    (hπ : ∀ c, π ≠ .Om c) (hAV : Lt A Vp) (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi .zero π Vp)) :
    ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u → Lt u (.Psi .zero π A) →
      Lt (.Psi .zero π Vp) (fund u .zero) := by
  intro u hu hup h1 h2
  have hπF := hP.psi.piF
  have hVF := hP.psi.aF
  have hAF := hy.psi.aF
  have hu1 : u ≠ .one := fun e => by
    rw [e] at h1
    have := lt_oneY hP h1
    cases this
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
  by_cases hmin : MinOver (.Psi .zero π Vp) u
  · exfalso
    have hyπ : Lt (.Psi .zero π A) π := lt_psi_targetY hy
    have huπ : Lt u π := lt_transY hu hy hπF h2 hyπ
    have hc4 : IdxC4 π .zero (.Psi .zero π Vp) := fun _ _ _ _ _ h _ => absurd h (not_lt_zero _)
    -- `y` は引数が `A` を越え `P` より大きい崩壊の閉包に入る
    have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt A g → Lt (.Psi .zero π Vp) (.Psi s κ g) →
        Lt (.Psi s κ g) π → inC (.Psi .zero π A) g (.Psi s κ g) = true := by
      intro s κ g hdF hAg hPd hdπ
      have hgF := hdF.psi.aF
      have hπC : inC π g (.Psi s κ g) = true :=
        inC_of_fr_lt hπF hπF hdF hAF hgF hy.psi.Cpi (Or.inr hdπ) (Or.inr hAg)
          fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hdF (FWOrder.k2t hP f hf) hPd
      have hAC : inC A g (.Psi s κ g) = true :=
        inC_of_fr_lt hAF hπF hdF hAF hgF hy.psi.Ca (Or.inr hdπ) (Or.inr hAg)
          fun f hf => lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hP hdF (hfrA f hf) hPd
      exact inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hAC, hAg⟩)
    -- 鎖の端の引数は `A` を越える
    have hcA : ∀ {ζ₀ c₀ τ : Tm}, MChainZ π Vp .zero (.Psi .zero π Vp) ζ₀ c₀ τ → Lt A c₀ := by
      intro ζ₀ c₀ τ hch
      obtain ⟨-, hk, -, hc, -⟩ := hch.top_info
      rcases hc with h | ⟨e, -⟩
      · exact lt_transY hAF hVF hk.psi.aF hAV h
      · rw [e]
        exact hAV
    -- 鎖に乗る目標は `y` より大きい
    have hpush : ∀ {ζ₀ c₀ τ : Tm}, MChainZ π Vp .zero (.Psi .zero π Vp) ζ₀ c₀ τ → WNF τ →
        Lt (.Psi .zero π Vp) τ → Lt τ π → Lt (.Psi .zero π A) τ := fun hch hτ hPτ hτπ =>
      chain_push_lt hP hAF hy hyπ hz hch.toM hτ hPτ hτπ (hcA hch)
    rcases min_shape_gen hP hu hup h1 huπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl⟩
    · obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ _ (Nat.le_refl _) hu
        (Or.inr (Or.inl ⟨m, q, rfl⟩)) h1 huπ hmin
      cases hch
    · obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ _ (Nat.le_refl _) hu
        (Or.inr (Or.inr ⟨s, ρ, a, rfl, hs⟩)) h1 huπ hmin
      exact Lt.asymmY hu hy h2 (hpush hch hu h1 huπ)
    · by_cases hρ : ρ = π
      · rw [hρ] at hu h1 h2 hmin
        have hWF := hu.psi.aF
        have hfrW : ∀ f, f ∈ fr π a → Lt f (.Psi .zero π Vp) := fun f hf =>
          hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
            (FWOrder.k2 hu f hf)
        have hVW : Lt Vp a := by
          rcases triY hWF hVF with h | h | h
          · exact absurd (psi_lt_psi_of_arg hu hP h hfrW) (Lt.asymmY hP hu h1)
          · rw [h] at h1
            exact absurd h1 (Lt.irrefl _)
          · exact h
        have hAW : Le A a := Or.inr (lt_transY hAF hVF hWF hAV hVW)
        have hAC : inC A a (.Psi .zero π a) = true :=
          inC_of_fr_lt hAF hπF hu hAF hWF hy.psi.Ca (Or.inr (lt_psi_targetY hu)) hAW fun f hf =>
            lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hP hu (hfrA f hf) h1
        exact not_lt_of_leY hy hu (le_psi_of_inC hy hu hAW hAC) h2
      · obtain ⟨hPρ, hρπ', hminρ⟩ := min_tgt_gen hP hu hρ h1 huπ hmin
        obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ ρ (Nat.le_refl _) hu.psi.piF hu.psi.tgt hPρ hρπ'
          hminρ
        have hyρ := hpush hch hu.psi.piF hPρ hρπ'
        obtain ⟨hc0F, hc0a⟩ := chain_arg hch.toM _ _ hu
        have hAa : Lt A a := lt_transY hAF hc0F hu.psi.aF (hcA hch) hc0a
        exact Lt.asymmY hu hy h2 (coll_psiY hu _ hy (hz _ _ _ hu hAa h1 huπ) hyρ)
  · obtain ⟨v, hv, hne, hlt, hPv⟩ : ∃ v, v ∈ subs u ∧ v ≠ u ∧ Lt v u ∧ ¬ Lt v (.Psi .zero π Vp) :=
      Classical.byContradiction fun hn => hmin fun v hv hne hlt =>
        Classical.byContradiction fun h' => hn ⟨v, hv, hne, hlt, h'⟩
    have hvF := hu.of_mem_subs hv
    exact lt_of_le_of_ltY hP hvF (fund_wnf hu WNF.zero) (le_of_not_ltY hvF hP hPv)
      (gap_first hu hup hd0 hd1 hv hne hlt)

/-- 種つきの列の鎖の端の下界（種 `P = Ψ^0_π(V_p)`、`mi π < P`、`X ≤ V_p`）：`y = Ψ^0_π(A)`（`A` の前線は `P` 以下、
    `P < y`）、端 `T = Ψ^ζ_π(c)` が `y` より大きく `A ≤ c < X` なら `y ≤ mcanon(T)`。`c` の前線が全て `P` 未満なら
    `T < P`（添字は `mi π` 未満なので `P` 未満）となり矛盾するので、`c` に `P` 以上の前線があり `y ≤ Ψ^0_π(c)` -/
theorem seedlim_hM {π Vp A X : Tm} (hP : WNF (.Psi .zero π Vp)) (hy : WNF (.Psi .zero π A)) (hXF : WNF X)
    (hmiP : Lt (mi π) (.Psi .zero π Vp)) (hXV : Le X Vp)
    (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi .zero π Vp)) (hPy : Lt (.Psi .zero π Vp) (.Psi .zero π A)) :
    ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Lt (.Psi .zero π A) (.Psi ζ π c) → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ) := by
  intro ζ c hk hζ hyk hAc hcX _
  have hπF := hP.psi.piF
  have hVF := hP.psi.aF
  have hcF := hk.psi.aF
  have hζF := hk.psi.xiF
  have hcV : Lt c Vp := lt_of_lt_of_leY hcF hXF hVF hcX hXV
  have hPk : Lt (.Psi .zero π Vp) (.Psi ζ π c) := lt_transY hP hy hk hPy hyk
  obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr π c ∧ Le (.Psi .zero π Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP : ∀ f, f ∈ fr π c → Lt f (.Psi .zero π Vp) := fun f hf =>
      Classical.byContradiction fun h' => hn ⟨f, hf, le_of_not_ltY (hcF.of_mem_subs (fr_spec hf).1) hP h'⟩
    have hcC : inC c Vp (.Psi .zero π Vp) = true :=
      inC_of_fr_lt hcF hπF hP hcF hVF hk.psi.Ca (Or.inr (lt_psi_targetY hP)) (Or.inr hcV) hfrP
    have hπC : inC π Vp (.Psi .zero π Vp) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
    have hζP : Lt ζ (.Psi .zero π Vp) := lt_transY hζF (WFY.WNF.mi hπF) hP hk.psi.mlt hmiP
    have hζC : inC ζ Vp (.Psi .zero π Vp) = true := WFY.inC_of_ltY _ hζF hP hζP
    have hne : Tm.Psi ζ π c ≠ .Psi .zero π Vp := fun e => by
      cases e
      exact Lt.irrefl _ hcV
    have hkP : Lt (.Psi ζ π c) (.Psi .zero π Vp) := by
      rw [lt_psi_psiY rfl hne]
      exact Or.inr ⟨lt_psi_targetY hP, lt_psi_targetY hk, Or.inl ⟨hcV, hcC, hζC, hπC⟩⟩
    exact Lt.asymmY hP hk hPk hkP
  have hb := wnf_base_psi hk hζ
  obtain ⟨hcanF, h0le, -⟩ := base_canon hb
  have hq : WNF (.Psi .zero π c) := (mctx_chain (X := sc c) hb (.refl _)).hw0
  have hPq : Lt (.Psi .zero π Vp) (.Psi .zero π c) :=
    lt_of_le_of_ltY hP (hcF.of_mem_subs (fr_spec hf).1) hq hPf (FWOrder.k2 hq f hf)
  have hyq : Le (.Psi .zero π A) (.Psi .zero π c) :=
    le_psi_of_fr hy hq hAc fun g hg =>
      lt_of_le_of_ltY (hy.psi.aF.of_mem_subs (fr_spec hg).1) hP hq (hfrA g hg) hPq
  exact le_transY hy hq hcanF hyq h0le

/-- 極限の引数への種の挿入（`R = K_m`、K の正準な塔、種 `p = Ψ^0_π(V_p)`）の列の区間の下界（Mahlo 添字は一般、
    `π` は `Ω` でない、`mi π < p`、`X ≤ V_p`） -/
theorem lbi_seedlim_KG {π X Vp : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hP : WNF (.Psi .zero π Vp))
    (hπ : ∀ c, π ≠ .Om c) (hmiP : Lt (mi π) (.Psi .zero π Vp)) (hXV : Le X Vp)
    (hsumY : summands X = pre ++ .K m :: rest) (hVp : Le (oadd (ofSummands pre) (.K m)) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π Vp)) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true)
    (hk0 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π Vp) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π Vp) .zero)
    (hgtN : ∃ N, Lt (.Psi .zero π Vp) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hVF := hP.psi.aF
  have hN0 : NFL (pre ++ .K m :: rest) := hsumY ▸ nfl_summands hXF
  have hN : NFL (pre ++ [.K m]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [.K m]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands X := by
    rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K m) := hXF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPF := hP
  have hPK : Lt (.Psi .zero π Vp) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hXC : inC X X (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hXF ht.psi.Ca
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
  have hXC' := inC_prefix_K hXF hsumY hXC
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
  have hX'le : Le (oadd (ofSummands pre) (.K m)) Vp := hVp
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi .zero π Vp))) := by
    intro n
    rw [he, app_nat_big hdK hlt _ (Or.inl (startCut_canon0 hcan hk0)), gam_canon hcan, argOf_canon hcan, hk0]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hX'Cπ := inC_prefix hXF hsumY ht.psi.Ca
  have hHC0 : inC (ofSummands pre) (oadd (ofSummands pre) (.K m)) π = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hX'F hX'Cπ (by rw [hsX]; exact List.mem_append_left _ hs')
  have hHC : inC (ofSummands pre) Vp (.Psi .zero π Vp) = true :=
    inC_of_fr_lt hpreF hπF hP hX'F hVF hHC0 (Or.inr (lt_psi_targetY hP)) hVp hfrH
  -- 塔の項は `C(pred X, P)` に入るので、前線は種未満
  have hC : ∀ n, inC ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) Vp
      (.Psi .zero π Vp) = true := by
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
      have hKV : Le (.K m) Vp := le_transY hKF hX'F hVF (le_oadd_right hpreF hKF) hVp
      have hDY : Lt D Vp := by
        rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact lt_of_lt_of_leY WNF.one hKF hVF (lt_of_lev_lt' (by simp only [lev]; omega)) hKV
        · exact lt_of_lt_of_leY (wnf_oadd hpreF (hxF n)) hX'F hVF
            (oadd_lt_oadd hpreF (hxF n) hKF (H.hxR (hγF n) (hγK n))) hX'le
      have hDC : inC D Vp (.Psi .zero π Vp) = true := by
        rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact inC_one _ _
        · exact inC_oadd hpreF (hxF n) hHC ih
      exact inC_xi_iff.mpr (Or.inr ⟨hDC, hDY⟩)
  have hfrx : ∀ n f, f ∈ fr π ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt f (.Psi .zero π Vp) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  -- 加数の均質性
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt (.Psi .zero π Vp) u) ∨
      ∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
        Lt u (.Psi .zero π Vp) := by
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
  have hPx : ∀ j, N ≤ j → Lt (.Psi .zero π Vp) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero j)) :=
    fun j hj => lt_of_lt_of_leY hP (hxF N) (hxF j) hPN (mono_le_seq hxF H.x_mono hj)
  have hD : ∀ n W₁, WNF W₁ → Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ →
      Le W₁ (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π Vp)) →
      DescT ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hL := lbi_chain_seq hxF H.x_mono hLx (N + 1) n
    have hlt : Lt (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π Vp))
        ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + (N + 1) + 1))) :=
      nsum_lt_prin (hxF _) hP (hxp _) (H.x_lt (by omega)) (hPx _ (by omega))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1)
      (LBI.mono hW₁F (hxF _) hL (Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF _) hP) (hxF _) h2 hlt)))
  -- 本体
  -- 本体
  have hI := seqI_dom_nat ht hd
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy] at hyF
  rw [hy'] at hy'F
  rw [hy, hy'] at hR
  have hxnF := hxF n
  have hnsF := wnf_nsum hxnF hP
  have hAV : Lt (oadd (ofSummands pre) (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n))
      (.Psi .zero π Vp))) Vp :=
    lt_of_lt_of_leY (wnf_oadd hpreF hnsF) hX'F hVF
      (oadd_lt_oadd hpreF hnsF hKF (nsum_lt_prin hxnF hP rfl (H.hxR (hγF n) (hγK n)) hPK)) hVp
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre) (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n))
      (.Psi .zero π Vp))) → Le f (.Psi .zero π Vp) := by
    intro f hf
    rcases mem_fr_oadd hpreF hnsF hf with h | h
    · exact Or.inr (hfrH f h)
    · rcases mem_fr_nsum hxnF hP h with h | h
      · exact Or.inr (hfrx n f h)
      · left
        rw [fr] at h
        simp only [lt_psi_targetY hP, ↓reduceIte, List.mem_singleton] at h
        exact h
  have hPy : Lt (.Psi .zero π Vp) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi .zero π Vp)))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hnsF (fr_nsum_of_right hxnF hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedlim_hM hP hyF hXF hmiP hXV hfrA hPy ζ c hk hζ hyk hAc hcX hfrc
  rw [hy'] at hO
  rw [hy, hy']
  exact lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (hx0' n) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPK (Or.inr hπK) hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F
    (seed_return_gen hP hyF hπ hAV hfrA) hmiP hR hO


/-- 極限の引数への種の挿入（`R = σ` は `π` より大きい正則項、塔の始点 0、種 `p = Ψ^0_π(V_p)`）の列の区間の下界
    （Mahlo 添字は一般、`π` は `Ω` でない、`mi π < p`、`X ≤ V_p`） -/
theorem lbi_seedlim_outRG {π X σ Vp : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hP : WNF (.Psi .zero π Vp)) (hπ : ∀ c, π ≠ .Om c) (hmiP : Lt (mi π) (.Psi .zero π Vp)) (hXV : Le X Vp)
    {rest : List Tm} (hsumY : summands X = H ++ σ :: rest) (hVp : Le (oadd (ofSummands H) σ) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrσ : ∀ f, f ∈ fr π σ → Lt f (.Psi .zero π Vp))
    (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
    (hπb : Lt π (base σ))
    (hG : Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero (.Psi .zero π Vp))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq (.Psi .zero π Vp) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hN0 : NFL (H ++ σ :: rest) := hsumY ▸ nfl_summands hXF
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
  have hYC : inC X X π = true := ht.psi.Ca
  -- 仮想的な頂点は接頭辞 `X' = H ⊕ σ` への崩壊（`rest` は使わない）
  have hX'F : WNF (oadd (ofSummands H) σ) := wnf_oadd hHF hσF
  have hsX' : summands (oadd (ofSummands H) σ) = H ++ [σ] := by
    rw [summands_oadd_pre hHN hσF (fun s h' r hs e => ?_), summands_principal hσN.2]
    rw [summands_principal hσN.2] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hX'C : inC (oadd (ofSummands H) σ) (oadd (ofSummands H) σ) π = true := inC_prefix hXF hsumY hYC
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
      .Psi .zero π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi .zero π Vp))) := by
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
  have hPσ : Lt (.Psi .zero π Vp) σ := lt_transY hP hπF hσF (lt_psi_targetY hP) hπσ
  have hfrx : ∀ k f, f ∈ fr π (xT .zero σ H (info σ).seq .zero .zero k) → Lt f (.Psi .zero π Vp) := by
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
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hnat n] at hy
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)] at hR
  have hP0x : ∀ k u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero k) → Lt (.Psi .zero π Vp) u := by
    intro k u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    exact lt_transY hP hπF (hxF k) (lt_psi_targetY hP) (hxπ k)
  -- 降下列の仮定：`(x_n, x_{n+2})` の元は `x_n` を降下列に持つ
  have hDn : ∀ W₁, WNF W₁ → Lt (xT .zero σ H (info σ).seq .zero .zero n) W₁ →
      Le W₁ (nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π Vp)) →
      DescT (xT .zero σ H (info σ).seq .zero .zero n) W₁ := by
    intro W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π Vp) =
        oadd (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi .zero π Vp) := by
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
  -- 種の戻りと鎖の端
  have hxnF := hxF n
  have hnsF := wnf_nsum hxnF hP
  have hAV : Lt (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi .zero π Vp))) Vp :=
    lt_of_lt_of_leY (wnf_oadd hHF hnsF) hX'F hP.psi.aF
      (oadd_lt_oadd hHF hnsF hσF (nsum_lt_prin hxnF hP hσN.2 (hxσ n) hPσ)) hVp
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi .zero π Vp))) →
      Le f (.Psi .zero π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hnsF hf with h | h
    · exact Or.inr (hfrH f h)
    · rcases mem_fr_nsum hxnF hP h with h | h
      · exact Or.inr (hfrx n f h)
      · left
        rw [fr] at h
        simp only [lt_psi_targetY hP, ↓reduceIte, List.mem_singleton] at h
        exact h
  have hPy : Lt (.Psi .zero π Vp)
      (.Psi .zero π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi .zero π Vp)))) :=
    FWOrder.k2 hy _ (fr_oadd_of_right hHF hnsF (fr_nsum_of_right hxnF hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n (hnat n) fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedlim_hM hP hy hXF hmiP hXV hfrA hPy ζ c hk hζ hyk hAc hcX hfrc
  rw [hnat (n + 1)] at hO
  rw [hnat n, hnat (n + 1)]
  exact lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hxπ (n + 1))) (hxσ n) (hxσ (n + 1)) hPσ
    (Or.inr hπσ) hVp hfrH (hfrx n) (hfrx (n + 1)) (Or.inl (hP0x n)) (Or.inl (hP0x (n + 1))) (hLx n) hDn hy hy'
    (seed_return_gen hP hy hπ hAV hfrA) hmiP hR hO


/-- 極限の引数への種の挿入（`R = π`、種 `p = Ψ^0_π(V_p)`、`pre ⊕ π ≤ V_p`）の列の区間の下界（Mahlo 添字は一般、
    `π` は `Ω` でない） -/
theorem lbi_seedlim_inG {π X Vp : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hP : WNF (.Psi .zero π Vp)) (hπO : ∀ c, π ≠ .Om c)
    {pre rest : List Tm} (hsumY : summands X = pre ++ π :: rest) (hVp : Le (oadd (ofSummands pre) π) Vp)
    (hbP0 : Lt (base π) (.Psi .zero π Vp))
    (hfrpre : ∀ f, f ∈ fr π (ofSummands pre) → Le f (.Psi .zero π Vp))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq (.Psi .zero π Vp) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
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
  have hPπ : Lt (.Psi .zero π Vp) π := lt_psi_targetY hP
  have H : DiagHyp .zero π X .zero (.Psi .zero π Vp) pre rest π (info π).seq :=
    { ht := ht, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := hP, hQR := hPπ, hQσ := hPπ,
      hI := IdxHyp.zero ht, hξ := zero_le _ }
  have hlt : ltB π π = false := by simp [ltB, cmp_self]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      gamT .zero π pre (info π).seq .zero (.Psi .zero π Vp) (n + 1) := by
    intro n
    rw [he]
    exact app_nat_in (genPsi0 π) H hdπ hlt n
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hN : NFL (pre ++ π :: rest) := hsumY ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hxF : ∀ n, WNF (xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) n) :=
    fun n => (H.tower n).2.2.hx
  have hT : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) n)) := by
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
  have hbP : Lt (base π) (.Psi .zero π Vp) := hbP0
  have hns : nsum (base π) (.Psi .zero π Vp) = oadd (.Psi .zero π Vp) (base π) :=
    nsum_eq_oadd_of_lt hbF' hP rfl fun u hu => by
      rw [summands_principal hbp, List.mem_singleton] at hu
      rw [hu]
      exact hbP
  have hbig : ∀ ξ, (info π).seq.big ξ = oadd (base π) ξ := fun ξ => by rw [hr]; rfl
  have hx0 : xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) 0 =
      oadd (.Psi .zero π Vp) (base π) := by
    show nsum ((info π).seq.big .zero) (.Psi .zero π Vp) = _
    rw [hbig, oadd_zero, hns]
  have hPbF := wnf_oadd hP hbF'
  -- `P < t[0]`
  have hPt0 : Lt (.Psi .zero π Vp) ((info (.Psi .zero π X)).seq.nat 0) := by
    have hy := htF 0
    rw [hT 0, hx0] at hy ⊢
    refine FWOrder.k2 hy _ (fr_oadd_of_right (wnf_ofSummands hpreN) hPbF ?_)
    refine (mem_fr_iff hPbF).mpr ⟨_, ?_, mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ⟩
    rw [show oadd (Tm.Psi .zero π Vp) (base π) = oadd (ofSummands [.Psi .zero π Vp]) (base π) from rfl,
      summands_oadd_le (nfl_of_wnf_principal hP rfl) hbF' fun s hs' u hu => by
        rw [List.mem_singleton] at hs'
        rw [summands_principal hbp, List.mem_singleton] at hu
        rw [hs', hu]
        exact Or.inr hbP]
    simp
  have hPt : ∀ k, Lt (.Psi .zero π Vp) ((info (.Psi .zero π X)).seq.nat k) := by
    intro k
    induction k with
    | zero => exact hPt0
    | succ k ih => exact lt_transY hP (htF k) (htF (k + 1)) ih (hG k).2.2
  have hxs : ∀ k, xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) (k + 1) =
      (info (.Psi .zero π X)).seq.nat k := by
    intro k
    show (info π).seq.big (gamT .zero π pre (info π).seq .zero (.Psi .zero π Vp) (k + 1)) = _
    rw [← hnat k, hbig]
    exact oadd_absorb hbp hbF' (htF k) (htp k) (lt_transY hbF' hP (htF k) hbP (hPt k))
  -- 一段
  have step : ∀ k, LBI (xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) k)
      (xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) (k + 1)) →
      Lt (xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) k)
        (xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) (k + 1)) →
      LBI ((info (.Psi .zero π X)).seq.nat k) ((info (.Psi .zero π X)).seq.nat (k + 1)) := by
    intro k hL hxlt
    have hge : ∀ s, s ∈ pre → ∀ u,
        u ∈ summands (xT .zero π pre (info π).seq .zero (.Psi .zero π Vp) (k + 1)) → Le u s := by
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
      have hfX : f ∈ fr π X :=
        (mem_fr_iff hXF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hsm, hfs⟩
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
      rcases h2 with e | h2
      · -- `u = t[0]`：種は `t[0]` の真の部分項（隙間）
        subst e
        have hu1 : (info (.Psi .zero π X)).seq.nat 0 ≠ .one := by rw [hT 0]; intro h; cases h
        obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
        have hPs : Tm.Psi .zero π Vp ∈ subs ((info (.Psi .zero π X)).seq.nat 0) := by
          rw [hT 0, hx0]
          refine subs_psi_a (subs_trans (mem_subs_of_mem_summands (?_ : _ ∈ summands _)) (self_mem_subs _))
          rw [summands_oadd_le hpreN hPbF (fun s hs' u hu' => ?_)]
          · refine List.mem_append_right _ ?_
            rw [show oadd (Tm.Psi .zero π Vp) (base π) = oadd (ofSummands [.Psi .zero π Vp]) (base π) from rfl,
              summands_oadd_le (nfl_of_wnf_principal hP rfl) hbF' fun s hs' u hu => by
                rw [List.mem_singleton] at hs'
                rw [summands_principal hbp, List.mem_singleton] at hu
                rw [hs', hu]
                exact Or.inr hbP]
            simp
          · have hu'F := ((nfl_summands hPbF).1 u hu').1
            exact hpreπ s hs' u hu'F (lt_of_le_of_ltY hu'F hPbF hπF (summand_le hPbF hu')
              (oadd_lt_prin hP hbF' hπp hPπ (by rw [hbe]; exact lt_psi_targetY hbF)))
        exact gap_first hu hup hd0 hd1 hPs (fun e => by rw [← e] at h1; exact Lt.irrefl _ h1) h1
      · -- `u < t[0]`：種の戻りの一般形
        have hy0 := htF 0
        rw [hT 0] at hy0 h2
        refine seed_return_gen hP hy0 hπO ?_ ?_ u hu hup h1 h2
        · rw [hx0]
          exact lt_of_lt_of_leY (wnf_oadd (wnf_ofSummands hpreN) hPbF) (wnf_oadd (wnf_ofSummands hpreN) hπF)
            hP.psi.aF (oadd_lt_oadd (wnf_ofSummands hpreN) hPbF hπF
              (oadd_lt_prin hP hbF' hπp hPπ (by rw [hbe]; exact lt_psi_targetY hbF))) hVp
        · intro f hf
          rw [hx0] at hf
          rcases mem_fr_oadd (wnf_ofSummands hpreN) hPbF hf with h | h
          · exact hfrpre f h
          · rcases mem_fr_oadd hP hbF' h with h | h
            · left
              rw [fr] at h
              simp only [lt_psi_targetY hP, ↓reduceIte, List.mem_singleton] at h
              exact h
            · rw [hbe] at h
              rw [fr] at h
              simp only [lt_psi_targetY hbF, ↓reduceIte, List.mem_singleton] at h
              rw [h, ← hbe]
              exact Or.inr hbP
    · rw [hx0, hxs 0]
      exact oadd_lt_prin hP hbF' (htp 0) hPt0 (lt_transY hbF' hP (htF 0) hbP hPt0)
  | succ n ih =>
    refine step (n + 1) ?_ ?_
    · rw [hxs n, hxs (n + 1)]
      exact ih
    · rw [hxs n, hxs (n + 1)]
      exact (hG n).2.2


end RTKA.Fund

namespace RTKA.Fund

open Tm W

/-- 極限の引数への種の挿入の残り（Mahlo 添字が一般の `K_m` の正準な塔・正則項 `σ`・`R = π` の場合も除く） -/
def SeedLimRest5 : Prop :=
  ∀ π X p, WNF (.Psi .zero π X) → X ≠ .zero → ¬ isSucc X = true → maxL (frB π X) = some p →
    (info (.Psi .zero π X)).seq = insertAtL π (info π).fam π p (info X).sums →
    (info (.Psi .zero π X)).seq ≠ .mul p 2 →
    ¬ (∃ G, (info (.Psi .zero π X)).seq = .tower G ∧ WNF G ∧ (G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G)) →
    ¬ (∃ (H L : List Tm) (R Vp : Tm), summands X = H ++ R :: L ∧ p = .Psi .zero π Vp ∧ mi π = .one ∧ dom R = .omega ∧
      Lt p R ∧ Le π R ∧ Le (oadd (ofSummands H) R) Vp ∧ (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧
      (∀ n f, f ∈ fr π ((info R).seq.nat n) → Lt f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H R (info R).seq p .zero) →
    ¬ (∃ (pre rest : List Tm) (m : Nat) (Vp : Tm), summands X = pre ++ .K m :: rest ∧ p = .Psi .zero π Vp ∧
      mi π = .one ∧ Le (oadd (ofSummands pre) (.K m)) Vp ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧
      ltB (.K m) π = false ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero p = .zero ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre (.K m) (info (.K m)).seq p .zero ∧
      ∃ N, Lt p ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (∃ (H rest : List Tm) (σ Vp : Tm), summands X = H ++ σ :: rest ∧ p = .Psi .zero π Vp ∧ mi π = .one ∧
      Le (oadd (ofSummands H) σ) Vp ∧ (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧ (∀ f, f ∈ fr π σ → Lt f p) ∧
      IsTgt σ ∧ σ ≠ π ∧ ltB σ π = false ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero p ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq p .zero) →
    ¬ (∃ (pre rest : List Tm) (Vp : Tm), summands X = pre ++ π :: rest ∧ p = .Psi .zero π Vp ∧ mi π = .one ∧
      Le (oadd (ofSummands pre) π) Vp ∧ Lt (base π) p ∧ (∀ f, f ∈ fr π (ofSummands pre) → Le f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq p .zero) →
    ¬ (∃ (pre rest : List Tm) (m : Nat) (Vp : Tm), summands X = pre ++ .K m :: rest ∧ p = .Psi .zero π Vp ∧
      (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi .zero π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands pre) (.K m)) Vp ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧
      ltB (.K m) π = false ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero p = .zero ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre (.K m) (info (.K m)).seq p .zero ∧
      ∃ N, Lt p ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (∃ (H rest : List Tm) (σ Vp : Tm), summands X = H ++ σ :: rest ∧ p = .Psi .zero π Vp ∧
      (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi .zero π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands H) σ) Vp ∧ (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧ (∀ f, f ∈ fr π σ → Lt f p) ∧
      IsTgt σ ∧ σ ≠ π ∧ ltB σ π = false ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero p ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq p .zero) →
    ¬ (∃ (pre rest : List Tm) (Vp : Tm), summands X = pre ++ π :: rest ∧ p = .Psi .zero π Vp ∧
      (∀ c, π ≠ .Om c) ∧
      Le (oadd (ofSummands pre) π) Vp ∧ Lt (base π) p ∧ (∀ f, f ∈ fr π (ofSummands pre) → Le f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq p .zero) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem seedLimRest4_of (h : SeedLimRest5) : SeedLimRest4 := by
  intro π X p ht hX0 hs hp he hm hT hc hk ho hi hIH
  have hXF := ht.psi.aF
  have hPF : ∀ Vp, p = .Psi .zero π Vp → WNF (.Psi .zero π Vp) := fun Vp e => by
    have hpm : p ∈ fr π X := by
      have := maxL_mem hp
      rwa [frB_eq_fr] at this
    rw [← e]
    exact hXF.of_mem_subs (fr_spec hpm).1
  by_cases hk' : ∃ (pre rest : List Tm) (m : Nat) (Vp : Tm), summands X = pre ++ .K m :: rest ∧
      p = .Psi .zero π Vp ∧ (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi .zero π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands pre) (.K m)) Vp ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧
      ltB (.K m) π = false ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero p = .zero ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre (.K m) (info (.K m)).seq p .zero ∧
      ∃ N, Lt p ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))
  · obtain ⟨pre, rest, m, Vp, hsum, rfl, hπ, hmiP, hXV, hVp, hfrH, hlt, hcan, hk0, hse, hgtN⟩ := hk'
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_seedlim_KG ht hd' (hPF Vp rfl) hπ hmiP hXV hsum hVp hfrH hlt hcan hk0 hse hgtN n
  by_cases ho' : ∃ (H rest : List Tm) (σ Vp : Tm), summands X = H ++ σ :: rest ∧ p = .Psi .zero π Vp ∧
      (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi .zero π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands H) σ) Vp ∧ (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧ (∀ f, f ∈ fr π σ → Lt f p) ∧
      IsTgt σ ∧ σ ≠ π ∧ ltB σ π = false ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero p ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq p .zero
  · obtain ⟨H, rest, σ, Vp, hsum, rfl, hπ, hmiP, hXV, hVp, hfrH, hfrσ, hσt, hσπ, hlt, hπb, hG, hse⟩ := ho'
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_seedlim_outRG ht hd' (hPF Vp rfl) hπ hmiP hXV hsum hVp hfrH hfrσ hσt hσπ hlt hπb hG hse n
  by_cases hi' : ∃ (pre rest : List Tm) (Vp : Tm), summands X = pre ++ π :: rest ∧ p = .Psi .zero π Vp ∧
      (∀ c, π ≠ .Om c) ∧
      Le (oadd (ofSummands pre) π) Vp ∧ Lt (base π) p ∧ (∀ f, f ∈ fr π (ofSummands pre) → Le f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq p .zero
  · obtain ⟨pre, rest, Vp, hsum, rfl, hπ, hVp, hbP, hfrp, hse⟩ := hi'
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_seedlim_inG ht hd' (hPF Vp rfl) hπ hsum hVp hbP hfrp hse n
  exact h π X p ht hX0 hs hp he hm hT hc hk ho hi hk' ho' hi' hIH

/-- 全体の帰着（極限の引数への種の挿入で、Mahlo 添字が一般の場合を証明した後の葉） -/
theorem ladderLB_of_leaves49 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest5)
    (hSA : SuccAppRest21) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves48 hI hD (seedLimRest4_of hS) hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
