import Compact.FS.LadSeedMIn

/-! 極限の引数への種の挿入が引数の下限で塞がる場合（`deadSeq`）：`t = Ψ^0_π(X)`、`X = pre ⊕ p`（最後の加数が最大の
前線 `p = Ψ^0_π(Y)`、`p < mi π`）、列は `t[n] = Ψ^p_π(pre ⊕ p[n])`（Mahlo 添字 `p` を固定した崩壊の梯子）。

* `seed_return_genI`：`seed_return_gen` の上の項 `y` の Mahlo 添字を一般（種以下）にしたもの。塞がった列の項
  `y = Ψ^p_π(A)` と種 `p` の間の主要項 `u` は `p < u[0]`（区間 `(p, y)` に `p` の上で極小な主要項はない）。 -/

namespace RTKA.Fund

open Tm W

/-- 種の厳密な戻り（上の項の Mahlo 添字が一般）：種 `P = Ψ^0_π(V_p)` と `y = Ψ^ξ_π(A)`（`A < V_p`、`A` の前線は
    `P` 以下、`ξ ≤ P`）の間の主要項 `u` は `P < u[0]` -/
theorem seed_return_genI {π Vp A ξ : Tm} (hP : WNF (.Psi .zero π Vp)) (hy : WNF (.Psi ξ π A))
    (hπ : ∀ c, π ≠ .Om c) (hAV : Lt A Vp) (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi .zero π Vp))
    (hξP : Le ξ (.Psi .zero π Vp)) :
    ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u → Lt u (.Psi ξ π A) →
      Lt (.Psi .zero π Vp) (fund u .zero) := by
  intro u hu hup h1 h2
  have hπF := hP.psi.piF
  have hVF := hP.psi.aF
  have hAF := hy.psi.aF
  have hξF := hy.psi.xiF
  have hu1 : u ≠ .one := fun e => by
    rw [e] at h1
    have := lt_oneY hP h1
    cases this
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
  by_cases hmin : MinOver (.Psi .zero π Vp) u
  · exfalso
    have hyπ : Lt (.Psi ξ π A) π := lt_psi_targetY hy
    have huπ : Lt u π := lt_transY hu hy hπF h2 hyπ
    have hc4 : IdxC4 π .zero (.Psi .zero π Vp) := fun _ _ _ _ _ h _ => absurd h (not_lt_zero _)
    -- `y` は引数が `A` を越え `P` より大きい崩壊の閉包に入る
    have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt A g → Lt (.Psi .zero π Vp) (.Psi s κ g) →
        Lt (.Psi s κ g) π → inC (.Psi ξ π A) g (.Psi s κ g) = true := by
      intro s κ g hdF hAg hPd hdπ
      have hgF := hdF.psi.aF
      have hπC : inC π g (.Psi s κ g) = true :=
        inC_of_fr_lt hπF hπF hdF hAF hgF hy.psi.Cpi (Or.inr hdπ) (Or.inr hAg)
          fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hdF (FWOrder.k2t hP f hf) hPd
      have hAC : inC A g (.Psi s κ g) = true :=
        inC_of_fr_lt hAF hπF hdF hAF hgF hy.psi.Ca (Or.inr hdπ) (Or.inr hAg)
          fun f hf => lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hP hdF (hfrA f hf) hPd
      have hξC : inC ξ g (.Psi s κ g) = true :=
        WFY.inC_of_ltY _ hξF hdF (lt_of_le_of_ltY hξF hP hdF hξP hPd)
      exact inC_psi_iff.mpr (Or.inr ⟨hπC, hξC, hAC, hAg⟩)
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
        Lt (.Psi .zero π Vp) τ → Lt τ π → Lt (.Psi ξ π A) τ := fun hch hτ hPτ hτπ =>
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
        have hAa : Lt A a := lt_transY hAF hVF hWF hAV hVW
        have hAC : inC A a (.Psi .zero π a) = true :=
          inC_of_fr_lt hAF hπF hu hAF hWF hy.psi.Ca (Or.inr (lt_psi_targetY hu)) (Or.inr hAa) fun f hf =>
            lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hP hu (hfrA f hf) h1
        have hξC : inC ξ a (.Psi .zero π a) = true :=
          WFY.inC_of_ltY _ hξF hu (lt_of_le_of_ltY hξF hP hu hξP h1)
        have hπC : inC π a (.Psi .zero π a) = true :=
          inC_of_fr_lt hπF hπF hu hAF hWF hy.psi.Cpi (Or.inr (lt_psi_targetY hu)) (Or.inr hAa)
            fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hu (FWOrder.k2t hP f hf) h1
        have hne : Tm.Psi ξ π A ≠ .Psi .zero π a := fun e => by
          cases e
          exact Lt.irrefl _ hAa
        have hyu : Lt (.Psi ξ π A) (.Psi .zero π a) := by
          rw [lt_psi_psiY rfl hne]
          exact Or.inr ⟨lt_psi_targetY hu, lt_psi_targetY hy, Or.inl ⟨hAa, hAC, hξC, hπC⟩⟩
        exact Lt.asymmY hu hy h2 hyu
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

/-- 鎖（`MChainZ`）の目標への崩壊の 0 番目は、鎖の端 `T = Ψ^{ζ₀}_π(c₀)` の底の 0 番目以上 -/
theorem chainZ_base {π A ξ y ζ₀ c₀ τ : Tm} (h : MChainZ π A ξ y ζ₀ c₀ τ) :
    ∀ a, WNF (.Psi .zero τ a) → Le (fund (base (.Psi ζ₀ π c₀)) .zero) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | top _ _ _ _ _ => intro a hw; exact base0_le_fund0 hw
  | step _ _ hch ih =>
    intro a hw
    obtain ⟨h0, hle⟩ := fund0_ge_floor hw
    have hle' := ih _ h0
    obtain ⟨hζ0, hk, -, -, -⟩ := hch.top_info
    have hbF := fund_wnf (wnf_base_psi hk hζ0) WNF.zero
    have hf0 := fund_wnf h0 WNF.zero
    have hf := fund_wnf hw WNF.zero
    exact le_transY hbF hf0 hf hle' (le_transY hf0 h0 hf (fund_zero_le h0) hle)

/-- 鎖の端も極小：鎖の始まりが `y` の上で極小なら、端 `T = Ψ^{ζ₀}_π(c₀)` も極小 -/
theorem chainZ_min {π A ξ y ζ₀ c₀ τ : Tm} (h : MChainZ π A ξ y ζ₀ c₀ τ) :
    WNF τ → MinOver y τ → MinOver y (.Psi ζ₀ π c₀) := by
  induction h with
  | top _ _ _ _ _ => exact fun _ hm => hm
  | step _ _ _ ih => exact fun hτ hm => ih hτ.psi.piF (MinOver.tgt hτ hm)

/-- 塞がった列の隣り合う項の区間の下界の核：`y = Ψ^P_π(pre ⊕ a)`、`y' = Ψ^P_π(pre ⊕ a')`（`P = Ψ^0_π(Y)`、`a, a' < P`、
    `pre ⊕ a' < Y`、`pre` の前線は `P` 未満）。区間の極小な主要項は、正則項なら `RegLB`、`π` への添字 0 の
    崩壊は `P` が閉包に入らないので区間になく、別の目標の崩壊は鎖の端 `T = Ψ^ζ_π(c)`（`c ≤ pre ⊕ a'` は押し込み）の
    底の 0 番目で押さえる（仮定 `hTop`） -/
theorem lbi_dead_core {π Y a a' : Tm} {pre : List Tm}
    (hP : WNF (.Psi .zero π Y)) (hπO : ∀ c, π ≠ .Om c) (hNR : NFL (pre ++ [.Psi .zero π Y]))
    (haF : WNF a) (ha'F : WNF a') (haP : Lt a (.Psi .zero π Y)) (ha'P : Lt a' (.Psi .zero π Y))
    (hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π Y))
    (hy : WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)))
    (hy' : WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a')))
    (hA'Y : Lt (oadd (ofSummands pre) a') Y)
    (hR : RegLB (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a))
      (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a')))
    (hTop : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero →
      Lt (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (.Psi ζ π c) →
      MinOver (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (.Psi ζ π c) →
      (Lt (oadd (ofSummands pre) a) c ∨ (c = oadd (ofSummands pre) a ∧ Lt (.Psi .zero π Y) ζ)) →
      Le c (oadd (ofSummands pre) a') →
      Le (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (fund (base (.Psi ζ π c)) .zero)) :
    LBI (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a))
      (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a')) := by
  have hπF := hP.psi.piF
  have hYF := hP.psi.aF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hyπ := lt_psi_targetY hy
  have hy'π := lt_psi_targetY hy'
  have hPy : Lt (.Psi .zero π Y) (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) := idx_lt_psi hy hPπ
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hPHF := wnf_oadd hHF hP
  -- `pre ⊕ x`（`x < P`）の前線は `P` 未満
  have hfrS : ∀ x, WNF x → Lt x (.Psi .zero π Y) → ∀ f, f ∈ fr π (oadd (ofSummands pre) x) →
      Lt f (.Psi .zero π Y) := by
    intro x hxF hxP f hf
    rcases mem_fr_oadd hHF hxF hf with h | h
    · exact hfrH f h
    · exact lt_of_le_of_ltY (hxF.of_mem_subs (fr_spec h).1) hxF hP (fr_leY hπF hxF h) hxP
  have hA'HP : Lt (oadd (ofSummands pre) a') (oadd (ofSummands pre) (.Psi .zero π Y)) :=
    oadd_lt_oadd hHF ha'F hP ha'P
  -- `[pre ⊕ a, pre ⊕ a']` の元の前線は `P` 未満
  have hfrB : ∀ v, WNF v → Le (oadd (ofSummands pre) a) v → Le v (oadd (ofSummands pre) a') →
      ∀ f, f ∈ fr π v → Lt f (.Psi .zero π Y) := by
    intro v hvF h1 h2
    obtain ⟨v₁, hv₁F, -, hv₁P, hve, -⟩ :=
      between_pre hNR haF haP hvF h1 (lt_of_le_of_ltY hvF hA'F hPHF h2 hA'HP)
    rw [hve]
    exact hfrS v₁ hv₁F hv₁P
  have hπC : inC π (oadd (ofSummands pre) a) (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) = true :=
    inC_tgt_of_k2t hy fun v hv => FWOrder.k2t hy v hv
  have hπCP : inC π Y (.Psi .zero π Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy' hπF h2 hy'π
  rcases min_shape_gen hy hw hwp h1 hwπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, b, rfl, hs⟩ | ⟨ρ, b, rfl⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨m, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨m, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, b, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, b, rfl, hs⟩) h1 h2)
  · by_cases hρ : ρ = π
    · -- `π` への添字 0 の崩壊は区間にない
      exfalso
      rw [hρ] at hw h1 h2 hmin hwπ
      have hWF := hw.psi.aF
      have hfrW : ∀ f, f ∈ fr π b → Lt f (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) := fun f hf =>
        hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
      have hne1 : Tm.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a) ≠ .Psi .zero π b := fun e => by cases e
      -- `y < w` から `A < b`、`P, π ∈ C(b, w)`
      obtain ⟨hAb, hPC, hπCw⟩ : Lt (oadd (ofSummands pre) a) b ∧ inC (.Psi .zero π Y) b (.Psi .zero π b) = true ∧
          inC π b (.Psi .zero π b) = true := by
        rcases (lt_psi_psiY rfl hne1).mp h1 with h | ⟨-, -, h | h | h | h⟩
        · exact absurd hwπ h
        · exact ⟨h.1, h.2.2.1, h.2.2.2⟩
        · exfalso
          apply h.2
          exact ⟨inC_of_fr_lt hWF hπF hy hWF hAF hw.psi.Ca (Or.inr hyπ) (le_of_ne_gtY hWF hAF h.1) hfrW,
            inC_zero _ _, hπC⟩
        · exact absurd h.2.2.1 (not_lt_zero _)
        · exact absurd ((inC_zero _ _).symm.trans h.2) (by decide)
      -- `w ≤ y'` から `b ≤ A'`
      have hbA' : Le b (oadd (ofSummands pre) a') := by
        have hne2 : Tm.Psi .zero π b ≠ .Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a') := fun e => by cases e
        have h2' := h2.resolve_left hne2
        rcases (lt_psi_psiY rfl hne2).mp h2' with h | ⟨-, -, h | h | h | h⟩
        · exact absurd hy'π h
        · exact Or.inr h.1
        · exfalso
          apply h.2
          refine ⟨inC_of_fr_lt hA'F hπF hw hA'F hWF hy'.psi.Ca (Or.inr (lt_psi_targetY hw))
            (le_of_ne_gtY hA'F hWF h.1) fun f hf => ?_, hPC, hπCw⟩
          exact lt_transY (hA'F.of_mem_subs (fr_spec hf).1) hP hw (hfrS a' ha'F ha'P f hf)
            (lt_transY hP hy hw hPy h1)
        · exact Or.inl (FWOrder.eq hWF hA'F h.1)
        · exact absurd h.1 (not_lt_zero _)
      have hbY : Lt b Y := lt_of_le_of_ltY hWF hA'F hYF hbA' hA'Y
      rcases inC_psi_iff.mp hPC with hPw | ⟨-, -, -, hYb⟩
      · -- `P < w` は起きない：`b` の前線は `P` 未満で `b < Y`
        have hbC : inC b Y (.Psi .zero π Y) = true :=
          inC_of_fr_lt hWF hπF hP hWF hYF hw.psi.Ca (Or.inr hPπ) (Or.inr hbY)
            (hfrB b hWF (Or.inr hAb) hbA')
        have hne3 : Tm.Psi .zero π b ≠ .Psi .zero π Y := fun e => by
          cases e
          exact Lt.irrefl _ hbY
        have hwP : Lt (.Psi .zero π b) (.Psi .zero π Y) := by
          rw [lt_psi_psiY rfl hne3]
          exact Or.inr ⟨hPπ, lt_psi_targetY hw, Or.inl ⟨hbY, hbC, inC_zero _ _, hπCP⟩⟩
        exact Lt.asymmY hP hw hPw hwP
      · exact Lt.asymmY hYF hWF hYb hbY
    · -- 別の目標：鎖の端
      obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt_gen hy hw hρ h1 hwπ hmin
      have hc4 := idxC4_of_lt hy hPπ
      obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hy hπO hc4 _ ρ (Nat.le_refl _) hw.psi.piF hw.psi.tgt hyρ hρπ' hminρ
      obtain ⟨hζ₀0, hk, hyk, hc, -⟩ := hch.top_info
      have hb0 := chainZ_base hch b hw
      have hc0F := hk.psi.aF
      obtain ⟨-, hc0b⟩ := chain_arg hch.toM _ _ hw
      have hf := fund_wnf hw WNF.zero
      have hbF0 := fund_wnf (wnf_base_psi hk hζ₀0) WNF.zero
      have hminT := chainZ_min hch hw.psi.piF hminρ
      -- 押し込み：`c₀ ≤ A'`
      have hy'C : ∀ s κ g, WNF (.Psi s κ g) → Lt (oadd (ofSummands pre) a') g →
          Lt (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (.Psi s κ g) → Lt (.Psi s κ g) π →
          inC (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a')) g (.Psi s κ g) = true := by
        intro s κ g hdF hA'g hyd hdπ
        have hgF := hdF.psi.aF
        have hπC' : inC π g (.Psi s κ g) = true :=
          inC_of_fr_lt hπF hπF hdF hA'F hgF hy'.psi.Cpi (Or.inr hdπ) (Or.inr hA'g)
            fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hy hdF (FWOrder.k2t hy f hf) hyd
        have hA'C : inC (oadd (ofSummands pre) a') g (.Psi s κ g) = true :=
          inC_of_fr_lt hA'F hπF hdF hA'F hgF hy'.psi.Ca (Or.inr hdπ) (Or.inr hA'g)
            fun f hf => lt_transY (hA'F.of_mem_subs (fr_spec hf).1) hP hdF (hfrS a' ha'F ha'P f hf)
              (lt_transY hP hy hdF hPy hyd)
        have hPC' : inC (.Psi .zero π Y) g (.Psi s κ g) = true :=
          WFY.inC_of_ltY _ hP hdF (lt_transY hP hy hdF hPy hyd)
        exact inC_psi_iff.mpr (Or.inr ⟨hπC', hPC', hA'C, hA'g⟩)
      have hc0A' : Le c₀ (oadd (ofSummands pre) a') := by
        refine le_of_not_ltY hA'F hc0F fun hlt => ?_
        have hy'ρ := chain_push_lt hy hA'F hy' hy'π hy'C hch.toM hw.psi.piF hyρ hρπ' hlt
        have hA'b := lt_transY hA'F hc0F hw.psi.aF hlt hc0b
        exact not_lt_of_leY hw hy' h2 (coll_psiY hw _ hy' (hy'C _ _ _ hw hA'b h1 hwπ) hy'ρ)
      exact le_transY hy hbF0 hf (hTop ζ₀ c₀ hk hζ₀0 hyk hminT hc hc0A') hb0

/-- 塞がった列の鎖の端の底の下界（床の型の残りの義務）：`y = Ψ^P_π(pre ⊕ a)`（`P = Ψ^0_π(Y)`、`a < a' < P`、
    `LBI a a'`、`pre ⊕ a' < Y`、`pre` の前線は `P` 未満、`pre` の加数は `π` 以上、`π ≤ mi π`、`idxOK π P`）の区間
    `(y, y']` に入る鎖の端 `T = Ψ^ζ_π(c)`（`y < T`、`T` は `y` の上で極小、`c ∈ [pre ⊕ a, pre ⊕ a']`）の底の
    0 番目は `y` 以上 -/
def DeadFloor : Prop :=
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
      Le (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (fund (base (.Psi ζ π c)) .zero)

/-- 塞がった列（`X = pre ⊕ P`、`P = Ψ^0_π(Y)` は ω 型、`X ≤ Y`、列 `t[n] = Ψ^P_π(pre ⊕ P[n])`）の区間の下界
    （床の型の義務 `DeadFloor` を仮定） -/
theorem lbi_dead (hDF : DeadFloor) {π X Y : Tm} {pre : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hπO : ∀ c, π ≠ .Om c)
    (hsum : summands X = pre ++ [.Psi .zero π Y]) (hXY : Le X Y)
    (hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π Y))
    (hpre : ∀ s, s ∈ pre → Le π s) (hπm : Le π (mi π)) (hidx : idxOK π (.Psi .zero π Y) = true)
    (hdP : dom (.Psi .zero π Y) = .omega)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.mahlo (.Psi .zero π Y) π) pre (.Psi .zero π Y) (info (.Psi .zero π Y)).seq .zero .zero)
    (hIH : SubLad (.Psi .zero π X)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hXF := ht.psi.aF
  have hN0 : NFL (pre ++ [.Psi .zero π Y]) := hsum ▸ nfl_summands hXF
  have hPm : Tm.Psi .zero π Y ∈ summands X := by
    rw [hsum]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hPF : WNF (.Psi .zero π Y) := hXF.of_mem_subs (mem_subs_of_mem_summands hPm)
  have hPs : Tm.Psi .zero π Y ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hPm)
  have hPne : Tm.Psi .zero π Y ≠ .Psi .zero π X := ne_of_size_lt (by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hPm)
    simp only [Tm.size] at this ⊢
    omega)
  have hdP' : (info (.Psi .zero π Y)).seq.dom = .omega := hdP
  have hLP := (hIH _ hPs hPne).nat hdP'
  have hPI := seqI_dom_nat hPF hdP
  have hdr : ∀ σ, (info (.Psi .zero π Y)).seq.dom ≠ .big σ := fun σ e => by
    rw [hdP'] at e
    cases e
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi (.Psi .zero π Y) π (oadd (ofSummands pre) ((info (.Psi .zero π Y)).seq.nat n)) := by
    intro n
    rw [he, app_nat_of_not_big hdr]
    show Tm.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
    rw [zero_oadd ((hPI.1.good n).1), nsum_zero _ ((hPI.1.good n).1)]
  have hI := seqI_dom_nat ht hd
  have hHP : Le (oadd (ofSummands pre) (.Psi .zero π Y)) X := top_le hXF (rest := []) hsum
  have hpreF := wnf_ofSummands (nfl_append_left hN0)
  have hYF := hPF.psi.aF
  intro n
  obtain ⟨haF, haP⟩ := (hPI.1.good n).1, (hPI.1.good n).2.1
  obtain ⟨ha'F, ha'P⟩ := (hPI.1.good (n + 1)).1, (hPI.1.good (n + 1)).2.1
  have haa' := (hPI.1.good n).2.2
  have hy := (hI.1.good n).1
  have hy' := (hI.1.good (n + 1)).1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hnat n] at hy
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)] at hR
  rw [hnat n, hnat (n + 1)]
  have hA'Y : Lt (oadd (ofSummands pre) ((info (.Psi .zero π Y)).seq.nat (n + 1))) Y :=
    lt_of_lt_of_leY (wnf_oadd hpreF ha'F) hXF hYF
      (lt_of_lt_of_leY (wnf_oadd hpreF ha'F) (wnf_oadd hpreF hPF) hXF (oadd_lt_oadd hpreF ha'F hPF ha'P) hHP) hXY
  exact lbi_dead_core hPF hπO hN0 haF ha'F haP ha'P hfrH hy hy' hA'Y hR
    (hDF π Y _ _ pre hPF hπO hN0 hpre hπm hidx hdP haF ha'F haP ha'P haa' (hLP n) hfrH hy hy' hA'Y)

/-- 極限の引数への種の挿入の残り（引数の下限で塞がる場合（`deadSeq`、`X = pre ⊕ p`）も除く） -/
def SeedLimRest6 : Prop :=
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
    ¬ (∃ (pre : List Tm) (Y : Tm), summands X = pre ++ [.Psi .zero π Y] ∧ p = .Psi .zero π Y ∧ (∀ c, π ≠ .Om c) ∧
      Le X Y ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧ (∀ s, s ∈ pre → Le π s) ∧ Le π (mi π) ∧
      idxOK π p = true ∧ dom p = .omega ∧
      (info (.Psi .zero π X)).seq = .app π (.mahlo p π) pre p (info p).seq .zero .zero) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq
theorem seedLimRest5_of (h : SeedLimRest6) (hDF : DeadFloor) : SeedLimRest5 := by
  intro π X p ht hX0 hs hp he hm hT hc hk ho hi hk' ho' hi' hIH
  by_cases hdead : ∃ (pre : List Tm) (Y : Tm), summands X = pre ++ [.Psi .zero π Y] ∧ p = .Psi .zero π Y ∧
      (∀ c, π ≠ .Om c) ∧ Le X Y ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧ (∀ s, s ∈ pre → Le π s) ∧
      Le π (mi π) ∧ idxOK π p = true ∧ dom p = .omega ∧
      (info (.Psi .zero π X)).seq = .app π (.mahlo p π) pre p (info p).seq .zero .zero
  · obtain ⟨pre, Y, hsum, rfl, hπ, hXY, hfrH, hpre, hπm, hidx, hdP, hse⟩ := hdead
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_dead hDF ht hd' hπ hsum hXY hfrH hpre hπm hidx hdP hse hIH n
  · exact h π X p ht hX0 hs hp he hm hT hc hk ho hi hk' ho' hi' hdead hIH

/-- 全体の帰着（極限の引数への種の挿入が塞がる場合を床の型の義務 `DeadFloor` に帰着した後の葉） -/
theorem ladderLB_of_leaves51 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest6) (hDF : DeadFloor)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves50 hI hD (seedLimRest5_of hS hDF) hSA hSD hSI hSM hFS hFL hFM

/-! ### 床の型の義務 `DeadFloor` の準備 -/

/-- Mahlo 型の崩壊 `T = Ψ^ζ_π(c)` の底の列は `mahloSeq`（種は `T` の前線の最大） -/
theorem info_base_psiM {ζ π c : Tm} (hk : WNF (.Psi ζ π c)) (hζ : ζ ≠ .zero) :
    (info (.Psi .zero (.Psi ζ π c) (sc c))).seq =
      mahloSeq π (info π).fam (.Psi ζ π c) c (info c).sums ζ (info ζ).sums
        (maxL (frB (.Psi ζ π c) (.Psi ζ π c))) := by
  have ht : WNF (.Psi .zero (.Psi ζ π c) (sc c)) := wnf_base_psi hk hζ
  have hcF := hk.psi.aF
  have hss : isSucc (sc c) = true := isSucc_succT c
  have hval : validR (.Psi ζ π c) (pred (sc c)) = false := by
    show validR (.Psi ζ π c) (pred (succT c)) = false
    rw [pred_succT hcF]
    show ltB c c = false
    exact ltB_self c
  rw [info_seq_psi0, cs_floor ht hss hval, info_fam_psi, famSeq]

/-- 種の厳密な戻り（種と上の項の Mahlo 添字がともに一般）：種 `P = Ψ^ζ_π(V_p)`（`ζ < π`）と `y = Ψ^ξ_π(A)`
    （`A < V_p`、`A` の前線は `P` 以下、`ξ ≤ P`）の間の主要項 `u` は `P < u[0]` -/
theorem seed_return_genM {π Vp A ξ ζ : Tm} (hP : WNF (.Psi ζ π Vp)) (hζπ : Lt ζ π) (hy : WNF (.Psi ξ π A))
    (hπ : ∀ c, π ≠ .Om c) (hAV : Lt A Vp) (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi ζ π Vp))
    (hξP : Le ξ (.Psi ζ π Vp)) :
    ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ζ π Vp) u → Lt u (.Psi ξ π A) →
      Lt (.Psi ζ π Vp) (fund u .zero) := by
  intro u hu hup h1 h2
  have hπF := hP.psi.piF
  have hVF := hP.psi.aF
  have hAF := hy.psi.aF
  have hξF := hy.psi.xiF
  have hu1 : u ≠ .one := fun e => by
    rw [e] at h1
    have := lt_oneY hP h1
    cases this
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
  by_cases hmin : MinOver (.Psi ζ π Vp) u
  · exfalso
    have hyπ : Lt (.Psi ξ π A) π := lt_psi_targetY hy
    have huπ : Lt u π := lt_transY hu hy hπF h2 hyπ
    have hc4 : IdxC4 π ζ (.Psi ζ π Vp) := idxC4_of_lt hP hζπ
    -- `y` は引数が `A` を越え `P` より大きい崩壊の閉包に入る
    have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt A g → Lt (.Psi ζ π Vp) (.Psi s κ g) →
        Lt (.Psi s κ g) π → inC (.Psi ξ π A) g (.Psi s κ g) = true := by
      intro s κ g hdF hAg hPd hdπ
      have hgF := hdF.psi.aF
      have hπC : inC π g (.Psi s κ g) = true :=
        inC_of_fr_lt hπF hπF hdF hAF hgF hy.psi.Cpi (Or.inr hdπ) (Or.inr hAg)
          fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hdF (FWOrder.k2t hP f hf) hPd
      have hAC : inC A g (.Psi s κ g) = true :=
        inC_of_fr_lt hAF hπF hdF hAF hgF hy.psi.Ca (Or.inr hdπ) (Or.inr hAg)
          fun f hf => lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hP hdF (hfrA f hf) hPd
      have hξC : inC ξ g (.Psi s κ g) = true :=
        WFY.inC_of_ltY _ hξF hdF (lt_of_le_of_ltY hξF hP hdF hξP hPd)
      exact inC_psi_iff.mpr (Or.inr ⟨hπC, hξC, hAC, hAg⟩)
    -- 鎖の端の引数は `A` を越える
    have hcA : ∀ {ζ₀ c₀ τ : Tm}, MChainZ π Vp ζ (.Psi ζ π Vp) ζ₀ c₀ τ → Lt A c₀ := by
      intro ζ₀ c₀ τ hch
      obtain ⟨-, hk, -, hc, -⟩ := hch.top_info
      rcases hc with h | ⟨e, -⟩
      · exact lt_transY hAF hVF hk.psi.aF hAV h
      · rw [e]
        exact hAV
    -- 鎖に乗る目標は `y` より大きい
    have hpush : ∀ {ζ₀ c₀ τ : Tm}, MChainZ π Vp ζ (.Psi ζ π Vp) ζ₀ c₀ τ → WNF τ →
        Lt (.Psi ζ π Vp) τ → Lt τ π → Lt (.Psi ξ π A) τ := fun hch hτ hPτ hτπ =>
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
        have hfrW : ∀ f, f ∈ fr π a → Lt f (.Psi ζ π Vp) := fun f hf =>
          hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
            (FWOrder.k2 hu f hf)
        have hVW : Lt Vp a := by
          rcases triY hWF hVF with h | h | h
          · exfalso
            have hne0 : Tm.Psi .zero π a ≠ .Psi ζ π Vp := fun e => by
              cases e
              exact Lt.irrefl _ h
            have haC : inC a Vp (.Psi ζ π Vp) = true :=
              inC_of_fr_lt hWF hπF hP hWF hVF hu.psi.Ca (Or.inr (lt_psi_targetY hP)) (Or.inr h) hfrW
            have hπCV : inC π Vp (.Psi ζ π Vp) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
            have huP : Lt (.Psi .zero π a) (.Psi ζ π Vp) := by
              rw [lt_psi_psiY rfl hne0]
              exact Or.inr ⟨lt_psi_targetY hP, lt_psi_targetY hu, Or.inl ⟨h, haC, inC_zero _ _, hπCV⟩⟩
            exact Lt.asymmY hP hu h1 huP
          · exfalso
            rw [h] at h1 hu
            by_cases hζ0 : ζ = .zero
            · rw [hζ0] at h1
              exact Lt.irrefl _ h1
            · exact Lt.asymmY hP hu h1 (psi0_lt_idx hu hP hζ0)
          · exact h
        have hAa : Lt A a := lt_transY hAF hVF hWF hAV hVW
        have hAC : inC A a (.Psi .zero π a) = true :=
          inC_of_fr_lt hAF hπF hu hAF hWF hy.psi.Ca (Or.inr (lt_psi_targetY hu)) (Or.inr hAa) fun f hf =>
            lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hP hu (hfrA f hf) h1
        have hξC : inC ξ a (.Psi .zero π a) = true :=
          WFY.inC_of_ltY _ hξF hu (lt_of_le_of_ltY hξF hP hu hξP h1)
        have hπC : inC π a (.Psi .zero π a) = true :=
          inC_of_fr_lt hπF hπF hu hAF hWF hy.psi.Cpi (Or.inr (lt_psi_targetY hu)) (Or.inr hAa)
            fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hu (FWOrder.k2t hP f hf) h1
        have hne : Tm.Psi ξ π A ≠ .Psi .zero π a := fun e => by
          cases e
          exact Lt.irrefl _ hAa
        have hyu : Lt (.Psi ξ π A) (.Psi .zero π a) := by
          rw [lt_psi_psiY rfl hne]
          exact Or.inr ⟨lt_psi_targetY hu, lt_psi_targetY hy, Or.inl ⟨hAa, hAC, hξC, hπC⟩⟩
        exact Lt.asymmY hu hy h2 hyu
      · obtain ⟨hPρ, hρπ', hminρ⟩ := min_tgt_gen hP hu hρ h1 huπ hmin
        obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ ρ (Nat.le_refl _) hu.psi.piF hu.psi.tgt hPρ hρπ'
          hminρ
        have hyρ := hpush hch hu.psi.piF hPρ hρπ'
        obtain ⟨hc0F, hc0a⟩ := chain_arg hch.toM _ _ hu
        have hAa : Lt A a := lt_transY hAF hc0F hu.psi.aF (hcA hch) hc0a
        exact Lt.asymmY hu hy h2 (coll_psiY hu _ hy (hz _ _ _ hu hAa h1 huπ) hyρ)
  · obtain ⟨v, hv, hne, hlt, hPv⟩ : ∃ v, v ∈ subs u ∧ v ≠ u ∧ Lt v u ∧ ¬ Lt v (.Psi ζ π Vp) :=
      Classical.byContradiction fun hn => hmin fun v hv hne hlt =>
        Classical.byContradiction fun h' => hn ⟨v, hv, hne, hlt, h'⟩
    have hvF := hu.of_mem_subs hv
    exact lt_of_le_of_ltY hP hvF (fund_wnf hu WNF.zero) (le_of_not_ltY hvF hP hPv)
      (gap_first hu hup hd0 hd1 hv hne hlt)

/-- 種つきの列の鎖の端の下界（Mahlo 型の種 `P = Ψ^ζ_π(V_p)`、`mi π < P`、`X ≤ V_p`）：`y = Ψ^0_π(A)`（`A` の前線は `P` 以下、
    `P < y`）、端 `T = Ψ^ζ_π(c)` が `y` より大きく `A ≤ c < X` なら `y ≤ mcanon(T)`。`c` の前線が全て `P` 未満なら
    `T < P`（添字は `mi π` 未満なので `P` 未満）となり矛盾するので、`c` に `P` 以上の前線があり `y ≤ Ψ^0_π(c)` -/
theorem seedlim_hMG {π Vp A X ζ : Tm} (hP : WNF (.Psi ζ π Vp)) (hy : WNF (.Psi .zero π A)) (hXF : WNF X)
    (hmiP : Lt (mi π) (.Psi ζ π Vp)) (hXV : Le X Vp)
    (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi ζ π Vp)) (hPy : Lt (.Psi ζ π Vp) (.Psi .zero π A)) :
    ∀ ζ' c, WNF (.Psi ζ' π c) → ζ' ≠ .zero → Lt (.Psi .zero π A) (.Psi ζ' π c) → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Le (.Psi .zero π A) (mcanon (.Psi ζ' π c) π c ζ') := by
  intro ζ' c hk hζ hyk hAc hcX _
  have hπF := hP.psi.piF
  have hVF := hP.psi.aF
  have hcF := hk.psi.aF
  have hζF := hk.psi.xiF
  have hcV : Lt c Vp := lt_of_lt_of_leY hcF hXF hVF hcX hXV
  have hPk : Lt (.Psi ζ π Vp) (.Psi ζ' π c) := lt_transY hP hy hk hPy hyk
  obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr π c ∧ Le (.Psi ζ π Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP : ∀ f, f ∈ fr π c → Lt f (.Psi ζ π Vp) := fun f hf =>
      Classical.byContradiction fun h' => hn ⟨f, hf, le_of_not_ltY (hcF.of_mem_subs (fr_spec hf).1) hP h'⟩
    have hcC : inC c Vp (.Psi ζ π Vp) = true :=
      inC_of_fr_lt hcF hπF hP hcF hVF hk.psi.Ca (Or.inr (lt_psi_targetY hP)) (Or.inr hcV) hfrP
    have hπC : inC π Vp (.Psi ζ π Vp) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
    have hζP : Lt ζ' (.Psi ζ π Vp) := lt_transY hζF (WFY.WNF.mi hπF) hP hk.psi.mlt hmiP
    have hζC : inC ζ' Vp (.Psi ζ π Vp) = true := WFY.inC_of_ltY _ hζF hP hζP
    have hne : Tm.Psi ζ' π c ≠ .Psi ζ π Vp := fun e => by
      cases e
      exact Lt.irrefl _ hcV
    have hkP : Lt (.Psi ζ' π c) (.Psi ζ π Vp) := by
      rw [lt_psi_psiY rfl hne]
      exact Or.inr ⟨lt_psi_targetY hP, lt_psi_targetY hk, Or.inl ⟨hcV, hcC, hζC, hπC⟩⟩
    exact Lt.asymmY hP hk hPk hkP
  have hb := wnf_base_psi hk hζ
  obtain ⟨hcanF, h0le, -⟩ := base_canon hb
  have hq : WNF (.Psi .zero π c) := (mctx_chain (X := sc c) hb (.refl _)).hw0
  have hPq : Lt (.Psi ζ π Vp) (.Psi .zero π c) :=
    lt_of_le_of_ltY hP (hcF.of_mem_subs (fr_spec hf).1) hq hPf (FWOrder.k2 hq f hf)
  have hyq : Le (.Psi .zero π A) (.Psi .zero π c) :=
    le_psi_of_fr hy hq hAc fun g hg =>
      lt_of_le_of_ltY (hy.psi.aF.of_mem_subs (fr_spec hg).1) hP hq (hfrA g hg) hPq
  exact le_transY hy hq hcanF hyq h0le

/-- 極限の引数への種の挿入（`R = K_m`、K の正準な塔、Mahlo 型の種 `p = Ψ^ζ_π(V_p)`、`ζ < π`）の列の区間の下界
    （`π` は `Ω` でない、`mi π < p`、`X ≤ V_p`） -/
theorem lbi_seedlim_KGM {π X Vp ζ : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hP : WNF (.Psi ζ π Vp))
    (hζπ : Lt ζ π) (hπ : ∀ c, π ≠ .Om c) (hmiP : Lt (mi π) (.Psi ζ π Vp)) (hXV : Le X Vp)
    (hsumY : summands X = pre ++ .K m :: rest) (hVp : Le (oadd (ofSummands pre) (.K m)) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi ζ π Vp)) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true)
    (hk0 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi ζ π Vp) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ζ π Vp) .zero)
    (hgtN : ∃ N, Lt (.Psi ζ π Vp) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) :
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
  have hPK : Lt (.Psi ζ π Vp) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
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
        (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi ζ π Vp))) := by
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
  have hHC : inC (ofSummands pre) Vp (.Psi ζ π Vp) = true :=
    inC_of_fr_lt hpreF hπF hP hX'F hVF hHC0 (Or.inr (lt_psi_targetY hP)) hVp hfrH
  -- 塔の項は `C(pred X, P)` に入るので、前線は種未満
  have hC : ∀ n, inC ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) Vp
      (.Psi ζ π Vp) = true := by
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
      have hDC : inC D Vp (.Psi ζ π Vp) = true := by
        rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact inC_one _ _
        · exact inC_oadd hpreF (hxF n) hHC ih
      exact inC_xi_iff.mpr (Or.inr ⟨hDC, hDY⟩)
  have hfrx : ∀ n f, f ∈ fr π ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt f (.Psi ζ π Vp) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  -- 加数の均質性
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt (.Psi ζ π Vp) u) ∨
      ∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
        Lt u (.Psi ζ π Vp) := by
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
  have hPx : ∀ j, N ≤ j → Lt (.Psi ζ π Vp) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero j)) :=
    fun j hj => lt_of_lt_of_leY hP (hxF N) (hxF j) hPN (mono_le_seq hxF H.x_mono hj)
  have hD : ∀ n W₁, WNF W₁ → Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ →
      Le W₁ (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi ζ π Vp)) →
      DescT ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hL := lbi_chain_seq hxF H.x_mono hLx (N + 1) n
    have hlt : Lt (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi ζ π Vp))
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
      (.Psi ζ π Vp))) Vp :=
    lt_of_lt_of_leY (wnf_oadd hpreF hnsF) hX'F hVF
      (oadd_lt_oadd hpreF hnsF hKF (nsum_lt_prin hxnF hP rfl (H.hxR (hγF n) (hγK n)) hPK)) hVp
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre) (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n))
      (.Psi ζ π Vp))) → Le f (.Psi ζ π Vp) := by
    intro f hf
    rcases mem_fr_oadd hpreF hnsF hf with h | h
    · exact Or.inr (hfrH f h)
    · rcases mem_fr_nsum hxnF hP h with h | h
      · exact Or.inr (hfrx n f h)
      · left
        rw [fr] at h
        simp only [lt_psi_targetY hP, ↓reduceIte, List.mem_singleton] at h
        exact h
  have hPy : Lt (.Psi ζ π Vp) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi ζ π Vp)))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hnsF (fr_nsum_of_right hxnF hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedlim_hMG hP hyF hXF hmiP hXV hfrA hPy ζ c hk hζ hyk hAc hcX hfrc
  rw [hy'] at hO
  rw [hy, hy']
  exact lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (hx0' n) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPK (Or.inr hπK) hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F
    (seed_return_genM hP hζπ hyF hπ hAV hfrA (zero_le _)) hmiP hR hO

/-- 極限の引数への種の挿入（`R = σ` は `π` より大きい正則項、塔の始点 0、種 `p = Ψ^0_π(V_p)`）の列の区間の下界
    （Mahlo 型の種 `p = Ψ^ζ_π(V_p)`、`ζ < π`、`π` は `Ω` でない、`mi π < p`、`X ≤ V_p`） -/
theorem lbi_seedlim_outRGM {π X σ Vp ζ : Tm} {H : List Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hP : WNF (.Psi ζ π Vp)) (hζπ : Lt ζ π) (hπ : ∀ c, π ≠ .Om c) (hmiP : Lt (mi π) (.Psi ζ π Vp)) (hXV : Le X Vp)
    {rest : List Tm} (hsumY : summands X = H ++ σ :: rest) (hVp : Le (oadd (ofSummands H) σ) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi ζ π Vp))
    (hfrσ : ∀ f, f ∈ fr π σ → Lt f (.Psi ζ π Vp))
    (hσt : IsTgt σ) (hσπ : σ ≠ π) (hlt : ltB σ π = false)
    (hπb : Lt π (base σ))
    (hG : Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero (.Psi ζ π Vp))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq (.Psi ζ π Vp) .zero) :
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
      .Psi .zero π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi ζ π Vp))) := by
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
  have hPσ : Lt (.Psi ζ π Vp) σ := lt_transY hP hπF hσF (lt_psi_targetY hP) hπσ
  have hfrx : ∀ k f, f ∈ fr π (xT .zero σ H (info σ).seq .zero .zero k) → Lt f (.Psi ζ π Vp) := by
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
  have hP0x : ∀ k u, u ∈ summands (xT .zero σ H (info σ).seq .zero .zero k) → Lt (.Psi ζ π Vp) u := by
    intro k u hu
    rw [summands_principal (hxp k), List.mem_singleton] at hu
    rw [hu]
    exact lt_transY hP hπF (hxF k) (lt_psi_targetY hP) (hxπ k)
  -- 降下列の仮定：`(x_n, x_{n+2})` の元は `x_n` を降下列に持つ
  have hDn : ∀ W₁, WNF W₁ → Lt (xT .zero σ H (info σ).seq .zero .zero n) W₁ →
      Le W₁ (nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi ζ π Vp)) →
      DescT (xT .zero σ H (info σ).seq .zero .zero n) W₁ := by
    intro W₁ hW₁F h1 h2
    have hLL := LBI.trans (hxF n) (hxF (n + 1)) (Or.inr (hxlt n)) (hLx n) (hLx (n + 1))
    have hns : nsum (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi ζ π Vp) =
        oadd (xT .zero σ H (info σ).seq .zero .zero (n + 1)) (.Psi ζ π Vp) := by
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
  have hAV : Lt (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi ζ π Vp))) Vp :=
    lt_of_lt_of_leY (wnf_oadd hHF hnsF) hX'F hP.psi.aF
      (oadd_lt_oadd hHF hnsF hσF (nsum_lt_prin hxnF hP hσN.2 (hxσ n) hPσ)) hVp
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi ζ π Vp))) →
      Le f (.Psi ζ π Vp) := by
    intro f hf
    rcases mem_fr_oadd hHF hnsF hf with h | h
    · exact Or.inr (hfrH f h)
    · rcases mem_fr_nsum hxnF hP h with h | h
      · exact Or.inr (hfrx n f h)
      · left
        rw [fr] at h
        simp only [lt_psi_targetY hP, ↓reduceIte, List.mem_singleton] at h
        exact h
  have hPy : Lt (.Psi ζ π Vp)
      (.Psi .zero π (oadd (ofSummands H) (nsum (xT .zero σ H (info σ).seq .zero .zero n) (.Psi ζ π Vp)))) :=
    FWOrder.k2 hy _ (fr_oadd_of_right hHF hnsF (fr_nsum_of_right hxnF hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n (hnat n) fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedlim_hMG hP hy hXF hmiP hXV hfrA hPy ζ c hk hζ hyk hAc hcX hfrc
  rw [hnat (n + 1)] at hO
  rw [hnat n, hnat (n + 1)]
  exact lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hxπ (n + 1))) (hxσ n) (hxσ (n + 1)) hPσ
    (Or.inr hπσ) hVp hfrH (hfrx n) (hfrx (n + 1)) (Or.inl (hP0x n)) (Or.inl (hP0x (n + 1))) (hLx n) hDn hy hy'
    (seed_return_genM hP hζπ hy hπ hAV hfrA (zero_le _)) hmiP hR hO

/-- 極限の引数への種の挿入（`R = π`、種 `p = Ψ^0_π(V_p)`、`pre ⊕ π ≤ V_p`）の列の区間の下界（Mahlo 型の種
    `p = Ψ^ζ_π(V_p)`、`ζ < π`、`π` は `Ω` でない） -/
theorem lbi_seedlim_inGM {π X Vp ζ : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hP : WNF (.Psi ζ π Vp)) (hζπ : Lt ζ π) (hπO : ∀ c, π ≠ .Om c)
    {pre rest : List Tm} (hsumY : summands X = pre ++ π :: rest) (hVp : Le (oadd (ofSummands pre) π) Vp)
    (hbP0 : Lt (base π) (.Psi ζ π Vp))
    (hfrpre : ∀ f, f ∈ fr π (ofSummands pre) → Le f (.Psi ζ π Vp))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq (.Psi ζ π Vp) .zero) :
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
  have hPπ : Lt (.Psi ζ π Vp) π := lt_psi_targetY hP
  have H : DiagHyp .zero π X .zero (.Psi ζ π Vp) pre rest π (info π).seq :=
    { ht := ht, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := hP, hQR := hPπ, hQσ := hPπ,
      hI := IdxHyp.zero ht, hξ := zero_le _ }
  have hlt : ltB π π = false := by simp [ltB, cmp_self]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      gamT .zero π pre (info π).seq .zero (.Psi ζ π Vp) (n + 1) := by
    intro n
    rw [he]
    exact app_nat_in (genPsi0 π) H hdπ hlt n
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hN : NFL (pre ++ π :: rest) := hsumY ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hxF : ∀ n, WNF (xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) n) :=
    fun n => (H.tower n).2.2.hx
  have hT : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) n)) := by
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
  have hbP : Lt (base π) (.Psi ζ π Vp) := hbP0
  have hns : nsum (base π) (.Psi ζ π Vp) = oadd (.Psi ζ π Vp) (base π) :=
    nsum_eq_oadd_of_lt hbF' hP rfl fun u hu => by
      rw [summands_principal hbp, List.mem_singleton] at hu
      rw [hu]
      exact hbP
  have hbig : ∀ ξ, (info π).seq.big ξ = oadd (base π) ξ := fun ξ => by rw [hr]; rfl
  have hx0 : xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) 0 =
      oadd (.Psi ζ π Vp) (base π) := by
    show nsum ((info π).seq.big .zero) (.Psi ζ π Vp) = _
    rw [hbig, oadd_zero, hns]
  have hPbF := wnf_oadd hP hbF'
  -- `P < t[0]`
  have hPt0 : Lt (.Psi ζ π Vp) ((info (.Psi .zero π X)).seq.nat 0) := by
    have hy := htF 0
    rw [hT 0, hx0] at hy ⊢
    refine FWOrder.k2 hy _ (fr_oadd_of_right (wnf_ofSummands hpreN) hPbF ?_)
    refine (mem_fr_iff hPbF).mpr ⟨_, ?_, mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ⟩
    rw [show oadd (Tm.Psi ζ π Vp) (base π) = oadd (ofSummands [.Psi ζ π Vp]) (base π) from rfl,
      summands_oadd_le (nfl_of_wnf_principal hP rfl) hbF' fun s hs' u hu => by
        rw [List.mem_singleton] at hs'
        rw [summands_principal hbp, List.mem_singleton] at hu
        rw [hs', hu]
        exact Or.inr hbP]
    simp
  have hPt : ∀ k, Lt (.Psi ζ π Vp) ((info (.Psi .zero π X)).seq.nat k) := by
    intro k
    induction k with
    | zero => exact hPt0
    | succ k ih => exact lt_transY hP (htF k) (htF (k + 1)) ih (hG k).2.2
  have hxs : ∀ k, xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) (k + 1) =
      (info (.Psi .zero π X)).seq.nat k := by
    intro k
    show (info π).seq.big (gamT .zero π pre (info π).seq .zero (.Psi ζ π Vp) (k + 1)) = _
    rw [← hnat k, hbig]
    exact oadd_absorb hbp hbF' (htF k) (htp k) (lt_transY hbF' hP (htF k) hbP (hPt k))
  -- 一段
  have step : ∀ k, LBI (xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) k)
      (xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) (k + 1)) →
      Lt (xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) k)
        (xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) (k + 1)) →
      LBI ((info (.Psi .zero π X)).seq.nat k) ((info (.Psi .zero π X)).seq.nat (k + 1)) := by
    intro k hL hxlt
    have hge : ∀ s, s ∈ pre → ∀ u,
        u ∈ summands (xT .zero π pre (info π).seq .zero (.Psi ζ π Vp) (k + 1)) → Le u s := by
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
        have hPs : Tm.Psi ζ π Vp ∈ subs ((info (.Psi .zero π X)).seq.nat 0) := by
          rw [hT 0, hx0]
          refine subs_psi_a (subs_trans (mem_subs_of_mem_summands (?_ : _ ∈ summands _)) (self_mem_subs _))
          rw [summands_oadd_le hpreN hPbF (fun s hs' u hu' => ?_)]
          · refine List.mem_append_right _ ?_
            rw [show oadd (Tm.Psi ζ π Vp) (base π) = oadd (ofSummands [.Psi ζ π Vp]) (base π) from rfl,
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
        refine seed_return_genM hP hζπ hy0 hπO ?_ ?_ (zero_le _) u hu hup h1 h2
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

/-- 極限の引数への種の挿入の残り（種が Mahlo 型 `Ψ^ζ_π(V_p)`（`ζ < π`）の K の正準な塔・正則項・`R = π` の場合も除く） -/
def SeedLimRest7 : Prop :=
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
    ¬ (∃ (pre : List Tm) (Y : Tm), summands X = pre ++ [.Psi .zero π Y] ∧ p = .Psi .zero π Y ∧ (∀ c, π ≠ .Om c) ∧
      Le X Y ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧ (∀ s, s ∈ pre → Le π s) ∧ Le π (mi π) ∧
      idxOK π p = true ∧ dom p = .omega ∧
      (info (.Psi .zero π X)).seq = .app π (.mahlo p π) pre p (info p).seq .zero .zero) →
    ¬ (∃ (pre rest : List Tm) (m : Nat) (Vp ζ : Tm), summands X = pre ++ .K m :: rest ∧ p = .Psi ζ π Vp ∧
      Lt ζ π ∧ (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi ζ π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands pre) (.K m)) Vp ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧
      ltB (.K m) π = false ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero p = .zero ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre (.K m) (info (.K m)).seq p .zero ∧
      ∃ N, Lt p ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (∃ (H rest : List Tm) (σ Vp ζ : Tm), summands X = H ++ σ :: rest ∧ p = .Psi ζ π Vp ∧
      Lt ζ π ∧ (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi ζ π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands H) σ) Vp ∧ (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧ (∀ f, f ∈ fr π σ → Lt f p) ∧
      IsTgt σ ∧ σ ≠ π ∧ ltB σ π = false ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero p ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq p .zero) →
    ¬ (∃ (pre rest : List Tm) (Vp ζ : Tm), summands X = pre ++ π :: rest ∧ p = .Psi ζ π Vp ∧
      Lt ζ π ∧ (∀ c, π ≠ .Om c) ∧
      Le (oadd (ofSummands pre) π) Vp ∧ Lt (base π) p ∧ (∀ f, f ∈ fr π (ofSummands pre) → Le f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq p .zero) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem seedLimRest6_of (h : SeedLimRest7) : SeedLimRest6 := by
  intro π X p ht hX0 hs hp he hm hT hc hk ho hi hk' ho' hi' hdead hIH
  have hXF := ht.psi.aF
  have hpm : p ∈ fr π X := by
    have := maxL_mem hp
    rwa [frB_eq_fr] at this
  have hpF : WNF p := hXF.of_mem_subs (fr_spec hpm).1
  by_cases hk'' : ∃ (pre rest : List Tm) (m : Nat) (Vp ζ : Tm), summands X = pre ++ .K m :: rest ∧ p = .Psi ζ π Vp ∧
      Lt ζ π ∧ (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi ζ π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands pre) (.K m)) Vp ∧ (∀ f, f ∈ fr π (ofSummands pre) → Lt f p) ∧
      ltB (.K m) π = false ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero p = .zero ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre (.K m) (info (.K m)).seq p .zero ∧
      ∃ N, Lt p ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))
  · obtain ⟨pre, rest, m, Vp, ζ, hsum, rfl, hζπ, hπ, hmiP, hXV, hVp, hfrH, hlt, hcan, hk0, hse, hgtN⟩ := hk''
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_seedlim_KGM ht hd' hpF hζπ hπ hmiP hXV hsum hVp hfrH hlt hcan hk0 hse hgtN n
  by_cases ho'' : ∃ (H rest : List Tm) (σ Vp ζ : Tm), summands X = H ++ σ :: rest ∧ p = .Psi ζ π Vp ∧
      Lt ζ π ∧ (∀ c, π ≠ .Om c) ∧ Lt (mi π) (.Psi ζ π Vp) ∧ Le X Vp ∧
      Le (oadd (ofSummands H) σ) Vp ∧ (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧ (∀ f, f ∈ fr π σ → Lt f p) ∧
      IsTgt σ ∧ σ ≠ π ∧ ltB σ π = false ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands H) σ) .zero p ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H σ (info σ).seq p .zero
  · obtain ⟨H, rest, σ, Vp, ζ, hsum, rfl, hζπ, hπ, hmiP, hXV, hVp, hfrH, hfrσ, hσt, hσπ, hlt, hπb, hG, hse⟩ := ho''
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_seedlim_outRGM ht hd' hpF hζπ hπ hmiP hXV hsum hVp hfrH hfrσ hσt hσπ hlt hπb hG hse n
  by_cases hi'' : ∃ (pre rest : List Tm) (Vp ζ : Tm), summands X = pre ++ π :: rest ∧ p = .Psi ζ π Vp ∧
      Lt ζ π ∧ (∀ c, π ≠ .Om c) ∧
      Le (oadd (ofSummands pre) π) Vp ∧ Lt (base π) p ∧ (∀ f, f ∈ fr π (ofSummands pre) → Le f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq p .zero
  · obtain ⟨pre, rest, Vp, ζ, hsum, rfl, hζπ, hπ, hVp, hbP, hfrp, hse⟩ := hi''
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_seedlim_inGM ht hd' hpF hζπ hπ hsum hVp hbP hfrp hse n
  exact h π X p ht hX0 hs hp he hm hT hc hk ho hi hk' ho' hi' hdead hk'' ho'' hi'' hIH

/-- 全体の帰着（極限の引数への種の挿入で、種が Mahlo 型の場合を証明した後の葉） -/
theorem ladderLB_of_leaves52 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7) (hDF : DeadFloor)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves51 hI hD (seedLimRest6_of hS) hDF hSA hSD hSI hSM hFS hFL hFM

/-! ### Mahlo 添字の塔（添字の上限 `K_1`）の一般の目標 -/

/-- `Ξ_1(b) < π`、`b ∈ C(Y, Ψ^γ_π(Y))`（同じ階）なら `Ξ_1(b) < Ψ^γ_π(Y)` -/
theorem xi1_lt_psiG {π b γ Y : Tm} (hq : WNF (.Psi γ π Y)) (hxF : WNF (.Xi 1 b))
    (hbπ : Lt (.Xi 1 b) π) (hbC : inC b Y (.Psi γ π Y) = true) (hl : lev π = 1) :
    Lt (.Xi 1 b) (.Psi γ π Y) := by
  have hπF := hq.psi.piF
  rcases triY hxF hq with h | h | h
  · exact h
  · cases h
  · exfalso
    rcases (lt_psi_xiY hl).mp h with h' | ⟨-, hn⟩
    · exact not_lt_of_leY hπF hxF (le_of_ne_gtY hπF hxF h') hbπ
    · rw [hbC] at hn
      cases hn

/-- 添字の上限が `K_1` の Mahlo 添字の塔の閉じた形（目標 `π < K_1` は `Ξ_1` について閉じる：`b < π` なら `Ξ_1(b) < π`） -/
theorem sK1_formG {π Y : Tm} (hπF : WNF π) (hπK : Lt π (.K 1)) (hl : lev π = 1)
    (hξ : ∀ b, WNF (.Xi 1 b) → (b = .one ∨ Lt b π) → Lt (.Xi 1 b) π)
    (hW : ∀ n, WNF ((sK1 π Y).nat n)) :
    ∀ n, WNF (gK1 (π) Y n) ∧ gK1 (π) Y (n + 1) = (sK1 (π) Y).nat n := by
  have hlt : ltB (.K 1) π = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF (WNF.K' (Nat.le_refl 1)) hπK (ltB_iff.mp h)
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gK1 (π) Y 0) := WNF.zero
    refine ⟨h0F, ?_⟩
    have h0 := hW 0
    rw [sK1_nat hlt 0 h0F] at h0 ⊢
    rw [gK1_succ 0 h0F]
    have hc : col (.K 1) (gK1 (π) Y 0) 0 = .Xi 1 .one := rfl
    have h1K : Lt .one (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
    have hq : Lt (.Xi 1 .one) (.Psi (gK1 (π) Y 0) (π) Y) :=
      xi1_lt_psiG h0 (wnf_xi_one (Nat.le_refl 1)) (hξ _ (wnf_xi_one (Nat.le_refl 1)) (Or.inl rfl)) (inC_one _ _) hl
    have hqK : Lt (.Psi (gK1 (π) Y 0) (π) Y) (.K 1) :=
      lt_transY h0 hπF hK (lt_psi_targetY h0) hπK
    rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq, ltB_iff.mpr hqK⟩)]
  | succ n ih =>
    obtain ⟨hnF, he⟩ := ih
    have hγF : WNF (gK1 (π) Y (n + 1)) := he ▸ hW n
    refine ⟨hγF, ?_⟩
    have h1 := hW (n + 1)
    rw [sK1_nat hlt (n + 1) hγF] at h1 ⊢
    rw [gK1_succ (n + 1) hγF]
    have hγe : gK1 (π) Y (n + 1) = .Psi (gK1 (π) Y n) (π) Y := by
      rw [he, sK1_nat hlt n hnF]
    have hγ0 : gK1 (π) Y (n + 1) ≠ .zero := by
      rw [hγe]
      intro e
      cases e
    have hγπ : Lt (gK1 (π) Y (n + 1)) (π) := by
      rw [hγe]
      exact lt_psi_targetY (hγe ▸ hγF)
    have hγK : Lt (gK1 (π) Y (n + 1)) (.K 1) := lt_transY hγF hπF hK hγπ hπK
    have hγS : Lt (gK1 (π) Y (n + 1)) (succK 1) := by
      have hl := (lt_K_iffY hγF (Nat.le_refl 1)).mp hγK
      exact lt_of_lev_lt' (by simp only [succK, lev]; omega)
    have hc : col (.K 1) (gK1 (π) Y (n + 1)) (n + 1) = .Xi 1 (gK1 (π) Y (n + 1)) := by
      show (if gK1 (π) Y (n + 1) = .zero then Tm.Xi 1 .one
        else if leB (gK1 (π) Y (n + 1)) (succK 1) = true then .Xi 1 (gK1 (π) Y (n + 1))
        else virtK 1 (n + 1)) = _
      rw [ite_eq_right hγ0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr hγS)))]
    have hxF : WNF (.Xi 1 (gK1 (π) Y (n + 1))) :=
      wnf_xi_mk (Nat.le_refl 1) hγF hγ0 (ne_gt_of_le (Or.inr hγS)) (WFY.inC_of_ltY _ hγF hK hγK)
    have hγq : Lt (gK1 (π) Y (n + 1)) (.Psi (gK1 (π) Y (n + 1)) (π) Y) :=
      idx_lt_psi h1 hγπ
    have hq := xi1_lt_psiG h1 hxF (hξ _ hxF (Or.inr hγπ)) (WFY.inC_of_ltY _ hγF h1 hγq) hl
    have hqK : Lt (.Psi (gK1 (π) Y (n + 1)) (π) Y) (.K 1) :=
      lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq, ltB_iff.mpr hqK⟩)]

/-- 添字の上限が `K_1` の Mahlo 添字の塔の梯子（目標は `Ξ_1` について閉じた一般の目標） -/
theorem lbi_sK1G {π X : Tm} (hπO : ∀ c, π ≠ .Om c) (hπK : Lt π (.K 1)) (hl : lev π = 1)
    (hξ : ∀ b, WNF (.Xi 1 b) → (b = .one ∨ Lt b π) → Lt (.Xi 1 b) π) (ht : WNF (.Psi .zero π X))
    (he : (info (.Psi .zero (π) X)).seq = sK1 (π) (pred X))
    (hd : dom (.Psi .zero (π) X) = .omega) :
    ∀ n, LBI ((sK1 (π) (pred X)).nat n) ((sK1 (π) (pred X)).nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hlt : ltB (.K 1) π = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF (WNF.K' (Nat.le_refl 1)) hπK (ltB_iff.mp h)
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sK1 (π) (pred X)).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sK1_formG hπF hπK hl hξ hW
  have hnat : ∀ n, (sK1 (π) (pred X)).nat n = .Psi (gK1 (π) (pred X) n) (π) (pred X) :=
    fun n => sK1_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sK1 (π) (pred X)).nat n) ((sK1 (π) (pred X)).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  have hzπ : ∀ n, Lt (gK1 (π) (pred X) n) (π) := by
    intro n
    cases n with
    | zero => exact zero_lt ht.psi.tgt.ne_zero
    | succ k =>
      rw [(hF k).2, hnat k]
      exact lt_psi_targetY (hnat k ▸ hW k)
  have step : ∀ n, LBI (gK1 (π) (pred X) n) ((sK1 (π) (pred X)).nat n) →
      LBI ((sK1 (π) (pred X)).nat n) ((sK1 (π) (pred X)).nat (n + 1)) := by
    intro n hL
    have hR := hRn n
    have hy'e : (sK1 (π) (pred X)).nat (n + 1) =
        .Psi ((sK1 (π) (pred X)).nat n) (π) (pred X) := by
      rw [hnat (n + 1), (hF n).2]
    have hyF := hW n
    have hy'F := hW (n + 1)
    rw [hy'e] at hR hy'F ⊢
    generalize hyy : (sK1 (π) (pred X)).nat n = y at hR hy'F hL hyF ⊢
    rw [hnat n] at hyy
    subst hyy
    exact lbi_idx hyF hy'F hπO (idx_lt_psi hyF (hzπ n)) (lt_psi_targetY hyF) hR
      (fun d hdF hyd => WFY.inC_of_ltY _ hyF hdF hyd) hL
  intro n
  induction n with
  | zero => exact step 0 (lbi_zero _)
  | succ k ih =>
    refine step (k + 1) ?_
    rw [(hF k).2]
    exact ih

/-- 目標 `π = Ψ^{K_1}_{Ξ_1(q)}(γ)`（`K_1 ≤ q`）は `Ξ_1` について閉じる：`b = 1` か `b < π` なら `Ξ_1(b) < π` -/
theorem xi1_closed_psi {q γ : Tm} (hπ : WNF (.Psi (.K 1) (.Xi 1 q) γ)) (hKq : Le (.K 1) q) :
    ∀ b, WNF (.Xi 1 b) → (b = .one ∨ Lt b (.Psi (.K 1) (.Xi 1 q) γ)) → Lt (.Xi 1 b) (.Psi (.K 1) (.Xi 1 q) γ) := by
  have hκF := hπ.psi.piF
  have hqF : WNF q := hκF.xi.2.1
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hπκ : Lt (.Psi (.K 1) (.Xi 1 q) γ) (.Xi 1 q) := lt_psi_targetY hπ
  have hκK : Lt (.Xi 1 q) (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
  have h1K : Lt .one (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
  intro b hxF hb
  have hbF : WNF b := hxF.xi.2.1
  have hbq : Lt b q := by
    rcases hb with rfl | hb
    · exact lt_of_lt_of_leY WNF.one hK hqF h1K hKq
    · exact lt_of_lt_of_leY hbF hK hqF (lt_transY hbF hπ hK hb (lt_transY hπ hκF hK hπκ hκK)) hKq
  have hbC : inC b q (.Xi 1 q) = true := by
    rcases hb with rfl | hb
    · exact inC_one _ _
    · exact WFY.inC_of_ltY _ hbF hκF (lt_transY hbF hπ hκF hb hπκ)
  have hne : b ≠ q := fun e => by
    rw [e] at hbq
    exact Lt.irrefl _ hbq
  have hxκ : Lt (.Xi 1 b) (.Xi 1 q) := (lt_xi_xi0 hne).mpr (Or.inl ⟨hbq, hbC⟩)
  have hbCπ : inC b γ (.Psi (.K 1) (.Xi 1 q) γ) = true := by
    rcases hb with rfl | hb
    · exact inC_one _ _
    · exact WFY.inC_of_ltY _ hbF hπ hb
  exact xi1_lt_psiG hπ hxF hxκ hbCπ rfl

/-- `SuccIdxRest7` のうち、目標が `Ψ^{K_1}_{Ξ_1(q)}(γ)`（`K_1 ≤ q`、添字の上限 `K_1`）の場合も除いたもの -/
def SuccIdxRest8 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ¬ (∃ (m : Nat) (q : Tm) (pre rest : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands q = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc q = true) →
    ¬ (∃ q γ, π = .Psi (.K 1) (.Xi 1 q) γ ∧ Le (.K 1) q) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest7_of (h : SuccIdxRest8) : SuccIdxRest7 := by
  intro π X s ht hs hval hmi hn1 hπS hn2 hcase he hsub
  by_cases hc : ∃ q γ, π = .Psi (.K 1) (.Xi 1 q) γ ∧ Le (.K 1) q
  · obtain ⟨q, γ, rfl, hKq⟩ := hc
    have hπF := ht.psi.piF
    have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
    have hπK : Lt (.Psi (.K 1) (.Xi 1 q) γ) (.K 1) :=
      lt_transY hπF hπF.psi.piF hK (lt_psi_targetY hπF) (lt_of_lev_lt' (by simp only [lev]; omega))
    rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
    · exact absurd hsμ (by show ¬ isSucc (Tm.K 1) = true; decide)
    · have hse' : s = (mkApp (.Psi (.K 1) (.Xi 1 q) γ) (.idx (.Psi (.K 1) (.Xi 1 q) γ) (pred X)) [] (.K 1)
          (info (.K 1)).seq .zero .zero).getD .none := hse
      rw [mkApp_idx_zero] at hse'
      have hs1 : s = sK1 (.Psi (.K 1) (.Xi 1 q) γ) (pred X) := hse'
      subst hs1
      refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero (.Psi (.K 1) (.Xi 1 q) γ) X) = .omega := by
        show (info _).seq.dom = _
        rw [he]
        exact hd
      exact lbi_sK1G (fun c e => by cases e) hπK rfl (xi1_closed_psi hπF hKq) ht he hd' n
  · exact h π X s ht hs hval hmi hn1 hπS hn2 hc hcase he hsub

/-- 全体の帰着（目標 `Ψ^{K_1}_{Ξ_1(q)}(γ)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves53 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7) (hDF : DeadFloor)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest8) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves52 hI hD hS hDF hSA hSD (succIdxRest7_of hSI) hSM hFS hFL hFM

/-! ### 天井つきの添字の塔（上限 `K_1`） -/

/-- Mahlo 添字の上限が `K_1` の添字の塔の列（天井 `ρ`、目標 `π`） -/
def sK1c (ρ π Y : Tm) : SeqD := .app ρ (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero

/-- その添字の塔 -/
abbrev gK1c (ρ π Y : Tm) : Nat → Tm := gam ρ (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero

theorem gK1c_argOf {ρ π Y γ : Tm} (hγ : WNF γ) :
    argOf ρ (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero γ = γ := by
  show oadd (ofSummands []) (nsum .zero (nsum .zero (oadd (base (.K 1)) γ))) = γ
  have hb : base (.K 1) = .zero := rfl
  rw [hb, zero_oadd hγ, zero_nsum γ hγ, zero_nsum γ hγ]
  exact zero_oadd hγ

theorem gK1c_succ {ρ π Y : Tm} (k : Nat) (hγ : WNF (gK1c ρ π Y k)) :
    gK1c ρ π Y (k + 1) =
      if (ltB (col (.K 1) (gK1c ρ π Y k) k) (.Psi (gK1c ρ π Y k) π Y) && ltB (.Psi (gK1c ρ π Y k) π Y) (.K 1)) = true
      then .Psi (gK1c ρ π Y k) π Y else col (.K 1) (gK1c ρ π Y k) k := by
  have e : gK1c ρ π Y (k + 1) =
      (let A := argOf ρ (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero (gK1c ρ π Y k)
       if (ltB (col (.K 1) A k) (Gen.ap (.idx π Y) A) && ltB (Gen.ap (.idx π Y) A) (.K 1)) = true
       then Gen.ap (.idx π Y) A else col (.K 1) A k) := rfl
  rw [e]
  simp only [gK1c_argOf hγ, Gen.ap]

theorem sK1c_dom {ρ π Y : Tm} (hlt : ltB (.K 1) ρ = false) : (sK1c ρ π Y).dom = .omega := by
  have hd : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  simp only [sK1c, SeqD.dom, hd, hlt, Bool.false_eq_true, ↓reduceIte]

theorem sK1c_nat {ρ π Y : Tm} (hlt : ltB (.K 1) ρ = false) (n : Nat) (hγ : WNF (gK1c ρ π Y n)) :
    (sK1c ρ π Y).nat n = .Psi (gK1c ρ π Y n) π Y := by
  have hd : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  have hsc : startCut ρ (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero = false := startCut_noseed rfl
  simp only [sK1c, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
  rw [gK1c_argOf hγ]

/-- 天井つきの添字の塔の閉じた形 -/
theorem sK1c_formG {ρ π Y : Tm} (hρF : WNF ρ) (hρK : Lt ρ (.K 1)) (hπF : WNF π) (hπK : Lt π (.K 1)) (hl : lev π = 1)
    (hξ : ∀ b, WNF (.Xi 1 b) → (b = .one ∨ Lt b π) → Lt (.Xi 1 b) π)
    (hW : ∀ n, WNF ((sK1c ρ π Y).nat n)) :
    ∀ n, WNF (gK1c ρ π Y n) ∧ gK1c ρ π Y (n + 1) = (sK1c ρ π Y).nat n := by
  have hlt : ltB (.K 1) ρ = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hρF (WNF.K' (Nat.le_refl 1)) hρK (ltB_iff.mp h)
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gK1c ρ π Y 0) := WNF.zero
    refine ⟨h0F, ?_⟩
    have h0 := hW 0
    rw [sK1c_nat hlt 0 h0F] at h0 ⊢
    rw [gK1c_succ 0 h0F]
    have hc : col (.K 1) (gK1c ρ π Y 0) 0 = .Xi 1 .one := rfl
    have h1K : Lt .one (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
    have hq : Lt (.Xi 1 .one) (.Psi (gK1c ρ π Y 0) (π) Y) :=
      xi1_lt_psiG h0 (wnf_xi_one (Nat.le_refl 1)) (hξ _ (wnf_xi_one (Nat.le_refl 1)) (Or.inl rfl)) (inC_one _ _) hl
    have hqK : Lt (.Psi (gK1c ρ π Y 0) (π) Y) (.K 1) :=
      lt_transY h0 hπF hK (lt_psi_targetY h0) hπK
    rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq, ltB_iff.mpr hqK⟩)]
  | succ n ih =>
    obtain ⟨hnF, he⟩ := ih
    have hγF : WNF (gK1c ρ π Y (n + 1)) := he ▸ hW n
    refine ⟨hγF, ?_⟩
    have h1 := hW (n + 1)
    rw [sK1c_nat hlt (n + 1) hγF] at h1 ⊢
    rw [gK1c_succ (n + 1) hγF]
    have hγe : gK1c ρ π Y (n + 1) = .Psi (gK1c ρ π Y n) (π) Y := by
      rw [he, sK1c_nat hlt n hnF]
    have hγ0 : gK1c ρ π Y (n + 1) ≠ .zero := by
      rw [hγe]
      intro e
      cases e
    have hγπ : Lt (gK1c ρ π Y (n + 1)) (π) := by
      rw [hγe]
      exact lt_psi_targetY (hγe ▸ hγF)
    have hγK : Lt (gK1c ρ π Y (n + 1)) (.K 1) := lt_transY hγF hπF hK hγπ hπK
    have hγS : Lt (gK1c ρ π Y (n + 1)) (succK 1) := by
      have hl := (lt_K_iffY hγF (Nat.le_refl 1)).mp hγK
      exact lt_of_lev_lt' (by simp only [succK, lev]; omega)
    have hc : col (.K 1) (gK1c ρ π Y (n + 1)) (n + 1) = .Xi 1 (gK1c ρ π Y (n + 1)) := by
      show (if gK1c ρ π Y (n + 1) = .zero then Tm.Xi 1 .one
        else if leB (gK1c ρ π Y (n + 1)) (succK 1) = true then .Xi 1 (gK1c ρ π Y (n + 1))
        else virtK 1 (n + 1)) = _
      rw [ite_eq_right hγ0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr hγS)))]
    have hxF : WNF (.Xi 1 (gK1c ρ π Y (n + 1))) :=
      wnf_xi_mk (Nat.le_refl 1) hγF hγ0 (ne_gt_of_le (Or.inr hγS)) (WFY.inC_of_ltY _ hγF hK hγK)
    have hγq : Lt (gK1c ρ π Y (n + 1)) (.Psi (gK1c ρ π Y (n + 1)) (π) Y) :=
      idx_lt_psi h1 hγπ
    have hq := xi1_lt_psiG h1 hxF (hξ _ hxF (Or.inr hγπ)) (WFY.inC_of_ltY _ hγF h1 hγq) hl
    have hqK : Lt (.Psi (gK1c ρ π Y (n + 1)) (π) Y) (.K 1) :=
      lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq, ltB_iff.mpr hqK⟩)]

/-- 天井つきの添字の塔の梯子 -/
theorem lbi_sK1cG {t ρ π Y : Tm} (hπO : ∀ c, π ≠ .Om c) (hπt : IsTgt π) (hπF : WNF π) (hπK : Lt π (.K 1))
    (hl : lev π = 1) (hρF : WNF ρ) (hρK : Lt ρ (.K 1))
    (hξ : ∀ b, WNF (.Xi 1 b) → (b = .one ∨ Lt b π) → Lt (.Xi 1 b) π) (ht : WNF t)
    (he : (info t).seq = sK1c ρ π Y)
    (hd : dom t = .omega) :
    ∀ n, LBI ((sK1c ρ π Y).nat n) ((sK1c ρ π Y).nat (n + 1)) := by
  have hlt : ltB (.K 1) ρ = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hρF (WNF.K' (Nat.le_refl 1)) hρK (ltB_iff.mp h)
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sK1c ρ π Y).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sK1c_formG hρF hρK hπF hπK hl hξ hW
  have hnat : ∀ n, (sK1c ρ π Y).nat n = .Psi (gK1c ρ π Y n) (π) Y :=
    fun n => sK1c_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sK1c ρ π Y).nat n) ((sK1c ρ π Y).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  have hzπ : ∀ n, Lt (gK1c ρ π Y n) (π) := by
    intro n
    cases n with
    | zero => exact zero_lt hπt.ne_zero
    | succ k =>
      rw [(hF k).2, hnat k]
      exact lt_psi_targetY (hnat k ▸ hW k)
  have step : ∀ n, LBI (gK1c ρ π Y n) ((sK1c ρ π Y).nat n) →
      LBI ((sK1c ρ π Y).nat n) ((sK1c ρ π Y).nat (n + 1)) := by
    intro n hL
    have hR := hRn n
    have hy'e : (sK1c ρ π Y).nat (n + 1) =
        .Psi ((sK1c ρ π Y).nat n) (π) Y := by
      rw [hnat (n + 1), (hF n).2]
    have hyF := hW n
    have hy'F := hW (n + 1)
    rw [hy'e] at hR hy'F ⊢
    generalize hyy : (sK1c ρ π Y).nat n = y at hR hy'F hL hyF ⊢
    rw [hnat n] at hyy
    subst hyy
    exact lbi_idx hyF hy'F hπO (idx_lt_psi hyF (hzπ n)) (lt_psi_targetY hyF) hR
      (fun d hdF hyd => WFY.inC_of_ltY _ hyF hdF hyd) hL
  intro n
  induction n with
  | zero => exact step 0 (lbi_zero _)
  | succ k ih =>
    refine step (k + 1) ?_
    rw [(hF k).2]
    exact ih

/-- `Ξ_1(q)`（`K_1 ≤ q`）は `Ξ_1` について閉じる：`b = 1` か `b < Ξ_1(q)` なら `Ξ_1(b) < Ξ_1(q)` -/
theorem xi1_closed_xi {q : Tm} (hκF : WNF (.Xi 1 q)) (hKq : Le (.K 1) q) :
    ∀ b, WNF (.Xi 1 b) → (b = .one ∨ Lt b (.Xi 1 q)) → Lt (.Xi 1 b) (.Xi 1 q) := by
  have hqF : WNF q := hκF.xi.2.1
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hκK : Lt (.Xi 1 q) (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
  have h1K : Lt .one (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
  intro b hxF hb
  have hbF : WNF b := hxF.xi.2.1
  have hbq : Lt b q := by
    rcases hb with rfl | hb
    · exact lt_of_lt_of_leY WNF.one hK hqF h1K hKq
    · exact lt_of_lt_of_leY hbF hK hqF (lt_transY hbF hκF hK hb hκK) hKq
  have hbC : inC b q (.Xi 1 q) = true := by
    rcases hb with rfl | hb
    · exact inC_one _ _
    · exact WFY.inC_of_ltY _ hbF hκF hb
  have hne : b ≠ q := fun e => by
    rw [e] at hbq
    exact Lt.irrefl _ hbq
  exact (lt_xi_xi0 hne).mpr (Or.inl ⟨hbq, hbC⟩)

/-- 目標 `T = Ψ^{K_1}_{Ξ_1(q)}(γ)`（`T` の前線がない）の底の列は天井 `T` の添字の塔 -/
theorem info_base_sK1 {q γ : Tm} (hT : WNF (.Psi (.K 1) (.Xi 1 q) γ))
    (hQ : maxL (frB (.Psi (.K 1) (.Xi 1 q) γ) (.Psi (.K 1) (.Xi 1 q) γ)) = none) :
    (info (.Psi .zero (.Psi (.K 1) (.Xi 1 q) γ) (sc γ))).seq = sK1c (.Psi (.K 1) (.Xi 1 q) γ) (.Xi 1 q) γ := by
  rw [info_base_psiM hT (by intro e; cases e), hQ]
  unfold mahloSeq
  rw [ite_eq_right (by intro e; cases e), ite_eq_right (by decide)]
  show (mkApp (.Psi (.K 1) (.Xi 1 q) γ) (.idx (.Xi 1 q) γ) [] (.K 1) (info (.K 1)).seq .zero .zero).getD .none = _
  rw [mkApp_idx_zero]
  rfl

/-- `FloorMahloCase` のうち、目標が `Ψ^{K_1}_{Ξ_1(q)}(γ)`（`K_1 ≤ q`、目標自身の前線がない）の場合を除いたもの -/
def FloorMahloRest : Prop :=
  ∀ ζ κ γ X, WNF (.Psi .zero (.Psi ζ κ γ) X) → isSucc X = true → validR (.Psi ζ κ γ) (pred X) = false →
    ¬ (ζ = .K 1 ∧ ∃ q, κ = .Xi 1 q ∧ Le (.K 1) q ∧ maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = none) →
    SubLad (.Psi .zero (.Psi ζ κ γ) X) → LadL (info (.Psi .zero (.Psi ζ κ γ) X)).seq

theorem floorMahloCase_of (h : FloorMahloRest) : FloorMahloCase := by
  intro ζ κ γ X ht hs hval hIH
  by_cases hc : ζ = .K 1 ∧ ∃ q, κ = .Xi 1 q ∧ Le (.K 1) q ∧ maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = none
  · obtain ⟨rfl, q, rfl, hKq, hQ⟩ := hc
    have hTF := ht.psi.piF
    have hκF := hTF.psi.piF
    have hXF := ht.psi.aF
    have hγF := hTF.psi.aF
    have hr : argR? (.Psi (.K 1) (.Xi 1 q) γ) = some γ := rfl
    have hpF := wnf_pred hXF
    have hnc : ¬ Lt γ (pred X) := fun h' => by
      have e : validR (.Psi (.K 1) (.Xi 1 q) γ) (pred X) = true := by
        unfold validR
        rw [hr]
        exact ltB_iff.mpr h'
      rw [hval] at e
      cases e
    have h3 : Le γ (pred X) := le_of_lt_succT hγF hpF (by rw [succT_pred hXF hs]; exact arg_lt_of_psi ht hr)
    have hre : γ = pred X := h3.resolve_right hnc
    have hXe : X = sc γ := by rw [hre]; exact (succT_pred hXF hs).symm
    subst hXe
    have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
    have hκK : Lt (.Xi 1 q) (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
    have hTK : Lt (.Psi (.K 1) (.Xi 1 q) γ) (.K 1) := lt_transY hTF hκF hK (lt_psi_targetY hTF) hκK
    have he := info_base_sK1 hTF hQ
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero (.Psi (.K 1) (.Xi 1 q) γ) (sc γ)) = .omega := hd
    rw [he] at hd ⊢
    exact lbi_sK1cG (fun c e => by cases e) (Or.inr (Or.inl ⟨1, q, rfl⟩)) hκF hκK rfl hTF hTK
      (xi1_closed_xi hκF hKq) ht he hd' n
  · exact h ζ κ γ X ht hs hval hc hIH

/-- 全体の帰着（目標 `Ψ^{K_1}_{Ξ_1(q)}(γ)` の底を証明した後の葉） -/
theorem ladderLB_of_leaves54 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7) (hDF : DeadFloor)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest8) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest) : LadderLB :=
  ladderLB_of_leaves53 hI hD hS hDF hSA hSD hSI hSM hFS hFL (floorMahloCase_of hFM)

/-! ### `DeadFloor` の計算の補助 -/

/-- 先頭が最大なら `maxL` は先頭 -/
theorem maxL_head {P : Tm} {l : List Tm} (hPF : WNF P) (hl : ∀ x, x ∈ l → WNF x ∧ Lt x P) :
    maxL (P :: l) = some P := by
  unfold maxL
  cases h : maxL l with
  | none => rfl
  | some y =>
    obtain ⟨hyF, hyP⟩ := hl y (maxL_mem h)
    have e : ltB P y = false := Bool.eq_false_iff.mpr fun h' => Lt.asymmY hyF hPF hyP (ltB_iff.mp h')
    simp only [e, Bool.false_eq_true, ↓reduceIte]

/-- 前線の閾値を下げる：`T < π` で、`x` の `π` についての前線が全て `T` 未満なら、`T` についての前線も同じ -/
theorem frB_lower {T π : Tm} (hTF : WNF T) (hπF : WNF π) (hTπ : Lt T π) :
    ∀ x, WNF x → (∀ f, f ∈ frB π x → Lt f T) → frB T x = frB π x
  | .zero, _, _ => rfl
  | .one, _, _ => rfl
  | .K _, _, _ => rfl
  | .plus a b, hx, h => by
    obtain ⟨haF, hbF, -, -⟩ := hx.plus
    simp only [frB] at h ⊢
    rw [frB_lower hTF hπF hTπ a haF fun f hf => h f (List.mem_append_left _ hf),
      frB_lower hTF hπF hTπ b hbF fun f hf => h f (List.mem_append_right _ hf)]
  | .Om a, hx, h => by
    simp only [frB] at h ⊢
    exact frB_lower hTF hπF hTπ a hx.om.1 h
  | .Xi m a, hx, h => by
    have haF : WNF a := hx.xi.2.1
    by_cases h1 : Lt (.Xi m a) T
    · have h2 : Lt (.Xi m a) π := lt_transY hx hTF hπF h1 hTπ
      simp only [frB, ltB_iff.mpr h1, ltB_iff.mpr h2, ↓reduceIte]
    · have e1 : ltB (.Xi m a) T = false := Bool.eq_false_iff.mpr fun h' => h1 (ltB_iff.mp h')
      by_cases h2 : Lt (.Xi m a) π
      · exfalso
        have hm : Tm.Xi m a ∈ frB π (.Xi m a) := by simp [frB, ltB_iff.mpr h2]
        exact h1 (h _ hm)
      · have e2 : ltB (.Xi m a) π = false := Bool.eq_false_iff.mpr fun h' => h2 (ltB_iff.mp h')
        simp only [frB, e1, e2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact frB_lower hTF hπF hTπ a haF h
  | .Psi s p a, hx, h => by
    have hsF := hx.psi.xiF
    have hpF := hx.psi.piF
    have haF := hx.psi.aF
    by_cases h1 : Lt (.Psi s p a) T
    · have h2 : Lt (.Psi s p a) π := lt_transY hx hTF hπF h1 hTπ
      simp only [frB, ltB_iff.mpr h1, ltB_iff.mpr h2, ↓reduceIte]
    · have e1 : ltB (.Psi s p a) T = false := Bool.eq_false_iff.mpr fun h' => h1 (ltB_iff.mp h')
      by_cases h2 : Lt (.Psi s p a) π
      · exfalso
        have hm : Tm.Psi s p a ∈ frB π (.Psi s p a) := by simp [frB, ltB_iff.mpr h2]
        exact h1 (h _ hm)
      · have e2 : ltB (.Psi s p a) π = false := Bool.eq_false_iff.mpr fun h' => h2 (ltB_iff.mp h')
        simp only [frB, e1, e2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [frB_lower hTF hπF hTπ s hsF fun f hf => h f (List.mem_append_left _ (List.mem_append_left _ hf)),
          frB_lower hTF hπF hTπ p hpF fun f hf => h f (List.mem_append_left _ (List.mem_append_right _ hf)),
          frB_lower hTF hπF hTπ a haF fun f hf => h f (List.mem_append_right _ hf)]

/-- `mahloSeq` の極限の Mahlo 添字・種つきの分岐で、種が添字の塔の 0 番目より大きく、添字の加数に種より大きいもの
    がなければ `insertAtM` -/
theorem mahloSeq_ins {τ ceil Y' μ p : Tm} {τf : Fam} {ys : DL} (h1 : μ ≠ .one) (hs : ¬ isSucc μ = true)
    (hlt : ¬ ltB p (s0Of ceil τ Y' μ).first = true) (hne : (s0Of ceil τ Y' μ).first ≠ p)
    (hsp : splitGtD p (info μ).sums = none) :
    mahloSeq τ τf ceil Y' ys μ (info μ).sums (some p) = insertAtM τ τf ceil p Y' ys := by
  unfold mahloSeq
  rw [ite_eq_right h1, ite_eq_right hs]
  simp only [s0Of] at hlt hne
  simp only [hlt, hne, hsp, ↓reduceIte, Bool.false_eq_true]

end RTKA.Fund
