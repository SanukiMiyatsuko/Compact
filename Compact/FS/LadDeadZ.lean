import Compact.FS.LadDeadS

/-! 塞がった列の床（`DeadFloor`）の `ζ > P` の場合。

`P = Ψ^0_π(Y)`、`y = Ψ^P_π(A)`（`A < Y`）、鎖の端 `T = Ψ^ζ_π(c)`（`A ≤ c < Y`、`ζ > P`、`MinOver y T`）。
`T > P` から `ζ ∉ C(Y, P)`。

* 底の列の 0 番目は `mcanon(T)` 以上（`base_canon`）。
* `ζ` が後者なら `mcanon = Ψ^{pred ζ}_π(c)` で、`pred ζ ∉ C(Y, P)` から `y ≤ mcanon`（`le_y_of_idx`）。
* `ζ` が極限で最初の近似の添字 `ι₀` が `C(Y, P)` に入らなければ同じ。
* `ι₀ ∈ C(Y, P)` なら、`T` の前線の最大 `p₀ ∈ [P, y)` が最初の近似を越え、底の列は種 `p₀` の添字の閉包
  （`ζ` の先頭の加数は `p₀` より大きい：そうでなければ `ζ` は `P` と `y` の間の主要項で、`P` 以上の前線を持ち
  （`front_ge`）、最初の近似がそれを越えるので矛盾）。その 0 番目の添字は `p₀` を見える形で含む。 -/

namespace RTKA.Fund

open Tm W

/-- `C(Y, P)` に入らない項は、`C(g0, Rt)`（`g0 ≤ g`、`d ≤ Rt`）に入るなら `d` 以上の前線（`Rt` について）を持つ -/
theorem fr_ge_of_not_inC {x g0 Rt g d : Tm} (hx : WNF x) (hRt : WNF Rt) (hd : WNF d) (hg0 : WNF g0)
    (hg : WNF g) (h0 : inC x g0 Rt = true) (hdR : Le d Rt) (hgg : Le g0 g) (hn : ¬ inC x g d = true) :
    ∃ w, w ∈ fr Rt x ∧ Le d w := by
  have h : ¬ ∀ w, w ∈ fr Rt x → inC w g d = true := fun h =>
    hn ((inC_frY hx hRt hd hg0 hg h0 hdR hgg).mpr h)
  obtain ⟨w, hw, hwn⟩ := exists_of_not_forall_mem _ h
  have hwF := hx.of_mem_subs (fr_spec hw).1
  exact ⟨w, hw, le_of_not_ltY hwF hd fun hlt => hwn (WFY.inC_of_ltY g hwF hd hlt)⟩

/-- `y = Ψ^P_π(A)` は、`P < R ≤ π`・`A < b` なら `C(b, R)` に入る -/
theorem y_inC {π Y A b R : Tm} (hP : WNF (.Psi .zero π Y)) (hy : WNF (.Psi (.Psi .zero π Y) π A))
    (hfrA : ∀ f, f ∈ fr π A → Lt f (.Psi .zero π Y)) (hRF : WNF R) (hPR : Lt (.Psi .zero π Y) R)
    (hRπ : Le R π) (hbF : WNF b) (hAb : Lt A b) : inC (.Psi (.Psi .zero π Y) π A) b R = true := by
  have hπF := hP.psi.piF
  have hAF := hy.psi.aF
  have hπC : inC π b R = true :=
    inC_of_fr_lt hπF hπF hRF hAF hbF hy.psi.Cpi hRπ (Or.inr hAb) fun f hf =>
      lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hRF (FWOrder.k2t hP f hf) hPR
  have hAC : inC A b R = true :=
    inC_of_fr_lt hAF hπF hRF hAF hbF hy.psi.Ca hRπ (Or.inr hAb) fun f hf =>
      lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hRF (hfrA f hf) hPR
  exact inC_psi_iff.mpr (Or.inr ⟨hπC, WFY.inC_of_ltY _ hP hRF hPR, hAC, hAb⟩)

/-- `P` と `y` の間の主要項（`y` を部分項に持たない）は、`P` 以上の前線（自分について）を持つ -/
theorem front_ge {π Y A : Tm} (hP : WNF (.Psi .zero π Y)) (hy : WNF (.Psi (.Psi .zero π Y) π A))
    (hAY : Lt A Y) (hfrA : ∀ f, f ∈ fr π A → Lt f (.Psi .zero π Y)) :
    ∀ R : Tm, WNF R → isPrincipal R = true → Lt (.Psi .zero π Y) R → Lt R (.Psi (.Psi .zero π Y) π A) →
      (∀ u, u ∈ subs R → u ≠ .Psi (.Psi .zero π Y) π A) →
      ∃ v, v ∈ fr R R ∧ Le (.Psi .zero π Y) v
  | .zero, _, hp, _, _, _ => by cases hp
  | .plus _ _, _, hp, _, _, _ => by cases hp
  | .one, hRF, _, hPR, hRy, _ => by
    exfalso
    have hRπ : Lt Tm.one π := lt_transY hRF hy hP.psi.piF hRy (lt_psi_targetY hy)
    exact Lt.asymmY hRF hP (coll_psiY hP _ hRF (inC_one _ _) hRπ) hPR
  | .K m, hRF, _, hPR, hRy, _ => by
    exfalso
    have hRπ : Lt (Tm.K m) π := lt_transY hRF hy hP.psi.piF hRy (lt_psi_targetY hy)
    exact Lt.asymmY hRF hP (coll_psiY hP _ hRF (inC_K _ _ _) hRπ) hPR
  | .Om a, hRF, _, hPR, hRy, _ => by
    have hπF := hP.psi.piF
    have hYF := hP.psi.aF
    have hRπ : Lt (Tm.Om a) π := lt_transY hRF hy hπF hRy (lt_psi_targetY hy)
    have hRC : ¬ inC (Tm.Om a) Y (.Psi .zero π Y) = true := fun h =>
      Lt.asymmY hRF hP (coll_psiY hP _ hRF h hRπ) hPR
    rw [inC_om] at hRC
    obtain ⟨haF, -, hlt⟩ := hRF.om
    have haR : Lt a (.Om a) := hlt
    obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC haF hRF hP WNF.zero hYF (WFY.inC_of_ltY _ haF hRF haR)
      (Or.inr hPR) (zero_le Y) hRC
    exact ⟨w, by rw [fr]; exact hw, hPw⟩
  | .Xi m b, hRF, _, hPR, hRy, _ => by
    have hπF := hP.psi.piF
    have hYF := hP.psi.aF
    have hAF := hy.psi.aF
    have hRπ : Lt (Tm.Xi m b) π := lt_transY hRF hy hπF hRy (lt_psi_targetY hy)
    have hRC : ¬ inC (Tm.Xi m b) Y (.Psi .zero π Y) = true := fun h =>
      Lt.asymmY hRF hP (coll_psiY hP _ hRF h hRπ) hPR
    obtain ⟨hm, hbF, -, -, hbC⟩ := hRF.xi
    have hKF : WNF (.K m) := WNF.K' hm
    have hRK : Lt (.Xi m b) (.K m) := (lt_K_iffY hRF hm).mpr (Nat.le_refl _)
    by_cases hbY : Lt b Y
    · have hb' : ¬ inC b Y (.Psi .zero π Y) = true := fun h => hRC (inC_xi_iff.mpr (Or.inr ⟨h, hbY⟩))
      obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC hbF hKF hP hbF hYF hbC
        (Or.inr (lt_transY hP hRF hKF hPR hRK)) (Or.inr hbY) hb'
      have hwR : Lt w (.Xi m b) := FWOrder.k2x hRF w hw
      refine ⟨w, ?_, hPw⟩
      have h2 : ¬ Lt (Tm.Xi m b) (.Xi m b) := Lt.irrefl _
      rw [fr]
      simp only [h2, ↓reduceIte]
      exact fr_of_fr hKF hRF (Or.inr hRK) hbF hw hwR
    · exfalso
      have hYb : Le Y b := le_of_not_ltY hbF hYF hbY
      have hAb : Lt A b := lt_of_lt_of_leY hAF hYF hbF hAY hYb
      have hyC := y_inC hP hy hfrA hRF hPR (Or.inr hRπ) hbF hAb
      have hπK : Le π (.K m) := le_of_not_ltY hKF hπF fun h =>
        Lt.asymmY hKF hP (coll_psiY hP _ hKF (inC_K _ _ _) h) (lt_transY hP hRF hKF hPR hRK)
      have hyK : Lt (.Psi (.Psi .zero π Y) π A) (.K m) :=
        lt_of_lt_of_leY hy hπF hKF (lt_psi_targetY hy) hπK
      exact Lt.asymmY hRF hy hRy (coll_xi0 hRF _ hy hyC hyK)
  | .Psi s κ b, hRF, _, hPR, hRy, hsub => by
    have hπF := hP.psi.piF
    have hYF := hP.psi.aF
    have hAF := hy.psi.aF
    have hR := hRF.psi
    have hRπ : Lt (Tm.Psi s κ b) π := lt_transY hRF hy hπF hRy (lt_psi_targetY hy)
    have hRC : ¬ inC (Tm.Psi s κ b) Y (.Psi .zero π Y) = true := fun h =>
      Lt.asymmY hRF hP (coll_psiY hP _ hRF h hRπ) hPR
    have hRκ : Lt (.Psi s κ b) κ := lt_psi_targetY hRF
    have hPκ : Lt (.Psi .zero π Y) κ := lt_transY hP hRF hR.piF hPR hRκ
    by_cases hbY : Lt b Y
    · have hbY' : Le b Y := Or.inr hbY
      by_cases h1 : inC κ Y (.Psi .zero π Y) = true
      · by_cases h2 : inC s Y (.Psi .zero π Y) = true
        · have h3 : ¬ inC b Y (.Psi .zero π Y) = true := fun h3 =>
            hRC (inC_psi_iff.mpr (Or.inr ⟨h1, h2, h3, hbY⟩))
          obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC hR.aF hR.piF hP hR.aF hYF hR.Ca (Or.inr hPκ) hbY' h3
          exact ⟨w, fr_comp_mem hRF (Or.inl hw), hPw⟩
        · obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC hR.xiF hR.piF hP hR.aF hYF hR.Cxi (Or.inr hPκ) hbY' h2
          exact ⟨w, fr_comp_mem hRF (Or.inr (Or.inr hw)), hPw⟩
      · obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC hR.piF hR.piF hP hR.aF hYF hR.Cpi (Or.inr hPκ) hbY' h1
        exact ⟨w, fr_comp_mem hRF (Or.inr (Or.inl hw)), hPw⟩
    · -- 引数が `Y` 以上：目標 `κ` は `R` と `y` の間
      have hYb : Le Y b := le_of_not_ltY hR.aF hYF hbY
      have hAb : Lt A b := lt_of_lt_of_leY hAF hYF hR.aF hAY hYb
      have hyC := y_inC hP hy hfrA hRF hPR (Or.inr hRπ) hR.aF hAb
      have hκy : Lt κ (.Psi (.Psi .zero π Y) π A) := by
        rcases triY hR.piF hy with h | h | h
        · exact h
        · exact absurd h (hsub κ (subs_psi_p (self_mem_subs κ)))
        · exact absurd (coll_psiY hRF _ hy hyC h) (Lt.asymmY hRF hy hRy)
      obtain ⟨v, hv, hPv⟩ := front_ge hP hy hAY hfrA κ hR.piF hR.tgt.principal hPκ hκy
        fun u hu => hsub u (subs_psi_p hu)
      exact ⟨v, fr_comp_mem hRF (Or.inr (Or.inl hv)), hPv⟩

/-- `y = Ψ^P_π(A)` と `Ψ^ι_π(X)`（`A ≤ X < Y`、`ι ∉ C(Y, P)`）の比較：`y ≤ Ψ^ι_π(X)` -/
theorem le_y_of_idx {π Y A ι X : Tm} (hP : WNF (.Psi .zero π Y)) (hy : WNF (.Psi (.Psi .zero π Y) π A))
    (hfrA : ∀ f, f ∈ fr π A → Lt f (.Psi .zero π Y))
    (hF : WNF (.Psi ι π X)) (hAX : Le A X) (hXY : Lt X Y) (hιY : ¬ inC ι Y (.Psi .zero π Y) = true) :
    Le (.Psi (.Psi .zero π Y) π A) (.Psi ι π X) := by
  have hπF := hP.psi.piF
  have hAF := hy.psi.aF
  have hXF := hF.psi.aF
  have hιF := hF.psi.xiF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hPι : Le (.Psi .zero π Y) ι := le_of_not_ltY hιF hP fun h => hιY (WFY.inC_of_ltY _ hιF hP h)
  have hneP : Tm.Psi .zero π Y ≠ .Psi ι π X := fun e => by
    have e3 := (Tm.Psi.inj e).2.2
    rw [e3] at hXY
    exact Lt.irrefl _ hXY
  have hPF : Lt (.Psi .zero π Y) (.Psi ι π X) :=
    (lt_psi_psiY rfl hneP).mpr (Or.inr ⟨lt_psi_targetY hF, hPπ,
      Or.inr (Or.inl ⟨ne_gt_of_le (Or.inr hXY), fun ⟨_, h, _⟩ => hιY h⟩)⟩)
  have hPCF : inC (.Psi .zero π Y) X (.Psi ι π X) = true := WFY.inC_of_ltY _ hP hF hPF
  rcases hAX with hAe | hAlt
  · subst hAe
    exact le_psi_idx' hy hF hPι hPCF
  · have hne : Tm.Psi (.Psi .zero π Y) π A ≠ .Psi ι π X := fun e => by
      have e3 := (Tm.Psi.inj e).2.2
      rw [e3] at hAlt
      exact Lt.irrefl _ hAlt
    refine Or.inr ((lt_psi_psiY rfl hne).mpr (Or.inr ⟨lt_psi_targetY hF, lt_psi_targetY hy,
      Or.inl ⟨hAlt, ?_, hPCF, ?_⟩⟩))
    · exact inC_of_fr_lt hAF hπF hF hAF hXF hy.psi.Ca (Or.inr (lt_psi_targetY hF)) (Or.inr hAlt)
        fun f hf => lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hF (hfrA f hf) hPF
    · exact inC_of_fr_lt hπF hπF hF hAF hXF hy.psi.Cpi (Or.inr (lt_psi_targetY hF)) (Or.inr hAlt)
        fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hF (FWOrder.k2t hP f hf) hPF

/-- `mahloSeq` の種の分岐（`μ` が極限で、種 `p` が最初の近似の 0 番目を越え、`μ` の加数を `p` より大きい最後の加数で
    分けられる）：添字の閉包 -/
theorem mahloSeq_tail_idx {τ ceil Y' μ p : Tm} {τf : Fam} {pre : List Tm} {R : Tm} {r : SeqD}
    (h1 : μ ≠ .one) (hs : ¬ isSucc μ = true)
    (hlt : ¬ ltB p (s0Of ceil τ Y' μ).first = true) (hne : (s0Of ceil τ Y' μ).first ≠ p)
    (hsp : splitGtD p (info μ).sums = some (pre, R, r)) (hpR : ltB p R = true) :
    mahloSeq τ τf ceil Y' (info Y').sums μ (info μ).sums (some p) = .app ceil (.idx τ Y') pre R r p .zero := by
  unfold mahloSeq
  rw [ite_eq_right h1, ite_eq_right hs]
  dsimp only
  change (if ltB p (s0Of ceil τ Y' μ).first = true then s0Of ceil τ Y' μ
    else if (s0Of ceil τ Y' μ).first = p then _ else _) = _
  rw [ite_eq_right hlt, ite_eq_right hne, hsp]
  dsimp only
  rw [mkApp_idx (Or.inr hpR)]

/-- 塞がった列の床の `ζ > P` の場合 -/
theorem deadFloorRest2_holds : DeadFloorRest2 := by
  intro π Y a a' pre hP _ hNR _ _ _ _ haF ha'F haP ha'P _ _ hfrH hy _ hA'Y
    ζ c hk hζ0 hyk hminT hc hcA' hPζ
  have hπF := hP.psi.piF
  have hYF := hP.psi.aF
  have hζF := hk.psi.xiF
  have hcF := hk.psi.aF
  have hAF := hy.psi.aF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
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
  have hfrA := hfrS a haF haP
  have hAc : Le (oadd (ofSummands pre) a) c := by
    rcases hc with h' | ⟨e, -⟩
    · exact Or.inr h'
    · exact Or.inl e.symm
  obtain ⟨c₁, hc₁F, -, hc₁P, hce, -⟩ := between_pre hNR haF haP hcF hAc
    (lt_of_le_of_ltY hcF hA'F hPHF hcA' (oadd_lt_oadd hHF ha'F hP ha'P))
  have hfrc : ∀ f, f ∈ fr π c → Lt f (.Psi .zero π Y) := by
    rw [hce]
    exact hfrS c₁ hc₁F hc₁P
  have hcY : Lt c Y := lt_of_le_of_ltY hcF hA'F hYF hcA' hA'Y
  have hAY : Lt (oadd (ofSummands pre) a) Y := lt_of_le_of_ltY hAF hcF hYF hAc hcY
  have hcC : inC c Y (.Psi .zero π Y) = true :=
    inC_of_fr_lt hcF hπF hP hcF hYF hk.psi.Ca (Or.inr hPπ) (Or.inr hcY) hfrc
  have hπCP : inC π Y (.Psi .zero π Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
  have hTπ : Lt (.Psi ζ π c) π := lt_psi_targetY hk
  have hPy := idx_lt_psi hy hPπ
  have hPT : Lt (.Psi .zero π Y) (.Psi ζ π c) := lt_transY hP hy hk hPy hyk
  -- `T > P` から `ζ ∉ C(Y, P)`
  have hζC : ¬ inC ζ Y (.Psi .zero π Y) = true := fun h =>
    Lt.asymmY hk hP (coll_psiY hP _ hk (inC_psi_iff.mpr (Or.inr ⟨hπCP, h, hcC, hcY⟩)) hTπ) hPT
  -- `y` は `T` の部分項でない
  have hyT : ∀ u, u ∈ subs (.Psi ζ π c) → u ≠ .Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a) := by
    intro u hu e
    subst e
    exact Lt.irrefl _ (hminT _ hu (Lt.ne hyk) hyk)
  have hζ1 : ζ ≠ .one := fun e => by
    rw [e] at hPζ
    have := lt_oneY hP hPζ
    cases this
  have hb := wnf_base_psi hk hζ0
  obtain ⟨hcanF, -, hcanb⟩ := base_canon hb
  have hfb0 := fund_wnf hb WNF.zero
  show Le _ (fund (.Psi .zero (.Psi ζ π c) (sc c)) .zero)
  by_cases hs : isSucc ζ = true
  · -- 後者：`mcanon = Ψ^{pred ζ}_π(c)`
    have hcan : mcanon (.Psi ζ π c) π c ζ = .Psi (pred ζ) π c := by
      unfold mcanon
      rw [ite_eq_right hζ1, ite_eq_left hs]
    rw [hcan] at hcanF hcanb
    have hpC : ¬ inC (pred ζ) Y (.Psi .zero π Y) = true := fun h => by
      have h' := inC_succT h
      rw [succT_pred hζF hs] at h'
      exact hζC h'
    exact le_transY hy hcanF hfb0 (le_y_of_idx hP hy hfrA hcanF hAc hcY hpC) hcanb
  · -- 極限：最初の近似 `Ψ^{ι₀}_π(c)`
    have hcan : mcanon (.Psi ζ π c) π c ζ = (s0Of (.Psi ζ π c) π c ζ).first := by
      unfold mcanon
      rw [ite_eq_right hζ1, ite_eq_right hs]
    have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ π c) (sc c)) → u ≠ .Psi .zero (.Psi ζ π c) (sc c) →
        SeqI u (info u).seq := fun u hu _ => seqI_all u (hb.of_mem_subs hu)
    have C := mctx_chain (X := sc c) hb (.refl _)
    obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH (.refl _)
    obtain ⟨pre₀, R, hsum, -, -, -, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
    obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, -, -, -, -, hx₀g⟩ := o0.form _ o0.mem
    have e0 : P₀ = .zero := by rcases hP₀ with h | h <;> exact h
    subst e0
    rw [nsum_zero x₀ hx₀F] at hyR
    by_cases hι : inC (approx pre₀ .zero x₀) Y (.Psi .zero π Y) = true
    · -- 最初の近似は `P` 未満で、種 `p₀`（`T` の前線の最大）は `P` 以上
      have hf0F : WNF (.Psi (approx pre₀ .zero x₀) π c) := hz₀ ▸ hfF
      have hf0P : Lt (s0Of (.Psi ζ π c) π c ζ).first (.Psi .zero π Y) := by
        rw [hz₀]
        exact coll_psiY hP _ hf0F (inC_psi_iff.mpr (Or.inr ⟨hπCP, hι, hcC, hcY⟩)) (lt_psi_targetY hf0F)
      obtain ⟨w, hw, hPw⟩ :=
        fr_ge_of_not_inC hζF hπF hP hcF hYF hk.psi.Cxi (Or.inr hPπ) (Or.inr hcY) hζC
      have hwT := fr_comp_mem hk (Or.inr (Or.inr hw))
      obtain ⟨p₀, hm⟩ : ∃ p₀, maxL (frB (.Psi ζ π c) (.Psi ζ π c)) = some p₀ := by
        cases e : maxL (frB (.Psi ζ π c) (.Psi ζ π c)) with
        | none =>
          have h1 := maxL_none e
          rw [frB_eq_fr] at h1
          rw [h1] at hwT
          cases hwT
        | some p₀ => exact ⟨p₀, rfl⟩
      obtain ⟨-, hp₀m, hp₀max⟩ := maxL_frt hb hm
      have hp₀s := fr_spec hp₀m
      have hp₀F : WNF p₀ := hk.of_mem_subs hp₀s.1
      have hp₀T : Lt p₀ (.Psi ζ π c) := hp₀s.2
      have hwF : WNF w := hζF.of_mem_subs (fr_spec hw).1
      have hPp₀ : Le (.Psi .zero π Y) p₀ := le_transY hP hwF hp₀F hPw (hp₀max w hwT)
      have hp₀y : Lt p₀ (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) :=
        hminT p₀ hp₀s.1 (Lt.ne hp₀T) hp₀T
      have hp₀π : Lt p₀ π := lt_transY hp₀F hk hπF hp₀T hTπ
      have hp₀C : ¬ inC p₀ Y (.Psi .zero π Y) = true := fun h =>
        not_lt_of_leY hP hp₀F hPp₀ (coll_psiY hP _ hp₀F h hp₀π)
      -- `ζ` の先頭の加数は `p₀` より大きい
      have hζN : NFL (pre₀ ++ [R]) := hsum ▸ nfl_summands hζF
      have hRN := hζN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      obtain ⟨q, tl, hq⟩ : ∃ q tl, (info ζ).sums = q :: tl := by
        cases e : (info ζ).sums with
        | nil =>
          have h1 := info_sums_fst ζ
          rw [e, hsum] at h1
          simp at h1
        | cons q tl => exact ⟨q, tl, rfl⟩
      have hq1 : summands ζ = q.1 :: tl.map Prod.fst := by
        rw [← info_sums_fst ζ, hq]
        rfl
      have hqm : q.1 ∈ summands ζ := by
        rw [hq1]
        exact List.mem_cons_self
      have hqN := (nfl_summands hζF).1 _ hqm
      have hpq : Lt p₀ q.1 := by
        refine Classical.byContradiction fun hn => ?_
        have hle : Le q.1 p₀ := le_of_not_ltY hp₀F hqN.1 hn
        have hqπ : Lt q.1 π := lt_of_le_of_ltY hqN.1 hp₀F hπF hle hp₀π
        cases pre₀ with
        | nil =>
          -- `ζ = R` は `P` と `y` の間の主要項：`P` 以上の前線が `x₀` 未満
          have hζR : ζ = R := by
            have h1 := ofSummands_summands ζ hζF
            rw [hsum] at h1
            exact h1.symm
          have hqR : q.1 = R := by
            have h1 := hqm
            rw [hsum] at h1
            simpa using h1
          rw [hqR] at hle hqπ
          have hPR : Lt (.Psi .zero π Y) R := hζR ▸ hPζ
          have hRy : Lt R (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) :=
            lt_of_le_of_ltY hRN.1 hp₀F hy hle hp₀y
          have hRsub : ∀ u, u ∈ subs R → u ≠ .Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a) := by
            intro u hu
            apply hyT u
            rw [← hζR] at hu
            exact subs_psi_s hu
          obtain ⟨v, hv, hPv⟩ := front_ge hP hy hAY hfrA R hRN.1 hRN.2 hPR hRy hRsub
          have hvs := fr_spec hv
          have hvF : WNF v := hRN.1.of_mem_subs hvs.1
          have hvx : Lt v x₀ := hx₀g v hvs.1 (Lt.ne hvs.2) hvs.2
          have hx₀C : inC x₀ Y (.Psi .zero π Y) = true := by
            have h1 := inC_of_oadd_right (b := ofSummands []) (ξ := nsum x₀ .zero) WNF.zero
              (wnf_nsum hx₀F WNF.zero) hι
            rwa [nsum_zero x₀ hx₀F] at h1
          have hx₀π : Lt x₀ π := lt_transY hx₀F hRN.1 hπF hyR hqπ
          exact not_lt_of_leY hP hx₀F (le_transY hP hvF hx₀F hPv (Or.inr hvx))
            (coll_psiY hP _ hx₀F hx₀C hx₀π)
        | cons h pre₁ =>
          -- 先頭の加数 `h` は `ι₀` の加数なので `C(Y, P)` に入り、`ζ < P`
          have hqh : q.1 = h := by
            have h1 := hq1
            rw [hsum] at h1
            simp only [List.cons_append, List.cons.injEq] at h1
            exact h1.1.symm
          rw [hqh] at hle hqπ hqN
          have hNpre : NFL (h :: pre₁) := nfl_append_left hζN
          have hsι : summands (oadd (ofSummands (h :: pre₁)) (nsum x₀ .zero)) =
              (h :: pre₁) ++ summands (nsum x₀ .zero) := by
            refine summands_oadd_pre hNpre (wnf_nsum hx₀F WNF.zero) fun s h' r hs e => ?_
            rw [nsum_zero x₀ hx₀F] at e
            have hh'm : h' ∈ summands x₀ := by
              rw [e]
              exact List.mem_cons_self
            have hh'F := ((nfl_summands hx₀F).1 h' hh'm).1
            have hsF := (hNpre.1 s hs).1
            have hRs : Le R s := le_of_ne_gtY hRN.1 hsF (le_of_nfl_append (rest := []) hζN s hs)
            exact leB_iff.mpr (ne_gt_of_le (Or.inr (lt_of_lt_of_leY hh'F hRN.1 hsF
              (lt_of_le_of_ltY hh'F hx₀F hRN.1 (summand_le hx₀F hh'm) hyR) hRs)))
          have hhm : h ∈ summands (oadd (ofSummands (h :: pre₁)) (nsum x₀ .zero)) := by
            rw [hsι]
            exact List.mem_cons_self
          have hhC : inC h Y (.Psi .zero π Y) = true := inC_of_mem_summands hf0F.psi.xiF hι hhm
          have hhP : Lt h (.Psi .zero π Y) := coll_psiY hP _ hqN.1 hhC hqπ
          have hζP : Lt ζ (.Psi .zero π Y) := lt_prin_of_head hsum rfl hqN.2 hhP
          exact Lt.asymmY hζF hP hζP hPζ
      -- 種 `p₀` の添字の閉包
      obtain ⟨⟨pre', R', r'⟩, hsp⟩ : ∃ x, splitGtD p₀ (info ζ).sums = some x := by
        cases e : splitGtD p₀ (info ζ).sums with
        | none =>
          rw [hq] at e
          have h1 := splitGtD_none_head e
          rw [ltB_iff.mpr hpq] at h1
          cases h1
        | some x => exact ⟨x, rfl⟩
      obtain ⟨L, rest, hLe, hLpre, hpR', -, -⟩ := splitGtD_spec hsp
      have hsumζ : summands ζ = pre' ++ R' :: rest.map Prod.fst := by
        rw [← info_sums_fst ζ, hLe, List.map_append, List.map_cons, hLpre]
      have hR'm : R' ∈ summands ζ := by
        rw [hsumζ]
        exact List.mem_append_right _ List.mem_cons_self
      have hR'N := (nfl_summands hζF).1 _ hR'm
      have hr' : r' = (info R').seq := coh_sums ζ (R', r') (by
        rw [hLe]
        exact List.mem_append_right _ List.mem_cons_self)
      have hpre'F : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left (hsumζ ▸ nfl_summands hζF))
      have hp₀R' : Lt p₀ R' := ltB_iff.mp hpR'
      have hR'1 : R' ≠ .one := fun e => by
        rw [e] at hp₀R'
        have h0 := lt_oneY hp₀F hp₀R'
        rw [h0] at hPp₀
        rcases hPp₀ with e' | h'
        · cases e'
        · exact not_lt_zero _ h'
      have hfp : Lt (s0Of (.Psi ζ π c) π c ζ).first p₀ := lt_of_lt_of_leY hfF hP hp₀F hf0P hPp₀
      have hlt0 : ¬ ltB p₀ (s0Of (.Psi ζ π c) π c ζ).first = true := fun h =>
        Lt.asymmY hfF hp₀F hfp (ltB_iff.mp h)
      have hne0 : (s0Of (.Psi ζ π c) π c ζ).first ≠ p₀ := fun e => by
        rw [e] at hfp
        exact Lt.irrefl _ hfp
      have hbase := info_base_psiM hk hζ0
      rw [hm, mahloSeq_tail_idx hζ1 hs hlt0 hne0 hsp hpR', hr'] at hbase
      obtain ⟨ι, hfirst, hιC⟩ := app_idx_first (ceil := .Psi ζ π c) (π := π) (X := c)
        hpre'F hR'N.1 hR'N.2 hR'1 hp₀F hp₀T hk
      have hb1 : base (.Psi ζ π c) ≠ .one := by intro e; cases e
      obtain ⟨hbd0, hbd1⟩ := dom_ne_of_principal hb rfl hb1
      have hfe : fund (.Psi .zero (.Psi ζ π c) (sc c)) .zero = .Psi ι π c := by
        rw [fund_zero_first hbd0 hbd1, hbase, hfirst]
      have hFF : WNF (.Psi ι π c) := hfe ▸ hfb0
      rw [hfe]
      exact le_y_of_idx hP hy hfrA hFF hAc hcY fun h => hp₀C (hιC Y _ hP h)
    · rw [hcan, hz₀] at hcanF hcanb
      exact le_transY hy hcanF hfb0 (le_y_of_idx hP hy hfrA hcanF hAc hcY hι) hcanb

/-- 葉から `DeadFloorRest2` を外した `LadderLB` への帰着 -/
theorem ladderLB_of_leaves58 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest9) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest) : LadderLB :=
  ladderLB_of_leaves57 hI hD hS deadFloorRest2_holds hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
