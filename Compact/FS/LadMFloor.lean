import Compact.FS.LadMDead
import Compact.FS.NotNF

/-! `FMDeadFloor`（Mahlo 添字に種を持つ塞がった列の鎖の端の底の下界）の `ζ > P`・`T < π` の場合。

`DeadFloor` の `ζ > P` の証明（`deadFloorRest2_holds`）を、種 `P = Ψ^ξ_π(Y)` が鎖の目標 `κ` と別の目標
`π`（`π < κ`、`lev π = lev κ`）を持つ場合に一般化する。 -/

namespace RTKA.Fund

open Tm W

/-- `y = Ψ^P_κ(A)` は、`P < R ≤ κ`・`A < b` なら `C(b, R)` に入る -/
theorem y_inCG {ξ π Y κ A b R : Tm} (hP : WNF (.Psi ξ π Y)) (hy : WNF (.Psi (.Psi ξ π Y) κ A))
    (hfrA : ∀ f, f ∈ fr κ A → Lt f (.Psi ξ π Y)) (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y))
    (hRF : WNF R) (hPR : Lt (.Psi ξ π Y) R) (hRκ : Le R κ) (hbF : WNF b) (hAb : Lt A b) :
    inC (.Psi (.Psi ξ π Y) κ A) b R = true := by
  have hκF := hy.psi.piF
  have hAF := hy.psi.aF
  have hκC : inC κ b R = true :=
    inC_of_fr_lt hκF hκF hRF hAF hbF hy.psi.Cpi hRκ (Or.inr hAb) fun f hf =>
      lt_transY (hκF.of_mem_subs (fr_spec hf).1) hP hRF (hfrκ f hf) hPR
  have hAC : inC A b R = true :=
    inC_of_fr_lt hAF hκF hRF hAF hbF hy.psi.Ca hRκ (Or.inr hAb) fun f hf =>
      lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hRF (hfrA f hf) hPR
  exact inC_psi_iff.mpr (Or.inr ⟨hκC, WFY.inC_of_ltY _ hP hRF hPR, hAC, hAb⟩)

/-- `P` と `y` の間の主要項（`y` を部分項に持たない）は、`P` 以上の前線（自分について）を持つ（`y < π` の一般形） -/
theorem front_geG {ξ π Y κ A : Tm} (hP : WNF (.Psi ξ π Y)) (hy : WNF (.Psi (.Psi ξ π Y) κ A))
    (hyπ : Lt (.Psi (.Psi ξ π Y) κ A) π) (hAY : Lt A Y)
    (hfrA : ∀ f, f ∈ fr κ A → Lt f (.Psi ξ π Y)) (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y)) :
    ∀ R : Tm, WNF R → isPrincipal R = true → Lt (.Psi ξ π Y) R → Lt R (.Psi (.Psi ξ π Y) κ A) →
      (∀ u, u ∈ subs R → u ≠ .Psi (.Psi ξ π Y) κ A) →
      ∃ v, v ∈ fr R R ∧ Le (.Psi ξ π Y) v
  | .zero, _, hp, _, _, _ => by cases hp
  | .plus _ _, _, hp, _, _, _ => by cases hp
  | .one, hRF, _, hPR, hRy, _ => by
    exfalso
    have hRπ : Lt Tm.one π := lt_transY hRF hy hP.psi.piF hRy hyπ
    exact Lt.asymmY hRF hP (coll_psiY hP _ hRF (inC_one _ _) hRπ) hPR
  | .K m, hRF, _, hPR, hRy, _ => by
    exfalso
    have hRπ : Lt (Tm.K m) π := lt_transY hRF hy hP.psi.piF hRy hyπ
    exact Lt.asymmY hRF hP (coll_psiY hP _ hRF (inC_K _ _ _) hRπ) hPR
  | .Om a, hRF, _, hPR, hRy, _ => by
    have hπF := hP.psi.piF
    have hYF := hP.psi.aF
    have hRπ : Lt (Tm.Om a) π := lt_transY hRF hy hπF hRy hyπ
    have hRC : ¬ inC (Tm.Om a) Y (.Psi ξ π Y) = true := fun h =>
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
    have hκF := hy.psi.piF
    have hRπ : Lt (Tm.Xi m b) π := lt_transY hRF hy hπF hRy hyπ
    have hRC : ¬ inC (Tm.Xi m b) Y (.Psi ξ π Y) = true := fun h =>
      Lt.asymmY hRF hP (coll_psiY hP _ hRF h hRπ) hPR
    obtain ⟨hm, hbF, -, -, hbC⟩ := hRF.xi
    have hKF : WNF (.K m) := WNF.K' hm
    have hRK : Lt (.Xi m b) (.K m) := (lt_K_iffY hRF hm).mpr (Nat.le_refl _)
    by_cases hbY : Lt b Y
    · have hb' : ¬ inC b Y (.Psi ξ π Y) = true := fun h => hRC (inC_xi_iff.mpr (Or.inr ⟨h, hbY⟩))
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
      have hRκ : Lt (Tm.Xi m b) κ := lt_transY hRF hy hκF hRy (lt_psi_targetY hy)
      have hyC := y_inCG hP hy hfrA hfrκ hRF hPR (Or.inr hRκ) hbF hAb
      have hπK : Le π (.K m) := le_of_not_ltY hKF hπF fun h =>
        Lt.asymmY hKF hP (coll_psiY hP _ hKF (inC_K _ _ _) h) (lt_transY hP hRF hKF hPR hRK)
      have hyK : Lt (.Psi (.Psi ξ π Y) κ A) (.K m) :=
        lt_of_lt_of_leY hy hπF hKF hyπ hπK
      exact Lt.asymmY hRF hy hRy (coll_xi0 hRF _ hy hyC hyK)
  | .Psi s la b, hRF, _, hPR, hRy, hsub => by
    have hπF := hP.psi.piF
    have hYF := hP.psi.aF
    have hAF := hy.psi.aF
    have hκF := hy.psi.piF
    have hR := hRF.psi
    have hRπ : Lt (Tm.Psi s la b) π := lt_transY hRF hy hπF hRy hyπ
    have hRC : ¬ inC (Tm.Psi s la b) Y (.Psi ξ π Y) = true := fun h =>
      Lt.asymmY hRF hP (coll_psiY hP _ hRF h hRπ) hPR
    have hRl : Lt (.Psi s la b) la := lt_psi_targetY hRF
    have hPl : Lt (.Psi ξ π Y) la := lt_transY hP hRF hR.piF hPR hRl
    by_cases hbY : Lt b Y
    · have hbY' : Le b Y := Or.inr hbY
      by_cases h1 : inC la Y (.Psi ξ π Y) = true
      · by_cases h2 : inC s Y (.Psi ξ π Y) = true
        · have h3 : ¬ inC b Y (.Psi ξ π Y) = true := fun h3 =>
            hRC (inC_psi_iff.mpr (Or.inr ⟨h1, h2, h3, hbY⟩))
          obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC hR.aF hR.piF hP hR.aF hYF hR.Ca (Or.inr hPl) hbY' h3
          exact ⟨w, fr_comp_mem hRF (Or.inl hw), hPw⟩
        · obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC hR.xiF hR.piF hP hR.aF hYF hR.Cxi (Or.inr hPl) hbY' h2
          exact ⟨w, fr_comp_mem hRF (Or.inr (Or.inr hw)), hPw⟩
      · obtain ⟨w, hw, hPw⟩ := fr_ge_of_not_inC hR.piF hR.piF hP hR.aF hYF hR.Cpi (Or.inr hPl) hbY' h1
        exact ⟨w, fr_comp_mem hRF (Or.inr (Or.inl hw)), hPw⟩
    · have hYb : Le Y b := le_of_not_ltY hR.aF hYF hbY
      have hAb : Lt A b := lt_of_lt_of_leY hAF hYF hR.aF hAY hYb
      have hRκ : Lt (Tm.Psi s la b) κ := lt_transY hRF hy hκF hRy (lt_psi_targetY hy)
      have hyC := y_inCG hP hy hfrA hfrκ hRF hPR (Or.inr hRκ) hR.aF hAb
      have hly : Lt la (.Psi (.Psi ξ π Y) κ A) := by
        rcases triY hR.piF hy with h | h | h
        · exact h
        · exact absurd h (hsub la (subs_psi_p (self_mem_subs la)))
        · exact absurd (coll_psiY hRF _ hy hyC h) (Lt.asymmY hRF hy hRy)
      obtain ⟨v, hv, hPv⟩ := front_geG hP hy hyπ hAY hfrA hfrκ la hR.piF hR.tgt.principal hPl hly
        fun u hu => hsub u (subs_psi_p hu)
      exact ⟨v, fr_comp_mem hRF (Or.inr (Or.inl hv)), hPv⟩

/-- 種 `P = Ψ^ξ_π(Y)` と `F = Ψ^ι_κ(X)`（`lev π = lev κ`、`P < κ`、`X < Y`、`ι ∉ C(Y, P)`）：`P < F` -/
theorem lt_PF {ξ π Y ι κ X : Tm} (_hF : WNF (.Psi ι κ X)) (hl : lev π = lev κ)
    (hPκ : Lt (.Psi ξ π Y) κ) (hXY : Lt X Y) (hι : ¬ inC ι Y (.Psi ξ π Y) = true) :
    Lt (.Psi ξ π Y) (.Psi ι κ X) := by
  have hne : Tm.Psi ξ π Y ≠ .Psi ι κ X := fun e => by
    have e3 := (Tm.Psi.inj e).2.2
    rw [e3] at hXY
    exact Lt.irrefl _ hXY
  rw [lt_psi_psiY hl hne]
  by_cases h : Lt (.Psi ι κ X) π
  · exact Or.inr ⟨h, hPκ, Or.inr (Or.inl ⟨ne_gt_of_le (Or.inr hXY), fun ⟨_, h', _⟩ => hι h'⟩)⟩
  · exact Or.inl h

/-- `y = Ψ^P_κ(A)` と `F = Ψ^ι_κ(X)`（`A ≤ X`、`P ≤ ι`、`P < F`）：`y ≤ F` -/
theorem le_yG {ξ π Y κ A ι X : Tm} (hP : WNF (.Psi ξ π Y)) (hy : WNF (.Psi (.Psi ξ π Y) κ A))
    (hfrA : ∀ f, f ∈ fr κ A → Lt f (.Psi ξ π Y)) (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y))
    (hF : WNF (.Psi ι κ X)) (hAX : Le A X) (hPι : Le (.Psi ξ π Y) ι)
    (hPF : Lt (.Psi ξ π Y) (.Psi ι κ X)) :
    Le (.Psi (.Psi ξ π Y) κ A) (.Psi ι κ X) := by
  have hκF := hy.psi.piF
  have hAF := hy.psi.aF
  have hXF := hF.psi.aF
  have hPCF : inC (.Psi ξ π Y) X (.Psi ι κ X) = true := WFY.inC_of_ltY _ hP hF hPF
  rcases hAX with hAe | hAlt
  · subst hAe
    exact le_psi_idx' hy hF hPι hPCF
  · have hne : Tm.Psi (.Psi ξ π Y) κ A ≠ .Psi ι κ X := fun e => by
      have e3 := (Tm.Psi.inj e).2.2
      rw [e3] at hAlt
      exact Lt.irrefl _ hAlt
    refine Or.inr ((lt_psi_psiY rfl hne).mpr (Or.inr ⟨lt_psi_targetY hF, lt_psi_targetY hy,
      Or.inl ⟨hAlt, ?_, hPCF, ?_⟩⟩))
    · exact inC_of_fr_lt hAF hκF hF hAF hXF hy.psi.Ca (Or.inr (lt_psi_targetY hF)) (Or.inr hAlt)
        fun f hf => lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hF (hfrA f hf) hPF
    · exact inC_of_fr_lt hκF hκF hF hAF hXF hy.psi.Cpi (Or.inr (lt_psi_targetY hF)) (Or.inr hAlt)
        fun f hf => lt_transY (hκF.of_mem_subs (fr_spec hf).1) hP hF (hfrκ f hf) hPF

/-- `le_yG` の `ι ∉ C(Y, P)` 版 -/
theorem le_yC {ξ π Y κ A ι X : Tm} (hP : WNF (.Psi ξ π Y)) (hy : WNF (.Psi (.Psi ξ π Y) κ A))
    (hfrA : ∀ f, f ∈ fr κ A → Lt f (.Psi ξ π Y)) (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y))
    (hl : lev π = lev κ) (hPκ : Lt (.Psi ξ π Y) κ)
    (hF : WNF (.Psi ι κ X)) (hAX : Le A X) (hXY : Lt X Y) (hι : ¬ inC ι Y (.Psi ξ π Y) = true) :
    Le (.Psi (.Psi ξ π Y) κ A) (.Psi ι κ X) :=
  le_yG hP hy hfrA hfrκ hF hAX
    (le_of_not_ltY hF.psi.xiF hP fun h => hι (WFY.inC_of_ltY _ hF.psi.xiF hP h))
    (lt_PF hF hl hPκ hXY hι)


/-- `FMDeadFloor` の `ζ > P`・`T < π` の場合（`deadFloorRest2_holds` の一般化） -/
theorem fmFloor_gt {ξ π Y κ A ζ c : Tm} (hP : WNF (.Psi ξ π Y)) (hl : lev π = lev κ)
    (hPκ : Lt (.Psi ξ π Y) κ) (hκC : inC κ Y (.Psi ξ π Y) = true)
    (hy : WNF (.Psi (.Psi ξ π Y) κ A)) (hyπ : Lt (.Psi (.Psi ξ π Y) κ A) π)
    (hfrA : ∀ f, f ∈ fr κ A → Lt f (.Psi ξ π Y)) (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y))
    (hk : WNF (.Psi ζ κ c)) (hζ0 : ζ ≠ .zero) (hyk : Lt (.Psi (.Psi ξ π Y) κ A) (.Psi ζ κ c))
    (hminT : MinOver (.Psi (.Psi ξ π Y) κ A) (.Psi ζ κ c))
    (hAc : Le A c) (hcY : Lt c Y) (hfrc : ∀ f, f ∈ fr κ c → Lt f (.Psi ξ π Y))
    (hTπ : Lt (.Psi ζ κ c) π) (hPζ : Lt (.Psi ξ π Y) ζ) :
    Le (.Psi (.Psi ξ π Y) κ A) (fund (base (.Psi ζ κ c)) .zero) := by
  have hπF := hP.psi.piF
  have hYF := hP.psi.aF
  have hκF := hy.psi.piF
  have hζF := hk.psi.xiF
  have hcF := hk.psi.aF
  have hAF := hy.psi.aF
  have hAY : Lt A Y := lt_of_le_of_ltY hAF hcF hYF hAc hcY
  have hcC : inC c Y (.Psi ξ π Y) = true :=
    inC_of_fr_lt hcF hκF hP hcF hYF hk.psi.Ca (Or.inr hPκ) (Or.inr hcY) hfrc
  have hPy := idx_lt_psi hy hPκ
  have hPT : Lt (.Psi ξ π Y) (.Psi ζ κ c) := lt_transY hP hy hk hPy hyk
  -- `T < π` と `T > P` から `ζ ∉ C(Y, P)`
  have hζC : ¬ inC ζ Y (.Psi ξ π Y) = true := fun h =>
    Lt.asymmY hk hP (coll_psiY hP _ hk (inC_psi_iff.mpr (Or.inr ⟨hκC, h, hcC, hcY⟩)) hTπ) hPT
  -- `y` は `T` の部分項でない
  have hyT : ∀ u, u ∈ subs (.Psi ζ κ c) → u ≠ .Psi (.Psi ξ π Y) κ A := by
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
  show Le _ (fund (.Psi .zero (.Psi ζ κ c) (sc c)) .zero)
  by_cases hs : isSucc ζ = true
  · -- 後者：`mcanon = Ψ^{pred ζ}_π(c)`
    have hcan : mcanon (.Psi ζ κ c) κ c ζ = .Psi (pred ζ) κ c := by
      unfold mcanon
      rw [ite_eq_right hζ1, ite_eq_left hs]
    rw [hcan] at hcanF hcanb
    have hpC : ¬ inC (pred ζ) Y (.Psi ξ π Y) = true := fun h => by
      have h' := inC_succT h
      rw [succT_pred hζF hs] at h'
      exact hζC h'
    exact le_transY hy hcanF hfb0 (le_yC hP hy hfrA hfrκ hl hPκ hcanF hAc hcY hpC) hcanb
  · -- 極限：最初の近似 `Ψ^{ι₀}_π(c)`
    have hcan : mcanon (.Psi ζ κ c) κ c ζ = (s0Of (.Psi ζ κ c) κ c ζ).first := by
      unfold mcanon
      rw [ite_eq_right hζ1, ite_eq_right hs]
    have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ c) (sc c)) → u ≠ .Psi .zero (.Psi ζ κ c) (sc c) →
        SeqI u (info u).seq := fun u hu _ => seqI_all u (hb.of_mem_subs hu)
    have C := mctx_chain (X := sc c) hb (.refl _)
    obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH (.refl _)
    obtain ⟨pre₀, R, hsum, -, -, -, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
    obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, -, -, -, -, hx₀g⟩ := o0.form _ o0.mem
    have e0 : P₀ = .zero := by rcases hP₀ with h | h <;> exact h
    subst e0
    rw [nsum_zero x₀ hx₀F] at hyR
    by_cases hι : inC (approx pre₀ .zero x₀) Y (.Psi ξ π Y) = true
    · -- 最初の近似は `P` 未満で、種 `p₀`（`T` の前線の最大）は `P` 以上
      have hf0F : WNF (.Psi (approx pre₀ .zero x₀) κ c) := hz₀ ▸ hfF
      have hf0π : Lt (.Psi (approx pre₀ .zero x₀) κ c) π := by
        have hcb := hcanb
        rw [hcan, hz₀] at hcb
        have hbT : Lt (fund (.Psi .zero (.Psi ζ κ c) (sc c)) .zero) (.Psi ζ κ c) :=
          lt_transY hfb0 hb hk (fund_lt_of_ne_zero hb WNF.zero (fun e => by cases e)) (lt_psi_targetY hb)
        exact lt_of_le_of_ltY hf0F hfb0 hπF hcb (lt_transY hfb0 hk hπF hbT hTπ)
      have hf0P : Lt (s0Of (.Psi ζ κ c) κ c ζ).first (.Psi ξ π Y) := by
        rw [hz₀]
        exact coll_psiY hP _ hf0F (inC_psi_iff.mpr (Or.inr ⟨hκC, hι, hcC, hcY⟩)) hf0π
      obtain ⟨w, hw, hPw⟩ :=
        fr_ge_of_not_inC hζF hκF hP hcF hYF hk.psi.Cxi (Or.inr hPκ) (Or.inr hcY) hζC
      have hwT := fr_comp_mem hk (Or.inr (Or.inr hw))
      obtain ⟨p₀, hm⟩ : ∃ p₀, maxL (frB (.Psi ζ κ c) (.Psi ζ κ c)) = some p₀ := by
        cases e : maxL (frB (.Psi ζ κ c) (.Psi ζ κ c)) with
        | none =>
          have h1 := maxL_none e
          rw [frB_eq_fr] at h1
          rw [h1] at hwT
          cases hwT
        | some p₀ => exact ⟨p₀, rfl⟩
      obtain ⟨-, hp₀m, hp₀max⟩ := maxL_frt hb hm
      have hp₀s := fr_spec hp₀m
      have hp₀F : WNF p₀ := hk.of_mem_subs hp₀s.1
      have hp₀T : Lt p₀ (.Psi ζ κ c) := hp₀s.2
      have hwF : WNF w := hζF.of_mem_subs (fr_spec hw).1
      have hPp₀ : Le (.Psi ξ π Y) p₀ := le_transY hP hwF hp₀F hPw (hp₀max w hwT)
      have hp₀y : Lt p₀ (.Psi (.Psi ξ π Y) κ A) :=
        hminT p₀ hp₀s.1 (Lt.ne hp₀T) hp₀T
      have hp₀π : Lt p₀ π := lt_transY hp₀F hk hπF hp₀T hTπ
      have hp₀C : ¬ inC p₀ Y (.Psi ξ π Y) = true := fun h =>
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
          have hPR : Lt (.Psi ξ π Y) R := hζR ▸ hPζ
          have hRy : Lt R (.Psi (.Psi ξ π Y) κ A) :=
            lt_of_le_of_ltY hRN.1 hp₀F hy hle hp₀y
          have hRsub : ∀ u, u ∈ subs R → u ≠ .Psi (.Psi ξ π Y) κ A := by
            intro u hu
            apply hyT u
            rw [← hζR] at hu
            exact subs_psi_s hu
          obtain ⟨v, hv, hPv⟩ := front_geG hP hy hyπ hAY hfrA hfrκ R hRN.1 hRN.2 hPR hRy hRsub
          have hvs := fr_spec hv
          have hvF : WNF v := hRN.1.of_mem_subs hvs.1
          have hvx : Lt v x₀ := hx₀g v hvs.1 (Lt.ne hvs.2) hvs.2
          have hx₀C : inC x₀ Y (.Psi ξ π Y) = true := by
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
          have hhC : inC h Y (.Psi ξ π Y) = true := inC_of_mem_summands hf0F.psi.xiF hι hhm
          have hhP : Lt h (.Psi ξ π Y) := coll_psiY hP _ hqN.1 hhC hqπ
          have hζP : Lt ζ (.Psi ξ π Y) := lt_prin_of_head hsum rfl hqN.2 hhP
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
      have hfp : Lt (s0Of (.Psi ζ κ c) κ c ζ).first p₀ := lt_of_lt_of_leY hfF hP hp₀F hf0P hPp₀
      have hlt0 : ¬ ltB p₀ (s0Of (.Psi ζ κ c) κ c ζ).first = true := fun h =>
        Lt.asymmY hfF hp₀F hfp (ltB_iff.mp h)
      have hne0 : (s0Of (.Psi ζ κ c) κ c ζ).first ≠ p₀ := fun e => by
        rw [e] at hfp
        exact Lt.irrefl _ hfp
      have hbase := info_base_psiM hk hζ0
      rw [hm, mahloSeq_tail_idx hζ1 hs hlt0 hne0 hsp hpR', hr'] at hbase
      obtain ⟨ι, hfirst, hιC⟩ := app_idx_first (ceil := .Psi ζ κ c) (π := κ) (X := c)
        hpre'F hR'N.1 hR'N.2 hR'1 hp₀F hp₀T hk
      have hb1 : base (.Psi ζ κ c) ≠ .one := by intro e; cases e
      obtain ⟨hbd0, hbd1⟩ := dom_ne_of_principal hb rfl hb1
      have hfe : fund (.Psi .zero (.Psi ζ κ c) (sc c)) .zero = .Psi ι κ c := by
        rw [fund_zero_first hbd0 hbd1, hbase, hfirst]
      have hFF : WNF (.Psi ι κ c) := hfe ▸ hfb0
      rw [hfe]
      exact le_yC hP hy hfrA hfrκ hl hPκ hFF hAc hcY fun h => hp₀C (hιC Y _ hP h)
    · rw [hcan, hz₀] at hcanF hcanb
      exact le_transY hy hcanF hfb0 (le_yC hP hy hfrA hfrκ hl hPκ hcanF hAc hcY hι) hcanb


/-- 葉：`FMDeadFloor` の `ζ = P`（`T < π`）の場合 -/
def FMFloorEq : Prop :=
  ∀ π X ξ κ ζπ γ R (pre : List Tm), WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FMDeadCase π X ξ κ ζπ γ R pre → SubLad (.Psi .zero π X) →
    ∀ n c, WNF (.Psi (.Psi ξ π (pred X)) κ c) →
      Lt (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (.Psi (.Psi ξ π (pred X)) κ c) →
      MinOver (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (.Psi (.Psi ξ π (pred X)) κ c) →
      Lt (fmA pre R n) c → Le c (fmA pre R (n + 1)) → Lt (.Psi (.Psi ξ π (pred X)) κ c) π →
      Le (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (fund (base (.Psi (.Psi ξ π (pred X)) κ c)) .zero)

/-- 葉：`FMDeadFloor` の `T > π` の場合（`ζ < ζπ`、`ζ ∉ C(ζπ, π)`） -/
def FMFloorBig : Prop :=
  ∀ π X ξ κ ζπ γ R (pre : List Tm), WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FMDeadCase π X ξ κ ζπ γ R pre →
    ∀ n ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero →
      Lt (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (.Psi ζ κ c) →
      MinOver (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (.Psi ζ κ c) →
      (Lt (fmA pre R n) c ∨ (c = fmA pre R n ∧ Lt (.Psi ξ π (pred X)) ζ)) →
      Le c (fmA pre R (n + 1)) → Lt π (.Psi ζ κ c) → Lt ζ ζπ → inC ζ ζπ π = false →
      Le (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (fund (base (.Psi ζ κ c)) .zero)

theorem fmDeadFloor_of (hEq : FMFloorEq) (hBig : FMFloorBig) : FMDeadFloor := by
  intro π X ξ κ ζπ γ R pre ht hd hs hval hξ hμπ hC hIH n ζ c hk hζ0 hyk hminT hc hcA'
  have hC0 := hC
  obtain ⟨hπe, hsumγ, hdR, -, -, hRP, hκC, hγCY⟩ := hC
  obtain ⟨-, -, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hγF := hπW.psi.aF
  have hζF := hk.psi.xiF
  have hcF := hk.psi.aF
  have hN : NFL (pre ++ [R]) := hsumγ ▸ nfl_summands hγF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hγF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hl : lev π = lev κ := by rw [hπe]; rfl
  have hκCπ : inC κ γ (.Psi ζπ κ γ) = true := inC_tgt_of_k2t hπW fun v hv => FWOrder.k2t hπW v hv
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hfrγ : ∀ f, f ∈ fr κ γ → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    have hfF := hγF.of_mem_subs (fr_spec hf).1
    have h2 : Lt f π := by rw [hπe]; exact FWOrder.k2 hπW f hf
    have h3 : inC f (pred X) (.Psi ξ π (pred X)) = true := fr_of_inC (R := κ) _
      (fun w hw hn hlt => hn (lt_transY (hγF.of_mem_subs hw) hP hκF hlt hPκ)) hγCY f hf
    exact coll_psiY hP f hfF h3 h2
  have hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    have hfF := hκF.of_mem_subs (fr_spec hf).1
    have h2 : Lt f π := by rw [hπe]; exact FWOrder.k2t hπW f hf
    have h3 : inC f (pred X) (.Psi ξ π (pred X)) = true := fr_of_inC (R := κ) _
      (fun w hw hn hlt => hn (lt_transY (hκF.of_mem_subs hw) hP hκF hlt hPκ)) hκC f hf
    exact coll_psiY hP f hfF h3 h2
  have hfrpre : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    exact hfrγ f ((mem_fr_iff hγF).mpr ⟨s, by rw [hsumγ]; exact List.mem_append_left _ hs', hfs⟩)
  have hγle : Le (oadd (ofSummands pre) R) γ := top_le hγF (rest := []) hsumγ
  have hpRF := wnf_oadd hpreF hRF
  have hRI := seqI_dom_nat hRF hdR
  obtain ⟨haF, haR⟩ := (hRI.1.good n).1, (hRI.1.good n).2.1
  obtain ⟨ha'F, ha'R⟩ := (hRI.1.good (n + 1)).1, (hRI.1.good (n + 1)).2.1
  have hAF := wnf_oadd hpreF haF
  have hA'F := wnf_oadd hpreF ha'F
  have hy : WNF (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) := by
    have hI := seqI_dom_nat ht hd
    have h := (hI.1.good n).1
    have hdr : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
      have hdR' : (info R).seq.dom = .omega := hdR
      rw [hdR'] at e
      cases e
    obtain ⟨-, -, -, -, he, -⟩ := hC0
    rw [he, app_nat_of_not_big hdr] at h
    change WNF (Tm.Psi (.Psi ξ π (pred X)) κ (oadd (ofSummands pre) (nsum (oadd .zero _) .zero))) at h
    rwa [zero_oadd haF, nsum_zero _ haF] at h
  have hA'pR : Lt (fmA pre R (n + 1)) (oadd (ofSummands pre) R) := oadd_lt_oadd hpreF ha'F hRF ha'R
  have hA'γ : Lt (fmA pre R (n + 1)) γ := lt_of_lt_of_leY hA'F hpRF hγF hA'pR hγle
  have hfrv : ∀ v, WNF v → Le (fmA pre R n) v → Le v (fmA pre R (n + 1)) →
      ∀ f, f ∈ fr κ v → Lt f (.Psi ξ π (pred X)) := by
    intro v hvF h1 h2
    obtain ⟨v₁, hv₁F, -, hv₁R, hve, -⟩ :=
      between_pre hN haF haR hvF h1 (lt_of_le_of_ltY hvF hA'F hpRF h2 hA'pR)
    rw [hve]
    intro f hf
    rcases mem_fr_oadd hpreF hv₁F hf with h | h
    · exact hfrpre f h
    · exact lt_transY (hv₁F.of_mem_subs (fr_spec h).1) hRF hP
        (lt_of_le_of_ltY (hv₁F.of_mem_subs (fr_spec h).1) hv₁F hRF (fr_leY hκF hv₁F h) hv₁R) hRP
  have hAc : Le (fmA pre R n) c := by
    rcases hc with h' | ⟨e, -⟩
    · exact Or.inr h'
    · exact Or.inl e.symm
  have hAA' : Le (fmA pre R n) (fmA pre R (n + 1)) :=
    Or.inr (oadd_lt_oadd hpreF haF ha'F (hRI.1.good n).2.2)
  have hfrA := hfrv _ hAF (Or.inl rfl) hAA'
  have hfrc := hfrv c hcF hAc hcA'
  have hcγ : Lt c γ := lt_of_le_of_ltY hcF hA'F hγF hcA' hA'γ
  have hcY : Lt c (pred X) := lt_transY hcF hγF hYF hcγ hγY
  have hAY : Lt (fmA pre R n) (pred X) := lt_of_le_of_ltY hAF hcF hYF hAc hcY
  have hcC : inC c (pred X) (.Psi ξ π (pred X)) = true :=
    inC_of_fr_lt hcF hκF hP hcF hYF hk.psi.Ca (Or.inr hPκ) (Or.inr hcY) hfrc
  have hPy := idx_lt_psi hy hPκ
  have hPT : Lt (.Psi ξ π (pred X)) (.Psi ζ κ c) := lt_transY hP hy hk hPy hyk
  -- `y < π`
  have hyπ : Lt (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) π := by
    have hAγ : Lt (fmA pre R n) γ := lt_of_le_of_ltY hAF hcF hγF hAc hcγ
    have hne : Tm.Psi (.Psi ξ π (pred X)) κ (fmA pre R n) ≠ .Psi ζπ κ γ := fun e => by
      have e3 := (Tm.Psi.inj e).2.2
      rw [e3] at hAγ
      exact Lt.irrefl _ hAγ
    suffices h : Lt (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (.Psi ζπ κ γ) by
      rw [← hπe] at h; exact h
    rw [lt_psi_psiY rfl hne]
    refine Or.inr ⟨lt_psi_targetY hπW, lt_psi_targetY hy, Or.inl ⟨hAγ, ?_, ?_, hκCπ⟩⟩
    · exact inC_of_fr_lt hAF hκF hπW hAF hγF hy.psi.Ca (Or.inr (lt_psi_targetY hπW)) (Or.inr hAγ)
        fun f hf => lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hπW (hfrA f hf) (hπe ▸ hPπ)
    · exact WFY.inC_of_ltY _ hP hπW (hπe ▸ hPπ)
  by_cases hTπ : Lt (.Psi ζ κ c) π
  · rcases triY hζF hP with hlt | heq | hgt
    · -- `ζ < P`：`T ∈ C(Y, P)` で `T < P`
      exfalso
      have hTC : inC (.Psi ζ κ c) (pred X) (.Psi ξ π (pred X)) = true :=
        inC_psi_iff.mpr (Or.inr ⟨hκC, WFY.inC_of_ltY _ hζF hP hlt, hcC, hcY⟩)
      exact Lt.asymmY hk hP (coll_psiY hP _ hk hTC hTπ) hPT
    · subst heq
      have hAc' : Lt (fmA pre R n) c := by
        rcases hc with h' | ⟨-, h'⟩
        · exact h'
        · exact absurd h' (Lt.irrefl _)
      exact hEq π X ξ κ ζπ γ R pre ht hd hs hval hξ hμπ hC0 hIH n c hk hyk hminT hAc' hcA' hTπ
    · exact fmFloor_gt hP hl hPκ hκC hy hyπ hfrA hfrκ hk hζ0 hyk hminT hAc hcY hfrc hTπ hgt
  · -- `T > π`
    have hTκ : Lt (.Psi ζ κ c) κ := lt_psi_targetY hk
    have hπT : Lt π (.Psi ζ κ c) := by
      rcases triY hπF hk with h | h | h
      · exact h
      · exfalso
        rw [hπe] at h
        have e3 := (Tm.Psi.inj h).2.2
        rw [e3] at hcγ
        exact Lt.irrefl _ hcγ
      · exact absurd h hTπ
    have hne : Tm.Psi ζπ κ γ ≠ .Psi ζ κ c := fun e => by
      have e3 := (Tm.Psi.inj e).2.2
      rw [e3] at hcγ
      exact Lt.irrefl _ hcγ
    have hπT' := hπT
    rw [hπe, lt_psi_psiY rfl hne] at hπT'
    rcases hπT' with h | ⟨-, -, h | h | h | h⟩
    · exact absurd hTκ h
    · exact absurd h.1 (Lt.asymmY hcF hγF hcγ)
    · -- `ζ ∉ C(γ, π)`：前線に `π` 以上があり、`MinOver` から `y` 未満、`y < π` に矛盾
      exfalso
      have hcCγ : inC c γ (.Psi ζπ κ γ) = true :=
        inC_of_fr_lt hcF hκF hπW hcF hγF hk.psi.Ca (Or.inr (lt_psi_targetY hπW)) (Or.inr hcγ)
          fun f hf => lt_transY (hcF.of_mem_subs (fr_spec hf).1) hP hπW (hfrc f hf) (hπe ▸ hPπ)
      have hζn : ¬ inC ζ γ (.Psi ζπ κ γ) = true := fun hζ => h.2 ⟨hcCγ, hζ, hκCπ⟩
      obtain ⟨w, hw, hπw⟩ := fr_ge_of_not_inC hζF hκF hπW hcF hγF hk.psi.Cxi
        (Or.inr (lt_psi_targetY hπW)) (Or.inr hcγ) hζn
      have hwT := fr_spec (fr_comp_mem hk (Or.inr (Or.inr hw)))
      have hwF : WNF w := hk.of_mem_subs hwT.1
      have hwy := hminT w hwT.1 (Lt.ne hwT.2) hwT.2
      rw [← hπe] at hπw
      exact not_lt_of_leY hπF hwF hπw (lt_transY hwF hy hπF hwy hyπ)
    · exfalso
      have e := FWOrder.eq hγF hcF h.1
      rw [e] at hcγ
      exact Lt.irrefl _ hcγ
    · rw [← hπe] at h
      exact hBig π X ξ κ ζπ γ R pre ht hd hs hval hξ hμπ hC0 n ζ c hk hζ0 hyk hminT hc hcA' hπT h.1 h.2

theorem ladderLB_of_leaves80 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest9) (hFSF : FSeedFloor2) (hFSS : FSeedFloorS)
    (hFE : FMFloorEq) (hFB : FMFloorBig) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves79 hI hD hS hSA hSD hFSF hFSS (fmDeadFloor_of hFE hFB) hSI hFS hFL hFM

end RTKA.Fund
