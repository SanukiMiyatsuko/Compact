import Compact.FS.LadSeedHgt

/-! Ξ の列（下の項が `Ξ_m(A)`）の区間の下界の道具。

`Ξ_m(A)` は `K_m` 未満の崩壊（`coll_xi0`：`C(A, Ξ_m(A))` の `K_m` 未満の元は `Ξ_m(A)` 未満）で、`Ω` の不動点。

* `min_shape_xi`：`y = Ξ_m(A)` の上の `K_m` 未満の極小な主要項は、正則項（`Ξ`・Mahlo 型）か、目標が `Ω_c` でない
  崩壊 `Ψ^0_ρ(a)`。`K` と `Ω_e` は閉包に入り、`Ψ^0_{Ω_c}(a)` は `y < c`（`lt_OF_psiOm`）から `c - 1 < y` で
  `c ≤ y` となり矛盾。 -/

namespace RTKA.Fund

open Tm W

/-- `Ξ_m(A)` の上の `K_m` 未満の極小な主要項の形 -/
theorem min_shape_xi {m : Nat} {A w : Tm} (hy : WNF (.Xi m A)) (hw : WNF w) (hwp : isPrincipal w = true)
    (h1 : Lt (.Xi m A) w) (hwK : Lt w (.K m)) (hmin : MinOver (.Xi m A) w) :
    (∃ n q, w = .Xi n q) ∨ (∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero) ∨
      ∃ ρ a, w = .Psi .zero ρ a ∧ ∀ c, ρ ≠ .Om c := by
  have hnC : ¬ inC w A (.Xi m A) = true := fun hC =>
    Lt.asymmY hy hw h1 (coll_xi0 hy w hw hC hwK)
  have hOF : IsOF (.Xi m A) := xiOF m A
  cases w with
  | zero => cases hwp
  | one => exact absurd (lt_oneY hy h1) (fun e => by cases e)
  | K n => exact absurd (inC_K _ _ _) hnC
  | plus a b => cases hwp
  | Om e =>
    exfalso
    have heF := hw.om.1
    have heO : Lt e (.Om e) := hw.om.2.2
    have hey := hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
    exact hnC (by rw [inC_om]; exact W.WFY.inC_of_ltY _ heF hy hey)
  | Xi n q => exact Or.inl ⟨n, q, rfl⟩
  | Psi s ρ a =>
    by_cases hs : s = .zero
    · subst hs
      refine Or.inr (Or.inr ⟨ρ, a, rfl, fun c e => ?_⟩)
      subst e
      -- `y < c`
      have hyc : Lt (.Xi m A) c := (lt_OF_psiOm hOF hy hw).mp h1
      have hcF := hw.psi.piF.om.1
      have hcs : isSucc c = true := (WNF.psiOm hw).2.2.1
      -- `c` の加数（最後の `1` を除く）は `w` 未満の真の部分項なので `y` 未満
      have hb := omBase_lt_psi hw
      have hpF := wnf_pred hcF
      by_cases hc1 : c = .one
      · subst hc1
        exact absurd (lt_oneY hy hyc) (fun e => by cases e)
      have hp0 : pred c ≠ .zero := by
        intro e
        apply hc1
        rw [← succT_pred hcF hcs, e]
        rfl
      have hpw : Lt (pred c) (.Psi .zero (.Om c) a) := by
        have hle : Le (pred c) (omBase c) := by
          unfold omBase
          rw [ite_eq_right hc1]
          exact le_omHat hpF hp0
        exact lt_of_le_of_ltY hpF (omBase_wnf hw.psi.piF hcs).1 hw hle hb
      have hpy : Lt (pred c) (.Xi m A) := by
        refine lt_of_summands_lt hpF hy rfl fun u hu => ?_
        have huF := (summands_WNF _ hpF u hu).1
        have huc : u ∈ summands c := by
          have h2 : summands (pred c) = (summands c).dropLast := by
            unfold pred
            exact summands_ofSummands _ fun x hx => ((nfl_summands hcF).1 x (List.dropLast_subset _ hx)).2
          rw [h2] at hu
          exact List.dropLast_subset _ hu
        have hus : u ∈ subs (.Psi .zero (.Om c) a) :=
          subs_psi_p (subs_om (mem_subs_of_mem_summands huc))
        have hune : u ≠ .Psi .zero (.Om c) a := ne_of_size_lt (by
          have := size_le_of_mem_subs (mem_subs_of_mem_summands huc)
          simp only [Tm.size]
          omega)
        exact hmin u hus hune (lt_of_le_of_ltY huF hpF hw (summand_le hpF hu) hpw)
      have hcy : Lt c (.Xi m A) := by
        rw [← succT_pred hcF hcs]
        exact succT_lt_OF hOF hpF hy hpy
      exact Lt.asymmY hy hcF hyc hcy
    · exact Or.inr (Or.inl ⟨s, ρ, a, rfl, hs⟩)

/-- Ξ の上の目標の鎖：頂点は `Ξ_m(q)`（`A ≤ q`、`q` の前線は `y` 未満）、各段は Mahlo 型の `Ψ^ζ_κ(c)` -/
inductive MChainXi (m : Nat) (A y : Tm) : Tm → Tm → Prop where
  | top {q : Tm} : Le A q → (∀ f, f ∈ fr (.K m) q → Lt f y) → MChainXi m A y (.Xi m q) q
  | step {ζ κ c q₀ : Tm} : ζ ≠ .zero → Lt κ (.K m) → MChainXi m A y κ q₀ → MChainXi m A y (.Psi ζ κ c) q₀

/-- `Ξ_m(A)` の上の `K_m` 未満の極小な目標は、Ξ の鎖に乗る -/
theorem chain_of_min_xi {m : Nat} {A : Tm} (hy : WNF (.Xi m A)) :
    ∀ (n : Nat) (τ : Tm), τ.size ≤ n → WNF τ → IsTgt τ → Lt (.Xi m A) τ → Lt τ (.K m) →
      MinOver (.Xi m A) τ → ∃ q₀, MChainXi m A (.Xi m A) τ q₀ := by
  have hm := hy.xi.1
  have hAF := hy.xi.2.1
  have hOF : IsOF (.Xi m A) := xiOF m A
  intro n
  induction n with
  | zero =>
    intro τ h
    have := Tm.size_pos τ
    omega
  | succ n ih =>
    intro τ hsz hτ ht h1 h2 hmin
    rcases ht with ⟨e, rfl, -⟩ | ⟨n', q, rfl⟩ | ⟨ζ, κ, c, rfl, hζ⟩
    · exfalso
      have heO : Lt e (.Om e) := hτ.om.2.2
      have hey : Lt e (.Xi m A) :=
        hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
      exact Lt.asymmY hy hτ h1 ((lt_om_OFG hOF).mpr hey)
    · have hl : n' = m := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := (lt_K_iffY hτ hm).mp h2
        simp only [lev] at a1 a2
        omega
      subst hl
      have hqF := hτ.xi.2.1
      have hfq : ∀ f, f ∈ fr (.K n') q → Lt f (.Xi n' A) := fun f hf =>
        hmin f (subs_xi (fr_spec hf).1) (ne_of_size_lt (by
          have := size_le_of_mem_subs (fr_spec hf).1
          simp only [Tm.size]
          omega)) (FWOrder.k2x hτ f hf)
      have hne : A ≠ q := fun e => by rw [e] at h1; exact Lt.irrefl _ h1
      rcases (ff_xiY hy hτ hne).mp h1 with ⟨hAq, -⟩ | ⟨-, f, hf, hnf⟩
      · exact ⟨q, MChainXi.top (Or.inr hAq) hfq⟩
      · exact absurd (hfq f hf) hnf
    · have hP := hτ.psi
      have hκF := hP.piF
      have hlκ : lev κ ≤ m := by
        have a2 := (lt_K_iffY hτ hm).mp h2
        simp only [lev] at a2
        exact a2
      have hκK : Lt κ (.K m) := (lt_K_iffY hκF hm).mpr hlκ
      obtain ⟨q₀, h⟩ := ih κ (by simp only [Tm.size] at hsz; omega) hκF hP.tgt
        (lt_transY hy hτ hκF h1 (lt_psi_targetY hτ)) hκK (MinOver.tgt hτ hmin)
      exact ⟨q₀, MChainXi.step hζ hκK h⟩

/-- 目標 `ρ` への崩壊の 0 番目は、目標の底の 0 番目以上（底より大きければ `lbi_base` で底以上） -/
theorem base0_le_fund0 {ρ a : Tm} (hw : WNF (.Psi .zero ρ a)) :
    Le (fund (base ρ) .zero) (fund (.Psi .zero ρ a) .zero) := by
  have hρF := hw.psi.piF
  have hρt := hw.psi.tgt
  obtain ⟨B, hbe, hbF, hfl⟩ := base_psi_form hρF hρt
  have hbF' : WNF (base ρ) := by rw [hbe]; exact hbF
  have hle := hfl a hw
  rw [← hbe] at hle
  have hw0F := fund_wnf hw WNF.zero
  have hb0F := fund_wnf hbF' WNF.zero
  rcases hle with e | hlt
  · rw [e]
    exact Or.inl rfl
  · have hL := lbi_base hρF hρt hw (lt_psi_targetY hw)
    have h1 := hL _ hw hlt (Or.inl rfl)
    have hb0 : Lt (fund (base ρ) .zero) (base ρ) := by
      refine fund_zero_lt hbF' fun e => ?_
      rw [hbe] at e
      cases e
    exact Or.inr (lt_of_lt_of_leY hb0F hbF' hw0F hb0 h1)

/-- Ξ の鎖に沿った下界：鎖の頂点 `Ξ_m(q₀)` の底の 0 番目は、鎖の目標への崩壊の 0 番目以下 -/
theorem chain_ineq_xi {m : Nat} {A y τ q₀ : Tm} (h : MChainXi m A y τ q₀) :
    Le A q₀ ∧ (∀ f, f ∈ fr (.K m) q₀ → Lt f y) ∧
      ∀ a, WNF (.Psi .zero τ a) → WNF (.Xi m q₀) ∧
        Le (fund (base (.Xi m q₀)) .zero) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | top hAq hfr => exact ⟨hAq, hfr, fun a hw => ⟨hw.psi.piF, base0_le_fund0 hw⟩⟩
  | @step ζ κ c q₀ hζ hκK _ ih =>
    obtain ⟨hAq, hfr, hb⟩ := ih
    refine ⟨hAq, hfr, fun a hw => ?_⟩
    obtain ⟨hk0, hk1⟩ := fund0_ge_floor hw
    obtain ⟨hqF, h2⟩ := hb c hk0
    have hk0F := fund_wnf hk0 WNF.zero
    have hlt : Lt (fund (.Psi .zero κ c) .zero) (.Psi .zero κ c) := fund_zero_lt hk0 (fun e => by cases e)
    have hbF : WNF (fund (base (.Xi m q₀)) .zero) := fund_wnf (wnf_base_xi hqF) WNF.zero
    exact ⟨hqF, le_transY hbF hk0 (fund_wnf hw WNF.zero) (le_transY hbF hk0F hk0 h2 (Or.inr hlt)) hk1⟩

/-- `V` の自分自身の閉包：`V ∈ C(V, Ξ_m(V))` -/
theorem inC_arg_xi {m : Nat} {V : Tm} (hq : WNF (.Xi m V)) : inC V V (.Xi m V) = true := by
  obtain ⟨hm, hVF, -, -, hVC⟩ := hq.xi
  have hKF := WNF.K' hm
  exact inC_of_fr_lt hVF hKF hq hVF hVF hVC
    (Or.inr ((lt_K_iffY hq hm).mpr (by simp only [lev]; exact Nat.le_refl _))) (Or.inl rfl)
    fun w hw => FWOrder.k2x hq w hw

/-- Ξ の降下列に沿った単調性：`A ∈ D(V)` なら `Ξ_m(A) ≤ Ξ_m(V)` -/
theorem le_xi_of_descT {m : Nat} {A : Tm} (hy : WNF (.Xi m A)) (V : NF) :
    WNF (.Xi m V.1) → DescT A V.1 → Le (.Xi m A) (.Xi m V.1) := by
  have hm := hy.xi.1
  have hAF := hy.xi.2.1
  have hA0 := hy.xi.2.2.1
  refine WellFounded.induction (C := fun V : NF => WNF (.Xi m V.1) → DescT A V.1 →
    Le (.Xi m A) (.Xi m V.1)) wellFounded_isNF V ?_
  intro V ih hq hD
  by_cases hAV : A = V.1
  · rw [hAV]
    exact Or.inl rfl
  have hVF := V.2
  have hKF := WNF.K' hm
  by_cases hs : isSucc V.1 = true
  · have hpF := wnf_pred hVF
    have hD' : DescT A (pred V.1) := by
      have := hD.of_ne hAV
      rwa [fund_eq, (dom_eq_one_iff hVF).mpr hs] at this
    have hAp := DescT.le hAF hpF hD'
    have hp0 : pred V.1 ≠ .zero := fun e => by
      rw [e] at hAp
      rcases hAp with e' | h'
      · exact hA0 e'
      · exact not_lt_zero _ h'
    obtain ⟨-, -, -, hle, hVC⟩ := hq.xi
    have hpV := pred_lt hVF hs
    have hq' : WNF (.Xi m (pred V.1)) := by
      refine wnf_xi_mk hm hpF hp0 ?_ (inC_pred_self hVF hs hVC)
      exact ne_gt_of_le (le_transY hpF hVF (WNF.succK hm) (Or.inr hpV) (le_of_ne_gtY hVF (WNF.succK hm) hle))
    have h1 := ih ⟨pred V.1, hpF⟩ hpV hq' hD'
    have h2 : Lt (.Xi m (pred V.1)) (.Xi m V.1) := by
      have hne : pred V.1 ≠ V.1 := fun e => by rw [e] at hpV; exact Lt.irrefl _ hpV
      have e1 : fr (.K m) (succT (pred V.1)) = fr (.K m) (pred V.1) := fr_succT _ _
      rw [succT_pred hVF hs] at e1
      refine (ff_xiY hq' hq hne).mpr (Or.inl ⟨hpV, fun w hw => FWOrder.k2x hq w ?_⟩)
      rw [e1]
      exact hw
    exact le_transY hy hq' hq h1 (Or.inr h2)
  · have hAV' : Lt A V.1 := by
      rcases DescT.le hAF hVF hD with e | h
      · exact absurd e hAV
      · exact h
    have hV0 : Lt .zero V.1 := lt_of_le_of_ltY WNF.zero hAF hVF (zero_le A) hAV'
    have hAC : inC A V.1 (.Xi m V.1) = true :=
      inC_of_descT hVF hq hV0 hD hVF (fun u σ hu _ _ hdu => bigOK_of_ns (seqI_dom_big hu hdu).1.hσF hVF hs)
        (inC_arg_xi hq)
    have hyC : inC (.Xi m A) V.1 (.Xi m V.1) = true := by
      rw [inC_xi]
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
      exact Or.inr ⟨hAC, hAV'⟩
    exact Or.inr (coll_xi0 hq _ hy hyC ((lt_K_iffY hy hm).mpr (by simp only [lev]; exact Nat.le_refl _)))

/-- Ξ の鎖の目標の引数の下限は、頂点の引数 `q₀` 以上 -/
theorem chain_arg_xi {m : Nat} {A y τ q₀ : Tm} (h : MChainXi m A y τ q₀) :
    WNF τ → WNF q₀ ∧ ∃ r, argR? τ = some r ∧ Le q₀ r := by
  induction h with
  | @top q _ _ => intro hτ; exact ⟨hτ.xi.2.1, q, rfl, Or.inl rfl⟩
  | @step ζ κ c q₀ _ _ _ ih =>
    intro hτ
    have hκF : WNF κ := hτ.psi.piF
    obtain ⟨hq0F, r, hr, hqr⟩ := ih hκF
    have hrF := wnf_of_argR hκF hr
    have hrc : Lt r c := arg_lt_of_psi hτ hr
    exact ⟨hq0F, c, rfl, Or.inr (lt_of_le_of_ltY hq0F hrF hτ.psi.aF hqr hrc)⟩

/-- Ξ の鎖の目標は頂点以下 -/
theorem chain_le_top_xi {m : Nat} {A y τ q₀ : Tm} (h : MChainXi m A y τ q₀) :
    WNF τ → WNF (.Xi m q₀) ∧ Le τ (.Xi m q₀) := by
  induction h with
  | top _ _ => intro hτ; exact ⟨hτ, Or.inl rfl⟩
  | @step ζ κ c q₀ _ _ _ ih =>
    intro hτ
    have hκF : WNF κ := hτ.psi.piF
    obtain ⟨htF, hle⟩ := ih hκF
    exact ⟨htF, le_transY hτ hκF htF (Or.inr (lt_psi_targetY hτ)) hle⟩

/-- Ξ の押し込み：`B'` の前線が `y` 以下で `B' < q₀` なら、`Ξ_m(B')` は鎖の全ての目標の下 -/
theorem chain_push_xi {m : Nat} {A y B' : Tm} (hyF : WNF y) (hy'F : WNF (.Xi m B'))
    (hfr' : ∀ f, f ∈ fr (.K m) B' → Le f y) {τ q₀ : Tm} (h : MChainXi m A y τ q₀) :
    WNF τ → Lt y τ → Lt τ (.K m) → Lt B' q₀ → Lt (.Xi m B') τ := by
  have hm := hy'F.xi.1
  have hB'F := hy'F.xi.2.1
  have hKF := WNF.K' hm
  have hB'C := hy'F.xi.2.2.2.2
  induction h with
  | @top q _ _ =>
    intro hτ hyτ _ hB'q
    have hne : B' ≠ q := fun e => by rw [e] at hB'q; exact Lt.irrefl _ hB'q
    exact (ff_xiY hy'F hτ hne).mpr (Or.inl ⟨hB'q, fun f hf =>
      lt_of_le_of_ltY (hB'F.of_mem_subs (fr_spec hf).1) hyF hτ (hfr' f hf) hyτ⟩)
  | @step ζ κ c q₀ _ hκK hch ih =>
    intro hτ hyτ hτK hB'q
    have hκF : WNF κ := hτ.psi.piF
    have hyκ : Lt y κ := lt_transY hyF hτ hκF hyτ (lt_psi_targetY hτ)
    have hy'κ := ih hκF hyκ hκK hB'q
    obtain ⟨hq0F, r, hr, hqr⟩ := chain_arg_xi hch hκF
    have hrF := wnf_of_argR hκF hr
    have hrc : Lt r c := arg_lt_of_psi hτ hr
    have hB'c : Lt B' c :=
      lt_transY hB'F hrF hτ.psi.aF (lt_of_lt_of_leY hB'F hq0F hrF hB'q hqr) hrc
    have hC : inC (.Xi m B') c (.Psi ζ κ c) = true := by
      rw [inC_xi]
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
      refine Or.inr ⟨inC_of_fr_lt hB'F hKF hτ hB'F hτ.psi.aF hB'C (Or.inr hτK) (Or.inr hB'c)
        (fun f hf => lt_of_le_of_ltY (hB'F.of_mem_subs (fr_spec hf).1) hyF hτ (hfr' f hf) hyτ), hB'c⟩
    exact coll_psiY hτ _ hy'F hC hy'κ

/-- 床の下界（Ξ の頂点）：`B < q`、`B ∈ D(q)`、`q` の前線が `Ξ_m(B)` 未満なら `Ξ_m(B) ≤ base(Ξ_m(q))[0]` -/
def FloorXi : Prop :=
  ∀ (m : Nat) B q, WNF (.Xi m B) → WNF (.Xi m q) → Lt B q → DescT B q →
    (∀ f, f ∈ fr (.K m) q → Lt f (.Xi m B)) → Le (.Xi m B) (fund (base (.Xi m q)) .zero)

/-- Ξ の写し：`LBI B B'` から `LBI Ξ_m(B) Ξ_m(B')`（床の下界 `FloorXi` を仮定） -/
theorem lbi_xi_coll (hFl : FloorXi) {m : Nat} {B B' : Tm} (hy : WNF (.Xi m B)) (hy' : WNF (.Xi m B'))
    (hfr' : ∀ f, f ∈ fr (.K m) B' → Le f (.Xi m B)) (hR : RegLB (.Xi m B) (.Xi m B')) (hL : LBI B B') :
    LBI (.Xi m B) (.Xi m B') := by
  have hm := hy.xi.1
  have hBF := hy.xi.2.1
  have hB'F := hy'.xi.2.1
  have hKF := WNF.K' hm
  have hy'K : Lt (.Xi m B') (.K m) := (lt_K_iffY hy' hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hy' hKF h2 hy'K
  rcases min_shape_xi hy hw hwp h1 hwK hmin with ⟨n, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl, -⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨n, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨n, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2)
  · have hρF := hw.psi.piF
    have hyρ : Lt (.Xi m B) ρ := lt_transY hy hw hρF h1 (lt_psi_targetY hw)
    have hρK : Lt ρ (.K m) := by
      have a2 := (lt_K_iffY hw hm).mp hwK
      simp only [lev] at a2
      exact (lt_K_iffY hρF hm).mpr a2
    obtain ⟨q₀, hch⟩ := chain_of_min_xi hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρK (MinOver.tgt hw hmin)
    obtain ⟨hBq, hfrq, hb⟩ := chain_ineq_xi hch
    obtain ⟨hqF, hle⟩ := hb a hw
    obtain ⟨hq0F, r, hr, hqr⟩ := chain_arg_xi hch hρF
    have hra : Lt r a := arg_lt_of_psi hw hr
    have hq0a : Lt q₀ a := lt_of_le_of_ltY hq0F (wnf_of_argR hρF hr) hw.psi.aF hqr hra
    -- `q₀ ≤ B'`（押し込み）
    have hq0B' : Le q₀ B' := by
      refine le_of_not_ltY hB'F hq0F fun hlt => ?_
      have hy'ρ := chain_push_xi hy hy' hfr' hch hρF hyρ hρK hlt
      have hB'a : Lt B' a := lt_transY hB'F hq0F hw.psi.aF hlt hq0a
      have hC : inC (.Xi m B') a (.Psi .zero ρ a) = true := by
        rw [inC_xi]
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
        refine Or.inr ⟨inC_of_fr_lt hB'F hKF hw hB'F hw.psi.aF hy'.xi.2.2.2.2 (Or.inr hwK) (Or.inr hB'a)
          (fun f hf => lt_of_le_of_ltY (hB'F.of_mem_subs (fr_spec hf).1) hy hw (hfr' f hf) h1), hB'a⟩
      exact not_lt_of_leY hw hy' h2 (coll_psiY hw _ hy' hC hy'ρ)
    -- `B < q₀`
    have hBq' : Lt B q₀ := by
      rcases hBq with e | h
      · exfalso
        subst e
        obtain ⟨-, hρt⟩ := chain_le_top_xi hch hρF
        exact not_lt_of_leY hρF hy hρt hyρ
      · exact h
    have hD : DescT B q₀ := descT_of_LBI ⟨q₀, hq0F⟩ (Or.inr hBq') (LBI.mono hq0F hB'F hL hq0B')
    exact le_transY hy (fund_wnf (wnf_base_xi hqF) WNF.zero) (fund_wnf hw WNF.zero)
      (hFl m B q₀ hy hqF hBq' hD hfrq) hle

theorem lev_le_of_le {w y : Tm} (h : Le w y) : lev w ≤ lev y := by
  rcases h with e | h
  · rw [e]; exact Nat.le_refl _
  · exact lev_le_of_lt_gen h

/-- Ξ の塔の隙間：`X = pre ⊕ K_m`、`B = pre ⊕ base K_m` なら、`X` の部分項で `Ξ_m(X)` 未満のものは `Ξ_m(B)` 未満。
    `X` と `B` は前線も閉包への所属も同じで、`pre` の節点の引数は大きさから `B` 以上で `X` 未満になれない -/
theorem xi_gap {m : Nat} {pre : List Tm} {X B : Tm} (hN : NFL (pre ++ [.K m]))
    (hXe : X = oadd (ofSummands pre) (.K m)) (hBe : B = oadd (ofSummands pre) (base (.K m)))
    (htX : WNF (.Xi m X)) (hy1 : WNF (.Xi m B)) :
    ∀ v, v ∈ subs X → Lt v (.Xi m X) → Lt v (.Xi m B) := by
  have hm := htX.xi.1
  have hKF := WNF.K' hm
  have hXF := htX.xi.2.1
  have hBF := hy1.xi.2.1
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hbF := wnf_base_K m
  have hKs : ∀ s, s ∈ pre → Le (.K m) s := fun s hs =>
    le_of_ne_gtY hKF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)
  have hsX : summands X = pre ++ [.K m] := by
    rw [hXe, summands_oadd_le hpreN hKF fun s hs u hu => by
      rw [summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact hKs s hs]
    rfl
  have hbK : Lt (base (.K m)) (.K m) := base_K_lt m
  have hsB : summands B = pre ++ summands (base (.K m)) := by
    rw [hBe]
    refine summands_oadd_le hpreN hbF fun s hs u hu => ?_
    have huF := (summands_WNF _ hbF u hu).1
    have hub : Le u (base (.K m)) := summand_le hbF hu
    exact le_transY huF hKF (hpreN.1 s hs).1 (Or.inr (lt_of_le_of_ltY huF hbF hKF hub hbK)) (hKs s hs)
  -- 前線は同じ
  have hfrXB : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) B := by
    intro f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hXF).mp hf
    rw [hsX] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact (mem_fr_iff hBF).mpr ⟨s, by rw [hsB]; exact List.mem_append_left _ hs, hfs⟩
    · rw [List.mem_singleton] at hs
      subst hs
      rw [← frB_eq_fr] at hfs
      simp [frB] at hfs
  -- 閉包への所属は同じ
  have hCBX : ∀ g d, inC B g d = true → inC X g d = true := by
    intro g d h
    refine (inC_iff_summands hXF).mpr fun x hx => ?_
    rw [hsX] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (inC_iff_summands hBF).mp h x (by rw [hsB]; exact List.mem_append_left _ hx)
    · rw [List.mem_singleton] at hx
      rw [hx]
      exact inC_K _ _ _
  have hXK : Lt (.Xi m X) (.K m) := (lt_K_iffY htX hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have hyK : Lt (.Xi m B) (.K m) := (lt_K_iffY hy1 hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have hlev1 : lev (.Xi m B) = m := by simp only [lev]
  -- 大きさの議論：`X` の節点の真の部分項 `a` で `X` 未満のものは `B` 未満
  have hsize : ∀ v a, v ∈ subs X → isPrincipal v = true → v ≠ .K m → a ∈ subs v → a ≠ v →
      WNF a → Lt a X → Lt a B := by
    intro v a hv hvp hvK ha hne haF haX
    refine Classical.byContradiction fun hn => ?_
    have hBa : Le B a := le_of_not_ltY haF hBF hn
    have hc1 : cmpList (pre ++ summands (base (.K m))) (summands a) ≠ .gt := by
      rw [← hsB, ← cmp_eq]
      exact ne_gt_of_le hBa
    have hc2 : cmpList (summands a) (pre ++ [.K m]) = .lt := by
      have := haX
      unfold Lt at this
      rwa [cmp_eq, hsX] at this
    obtain ⟨V', hV'⟩ := prefix_of_between (hsB ▸ nfl_summands hBF) (nfl_summands haF) hc1 hc2
    obtain ⟨s, hs, hvs⟩ := mem_subs_summand hvp hv
    rw [hsX] at hs
    rcases List.mem_append.mp hs with hs | hs
    · have hsa : s ∈ summands a := by rw [hV']; exact List.mem_append_left _ hs
      have h1 := size_le_of_mem_summands a s hsa
      have h2 := size_lt_of_mem_subs_ne ha hne
      have h3 := size_le_of_mem_subs hvs
      omega
    · rw [List.mem_singleton] at hs
      subst hs
      have : v = .K m := by simpa [subs] using hvs
      exact hvK this
  suffices H : ∀ n v, v.size ≤ n → v ∈ subs X → Lt v (.Xi m X) → Lt v (.Xi m B) from
    fun v hv hlt => H _ v (Nat.le_refl _) hv hlt
  intro n
  induction n with
  | zero =>
    intro v h
    have := Tm.size_pos v
    omega
  | succ n ih =>
    intro v hsz hv hlt
    have hvF := hXF.of_mem_subs hv
    have hvK : Lt v (.K m) := lt_transY hvF htX hKF hlt hXK
    refine Classical.byContradiction fun hn => ?_
    have hyv : Le (.Xi m B) v := le_of_not_ltY hvF hy1 hn
    have hlv : m ≤ lev v := by
      have := lev_le_of_le hyv
      rwa [hlev1] at this
    have hlv' : lev v ≤ m := (lt_K_iffY hvF hm).mp hvK
    cases v with
    | zero => exact hn (zero_lt (by intro e; cases e))
    | one => exact hn (coll_xi0 hy1 _ hvF (inC_one _ _) hvK)
    | K n' => exact hn (coll_xi0 hy1 _ hvF (inC_K _ _ _) hvK)
    | plus a b =>
      refine hn (lt_of_summands_lt hvF hy1 rfl fun u hu => ?_)
      have huF := (summands_WNF _ hvF u hu).1
      have hus : u.size < (Tm.plus a b).size := by
        rw [summands] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simp only [Tm.size]
          omega
        · have := size_le_of_mem_summands b u hu
          simp only [Tm.size]
          omega
      exact ih u (by omega) (subs_trans hv (mem_subs_of_mem_summands hu))
        (lt_of_le_of_ltY huF hvF htX (summand_le hvF hu) hlt)
    | Om e =>
      have heF := hvF.om.1
      have heO : Lt e (.Om e) := hvF.om.2.2
      have hey := ih e (by simp only [Tm.size] at hsz; omega) (subs_trans hv (subs_om (self_mem_subs e)))
        (lt_transY heF hvF htX heO hlt)
      exact hn ((lt_om_OFG (xiOF m B)).mpr hey)
    | Xi n' a =>
      have hl : n' = m := by
        simp only [lev] at hlv hlv'
        omega
      subst hl
      have haF := hvF.xi.2.1
      have hne : a ≠ X := fun e => by rw [e] at hlt; exact Lt.irrefl _ hlt
      rcases (ff_xiY hvF htX hne).mp hlt with ⟨haX, hfa⟩ | ⟨-, f, hf, hnf⟩
      · have haB : Lt a B := hsize _ a hv rfl (by intro e; cases e) (subs_xi (self_mem_subs a))
          (ne_of_size_lt (by simp only [Tm.size]; omega)) haF haX
        have hneB : a ≠ B := fun e => by rw [e] at haB; exact Lt.irrefl _ haB
        refine hn ((ff_xiY hvF hy1 hneB).mpr (Or.inl ⟨haB, fun f hf => ?_⟩))
        have hfs : f ∈ subs a := (fr_spec hf).1
        exact ih f (by have := size_le_of_mem_subs hfs; simp only [Tm.size] at hsz; omega)
          (subs_trans hv (subs_xi hfs)) (hfa f hf)
      · have hfF := hXF.of_mem_subs (fr_spec hf).1
        exact hnf (lt_of_lt_of_leY hfF hy1 hvF (FWOrder.k2x hy1 f (hfrXB f hf)) hyv)
    | Psi s ρ a =>
      have hP := hvF.psi
      have hρF := hP.piF
      have hlρ : lev ρ = m := by
        simp only [lev] at hlv hlv'
        omega
      have hρs : ρ ∈ subs (Tm.Psi s ρ a) := subs_psi_p (self_mem_subs ρ)
      by_cases hρX : Lt ρ (.Xi m X)
      · have hρy := ih ρ (by simp only [Tm.size] at hsz; omega) (subs_trans hv hρs) hρX
        exact hn (lt_transY hvF hρF hy1 (lt_psi_targetY hvF) hρy)
      · rcases (lt_psi_xiY hlρ).mp hlt with h1 | ⟨hXa, hXC⟩
        · exfalso
          have e : ρ = .Xi m X := by
            rcases le_of_ne_gtY hρF htX h1 with e | h
            · exact e
            · exact absurd h hρX
          have h1' := size_le_of_mem_subs (subs_trans hv hρs)
          rw [e] at h1'
          simp only [Tm.size] at h1'
          omega
        · have haF := hP.aF
          have hBX : Lt B X := by
            rw [hXe, hBe]
            exact oadd_lt_oadd hpreF hbF hKF hbK
          have hBa : Lt B a := lt_transY hBF hXF haF hBX hXa
          have hnot : ¬ (cmp ρ (.Xi m B) ≠ .gt ∨ (Lt B a ∧ inC B a (.Psi s ρ a) = false)) :=
            fun h => hn ((lt_psi_xiY hlρ).mpr h)
          have hBC : inC B a (.Psi s ρ a) = true := by
            cases e : inC B a (.Psi s ρ a) with
            | true => rfl
            | false => exact absurd (Or.inr ⟨hBa, e⟩) hnot
          rw [hCBX _ _ hBC] at hXC
          cases hXC

end RTKA.Fund
