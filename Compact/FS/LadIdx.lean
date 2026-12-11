import Compact.FS.LadSeedK

/-! Mahlo 添字の塔の梯子。

* `min_shape_gen`・`min_tgt_gen`：区間 `(y, y']`（`y = Ψ^ξ_π(A)`、Mahlo 添字は一般）の極小な主要項の分類と、別の目標の
  崩壊の目標の性質（`min_shape`・`min_tgt` の一般化）。
* `MChainZ`・`chain_of_min_z`：目標の鎖の端の節点 `Ψ^{ζ₀}_π(c₀)` は `A < c₀`、または `c₀ = A` で `ξ < ζ₀`
  （`ξ < π` のとき。添字が `ξ` 未満の節点の添字は目標未満なので、前線から `C(ξ, y)` に入り、比較の第 4 の場合は起きない）。
* `lbi_idx`：添字の写し。添字の区間の下界 `LBI z z'` から `LBI Ψ^z_π(A) Ψ^{z'}_π(A)`（`z' ∈ C(A, d)`（`d > y`）、
  正則項の性質を仮定）。同じ目標の極小な崩壊は区間に入らず、別の目標の極小な崩壊は鎖の端の `mcanon`
  （`Ψ^{ζ₀⁻}_π(A)`、`ζ₀ ∈ (z, z']`）で押さえる。 -/

namespace RTKA.Fund

open Tm W

/-! ### 極小な元の分類（Mahlo 添字は一般） -/

theorem min_shape_gen {ξ π A w : Tm} (hy : WNF (.Psi ξ π A)) (hw : WNF w) (hwp : isPrincipal w = true)
    (h1 : Lt (.Psi ξ π A) w) (hwπ : Lt w π)
    (hmin : ∀ u, u ∈ subs w → u ≠ w → Lt u w → Lt u (.Psi ξ π A)) :
    (∃ m q, w = .Xi m q) ∨ (∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero) ∨ ∃ ρ a, w = .Psi .zero ρ a := by
  have hnC : ¬ inC w A (.Psi ξ π A) = true := fun hC =>
    Lt.asymmY hy hw h1 (coll_psiY hy w hw hC hwπ)
  cases w with
  | zero => cases hwp
  | one => exact absurd (lt_oneY hy h1) (fun e => by cases e)
  | K m => exact absurd (inC_K _ _ _) hnC
  | plus a b => cases hwp
  | Om e =>
    exfalso
    have heF := hw.om.1
    have heO : Lt e (.Om e) := hw.om.2.2
    have hey : ¬ Lt e (.Psi ξ π A) := fun h => hnC (by rw [inC_om]; exact W.WFY.inC_of_ltY _ heF hy h)
    exact hey (hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO)
  | Xi m q => exact Or.inl ⟨m, q, rfl⟩
  | Psi s ρ a =>
    by_cases hs : s = .zero
    · subst hs
      exact Or.inr (Or.inr ⟨ρ, a, rfl⟩)
    · exact Or.inr (Or.inl ⟨s, ρ, a, rfl, hs⟩)

/-- 極小な別の目標の崩壊の目標は `π` 未満で、極小（`y = Ψ^ξ_π(A)`） -/
theorem min_tgt_gen {ξ π A ρ a : Tm} (hy : WNF (.Psi ξ π A)) (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi ξ π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi ξ π A) (.Psi .zero ρ a)) :
    Lt (.Psi ξ π A) ρ ∧ Lt ρ π ∧ MinOver (.Psi ξ π A) ρ := by
  have hπF := hy.psi.piF
  have hAF := hy.psi.aF
  have hρF := hw.psi.piF
  have haF := hw.psi.aF
  have hyρ : Lt (.Psi ξ π A) ρ := lt_transY hy hw hρF h1 (lt_psi_targetY hw)
  refine ⟨hyρ, ?_, MinOver.tgt hw hmin⟩
  have hl : lev π = lev ρ := by
    have a1 := lev_le_of_lt_gen h1
    have a2 := lev_le_of_lt_gen h2
    simp only [lev] at a1 a2
    omega
  rcases triY hρF hπF with h | h | hπρ
  · exact h
  · exact absurd h hρπ
  · exfalso
    have hne : Tm.Psi ξ π A ≠ .Psi .zero ρ a := fun e => by
      cases e
      exact hρπ rfl
    have hfa : ∀ w, w ∈ fr ρ a → Lt w (.Psi ξ π A) := fun w hw' =>
      hmin w (subs_psi_a (fr_spec hw').1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hw').1))) (FWOrder.k2 hw w hw')
    have hfp : ∀ w, w ∈ fr ρ ρ → Lt w (.Psi ξ π A) := fun w hw' =>
      hmin w (subs_psi_p (fr_spec hw').1) (ne_of_mem_comp (Or.inr (Or.inl (fr_spec hw').1))) (FWOrder.k2t hw w hw')
    rcases (lt_psi_psiY hl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
    · exact h h2
    · exact Lt.asymmY hw hπF h2 (coll_psiY hw π hπF h.2.2.2 hπρ)
    · have haA : Le a A := le_of_ne_gtY haF hAF h.1
      apply h.2
      exact ⟨inC_of_fr_lt haF hρF hy haF hAF hw.psi.Ca (Or.inr hyρ) haA hfa, inC_zero _ _,
        inC_of_fr_lt hρF hρF hy haF hAF hw.psi.Cpi (Or.inr hyρ) haA hfp⟩
    · exact hρπ h.2.1
    · exact absurd ((inC_zero _ _).symm.trans h.2) (by decide)

/-! ### 目標の鎖（Mahlo 添字の版） -/

/-- 目標の鎖：`τ` から目標をたどって `π` の Mahlo 型の節点 `Ψ^{ζ₀}_π(c₀)` に着く。端は `y` より大きく、
    `A < c₀`、または `c₀ = A` で `ξ < ζ₀` -/
inductive MChainZ (π A ξ y ζ₀ c₀ : Tm) : Tm → Prop where
  | top : ζ₀ ≠ .zero → WNF (.Psi ζ₀ π c₀) → Lt y (.Psi ζ₀ π c₀) → (Lt A c₀ ∨ (c₀ = A ∧ Lt ξ ζ₀)) →
      (∀ f, f ∈ fr π c₀ → Lt f y) → MChainZ π A ξ y ζ₀ c₀ (.Psi ζ₀ π c₀)
  | step {ζ κ c : Tm} : ζ ≠ .zero → Lt κ π → MChainZ π A ξ y ζ₀ c₀ κ →
      MChainZ π A ξ y ζ₀ c₀ (.Psi ζ κ c)

theorem MChainZ.toM {π A ξ y ζ₀ c₀ τ : Tm} (h : MChainZ π A ξ y ζ₀ c₀ τ) : MChain π A y τ c₀ := by
  induction h with
  | top hζ _ _ hc hfr =>
    refine MChain.top hζ ?_ hfr
    rcases hc with h | ⟨e, -⟩
    · exact Or.inr h
    · exact Or.inl e.symm
  | step hζ hκ _ ih => exact MChain.step hζ hκ ih

theorem MChainZ.top_info {π A ξ y ζ₀ c₀ τ : Tm} (h : MChainZ π A ξ y ζ₀ c₀ τ) :
    ζ₀ ≠ .zero ∧ WNF (.Psi ζ₀ π c₀) ∧ Lt y (.Psi ζ₀ π c₀) ∧ (Lt A c₀ ∨ (c₀ = A ∧ Lt ξ ζ₀)) ∧
      (∀ f, f ∈ fr π c₀ → Lt f y) := by
  induction h with
  | top h0 h1 h2 h3 h4 => exact ⟨h0, h1, h2, h3, h4⟩
  | step _ _ _ ih => exact ih

/-- 比較の第 4 の場合の除外の条件：添字が `ξ` 未満で目標が `π` 以上の崩壊の添字（前線は `y` 未満）は `C(ξ, y)` に入る -/
def IdxC4 (π ξ y : Tm) : Prop :=
  ∀ ζ κ c, WNF (.Psi ζ κ c) → Le π κ → Lt ζ ξ → (∀ f, f ∈ fr κ ζ → Lt f y) → inC ζ ξ y = true

/-- 添字が目標未満なら比較の第 4 の場合の除外の条件が成り立つ -/
theorem idxC4_of_lt {ξ π A : Tm} (hy : WNF (.Psi ξ π A)) (hξπ : Lt ξ π) : IdxC4 π ξ (.Psi ξ π A) := by
  intro ζ κ c hk hπκ hζξ hfs
  have hπF := hy.psi.piF
  have hξF := hy.psi.xiF
  have hζF := hk.psi.xiF
  have hκF := hk.psi.piF
  have hζκ : Lt ζ κ := lt_of_lt_of_leY hζF hπF hκF (lt_transY hζF hξF hπF hζξ hξπ) hπκ
  exact inC_of_fr_lt hζF hκF hy WNF.zero hξF (WFY.inC_of_ltY _ hζF hκF hζκ)
    (Or.inr (lt_of_lt_of_leY hy hπF hκF (lt_psi_targetY hy) hπκ)) (zero_le ξ) hfs

/-- 極小な目標 `τ ∈ (y, π)`（`y = Ψ^ξ_π(A)`、`π` は `Ω` でない、第 4 の場合の除外の条件）は Mahlo 型で、
    目標の鎖が `π` の節点に着く -/
theorem chain_of_min_z {ξ π A : Tm} (hy : WNF (.Psi ξ π A)) (hπ : ∀ c, π ≠ .Om c)
    (hc4 : IdxC4 π ξ (.Psi ξ π A)) :
    ∀ (n : Nat) (τ : Tm), τ.size ≤ n → WNF τ → IsTgt τ → Lt (.Psi ξ π A) τ → Lt τ π →
      MinOver (.Psi ξ π A) τ → ∃ ζ₀ c₀, MChainZ π A ξ (.Psi ξ π A) ζ₀ c₀ τ := by
  have hπF := hy.psi.piF
  have hAF := hy.psi.aF
  have hyπ : Lt (.Psi ξ π A) π := lt_psi_targetY hy
  have hπC : inC π A (.Psi ξ π A) = true := inC_tgt_of_k2t hy fun v hv => FWOrder.k2t hy v hv
  have hOF : IsOF (.Psi ξ π A) := IsOF.psi hy hπ
  intro n
  induction n with
  | zero =>
    intro τ h
    have := Tm.size_pos τ
    omega
  | succ n ih =>
    intro τ hsz hτ ht h1 h2 hmin
    rcases ht with ⟨e, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, c, rfl, hζ⟩
    · -- `Ω_e`：`e < y` なので `Ω_e < y`
      exfalso
      have heO : Lt e (.Om e) := hτ.om.2.2
      have hey : Lt e (.Psi ξ π A) :=
        hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
      exact Lt.asymmY hy hτ h1 ((lt_om_OFG hOF).mpr hey)
    · -- `Ξ_m(q)`：`q` は `C(A, y)` に入る
      exfalso
      have hqF := hτ.xi.2.1
      have hm := hτ.xi.1
      have hKF : WNF (.K m) := WNF.K' hm
      have hl : lev π = m := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := lev_le_of_lt_gen h2
        simp only [lev] at a1 a2
        omega
      rcases (lt_psi_xiY hl).mp h1 with h | ⟨hqA, hnC⟩
      · exact not_lt_of_leY hπF hτ (le_of_ne_gtY hπF hτ h) h2
      · have hτK : Lt (.Xi m q) (.K m) := (lt_K_iffY hτ hm).mpr (Nat.le_refl _)
        have hC : inC q A (.Psi ξ π A) = true :=
          inC_of_fr_lt hqF hKF hy hqF hAF hτ.xi.2.2.2.2 (Or.inr (lt_transY hy hτ hKF h1 hτK)) (Or.inr hqA)
            fun w hw => hmin w (subs_xi (fr_spec hw).1) (ne_of_size_lt (by
              have := size_le_of_mem_subs (fr_spec hw).1
              simp only [Tm.size]
              omega)) (FWOrder.k2x hτ w hw)
        rw [hC] at hnC
        cases hnC
    · -- `Ψ^ζ_κ(c)`
      have hP := hτ.psi
      have hκF := hP.piF
      have hcF := hP.aF
      have hζF := hP.xiF
      have hl : lev π = lev κ := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := lev_le_of_lt_gen h2
        simp only [lev] at a1 a2
        omega
      have hfa : ∀ w, w ∈ fr κ c → Lt w (.Psi ξ π A) := fun w hw =>
        hmin w (subs_psi_a (fr_spec hw).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hw).1))) (FWOrder.k2 hτ w hw)
      have hfs : ∀ w, w ∈ fr κ ζ → Lt w (.Psi ξ π A) := fun w hw =>
        hmin w (subs_psi_s (fr_spec hw).1) (ne_of_mem_comp (Or.inl (fr_spec hw).1)) (FWOrder.k2s hτ w hw)
      have hfp : ∀ w, w ∈ fr κ κ → Lt w (.Psi ξ π A) := fun w hw =>
        hmin w (subs_psi_p (fr_spec hw).1) (ne_of_mem_comp (Or.inr (Or.inl (fr_spec hw).1))) (FWOrder.k2t hτ w hw)
      have hne : Tm.Psi ξ π A ≠ .Psi ζ κ c := fun e => by
        rw [e] at h1
        exact Lt.irrefl _ h1
      rcases triY hκF hπF with hκπ | hκπ | hκπ
      · -- `κ < π`：`κ` も極小
        obtain ⟨ζ₀, c₀, h⟩ := ih κ (by simp only [Tm.size] at hsz; omega) hκF hP.tgt
          (lt_transY hy hτ hκF h1 (lt_psi_targetY hτ)) hκπ (MinOver.tgt hτ hmin)
        exact ⟨ζ₀, c₀, MChainZ.step hζ hκπ h⟩
      · -- `κ = π`
        subst hκπ
        rcases (lt_psi_psiY hl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
        · exact absurd h2 h
        · exact ⟨ζ, c, MChainZ.top hζ hτ h1 (Or.inl h.1) hfa⟩
        · exfalso
          have hcA : Le c A := le_of_ne_gtY hcF hAF h.1
          apply h.2
          exact ⟨inC_of_fr_lt hcF hκF hy hcF hAF hP.Ca (Or.inr hyπ) hcA hfa,
            inC_of_fr_lt hζF hκF hy hcF hAF hP.Cxi (Or.inr hyπ) hcA hfs, hπC⟩
        · exact ⟨ζ, c, MChainZ.top hζ hτ h1 (Or.inr ⟨(FWOrder.eq hAF hcF h.1).symm, h.2.2.1⟩) hfa⟩
        · exfalso
          rw [hc4 ζ _ c hτ (Or.inl rfl) h.1 hfs] at h
          exact absurd h.2 (by decide)
      · -- `π < κ` は起きない
        exfalso
        have hyκ : Lt (.Psi ξ π A) κ := lt_transY hy hτ hκF h1 (lt_psi_targetY hτ)
        rcases (lt_psi_psiY hl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
        · exact h h2
        · exact Lt.asymmY hτ hπF h2 (coll_psiY hτ π hπF h.2.2.2 hκπ)
        · have hcA : Le c A := le_of_ne_gtY hcF hAF h.1
          apply h.2
          exact ⟨inC_of_fr_lt hcF hκF hy hcF hAF hP.Ca (Or.inr hyκ) hcA hfa,
            inC_of_fr_lt hζF hκF hy hcF hAF hP.Cxi (Or.inr hyκ) hcA hfs,
            inC_of_fr_lt hκF hκF hy hcF hAF hP.Cpi (Or.inr hyκ) hcA hfp⟩
        · rw [h.2.1] at hκπ
          exact Lt.irrefl _ hκπ
        · rw [hc4 ζ κ c hτ (Or.inr hκπ) h.1 hfs] at h
          exact absurd h.2 (by decide)

/-- 鎖の不等式（`mcanon` 版、端の節点は `Ψ^{ζ₀}_π(c₀)`） -/
theorem chain_canon_z {π A ξ y ζ₀ c₀ τ : Tm} (h : MChainZ π A ξ y ζ₀ c₀ τ) :
    ∀ a, WNF (.Psi .zero τ a) →
      WNF (.Psi ζ₀ π c₀) ∧ WNF (mcanon (.Psi ζ₀ π c₀) π c₀ ζ₀) ∧
        Le (mcanon (.Psi ζ₀ π c₀) π c₀ ζ₀) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | top _ hk _ _ _ =>
    exact fun a hw => ⟨hk, (mcanon_le_fund0 hw).1, (mcanon_le_fund0 hw).2⟩
  | step _ _ _ ih =>
    intro a hw
    obtain ⟨h0, hle⟩ := fund0_ge_floor hw
    obtain ⟨hk, hcanF, hle'⟩ := ih _ h0
    refine ⟨hk, hcanF, ?_⟩
    have hf0 := fund_wnf h0 WNF.zero
    have hf := fund_wnf hw WNF.zero
    exact le_transY hcanF hf0 hf hle' (le_transY hf0 h0 hf (fund_zero_le h0) hle)

/-- 押し込み（端の引数より大きい引数の崩壊の閉包に `z` が入り、`z` が端の節点未満なら、`z` は鎖の全ての目標の下） -/
theorem chainZ_push {π A ξ y ζ₀ c₀ z : Tm} (hyF : WNF y) (hzF : WNF z)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt c₀ g → Lt y (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : Lt z (.Psi ζ₀ π c₀)) {τ : Tm} (h : MChainZ π A ξ y ζ₀ c₀ τ) :
    WNF τ → Lt y τ → Lt τ π → Lt z τ := by
  induction h with
  | top => exact fun _ _ _ => htop
  | @step ζ κ c _ hκπ hch ih =>
    intro hτ hyτ hτπ
    have hκF : WNF κ := hτ.psi.piF
    have hyκ : Lt y κ := lt_transY hyF hτ hκF hyτ (lt_psi_targetY hτ)
    have hzκ : Lt z κ := ih hκF hyκ hκπ
    obtain ⟨-, hc0c⟩ := chain_arg hch.toM _ _ hτ
    exact coll_psiY hτ z hzF (hz ζ κ c hτ hc0c hyτ hτπ) hzκ

/-- 押し込み（端の引数が `X` より大きいとき） -/
theorem chain_push_lt {π A y X z : Tm} (hyF : WNF y) (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt y (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true) {τ c₀ : Tm} (h : MChain π A y τ c₀) :
    WNF τ → Lt y τ → Lt τ π → Lt X c₀ → Lt z τ := by
  induction h with
  | @top ζ c _ _ _ =>
    intro hτ hyτ hτπ hXc
    exact coll_psiY hτ z hzF (hz ζ π c hτ hXc hyτ hτπ) hzπ
  | @step ζ κ c c₀ _ hκπ hch ih =>
    intro hτ hyτ hτπ hXc
    have hκF : WNF κ := hτ.psi.piF
    have hyκ : Lt y κ := lt_transY hyF hτ hκF hyτ (lt_psi_targetY hτ)
    have hzκ : Lt z κ := ih hκF hyκ hκπ hXc
    obtain ⟨hc0F, hc0c⟩ := chain_arg hch _ _ hτ
    have hXg : Lt X c := lt_transY hXF hc0F hτ.psi.aF hXc hc0c
    exact coll_psiY hτ z hzF (hz ζ κ c hτ hXg hyτ hτπ) hzκ

/-! ### 添字の比較と `mcanon` -/

/-- 目標未満の添字は崩壊未満 -/
theorem idx_lt_psi {π A w : Tm} (hq : WNF (.Psi w π A)) (hwπ : Lt w π) : Lt w (.Psi w π A) :=
  coll_psiY hq w hq.psi.xiF (inC_of_fr_lt hq.psi.xiF hq.psi.piF hq hq.psi.aF hq.psi.aF hq.psi.Cxi
    (Or.inr (lt_psi_targetY hq)) (Or.inl rfl) (FWOrder.k2s hq)) hwπ

/-- 同じ目標・引数の崩壊は、目標未満の添字について単調 -/
theorem le_psi_idx {π A z w : Tm} (hy : WNF (.Psi z π A)) (hq : WNF (.Psi w π A)) (hzw : Le z w)
    (hwπ : Lt w π) : Le (.Psi z π A) (.Psi w π A) := by
  rcases hzw with e | hlt
  · rw [e]
    exact Or.inl rfl
  · have hwF := hq.psi.xiF
    have hzF := hy.psi.xiF
    have hzq : Lt z (.Psi w π A) := lt_transY hzF hwF hq hlt (idx_lt_psi hq hwπ)
    have hne : Tm.Psi z π A ≠ .Psi w π A := fun e => by
      cases e
      exact Lt.irrefl _ hlt
    exact Or.inr ((lt_psi_psiY rfl hne).mpr (Or.inr ⟨lt_psi_targetY hq, lt_psi_targetY hy,
      Or.inr (Or.inr (Or.inl ⟨cmp_self _, rfl, hlt, WFY.inC_of_ltY _ hzF hq hzq⟩))⟩))

/-- 極限の Mahlo 添字の `mcanon` は、添字の 0 番目の崩壊 -/
theorem mcanon_lim {ρ π A ζ : Tm} (hζF : WNF ζ) (hζ0 : ζ ≠ .zero) (h1 : ζ ≠ .one) (hs : ¬ isSucc ζ = true) :
    mcanon ρ π A ζ = .Psi (fund ζ .zero) π A := by
  have hsum := summands_pre_last hζ0
  have hlast : lastS (info ζ).sums = (info (lastT (info ζ).sums)).seq := lastS_coh (coh_sums ζ)
  obtain ⟨pre, hpr⟩ : ∃ pre, preT (info ζ).sums = pre := ⟨_, rfl⟩
  rw [hpr] at hsum
  generalize hR : lastT (info ζ).sums = R at hsum hlast
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hζF
  have hRm : R ∈ summands ζ := by
    rw [hsum]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hRp : isPrincipal R = true := (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).2
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands ζ).getLast? == some one
    rw [hsum, e]
    simp
  have hpreN : NFL pre := nfl_append_left hN
  have hR0 : R ≠ .zero := by
    intro e
    rw [e] at hRp
    cases hRp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRF hRp hR1
  have hf0F : WNF (fund R .zero) := fund_wnf hRF WNF.zero
  -- `ζ` の 0 番目
  have hζe : ζ = oadd (ofSummands pre) R := eq_oadd_last hζF hsum
  have hfζ : fund ζ .zero = oadd (ofSummands pre) (fund R .zero) := by
    rw [hζe]
    refine fund_oadd_pre hpreN hRF hR0 fun s hs u hu => ?_
    rw [summands_principal hRp, List.mem_singleton] at hu
    subst hu
    exact le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)
  unfold mcanon s0Of
  rw [ite_eq_right h1, ite_eq_right hs, hpr, hR, hlast, mkApp_idx_zero, Option.getD_some, hfζ]
  -- `app` の 0 番目
  unfold SeqD.first
  have hcomb : ∀ x, WNF x → combine (.idx π A) pre .zero .zero x = oadd (ofSummands pre) x := fun x hx => by
    show oadd (ofSummands pre) (nsum .zero (nsum .zero x)) = _
    rw [zero_nsum x hx, zero_nsum x hx]
  cases hdR : (info R).seq.dom with
  | zero => exact absurd hdR hd0
  | one => exact absurd hdR hd1
  | omega =>
    have e1 : (SeqD.app ρ (.idx π A) pre R (info R).seq .zero .zero).dom = .omega := by
      simp only [SeqD.dom, hdR]
    have e2 : fund R .zero = (info R).seq.nat 0 := by
      simp only [fund, hdR]
      rfl
    rw [e1]
    simp only [SeqD.nat, hdR]
    rw [← e2, hcomb _ hf0F]
    rfl
  | big σ =>
    have e2 : fund R .zero = (info R).seq.big .zero := by
      simp only [fund, hdR]
      split <;> rfl
    by_cases hσ : ltB σ ρ = true
    · have e1 : (SeqD.app ρ (.idx π A) pre R (info R).seq .zero .zero).dom = .big σ := by
        simp only [SeqD.dom, hdR, hσ, ↓reduceIte]
      rw [e1]
      simp only [SeqD.big]
      rw [← e2, hcomb _ hf0F]
      rfl
    · have hσ' : ltB σ ρ = false := by simpa using hσ
      have e1 : (SeqD.app ρ (.idx π A) pre R (info R).seq .zero .zero).dom = .omega := by
        simp only [SeqD.dom, hdR, hσ', Bool.false_eq_true, ↓reduceIte]
      rw [e1]
      have hg0 : gam ρ σ (.idx π A) pre R (info R).seq .zero .zero 0 = .zero := by
        cases σ <;> simp [gam, canonK, outsideMode, seedOut]
      have ha : argOf ρ σ (.idx π A) pre R (info R).seq .zero .zero .zero =
          combine (.idx π A) pre .zero .zero ((info R).seq.big .zero) := by
        cases σ <;> simp [argOf, canonK, outsideMode, seedOut]
      have hsc : startCut ρ σ (.idx π A) pre R (info R).seq .zero .zero = false := startCut_noseed rfl
      simp only [SeqD.nat, hdR, hσ', Bool.false_eq_true, ↓reduceIte, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
      rw [hg0, ha, ← e2, hcomb _ hf0F]
      rfl


/-! ### 添字の写し -/

/-- 同じ目標の極小な崩壊は区間 `(Ψ^z_π(A), Ψ^{z'}_π(A)]` に入らない（引数が `A` 未満なら `C(A, y)` に入り、
    `A` を越えるなら `z' ∈ C(a, w)` で上端を越える） -/
theorem idx_same_absurd {π A z z' a : Tm} (hyF : WNF (.Psi z π A)) (hy'F : WNF (.Psi z' π A))
    (hw : WNF (.Psi .zero π a)) (hz'0 : z' ≠ .zero)
    (hz'C : ∀ d, WNF d → Lt (.Psi z π A) d → inC z' A d = true)
    (h1 : Lt (.Psi z π A) (.Psi .zero π a)) (h2 : Le (.Psi .zero π a) (.Psi z' π A))
    (hmin : MinOver (.Psi z π A) (.Psi .zero π a)) : False := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have haF := hw.psi.aF
  have hz'F := hy'F.psi.xiF
  have hyπ := lt_psi_targetY hyF
  have hwπ := lt_psi_targetY hw
  have hy'π := lt_psi_targetY hy'F
  have hπC : inC π A (.Psi z π A) = true := inC_tgt_of_k2t hyF fun v hv => FWOrder.k2t hyF v hv
  have hfa : ∀ f, f ∈ fr π a → Lt f (.Psi z π A) := fun f hf =>
    hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
  have hne1 : Tm.Psi z π A ≠ .Psi .zero π a := fun e => by
    rw [e] at h1
    exact Lt.irrefl _ h1
  rcases triY haF hAF with haA | hae | hAa
  · -- `a < A`：`a ∈ C(A, y)` なので `y < w` にならない
    rcases (lt_psi_psiY rfl hne1).mp h1 with h | ⟨-, -, h | h | h | h⟩
    · exact h hwπ
    · exact Lt.asymmY haF hAF haA h.1
    · apply h.2
      exact ⟨inC_of_fr_lt haF hπF hyF haF hAF hw.psi.Ca (Or.inr hyπ) (Or.inr haA) hfa, inC_zero _ _, hπC⟩
    · exact not_lt_zero _ h.2.2.1
    · exact absurd ((inC_zero _ _).symm.trans h.2) (by decide)
  · -- `a = A`
    rw [hae] at hw h1
    by_cases hz0 : z = .zero
    · rw [hz0] at h1
      exact Lt.irrefl _ h1
    · exact Lt.asymmY hyF hw h1 (psi0_lt_idx hw hyF hz0)
  · -- `A < a`：`y < w` の条件と `w ≤ y'` が矛盾
    rcases (lt_psi_psiY rfl hne1).mp h1 with h | ⟨-, -, h | h | h | h⟩
    · exact h hwπ
    · obtain ⟨-, hA, -, hπw⟩ := h
      have hne2 : Tm.Psi .zero π a ≠ .Psi z' π A := fun e => hz'0 (Tm.Psi.inj e).1.symm
      have h2' : Lt (.Psi .zero π a) (.Psi z' π A) := h2.resolve_left hne2
      have hz'w : inC z' a (.Psi .zero π a) = true :=
        inC_mono z' A _ a _ (hz'C _ hw h1) (fun v _ hv => hv)
          (fun v hv hvA => lt_transY (hz'F.of_mem_subs hv) hAF haF hvA hAa)
      rcases (lt_psi_psiY rfl hne2).mp h2' with h | ⟨-, -, h | h | h | h⟩
      · exact h hy'π
      · exact Lt.asymmY haF hAF h.1 hAa
      · exact h.2 ⟨hA, hz'w, hπw⟩
      · have e := FWOrder.eq haF hAF h.1
        rw [e] at hAa
        exact Lt.irrefl _ hAa
      · exact not_lt_zero _ h.1
    · exact not_lt_of_leY haF hAF (le_of_ne_gtY haF hAF h.1) hAa
    · have e := FWOrder.eq hAF haF h.1
      rw [e] at hAa
      exact Lt.irrefl _ hAa
    · exact absurd ((inC_zero _ _).symm.trans h.2) (by decide)

/-- `y' = Ψ^{z'}_π(A)` は、引数が `A` を越え `y` より大きい崩壊の閉包に入る -/
theorem idx_top_inC {π A z z' : Tm} (hyF : WNF (.Psi z π A)) (hy'F : WNF (.Psi z' π A))
    (hz'C : ∀ d, WNF d → Lt (.Psi z π A) d → inC z' A d = true) :
    ∀ s κ g, WNF (.Psi s κ g) → Lt A g → Lt (.Psi z π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC (.Psi z' π A) g (.Psi s κ g) = true := by
  intro s κ g hdF hAg hyd hdπ
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hz'F := hy'F.psi.xiF
  have hgF := hdF.psi.aF
  have hπC' : inC π g (.Psi s κ g) = true :=
    inC_of_fr_lt hπF hπF hdF hAF hgF hyF.psi.Cpi (Or.inr hdπ) (Or.inr hAg)
      fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2t hyF f hf) hyd
  have hAC : inC A g (.Psi s κ g) = true :=
    inC_of_fr_lt hAF hπF hdF hAF hgF hyF.psi.Ca (Or.inr hdπ) (Or.inr hAg)
      fun f hf => lt_transY (hAF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2 hyF f hf) hyd
  have hz'C' : inC z' g (.Psi s κ g) = true :=
    inC_mono z' A _ g _ (hz'C _ hdF hyd) (fun v _ hv => hv)
      (fun v hv hvA => lt_transY (hz'F.of_mem_subs hv) hAF hgF hvA hAg)
  exact inC_psi_iff.mpr (Or.inr ⟨hπC', hz'C', hAC, hAg⟩)

/-- 区間の極小な別の目標の崩壊：鎖の端は `Ψ^{ζ₀}_π(A)`（`ζ₀ ∈ (z, z']`）で、端の下界 `hTop` から `y ≤ w[0]` -/
theorem idx_other_core {π A z z' ρ a : Tm} (hyF : WNF (.Psi z π A)) (hy'F : WNF (.Psi z' π A))
    (hπ : ∀ c, π ≠ .Om c) (hc4 : IdxC4 π z (.Psi z π A))
    (hz'C : ∀ d, WNF d → Lt (.Psi z π A) d → inC z' A d = true)
    (hTop : ∀ ζ₀, WNF (.Psi ζ₀ π A) → ζ₀ ≠ .zero → Lt z ζ₀ → Le ζ₀ z' →
      Le (.Psi z π A) (mcanon (.Psi ζ₀ π A) π A ζ₀))
    (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi z π A) (.Psi .zero ρ a)) (h2 : Le (.Psi .zero ρ a) (.Psi z' π A))
    (hmin : MinOver (.Psi z π A) (.Psi .zero ρ a)) :
    Le (.Psi z π A) (fund (.Psi .zero ρ a) .zero) := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hz'F := hy'F.psi.xiF
  have hy'π : Lt (.Psi z' π A) π := lt_psi_targetY hy'F
  have hρF := hw.psi.piF
  have hwπ : Lt (.Psi .zero ρ a) π := lt_of_le_of_ltY hw hy'F hπF h2 hy'π
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt_gen hyF hw hρπ h1 hwπ hmin
  obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hyF hπ hc4 _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨hk, hcanF, hle⟩ := chain_canon_z hch a hw
  obtain ⟨hζ₀0, -, hyk, hc, -⟩ := hch.top_info
  have hf := fund_wnf hw WNF.zero
  have hc0F : WNF c₀ := hk.psi.aF
  have hζ₀F : WNF ζ₀ := hk.psi.xiF
  have hyC := idx_top_inC hyF hy'F hz'C
  obtain ⟨-, hc0a⟩ := chain_arg hch.toM _ _ hw
  rcases hc with hAc | ⟨hcA, hzζ⟩
  · -- `A < c₀`：押し込みで `y' < w` となり矛盾
    exfalso
    have hy'ρ : Lt (.Psi z' π A) ρ :=
      chain_push_lt hyF hAF hy'F hy'π hyC hch.toM hρF hyρ hρπ' hAc
    have hAa : Lt A a := lt_transY hAF hc0F hw.psi.aF hAc hc0a
    exact not_lt_of_leY hw hy'F h2 (coll_psiY hw _ hy'F (hyC _ _ _ hw hAa h1 hwπ) hy'ρ)
  · -- `c₀ = A`、`z < ζ₀`
    rw [hcA] at hk hcanF hle hyk hc0a
    have hAa := hc0a
    -- `ζ₀ ≤ z'`
    have hζz' : Le ζ₀ z' := by
      refine le_of_not_ltY hz'F hζ₀F fun hz'ζ => ?_
      have hne : Tm.Psi z' π A ≠ .Psi ζ₀ π A := fun e => by
        cases e
        exact Lt.irrefl _ hz'ζ
      have htop : Lt (.Psi z' π A) (.Psi ζ₀ π A) :=
        (lt_psi_psiY rfl hne).mpr (Or.inr ⟨lt_psi_targetY hk, hy'π,
          Or.inr (Or.inr (Or.inl ⟨cmp_self _, rfl, hz'ζ, hz'C _ hk hyk⟩))⟩)
      rw [hcA] at hch
      have hy'ρ : Lt (.Psi z' π A) ρ :=
        chainZ_push hyF hy'F (fun s κ g hdF hAg hyd hdπ => hyC s κ g hdF hAg hyd hdπ) htop hch hρF hyρ hρπ'
      exact not_lt_of_leY hw hy'F h2 (coll_psiY hw _ hy'F (hyC _ _ _ hw hAa h1 hwπ) hy'ρ)
    exact le_transY hyF hcanF hf (hTop ζ₀ hk hζ₀0 hzζ hζz') hle

/-- 添字の写しの核：正則項の性質、`z' ∈ C(A, d)`（`d > y`）、第 4 の場合の除外、鎖の端の下界から
    `LBI Ψ^z_π(A) Ψ^{z'}_π(A)` -/
theorem lbi_idx_core {π A z z' : Tm} (hyF : WNF (.Psi z π A)) (hy'F : WNF (.Psi z' π A))
    (hπ : ∀ c, π ≠ .Om c) (hz'0 : z' ≠ .zero)
    (hR : RegLB (.Psi z π A) (.Psi z' π A))
    (hz'C : ∀ d, WNF d → Lt (.Psi z π A) d → inC z' A d = true)
    (hc4 : IdxC4 π z (.Psi z π A))
    (hTop : ∀ ζ₀, WNF (.Psi ζ₀ π A) → ζ₀ ≠ .zero → Lt z ζ₀ → Le ζ₀ z' →
      Le (.Psi z π A) (mcanon (.Psi ζ₀ π A) π A ζ₀)) :
    LBI (.Psi z π A) (.Psi z' π A) := by
  have hπF := hyF.psi.piF
  have hy'π : Lt (.Psi z' π A) π := lt_psi_targetY hy'F
  refine lbi_of_min hyF rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy'F hπF h2 hy'π
  rcases min_shape_gen hyF hw hwp h1 hwπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨m, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨m, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2)
  · by_cases hρ : ρ = π
    · rw [hρ] at hw h1 h2 hmin
      exact (idx_same_absurd hyF hy'F hw hz'0 hz'C h1 h2 hmin).elim
    · exact idx_other_core hyF hy'F hπ hc4 hz'C hTop hw hρ h1 h2 hmin

/-- 鎖の端の下界：添字の区間の下界 `LBI z z'`（`z' < π`）から、`ζ₀ ∈ (z, z']` の `mcanon` は `y` 以上 -/
theorem idx_top_of_lbi {π A z z' : Tm} (hyF : WNF (.Psi z π A)) (hz'F : WNF z') (hz'π : Lt z' π) (hL : LBI z z') :
    ∀ ζ₀, WNF (.Psi ζ₀ π A) → ζ₀ ≠ .zero → Lt z ζ₀ → Le ζ₀ z' →
      Le (.Psi z π A) (mcanon (.Psi ζ₀ π A) π A ζ₀) := by
  intro ζ₀ hk hζ₀0 hzζ hζz'
  have hπF := hyF.psi.piF
  have hzF := hyF.psi.xiF
  have hζ₀F : WNF ζ₀ := hk.psi.xiF
  have hζπ : Lt ζ₀ π := lt_of_le_of_ltY hζ₀F hz'F hπF hζz' hz'π
  have hcanF := (mcanon_le_fund0 (wnf_base_psi hk hζ₀0)).1
  by_cases h1' : ζ₀ = .one
  · rw [h1'] at hzζ
    have hz0 : z = .zero := lt_oneY hzF hzζ
    unfold mcanon
    rw [ite_eq_left h1', hz0]
    exact Or.inl rfl
  · by_cases hs : isSucc ζ₀ = true
    · have e : mcanon (.Psi ζ₀ π A) π A ζ₀ = .Psi (pred ζ₀) π A := by
        unfold mcanon
        rw [ite_eq_right h1', ite_eq_left hs]
      rw [e] at hcanF ⊢
      have hpF := wnf_pred hζ₀F
      have hzp : Le z (pred ζ₀) := le_of_lt_succT hzF hpF (by rw [succT_pred hζ₀F hs]; exact hzζ)
      exact le_psi_idx hyF hcanF hzp (lt_transY hpF hζ₀F hπF (pred_lt hζ₀F hs) hζπ)
    · rw [mcanon_lim hζ₀F hζ₀0 h1' hs] at hcanF ⊢
      have hzf : Le z (fund ζ₀ .zero) := hL ζ₀ hζ₀F hzζ hζz'
      have hf0F := fund_wnf hζ₀F WNF.zero
      exact le_psi_idx hyF hcanF hzf (lt_of_le_of_ltY hf0F hζ₀F hπF (fund_zero_le hζ₀F) hζπ)

/-- 添字の写し：添字の区間の下界 `LBI z z'` から、崩壊の区間の下界 `LBI Ψ^z_π(A) Ψ^{z'}_π(A)`
    （`z < z' < π`、`z' ∈ C(A, d)`（`d > y`）、`π` は `Ω` でない、正則項の性質を仮定） -/
theorem lbi_idx {π A z z' : Tm} (hyF : WNF (.Psi z π A)) (hy'F : WNF (.Psi z' π A))
    (hπ : ∀ c, π ≠ .Om c) (hzz' : Lt z z') (hz'π : Lt z' π)
    (hR : RegLB (.Psi z π A) (.Psi z' π A))
    (hz'C : ∀ d, WNF d → Lt (.Psi z π A) d → inC z' A d = true)
    (hL : LBI z z') :
    LBI (.Psi z π A) (.Psi z' π A) := by
  have hz'F := hy'F.psi.xiF
  have hzπ : Lt z π := lt_transY hyF.psi.xiF hz'F hyF.psi.piF hzz' hz'π
  have hz'0 : z' ≠ .zero := fun e => by
    rw [e] at hzz'
    exact not_lt_zero _ hzz'
  exact lbi_idx_core hyF hy'F hπ hz'0 hR hz'C (idxC4_of_lt hyF hzπ) (idx_top_of_lbi hyF hz'F hz'π hL)

/-! ### 目標 `Ξ_1(K_1)` の Mahlo 添字の塔（添字の上限 `K_1`） -/

/-- Mahlo 添字の上限が `K_1` の後者の崩壊の列 -/
def sK1 (π Y : Tm) : SeqD := .app π (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero

/-- その添字の塔 -/
abbrev gK1 (π Y : Tm) : Nat → Tm := gam π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero

theorem gK1_argOf {π Y γ : Tm} (hγ : WNF γ) :
    argOf π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero γ = γ := by
  show oadd (ofSummands []) (nsum .zero (nsum .zero (oadd (base (.K 1)) γ))) = γ
  have hb : base (.K 1) = .zero := rfl
  rw [hb, zero_oadd hγ, zero_nsum γ hγ, zero_nsum γ hγ]
  exact zero_oadd hγ

theorem gK1_succ {π Y : Tm} (k : Nat) (hγ : WNF (gK1 π Y k)) :
    gK1 π Y (k + 1) =
      if (ltB (col (.K 1) (gK1 π Y k) k) (.Psi (gK1 π Y k) π Y) && ltB (.Psi (gK1 π Y k) π Y) (.K 1)) = true
      then .Psi (gK1 π Y k) π Y else col (.K 1) (gK1 π Y k) k := by
  have e : gK1 π Y (k + 1) =
      (let A := argOf π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero (gK1 π Y k)
       if (ltB (col (.K 1) A k) (Gen.ap (.idx π Y) A) && ltB (Gen.ap (.idx π Y) A) (.K 1)) = true
       then Gen.ap (.idx π Y) A else col (.K 1) A k) := rfl
  rw [e]
  simp only [gK1_argOf hγ, Gen.ap]

theorem sK1_dom {π Y : Tm} (hlt : ltB (.K 1) π = false) : (sK1 π Y).dom = .omega := by
  have hd : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  simp only [sK1, SeqD.dom, hd, hlt, Bool.false_eq_true, ↓reduceIte]

theorem sK1_nat {π Y : Tm} (hlt : ltB (.K 1) π = false) (n : Nat) (hγ : WNF (gK1 π Y n)) :
    (sK1 π Y).nat n = .Psi (gK1 π Y n) π Y := by
  have hd : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  have hsc : startCut π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero .zero = false := startCut_noseed rfl
  simp only [sK1, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
  rw [gK1_argOf hγ]

/-- `Ξ_1(b) < Ψ^γ_{Ξ_1(K_1)}(Y)`（`b < K_1`、`b ∈ C(K_1, Ξ_1(K_1))`、`b ∈ C(Y, Ψ)`） -/
theorem xi1_lt_psi {b γ Y : Tm} (hq : WNF (.Psi γ (.Xi 1 (.K 1)) Y)) (hxF : WNF (.Xi 1 b))
    (hbK : Lt b (.K 1)) (hbπC : inC b (.K 1) (.Xi 1 (.K 1)) = true)
    (hbC : inC b Y (.Psi γ (.Xi 1 (.K 1)) Y) = true) :
    Lt (.Xi 1 b) (.Psi γ (.Xi 1 (.K 1)) Y) := by
  have hπF : WNF (.Xi 1 (.K 1)) := hq.psi.piF
  have hne : b ≠ .K 1 := fun e => by
    rw [e] at hbK
    exact Lt.irrefl _ hbK
  have hxπ : Lt (.Xi 1 b) (.Xi 1 (.K 1)) := (lt_xi_xi0 hne).mpr (Or.inl ⟨hbK, hbπC⟩)
  rcases triY hxF hq with h | h | h
  · exact h
  · cases h
  · exfalso
    rcases (lt_psi_xiY (show lev (Tm.Xi 1 (.K 1)) = 1 from rfl)).mp h with h' | ⟨-, hn⟩
    · exact not_lt_of_leY hπF hxF (le_of_ne_gtY hπF hxF h') hxπ
    · rw [hbC] at hn
      cases hn

theorem xi1K_facts : WNF (.Xi 1 (.K 1)) ∧ Lt (.Xi 1 (.K 1)) (.K 1) ∧ ltB (.K 1) (.Xi 1 (.K 1)) = false := by
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hπF : WNF (.Xi 1 (.K 1)) :=
    wnf_xi_mk (Nat.le_refl 1) hK (by intro e; cases e)
      (ne_gt_of_le (Or.inr (WFY.K_lt_succK (Nat.le_refl 1)))) (inC_K _ _ _)
  have hπK : Lt (.Xi 1 (.K 1)) (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
  exact ⟨hπF, hπK, Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF hK hπK (ltB_iff.mp h)⟩

/-- 目標 `Ξ_1(K_1)` の Mahlo 添字の塔の閉じた形：`γ_0 = 0`、`γ_{n+1} = t[n]` -/
theorem sK1_form {Y : Tm} (hW : ∀ n, WNF ((sK1 (.Xi 1 (.K 1)) Y).nat n)) :
    ∀ n, WNF (gK1 (.Xi 1 (.K 1)) Y n) ∧ gK1 (.Xi 1 (.K 1)) Y (n + 1) = (sK1 (.Xi 1 (.K 1)) Y).nat n := by
  obtain ⟨hπF, hπK, hlt⟩ := xi1K_facts
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gK1 (.Xi 1 (.K 1)) Y 0) := WNF.zero
    refine ⟨h0F, ?_⟩
    have h0 := hW 0
    rw [sK1_nat hlt 0 h0F] at h0 ⊢
    rw [gK1_succ 0 h0F]
    have hc : col (.K 1) (gK1 (.Xi 1 (.K 1)) Y 0) 0 = .Xi 1 .one := rfl
    have h1K : Lt .one (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
    have hq : Lt (.Xi 1 .one) (.Psi (gK1 (.Xi 1 (.K 1)) Y 0) (.Xi 1 (.K 1)) Y) :=
      xi1_lt_psi h0 (wnf_xi_one (Nat.le_refl 1)) h1K (inC_one _ _) (inC_one _ _)
    have hqK : Lt (.Psi (gK1 (.Xi 1 (.K 1)) Y 0) (.Xi 1 (.K 1)) Y) (.K 1) :=
      lt_transY h0 hπF hK (lt_psi_targetY h0) hπK
    rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq, ltB_iff.mpr hqK⟩)]
  | succ n ih =>
    obtain ⟨hnF, he⟩ := ih
    have hγF : WNF (gK1 (.Xi 1 (.K 1)) Y (n + 1)) := he ▸ hW n
    refine ⟨hγF, ?_⟩
    have h1 := hW (n + 1)
    rw [sK1_nat hlt (n + 1) hγF] at h1 ⊢
    rw [gK1_succ (n + 1) hγF]
    have hγe : gK1 (.Xi 1 (.K 1)) Y (n + 1) = .Psi (gK1 (.Xi 1 (.K 1)) Y n) (.Xi 1 (.K 1)) Y := by
      rw [he, sK1_nat hlt n hnF]
    have hγ0 : gK1 (.Xi 1 (.K 1)) Y (n + 1) ≠ .zero := by
      rw [hγe]
      intro e
      cases e
    have hγπ : Lt (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (.Xi 1 (.K 1)) := by
      rw [hγe]
      exact lt_psi_targetY (hγe ▸ hγF)
    have hγK : Lt (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (.K 1) := lt_transY hγF hπF hK hγπ hπK
    have hγS : Lt (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (succK 1) := by
      have hl := (lt_K_iffY hγF (Nat.le_refl 1)).mp hγK
      exact lt_of_lev_lt' (by simp only [succK, lev]; omega)
    have hc : col (.K 1) (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (n + 1) = .Xi 1 (gK1 (.Xi 1 (.K 1)) Y (n + 1)) := by
      show (if gK1 (.Xi 1 (.K 1)) Y (n + 1) = .zero then Tm.Xi 1 .one
        else if leB (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (succK 1) = true then .Xi 1 (gK1 (.Xi 1 (.K 1)) Y (n + 1))
        else virtK 1 (n + 1)) = _
      rw [ite_eq_right hγ0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr hγS)))]
    have hxF : WNF (.Xi 1 (gK1 (.Xi 1 (.K 1)) Y (n + 1))) :=
      wnf_xi_mk (Nat.le_refl 1) hγF hγ0 (ne_gt_of_le (Or.inr hγS)) (WFY.inC_of_ltY _ hγF hK hγK)
    have hγq : Lt (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (.Psi (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (.Xi 1 (.K 1)) Y) :=
      idx_lt_psi h1 hγπ
    have hq := xi1_lt_psi h1 hxF hγK (WFY.inC_of_ltY _ hγF hπF hγπ) (WFY.inC_of_ltY _ hγF h1 hγq)
    have hqK : Lt (.Psi (gK1 (.Xi 1 (.K 1)) Y (n + 1)) (.Xi 1 (.K 1)) Y) (.K 1) :=
      lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq, ltB_iff.mpr hqK⟩)]

/-- 目標 `Ξ_1(K_1)` の Mahlo 添字の塔の梯子（添字の写し `lbi_idx` を塔に沿って繰り返す） -/
theorem lbi_sK1 {X : Tm} (ht : WNF (.Psi .zero (.Xi 1 (.K 1)) X))
    (he : (info (.Psi .zero (.Xi 1 (.K 1)) X)).seq = sK1 (.Xi 1 (.K 1)) (pred X))
    (hd : dom (.Psi .zero (.Xi 1 (.K 1)) X) = .omega) :
    ∀ n, LBI ((sK1 (.Xi 1 (.K 1)) (pred X)).nat n) ((sK1 (.Xi 1 (.K 1)) (pred X)).nat (n + 1)) := by
  obtain ⟨hπF, -, hlt⟩ := xi1K_facts
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sK1 (.Xi 1 (.K 1)) (pred X)).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sK1_form hW
  have hnat : ∀ n, (sK1 (.Xi 1 (.K 1)) (pred X)).nat n = .Psi (gK1 (.Xi 1 (.K 1)) (pred X) n) (.Xi 1 (.K 1)) (pred X) :=
    fun n => sK1_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sK1 (.Xi 1 (.K 1)) (pred X)).nat n) ((sK1 (.Xi 1 (.K 1)) (pred X)).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  have hzπ : ∀ n, Lt (gK1 (.Xi 1 (.K 1)) (pred X) n) (.Xi 1 (.K 1)) := by
    intro n
    cases n with
    | zero => exact zero_lt (by intro e; cases e)
    | succ k =>
      rw [(hF k).2, hnat k]
      exact lt_psi_targetY (hnat k ▸ hW k)
  have step : ∀ n, LBI (gK1 (.Xi 1 (.K 1)) (pred X) n) ((sK1 (.Xi 1 (.K 1)) (pred X)).nat n) →
      LBI ((sK1 (.Xi 1 (.K 1)) (pred X)).nat n) ((sK1 (.Xi 1 (.K 1)) (pred X)).nat (n + 1)) := by
    intro n hL
    have hR := hRn n
    have hy'e : (sK1 (.Xi 1 (.K 1)) (pred X)).nat (n + 1) =
        .Psi ((sK1 (.Xi 1 (.K 1)) (pred X)).nat n) (.Xi 1 (.K 1)) (pred X) := by
      rw [hnat (n + 1), (hF n).2]
    have hyF := hW n
    have hy'F := hW (n + 1)
    rw [hy'e] at hR hy'F ⊢
    generalize hyy : (sK1 (.Xi 1 (.K 1)) (pred X)).nat n = y at hR hy'F hL hyF ⊢
    rw [hnat n] at hyy
    subst hyy
    exact lbi_idx hyF hy'F (fun c e => by cases e) (idx_lt_psi hyF (hzπ n)) (lt_psi_targetY hyF) hR
      (fun d hdF hyd => WFY.inC_of_ltY _ hyF hdF hyd) hL
  intro n
  induction n with
  | zero => exact step 0 (lbi_zero _)
  | succ k ih =>
    refine step (k + 1) ?_
    rw [(hF k).2]
    exact ih

/-- `SuccIdxCase` のうち、目標が `Ξ_1(K_1)` の場合を除いたもの -/
def SuccIdxRest : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    π ≠ .Xi 1 (.K 1) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxCase_of (h : SuccIdxRest) : SuccIdxCase := by
  intro π X s ht hs hval hmi hcase he hsub
  by_cases hπ : π = .Xi 1 (.K 1)
  · subst hπ
    rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
    · exact absurd hsμ (by decide)
    · have hse' : s = (mkApp (.Xi 1 (.K 1)) (.idx (.Xi 1 (.K 1)) (pred X)) [] (.K 1) (info (.K 1)).seq
          .zero .zero).getD .none := hse
      rw [mkApp_idx_zero] at hse'
      have hs1 : s = sK1 (.Xi 1 (.K 1)) (pred X) := hse'
      subst hs1
      refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero (.Xi 1 (.K 1)) X) = .omega := by
        show (info _).seq.dom = _
        rw [he]
        exact hd
      exact lbi_sK1 ht he hd' n
  · exact h π X s ht hs hval hmi hπ hcase he hsub

/-- 全体の帰着（目標 `Ξ_1(K_1)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves18 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest)
    (hSA : SuccAppRest6) (hSD : SuccDeadRest) (hSI : SuccIdxRest) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves17 hI hD hS hSA hSD (succIdxCase_of hSI) hSM hFS hFL hFM

end RTKA.Fund
