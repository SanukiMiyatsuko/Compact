import Compact.FS.LadFloorXi

/-! `K_m` への対角化（最後の加数 `R = K_m`、正準な塔、調整なし）の列の区間の下界。

`t = Ψ^0_π(X)`、`X = pre ⊕ K_m`（`π < K_m`、`pre ⊕ K_m < K_m⁺`）の列は `t[n] = Ψ^0_π(pre ⊕ x_n)`、
`x_0 = base K_m`、`x_{k+1} = γ_{k+1} = Ξ_m(pre ⊕ x_k)`（仮想的な `Ξ_m(X)` の正準な塔）。
* 塔の最初の段 `LBI (base K_m) γ_1`：`K_{m-1}` の上の `K_m` 未満の極小な元は正則項か、目標の鎖が `Ξ_m(q₀)` に着く
  崩壊で、0 番目は `Ξ_m(q₀)` の底の 0 番目（`xcanon` 以上、`K_{m-1}` 以上）以上（`lbi_baseK`）。
* 塔の以降の段：Ξ の写し `lbi_xi_coll`（正則項の下界は目標の不変量と Ξ の塔の隙間 `xi_gap`）。
* 主列：`lbi_seq_coll`。前線の条件は、`γ_{n+1} < π` なら同じ引数の崩壊の比較（`xi_lt_psi_tgt`）、
  そうでなければ `γ_{n+1}` の前線は `t[n]` の引数の前線。 -/

namespace RTKA.Fund

open Tm W

/-- 大きい「目標」`K_m` への崩壊 `Ξ_m(A)` が `π` 未満なら、同じ引数の `π` への崩壊未満 -/
theorem xi_lt_psi_tgt {m : Nat} {π A B : Tm} (hy : WNF (.Xi m B)) (ht : WNF (.Psi .zero π A))
    (hlt : Lt (.Xi m B) π) (hBA : ¬ Lt B A) : Lt (.Xi m B) (.Psi .zero π A) := by
  have hπF := ht.psi.piF
  rcases Nat.lt_trichotomy (lev π) m with hl | hl | hl
  · exfalso
    have h' : Lt π (.Xi m B) := lt_of_lev_lt' (by simp only [lev]; exact hl)
    exact Lt.asymmY hy hπF hlt h'
  · rw [lt_xi_psiY hl, lt_psi_xiY hl]
    rintro (h | ⟨h, -⟩)
    · exact not_lt_of_leY hπF hy (le_of_ne_gtY hπF hy h) hlt
    · exact hBA h
  · exact lt_of_lev_lt' (by simp only [lev]; exact hl)

/-- `K_{m-1}` の上の `K_m` 未満の極小な目標は、Ξ の鎖に乗る -/
theorem chain_of_min_K {m : Nat} (hm : 2 ≤ m) :
    ∀ (n : Nat) (τ : Tm), τ.size ≤ n → WNF τ → IsTgt τ → Lt (.K (m - 1)) τ → Lt τ (.K m) →
      MinOver (.K (m - 1)) τ → ∃ q₀, MChainXi m .zero (.K (m - 1)) τ q₀ := by
  have hm1 : 1 ≤ m - 1 := by omega
  have hKF := WNF.K' hm1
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
      have heF := hτ.om.1
      have heO : Lt e (.Om e) := hτ.om.2.2
      have hey : Lt e (.K (m - 1)) :=
        hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
      exact Lt.asymmY hKF hτ h1 ((lt_om_K_iff heF hm1 hτ).mpr hey)
    · have hl : n' = m := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := (lt_K_iffY hτ (by omega)).mp h2
        simp only [lev] at a1 a2
        omega
      subst hl
      refine ⟨q, MChainXi.top (zero_le q) fun f hf => ?_⟩
      exact hmin f (subs_xi (fr_spec hf).1) (ne_of_size_lt (by
          have := size_le_of_mem_subs (fr_spec hf).1
          simp only [Tm.size]
          omega)) (FWOrder.k2x hτ f hf)
    · have hP := hτ.psi
      have hκF := hP.piF
      have hlκ : lev κ ≤ m := by
        have a2 := (lt_K_iffY hτ (by omega)).mp h2
        simp only [lev] at a2
        exact a2
      have hκK : Lt κ (.K m) := (lt_K_iffY hκF (by omega)).mpr hlκ
      obtain ⟨q₀, h⟩ := ih κ (by simp only [Tm.size] at hsz; omega) hκF hP.tgt
        (lt_transY hKF hτ hκF h1 (lt_psi_targetY hτ)) hκK (MinOver.tgt hτ hmin)
      exact ⟨q₀, MChainXi.step hζ hκK h⟩

/-- `K_m` の底は全ての `Ξ_m(z)` 未満 -/
theorem floorLev_lt_xi {m : Nat} {z : Tm} (hz : WNF (.Xi m z)) : Lt (floorLev m) (.Xi m z) := by
  have hm := hz.xi.1
  unfold floorLev
  split
  · exact zero_lt (by intro e; cases e)
  · rename_i h
    have hm1 : 1 ≤ m - 1 := by omega
    exact coll_xi0 hz _ (WNF.K' hm1) (inC_K _ _ _)
      ((lt_K_iffY (WNF.K' hm1) hm).mpr (by simp only [lev]; omega))

/-- `Ξ_m(q)` の最初の近似は `K_m` の底以上 -/
theorem floorLev_le_xcanon {m : Nat} {q : Tm} (hρ : WNF (.Xi m q)) :
    WNF (xcanon (.Xi m q) m q) ∧ Le (floorLev m) (xcanon (.Xi m q) m q) := by
  have hq0 := hρ.xi.2.2.1
  have hm := hρ.xi.1
  by_cases h1 : q = .one
  · unfold xcanon
    rw [ite_eq_left h1]
    refine ⟨?_, Or.inl rfl⟩
    unfold floorLev
    split
    · exact WNF.zero
    · exact WNF.K' (by omega)
  by_cases hs : isSucc q = true
  · unfold xcanon
    rw [ite_eq_right h1, ite_eq_left hs]
    exact ⟨wnf_xi_pred_of hρ hs h1, Or.inr (floorLev_lt_xi (wnf_xi_pred_of hρ hs h1))⟩
  · unfold xcanon
    rw [ite_eq_right h1, ite_eq_right hs]
    have ht := wnf_base_xi hρ
    have hc : Chain (.Xi m q) (.Xi m q) := .refl _
    have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
        SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
    obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
    obtain ⟨pre, R, -, -, -, -, -, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
    obtain ⟨P₀, x₀, -, hz₀, hfF, -⟩ := o0.form _ o0.mem
    rw [hz₀] at hfF ⊢
    exact ⟨hfF, Or.inr (floorLev_lt_xi hfF)⟩

/-- `K_m` の底から始まる区間の下界：`y' < K_m` なら `LBI (base K_m) y'` -/
theorem lbi_baseK {m : Nat} {y' : Tm} (hm : 1 ≤ m) (hy'F : WNF y') (hy'K : Lt y' (.K m)) :
    LBI (base (.K m)) y' := by
  by_cases hm1 : m ≤ 1
  · have e : base (.K m) = .zero := by simp [base, hm1]
    rw [e]
    intro w _ _ _
    exact zero_le _
  have hm2 : 2 ≤ m := by omega
  have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
  have ef : floorLev m = .K (m - 1) := by simp [floorLev, hm1]
  rw [e]
  have hm1' : 1 ≤ m - 1 := by omega
  have hKF := WNF.K' hm1'
  refine lbi_of_min hKF rfl fun w hw hwp h1 h2 hmin => ?_
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hy'F (WNF.K' hm) h2 hy'K
  cases w with
  | zero => cases hwp
  | one => exact absurd (lt_oneY hKF h1) (fun e => by cases e)
  | K n =>
    exfalso
    have a1 := lev_le_of_lt_gen h1
    have a2 := (lt_K_iffY hw hm).mp hwK
    simp only [lev] at a1 a2
    have hn : n = m - 1 := by omega
    subst hn
    exact Lt.irrefl _ h1
  | plus a b => cases hwp
  | Om e =>
    exfalso
    have heF := hw.om.1
    have heO : Lt e (.Om e) := hw.om.2.2
    have hey : Lt e (.K (m - 1)) :=
      hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
    exact Lt.asymmY hKF hw h1 ((lt_om_K_iff heF hm1' hw).mpr hey)
  | Xi n q =>
    rw [fund_reg_zero (info_reg_of (Or.inl ⟨n, q, rfl⟩))]
    exact Or.inr (coll_psiY (wnf_base_xi hw) _ hKF (inC_K _ _ _) h1)
  | Psi s ρ a =>
    by_cases hs : s = .zero
    · subst hs
      have hρF := hw.psi.piF
      have hKρ : Lt (.K (m - 1)) ρ := lt_transY hKF hw hρF h1 (lt_psi_targetY hw)
      have hρK : Lt ρ (.K m) := by
        have a2 := (lt_K_iffY hw hm).mp hwK
        simp only [lev] at a2
        exact (lt_K_iffY hρF hm).mpr a2
      obtain ⟨q₀, hch⟩ := chain_of_min_K hm2 _ ρ (Nat.le_refl _) hρF hw.psi.tgt hKρ hρK (MinOver.tgt hw hmin)
      obtain ⟨-, -, hb⟩ := chain_ineq_xi hch
      obtain ⟨hqF, hle⟩ := hb a hw
      have h3 := xcanon_le_floor0 hqF
      obtain ⟨hcF, h4⟩ := floorLev_le_xcanon hqF
      rw [ef] at h4
      have hbF := fund_wnf (wnf_base_xi hqF) WNF.zero
      exact le_transY hKF hbF (fund_wnf hw WNF.zero) (le_transY hKF hcF hbF h4 h3) hle
    · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
      exact Or.inr (coll_psiY (wnf_base_psi hw hs) _ hKF (inC_K _ _ _) h1)

/-- `Ξ_m(q)` の底の 0 番目は `K_m` の底より大きい -/
theorem floor0_pos {m : Nat} {q : Tm} (hρ : WNF (.Xi m q)) :
    Lt (floorLev m) (fund (base (.Xi m q)) .zero) := by
  have hm := hρ.xi.1
  have hfF : WNF (floorLev m) := by
    unfold floorLev
    split
    · exact WNF.zero
    · exact WNF.K' (by omega)
  have h := xcanon_le_floor0 hρ
  obtain ⟨hcF, -⟩ := floorLev_le_xcanon hρ
  have hbF := fund_wnf (wnf_base_xi hρ) WNF.zero
  by_cases h1 : q = .one
  · subst h1
    have hfr : frB (.Xi m .one) (.Xi m .one) = [] := by
      have hn : ltB (.Xi m .one) (.Xi m .one) = false := ltB_self _
      simp [frB, hn]
    have hseq := info_base_xi hρ
    rw [hfr] at hseq
    have hseq' : (info (.Psi .zero (.Xi m .one) (sc .one))).seq = .tower (floorLev m) := by
      rw [hseq]
      unfold mahloVK
      simp [maxL, maxO]
    have e : fund (base (.Xi m .one)) .zero = .Om (sc (floorLev m)) := by
      show fund (.Psi .zero (.Xi m .one) (sc .one)) .zero = _
      unfold fund
      rw [hseq']
      rfl
    rw [e]
    exact lt_transY hfF (succT_WNF hfF) (WNF.om_succT hfF) (lt_succT _) (WNF.om_succT hfF).om.2.2
  · have hlt : Lt (floorLev m) (xcanon (.Xi m q) m q) := by
      by_cases hs : isSucc q = true
      · unfold xcanon
        rw [ite_eq_right h1, ite_eq_left hs]
        exact floorLev_lt_xi (wnf_xi_pred_of hρ hs h1)
      · unfold xcanon
        rw [ite_eq_right h1, ite_eq_right hs]
        have hq0 := hρ.xi.2.2.1
        have ht := wnf_base_xi hρ
        have hc : Chain (.Xi m q) (.Xi m q) := .refl _
        have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
            SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
        obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
        obtain ⟨pre, R, -, -, -, -, -, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
        obtain ⟨P₀, x₀, -, hz₀, hfF', -⟩ := o0.form _ o0.mem
        rw [hz₀] at hfF' ⊢
        exact floorLev_lt_xi hfF'
    exact lt_of_lt_of_leY hfF hcF hbF hlt h

/-- `K_1` の下で `1` の上の極小な目標は、Ξ の鎖に乗る -/
theorem chain_of_min_one :
    ∀ (n : Nat) (τ : Tm), τ.size ≤ n → WNF τ → IsTgt τ → Lt .one τ → Lt τ (.K 1) →
      MinOver .one τ → ∃ q₀, MChainXi 1 .zero .one τ q₀ := by
  intro n
  induction n with
  | zero =>
    intro τ h
    have := Tm.size_pos τ
    omega
  | succ n ih =>
    intro τ hsz hτ ht h1 h2 hmin
    rcases ht with ⟨e, rfl, hes⟩ | ⟨n', q, rfl⟩ | ⟨ζ, κ, c, rfl, hζ⟩
    · exfalso
      have heF := hτ.om.1
      have heO : Lt e (.Om e) := hτ.om.2.2
      have hey : Lt e .one :=
        hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
      exact hτ.om.2.1 (lt_oneY heF hey)
    · have hl : n' = 1 := by
        have a0 := hτ.xi.1
        have a2 := (lt_K_iffY hτ (Nat.le_refl 1)).mp h2
        simp only [lev] at a2
        omega
      subst hl
      refine ⟨q, MChainXi.top (zero_le q) fun f hf => ?_⟩
      exact hmin f (subs_xi (fr_spec hf).1) (ne_of_size_lt (by
          have := size_le_of_mem_subs (fr_spec hf).1
          simp only [Tm.size]
          omega)) (FWOrder.k2x hτ f hf)
    · have hP := hτ.psi
      have hκF := hP.piF
      have hlκ : lev κ ≤ 1 := by
        have a2 := (lt_K_iffY hτ (Nat.le_refl 1)).mp h2
        simp only [lev] at a2
        exact a2
      have hκK : Lt κ (.K 1) := (lt_K_iffY hκF (Nat.le_refl 1)).mpr hlκ
      obtain ⟨q₀, h⟩ := ih κ (by simp only [Tm.size] at hsz; omega) hκF hP.tgt
        (lt_transY WNF.one hτ hκF h1 (lt_psi_targetY hτ)) hκK (MinOver.tgt hτ hmin)
      exact ⟨q₀, MChainXi.step hζ hκK h⟩

/-- `1` から始まる `K_1` 未満の区間の下界 -/
theorem lbi_one_K1 {y' : Tm} (hy'F : WNF y') (hy'K : Lt y' (.K 1)) : LBI .one y' := by
  refine lbi_of_min WNF.one rfl fun w hw hwp h1 h2 hmin => ?_
  have hwK : Lt w (.K 1) := lt_of_le_of_ltY hw hy'F (WNF.K' (Nat.le_refl 1)) h2 hy'K
  cases w with
  | zero => cases hwp
  | one => exact absurd h1 (Lt.irrefl _)
  | K n =>
    exfalso
    have a1 := hw.k
    have a2 := (lt_K_iffY hw (Nat.le_refl 1)).mp hwK
    simp only [lev] at a2
    omega
  | plus a b => cases hwp
  | Om e =>
    exfalso
    have heF := hw.om.1
    have heO : Lt e (.Om e) := hw.om.2.2
    have hey : Lt e .one :=
      hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
    exact hw.om.2.1 (lt_oneY heF hey)
  | Xi n q =>
    rw [fund_reg_zero (info_reg_of (Or.inl ⟨n, q, rfl⟩))]
    exact Or.inr (coll_psiY (wnf_base_xi hw) _ WNF.one (inC_one _ _) h1)
  | Psi s ρ a =>
    by_cases hs : s = .zero
    · subst hs
      have hρF := hw.psi.piF
      have h1ρ : Lt .one ρ := lt_transY WNF.one hw hρF h1 (lt_psi_targetY hw)
      have hρK : Lt ρ (.K 1) := by
        have a2 := (lt_K_iffY hw (Nat.le_refl 1)).mp hwK
        simp only [lev] at a2
        exact (lt_K_iffY hρF (Nat.le_refl 1)).mpr a2
      obtain ⟨q₀, hch⟩ := chain_of_min_one _ ρ (Nat.le_refl _) hρF hw.psi.tgt h1ρ hρK (MinOver.tgt hw hmin)
      obtain ⟨-, -, hb⟩ := chain_ineq_xi hch
      obtain ⟨hqF, hle⟩ := hb a hw
      have hbF := fund_wnf (wnf_base_xi hqF) WNF.zero
      have h3 : Lt .zero (fund (base (.Xi 1 q₀)) .zero) := floor0_pos hqF
      have h4 : Le .one (fund (base (.Xi 1 q₀)) .zero) := succT_le_of_lt WNF.zero hbF h3
      exact le_transY WNF.one hbF (fund_wnf hw WNF.zero) h4 hle
    · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
      exact Or.inr (coll_psiY (wnf_base_psi hw hs) _ WNF.one (inC_one _ _) h1)

/-- `K_m` の底を前に置いた `Ξ_m(D)` は吸収される -/
theorem oadd_base_xi {m : Nat} {D : Tm} (hy : WNF (.Xi m D)) : oadd (base (.K m)) (.Xi m D) = .Xi m D := by
  have hlt := floorLev_lt_xi hy
  have hm := hy.xi.1
  by_cases h : m ≤ 1
  · have e : base (.K m) = .zero := by simp [base, h]
    rw [e]
    exact zero_oadd hy
  · have e : base (.K m) = .K (m - 1) := by simp [base, h]
    have e' : floorLev m = .K (m - 1) := by simp [floorLev, h]
    rw [e', ← e] at hlt
    rw [e] at hlt ⊢
    exact oadd_absorb rfl (WNF.K' (by omega)) hy rfl hlt

/-- `pre` の前線は `pre ⊕ y` の前線 -/
theorem fr_oadd_of_pre {R : Tm} {pre : List Tm} {y f : Tm} (hpreN : NFL pre) (hy : WNF y)
    (hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands y → Le u s) (hf : f ∈ fr R (ofSummands pre)) :
    f ∈ fr R (oadd (ofSummands pre) y) := by
  obtain ⟨s, hs, hfs⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp hf
  rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
  refine (mem_fr_iff (wnf_oadd (wnf_ofSummands hpreN) hy)).mpr ⟨s, ?_, hfs⟩
  rw [summands_oadd_le hpreN hy hge]
  exact List.mem_append_left _ hs

/-- 最後の加数が `K_m` そのもので、正準な塔・調整なしの対角化の列の区間の下界。
    列のずらし `i`・`K_m` の列のずらし `j` は任意 -/
theorem lbi_diag_K {π X : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [.K m]) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre (.K m) (shiftN j (info (.K m)).seq) .zero .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hP := ht.psi
  have hXF := hP.aF
  have hN : NFL (pre ++ [.K m]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hKF : WNF (.K m) := (hN.1 (.K m) (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K hP.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hXC : inC X X (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hXF hP.Ca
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
  have H : KCanon m X pre [] (.K m) (info (.K m)).seq .zero :=
    ⟨hm, hXF, hXC, hsum, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  -- 塔の基本的な性質
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) := H.x_F
  have hbF : WNF (base (.K m)) := wnf_base_K m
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
  have hmono : ∀ j d, Le (kTow m pre (info (.K m)).seq .zero j) (kTow m pre (info (.K m)).seq .zero (j + d)) := by
    intro j d
    induction d with
    | zero => exact Or.inl rfl
    | succ d ih => exact le_transY (hγF j) (hγF (j + d)) (hγF (j + d + 1)) ih (Or.inr (H.mono (j + d)))
  -- `pre` の加数は `K_m` 以上
  have hKs : ∀ s, s ∈ pre → Le (.K m) s := fun s hs =>
    le_of_ne_gtY hKF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)
  have hgeK : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u (.K m) → Le u s := fun s hs u huF hu =>
    Or.inr (lt_of_lt_of_leY huF hKF (hpreN.1 s hs).1 hu (hKs s hs))
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) →
      Le u s := by
    intro k s hs u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact hgeK s hs u huF (lt_of_le_of_ltY huF (hxF k) hKF (summand_le (hxF k) hu)
      (H.hxR (hγF k) (hγK k)))
  -- `D_0 = 0` は `X = K_1` のときだけ
  have hD0 : oadd (ofSummands pre) (base (.K m)) = .zero → pre = [] ∧ m = 1 := by
    intro h0
    have h1 := le_oadd_right hpreF hbF
    have h2 := le_oadd_left hpreF hbF
    rw [h0] at h1 h2
    have hb0 : base (.K m) = .zero := by
      rcases h1 with e | e
      · exact e
      · exact absurd e (not_lt_zero _)
    have hp0 : ofSummands pre = .zero := by
      rcases h2 with e | e
      · exact e
      · exact absurd e (not_lt_zero _)
    refine ⟨?_, ?_⟩
    · have := summands_ofSummands _ (nfl_principal hpreN)
      rw [hp0] at this
      exact this.symm
    · by_cases hm1 : m ≤ 1
      · omega
      · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
        rw [e] at hb0
        cases hb0
  have hDk : ∀ k, oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) = .zero →
      k = 0 ∧ pre = [] ∧ m = 1 := by
    intro k h0
    cases k with
    | zero =>
      rw [hx0] at h0
      exact ⟨rfl, hD0 h0⟩
    | succ k =>
      exfalso
      obtain ⟨D, e, -, -⟩ := H.form k
      have h1 := le_oadd_right hpreF (hxF (k + 1))
      rw [h0, hxs k, e] at h1
      rcases h1 with e' | e'
      · cases e'
      · exact not_lt_zero _ e'
  -- 仮想的な頂点 `Ξ_m(X)`
  have hXe : X = oadd (ofSummands pre) (.K m) := eq_oadd_of_sum hXF hsum
  have hX0 : X ≠ .zero := fun e => by
    rw [e] at hKm
    simp [summands] at hKm
  have htX : WNF (.Xi m X) := wnf_xi_mk hm hXF hX0 (ne_gt_of_le (Or.inr (by rw [hXe]; exact hT))) hXC
  have hfrX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Lt f (.Xi m X) := by
    intro f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    exact FWOrder.k2x htX f ((mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
  -- 塔は頂点の下
  have htop : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero (k + 1)) (.Xi m X) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨B, eB, hyB, hBc⟩ := H.form 0
      rw [eB]
      rcases hBc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have h1X : Lt .one X := lt_of_lt_of_leY WNF.one hKF hXF
          (lt_of_lev_lt' (by simp only [lev]; omega)) (summand_le hXF hKm)
        exact (ff_xiY hyB htX (fun e => by rw [← e] at h1X; exact Lt.irrefl _ h1X)).mpr
          (Or.inl ⟨h1X, fun f hf => by simp [fr] at hf⟩)
      · have hDX : Lt (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero 0))) X := by
          rw [hXe]
          exact oadd_lt_oadd hpreF (hxF 0) hKF (H.hxR (hγF 0) (hγK 0))
        refine (ff_xiY hyB htX (fun e => by rw [e] at hDX; exact Lt.irrefl _ hDX)).mpr (Or.inl ⟨hDX, fun f hf => ?_⟩)
        rcases mem_fr_oadd hpreF (hxF 0) hf with h | h
        · exact hfrX f h
        · rw [hx0] at h
          exfalso
          by_cases hm1 : m ≤ 1
          · have e : base (.K m) = .zero := by simp [base, hm1]
            rw [e] at h
            simp [fr] at h
          · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
            rw [e] at h
            simp [fr] at h
    | succ k ih =>
      obtain ⟨B, eB, hyB, hBc⟩ := H.form (k + 1)
      rw [eB]
      rcases hBc with ⟨h0, -⟩ | ⟨-, rfl⟩
      · exact absurd (hDk _ h0).1 (by omega)
      · have hDX : Lt (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)))) X := by
          rw [hXe]
          exact oadd_lt_oadd hpreF (hxF _) hKF (H.hxR (hγF _) (hγK _))
        refine (ff_xiY hyB htX (fun e => by rw [e] at hDX; exact Lt.irrefl _ hDX)).mpr (Or.inl ⟨hDX, fun f hf => ?_⟩)
        rcases mem_fr_oadd hpreF (hxF _) hf with h | h
        · exact hfrX f h
        · rw [hxs k] at h
          obtain ⟨B', eB', -, -⟩ := H.form k
          rw [eB'] at h
          have hfe := eq_of_mem_fr_node (Or.inl ⟨m, B', rfl⟩) (by rw [← eB']; exact hγK (k + 1)) h
          rw [hfe, ← eB']
          exact ih
  -- 目標の不変量
  have hS0 := tgtOK_self (.Xi m X)
  have hKsub : Tm.K m ∈ subs (.Xi m X) := subs_xi (mem_subs_of_mem_summands hKm)
  have hpreT : TgtOK (· ∈ subs (.Xi m X)) (ofSummands pre) := tgtOK_ofSummands fun s hs =>
    hS0.sub (subs_xi (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_left _ hs)))
  have hTg : ∀ k, TgtOK (· ∈ subs (.Xi m X)) (kTow m pre (info (.K m)).seq .zero k) := by
    intro k
    induction k with
    | zero => exact tgtOK_zero _
    | succ k ih =>
      show TgtOK _ (col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (kTow m pre (info (.K m)).seq .zero k))) k)
      exact tgtOK_col k hKsub (tgtOK_K _ m) (tgtOK_oadd hpreT (tgtOK_oadd (tgtOK_base hKsub (tgtOK_K _ m)) ih))
  -- 塔の区間の下界
  have hLx : ∀ k, LBI ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k))
      ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) := by
    intro k
    induction k with
    | zero =>
      rw [hx0, hxs 0]
      exact lbi_baseK hm (hγF 1) (hγK 1)
    | succ k ih =>
      rw [hxs k, hxs (k + 1)]
      obtain ⟨B, eB, hyB, hBc⟩ := H.form k
      obtain ⟨B', eB', hyB', hBc'⟩ := H.form (k + 1)
      have hB'e : B' = oadd (ofSummands pre) (kTow m pre (info (.K m)).seq .zero (k + 1)) := by
        rcases hBc' with ⟨h0, -⟩ | ⟨-, h⟩
        · exact absurd (hDk _ h0).1 (by omega)
        · rw [h, hxs k]
      have hge' : ∀ s, s ∈ pre → ∀ u, u ∈ summands (kTow m pre (info (.K m)).seq .zero (k + 1)) → Le u s := by
        intro s hs u hu
        rw [eB, summands_principal rfl, List.mem_singleton] at hu
        rw [hu, ← eB]
        exact hgeK s hs _ (hγF _) (hγK _)
      have hTk := hTg (k + 1)
      rw [eB'] at ⊢
      rw [eB] at hTk ⊢
      subst hB'e
      refine lbi_xi_coll floorXi_holds hyB hyB' ?_ ?_ ?_
      · -- `B'` の前線は `Ξ_m(B)` 以下
        intro f hf
        rcases mem_fr_oadd hpreF (hγF _) hf with h | h
        · rcases hBc with ⟨h0, rfl⟩ | ⟨-, rfl⟩
          · obtain ⟨-, hp, -⟩ := hDk _ h0
            subst hp
            simp [ofSummands, fr] at h
          · exact Or.inr (FWOrder.k2x hyB f (fr_oadd_of_pre hpreN (hxF k) (hgex k) h))
        · rw [eB] at h
          exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, B, rfl⟩) (by rw [← eB]; exact hγK _) h)
      · -- 正則項の下界：目標の不変量と Ξ の塔の隙間
        refine regLB_of_tgt hyB hyB' (· ∈ subs (.Xi m X)) hTk fun ρ hρ hρF hregρ h1 h2 => ?_
        have hρX : Lt ρ (.Xi m X) := by
          have := htop (k + 1)
          rw [eB'] at this
          exact lt_of_le_of_ltY hρF hyB' htX h2 this
        have hρs : ρ ∈ subs X := by
          simp only [subs, List.mem_cons] at hρ
          rcases hρ with e | h
          · rw [e] at hρX
            exact absurd hρX (Lt.irrefl _)
          · exact h
        by_cases hD00 : oadd (ofSummands pre) (base (.K m)) = .zero
        · obtain ⟨hp, hm1⟩ := hD0 hD00
          subst hp
          subst hm1
          have hX1 : X = .K 1 := by rw [hXe]; exact zero_oadd hKF
          rw [hX1] at hρs
          simp [subs] at hρs
          rw [hρs] at hregρ
          rcases hregρ with ⟨_, _, e⟩ | ⟨_, _, _, e, _⟩ <;> cases e
        · obtain ⟨B₁, eB₁, hyB₁, hB₁c⟩ := H.form 0
          rw [hx0] at hB₁c
          have hB₁e : B₁ = oadd (ofSummands pre) (base (.K m)) := by
            rcases hB₁c with ⟨h0, -⟩ | ⟨-, h⟩
            · exact absurd h0 hD00
            · exact h
          have hg := xi_gap hN hXe hB₁e htX hyB₁ ρ hρs hρX
          have hle1 : Le (.Xi m B₁) (.Xi m B) := by
            have := hmono 1 k
            rw [eB₁, show 1 + k = k + 1 by omega, eB] at this
            exact this
          exact Lt.asymmY hyB hρF h1 (lt_of_lt_of_leY hρF hyB₁ hyB hg hle1)
      · -- 引数の区間の下界
        rcases hBc with ⟨h0, rfl⟩ | ⟨-, rfl⟩
        · obtain ⟨hk, hp, hm1⟩ := hDk _ h0
          subst hk
          subst hp
          subst hm1
          have e1 : oadd (ofSummands []) (kTow 1 [] (info (.K 1)).seq .zero (0 + 1)) =
              kTow 1 [] (info (.K 1)).seq .zero (0 + 1) := zero_oadd (hγF _)
          rw [e1]
          exact lbi_one_K1 (hγF _) (hγK _)
        · have := lbi_oadd_pre hpreN (hxF k) (hxF (k + 1)) (Or.inr (H.x_mono k)) (hgex (k + 1)) ih
          rw [hxs k] at this
          exact this
  -- 主列
  have hk00 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero .zero = .zero :=
    kStart_zero_zero fun _ e => by cases e; exact ht.psi.tgt.ne_zero
  have hnat' : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i)))) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j _ hdK hlt, app_nat_big hdK hlt _ (Or.inl (startCut_canon0 hcan hk00)), gam_canon hcan, argOf_canon hcan,
      hk00]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
    rw [zero_oadd (hxF _), nsum_zero _ (hxF _)]
  have hI := seqI_dom_nat ht hd
  have hgapX : ∀ n f, f ∈ fr π X → Le f ((info (.Psi .zero π X)).seq.nat n) := by
    intro n f hfX
    have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    exact Or.inr (hI.2 n f hfs' hne hft)
  intro n
  have hy := hnat' n
  have hy2 : (info (.Psi .zero π X)).seq.nat (n + 1) =
      .Psi .zero π (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + 1)))) := by
    rw [hnat' (n + 1), show n + 1 + i = n + i + 1 by omega]
  have hyF := (hI.1.good n).1
  rw [hy] at hyF
  refine lbi_seq_coll ht hd n hy hy2 (oadd_lt_oadd hpreF (hxF _) (hxF _) (H.x_mono _)) ?_
    (lbi_oadd_pre hpreN (hxF _) (hxF _) (Or.inr (H.x_mono _)) (hgex _) (hLx _))
  intro f hf
  rcases mem_fr_oadd hpreF (hxF _) hf with h | h
  · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
    rw [← hy]
    exact hgapX n f hfX
  · rw [hxs (n + i)] at h
    obtain ⟨B, eB, hyB, hBc⟩ := H.form (n + i)
    rw [eB] at h
    by_cases hγπ : Lt (.Xi m B) π
    · rw [eq_of_mem_fr_node (Or.inl ⟨m, B, rfl⟩) hγπ h]
      refine Or.inr (xi_lt_psi_tgt hyB hyF hγπ ?_)
      rcases hBc with ⟨h0, rfl⟩ | ⟨-, rfl⟩
      · rw [h0]
        exact not_lt_zero _
      · exact Lt.irrefl _
    · rw [← frB_eq_fr] at h
      have hltB : ltB (.Xi m B) π = false := by
        cases e : ltB (.Xi m B) π with
        | false => rfl
        | true => exact absurd (ltB_iff.mp e) hγπ
      simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte] at h
      rw [frB_eq_fr] at h
      rcases hBc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp [fr] at h
      · exact Or.inr (FWOrder.k2 hyF f h)

/-- 対角化の残り（目標そのもの・外の塔の `R = σ` と、`K_m` の正準な塔で `R = K_m`・調整なしを除く） -/
def DiagRestGen2 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen_of (h : DiagRestGen2) : DiagRestGen := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hIH
  by_cases hK : ∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true
  · obtain ⟨m, rfl, rfl, hcan⟩ := hK
    have e : (Cof.big (Tm.K m) : Cof Tm) = .big σ := hdR
    cases e
    exact ladL_of_nat fun hd n => lbi_diag_K ht hd hsum hl hcan i j he n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hIH

end RTKA.Fund
