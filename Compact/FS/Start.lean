import Compact.FS.Inner

/-! 塔の始点：閉じた点の探索（`maxCl`）の仕様。 -/

namespace RTKA.Fund

open Tm W

/-- `x` が `e` の中に `x` 以上の節点だけを通って現れるなら、`e ∈ C(g, d)` から `x ∈ C(g, d)` -/
theorem inC_of_selfVis {x g d : Tm} (hx : WNF x) (hd : WNF d) : ∀ {e : Tm}, WNF e → selfVis x e = true →
    inC e g d = true → inC x g d = true
  | .zero, _, h, _ | .one, _, h, _ | .K _, _, h, _ => by simp [selfVis] at h
  | .plus a b, he, h, hC => by
    obtain ⟨ha, hb, -, -⟩ := he.plus
    rw [inC_plus, Bool.and_eq_true] at hC
    simp only [selfVis, Bool.or_eq_true] at h
    rcases h with h | h
    · exact inC_of_selfVis hx hd ha h hC.1
    · exact inC_of_selfVis hx hd hb h hC.2
  | .Om a, he, h, hC => by
    rw [inC_om] at hC
    exact inC_of_selfVis hx hd he.om.1 h hC
  | .Xi m a, he, h, hC => by
    simp only [selfVis, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · rw [← h]
      exact hC
    · have hle : Le x (.Xi m a) := le_of_ne_gtY hx he (leB_iff.mp h1)
      rcases inC_xi_iff.mp hC with h3 | ⟨h3, -⟩
      · exact WFY.inC_of_ltY _ hx hd (lt_of_le_of_ltY hx he hd hle h3)
      · exact inC_of_selfVis hx hd he.xi.2.1 h2 h3
  | .Psi s p a, he, h, hC => by
    simp only [selfVis, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · rw [← h]
      exact hC
    · have hle : Le x (.Psi s p a) := le_of_ne_gtY hx he (leB_iff.mp h1)
      have hP := he.psi
      rcases inC_psi_iff.mp hC with h3 | ⟨h3, h4, h5, -⟩
      · exact WFY.inC_of_ltY _ hx hd (lt_of_le_of_ltY hx he hd hle h3)
      · rcases h2 with (h2 | h2) | h2
        · exact inC_of_selfVis hx hd hP.xiF h2 h4
        · exact inC_of_selfVis hx hd hP.piF h2 h3
        · exact inC_of_selfVis hx hd hP.aF h2 h5

theorem maxOpt_cases {P Q : Option Tm} {x : Tm} (h : maxOpt P Q = some x) : P = some x ∨ Q = some x := by
  unfold maxOpt at h
  split at h
  · exact Or.inr h
  · exact Or.inl h
  · simp only [Option.some.injEq] at h
    split at h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h])

/-- 始点の仕様 -/
theorem maxCl_spec {cl : Tm → Bool} {ub G : Tm} : ∀ {e : Tm}, maxCl cl ub e = some G →
    G ∈ subs e ∧ cl G = true ∧ selfVis G ub = true
  | .zero, h | .one, h | .K _, h => by simp [maxCl] at h
  | .plus a b, h => by
    rcases maxOpt_cases h with h | h
    · obtain ⟨h1, h2, h3⟩ := maxCl_spec h
      exact ⟨subs_plus_l h1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := maxCl_spec h
      exact ⟨subs_plus_r h1, h2, h3⟩
  | .Om a, h => by
    obtain ⟨h1, h2, h3⟩ := maxCl_spec (e := a) h
    exact ⟨subs_om h1, h2, h3⟩
  | .Xi m' a, h => by
    rcases maxOpt_cases h with h | h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.some.injEq] at hc h
        subst h
        exact ⟨self_mem_subs _, hc.1.1, hc.2⟩
      · cases h
    · obtain ⟨h1, h2, h3⟩ := maxCl_spec h
      exact ⟨subs_xi h1, h2, h3⟩
  | .Psi s p a, h => by
    rcases maxOpt_cases h with h | h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.some.injEq] at hc h
        subst h
        exact ⟨self_mem_subs _, hc.1.1, hc.2⟩
      · cases h
    · rcases maxOpt_cases h with h | h
      · obtain ⟨h1, h2, h3⟩ := maxCl_spec h
        exact ⟨subs_psi_s h1, h2, h3⟩
      · rcases maxOpt_cases h with h | h
        · obtain ⟨h1, h2, h3⟩ := maxCl_spec h
          exact ⟨subs_psi_p h1, h2, h3⟩
        · obtain ⟨h1, h2, h3⟩ := maxCl_spec h
          exact ⟨subs_psi_a h1, h2, h3⟩

theorem maxXiClosed_spec {m : Nat} {T : Tm} {ub G e : Tm} (h : maxXiClosed m T ub e = some G) :
    G ∈ subs e ∧ closedPt m T G = true ∧ selfVis G ub = true :=
  maxCl_spec h

/-- 閉じた点は `K_m` 未満 -/
theorem closedPt_lt {m : Nat} {T : Tm} (hm : 1 ≤ m) : ∀ {G : Tm}, WNF G → closedPt m T G = true → Lt G (.K m)
  | .zero, _, h | .one, _, h | .K _, _, h | .plus _ _, _, h | .Om _, _, h => by simp [closedPt] at h
  | .Xi m' w, hG, h => by
    simp only [closedPt, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1] at hG ⊢
    exact (lt_K_iffY hG hm).mpr (Nat.le_refl _)
  | .Psi s ρ a, hG, h => by
    have hP := hG.psi
    exact lt_transY hG hP.piF (WNF.K' hm) (lt_psi_targetY hG) (closedPt_lt hm hP.piF h)

/-- 閉じた点・調整・種の中の閉じた点の最大のもの -/
theorem start0_spec {m : Nat} {T : Tm} {c P : Tm} (hm : 1 ≤ m) (hc : WNF c) (hP : WNF P) :
    WNF (kStart0 m T c P) ∧ Lt (kStart0 m T c P) (.K m) ∧
      (kStart0 m T c P ≠ .zero → closedPt m T (kStart0 m T c P) = true) ∧
      ∀ g d, WNF d → inC c g d = true → inC P g d = true → inC (kStart0 m T c P) g d = true := by
  unfold kStart0
  cases h : maxOpt (maxXiClosed m T c c) (maxXiClosed m T P P) with
  | none => exact ⟨WNF.zero, zero_lt (by intro e; cases e), fun h => absurd rfl h,
      fun _ _ _ _ _ => inC_zero _ _⟩
  | some G =>
    rcases maxOpt_cases h with h' | h'
    · obtain ⟨h1, h2, h3⟩ := maxXiClosed_spec h'
      have hG := hc.of_mem_subs h1
      exact ⟨hG, closedPt_lt hm hG h2, fun _ => h2, fun g d hd hC _ => inC_of_selfVis hG hd hc h3 hC⟩
    · obtain ⟨h1, h2, h3⟩ := maxXiClosed_spec h'
      have hG := hP.of_mem_subs h1
      exact ⟨hG, closedPt_lt hm hG h2, fun _ => h2, fun g d hd _ hC => inC_of_selfVis hG hd hP h3 hC⟩

/-- 閉じた点の目標は閉じている -/
theorem seedTgt_spec {m : Nat} {T : Tm} (hm : 1 ≤ m) {P : Tm} (hP : WNF P) (hcl : closedPt m T P = true) :
    WNF (seedTgt P) ∧ Lt (seedTgt P) (.K m) := by
  cases P with
  | Psi s ρ a =>
    have hρ := hP.psi.piF
    show WNF ρ ∧ Lt ρ (.K m)
    exact ⟨hρ, closedPt_lt hm hρ (by simpa [closedPt] using hcl)⟩
  | Xi n w => exact ⟨hP, closedPt_lt hm hP hcl⟩
  | _ => simp [closedPt] at hcl

/-- 閉じた点の目標の鎖の頂点は閉じている -/
theorem closedPt_chainTop {m : Nat} {T : Tm} : ∀ {P : Tm}, closedPt m T P = true → closedPt m T (chainTop P) = true
  | .Psi _ ρ _, h => closedPt_chainTop (P := ρ) (by simpa [closedPt] using h)
  | .zero, h | .one, h | .K _, h | .plus _ _, h | .Om _, h | .Xi _ _, h => h

/-- 種の鎖の頂点は種の目標の鎖の頂点 -/
theorem chainTop_seedTgt : ∀ P : Tm, chainTop (seedTgt P) = chainTop P
  | .Psi _ _ _ | .zero | .one | .K _ | .plus _ _ | .Om _ | .Xi _ _ => rfl

/-- 閉じた点の目標の鎖の頂点 -/
theorem chainTop_spec {m : Nat} {T : Tm} (hm : 1 ≤ m) {P : Tm} (hP : WNF P) (hcl : closedPt m T P = true) :
    WNF (chainTop P) ∧ Lt (chainTop P) (.K m) := by
  have h := WNF.of_mem_subs hP (chainTop_mem_subs P)
  exact ⟨h, closedPt_lt hm h (closedPt_chainTop hcl)⟩

/-- 調整の中の閉じた点の最大のもの -/
theorem startC_spec {m : Nat} {T : Tm} {c : Tm} (hm : 1 ≤ m) (hc : WNF c) :
    WNF ((maxXiClosed m T c c).getD .zero) ∧ Lt ((maxXiClosed m T c c).getD .zero) (.K m) ∧
      ((maxXiClosed m T c c).getD .zero ≠ .zero → closedPt m T ((maxXiClosed m T c c).getD .zero) = true) ∧
      ∀ g d, WNF d → inC c g d = true → inC ((maxXiClosed m T c c).getD .zero) g d = true := by
  cases h : maxXiClosed m T c c with
  | none => exact ⟨WNF.zero, zero_lt (by intro e; cases e), fun h => absurd rfl h,
      fun g d _ _ => inC_zero g d⟩
  | some G =>
    obtain ⟨h1, h2, h3⟩ := maxXiClosed_spec h
    have hG := hc.of_mem_subs h1
    exact ⟨hG, closedPt_lt hm hG h2, fun _ => h2, fun g d hd hC => inC_of_selfVis hG hd hc h3 hC⟩

/-- 始点の性質 -/
theorem start_spec {m : Nat} {T : Tm} {gn : Gen} {c P : Tm} (hm : 1 ≤ m) (hc : WNF c) (hP : WNF P) :
    WNF (kStart m T gn c P) ∧ Lt (kStart m T gn c P) (.K m) ∧
      ∀ g d, WNF d → inC c g d = true → inC P g d = true →
        inC (kStart m T gn c P) g d = true := by
  obtain ⟨h1, h2, h3, h4⟩ := start0_spec hm hc hP
  obtain ⟨k1, k2, k3, k4⟩ := startC_spec hm hc
  unfold kStart
  cases ht : gn.tgt? with
  | none => exact ⟨h1, h2, h4⟩
  | some π =>
    by_cases e : kStart0 m T c P = P ∧ seedTgt P = π
    · have eb : (kStart0 m T c P == P && seedTgt P == π) = true := by simp [e.1, e.2]
      simp only [eb, ↓reduceIte]
      exact ⟨k1, k2, fun g d hd hcC _ => k4 g d hd hcC⟩
    · have eb : (kStart0 m T c P == P && seedTgt P == π) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_cases e1 : kStart0 m T c P = P
        · exact Or.inr fun e2 => e ⟨e1, e2⟩
        · exact Or.inl e1
      simp only [eb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1, h2, h4⟩

/-- 始点は、閉じた点の最大のものか、調整の中の閉じた点の最大のもの（種の目標が生成子の目標で、最大のものが種のとき） -/
theorem kStart_cases (m : Nat) (T : Tm) (gn : Gen) (c P : Tm) :
    kStart m T gn c P = kStart0 m T c P ∨
      (kStart0 m T c P = P ∧ gn.tgt? = some (seedTgt P) ∧
        kStart m T gn c P = (maxXiClosed m T c c).getD .zero) := by
  unfold kStart
  cases ht : gn.tgt? with
  | none => exact Or.inl rfl
  | some π =>
    by_cases e : kStart0 m T c P = P ∧ seedTgt P = π
    · have eb : (kStart0 m T c P == P && seedTgt P == π) = true := by simp [e.1, e.2]
      simp only [eb, ↓reduceIte]
      exact Or.inr ⟨e.1, by rw [e.2], by simp⟩
    · have eb : (kStart0 m T c P == P && seedTgt P == π) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_cases e1 : kStart0 m T c P = P
        · exact Or.inr fun e2 => e ⟨e1, e2⟩
        · exact Or.inl e1
      simp only [eb, Bool.false_eq_true, ↓reduceIte]
      simp

/-- 種も調整も 0 なら始点は 0（生成子の目標は 0 でない） -/
theorem kStart_zero_zero {m : Nat} {T : Tm} {gn : Gen} (h : ∀ π, gn.tgt? = some π → π ≠ .zero) :
    kStart m T gn .zero .zero = .zero := by
  unfold kStart
  cases e : gn.tgt? with
  | none => rfl
  | some π =>
    have hb : (Tm.zero == π) = false := beq_eq_false_iff_ne.mpr (Ne.symm (h π e))
    have e1 : seedTgt .zero = .zero := rfl
    have e2 : kStart0 m T .zero .zero = .zero := rfl
    simp [e1, e2, hb]

/-! ### `col` -/

/-- 閉じた点は `σ` 未満 -/
theorem closedS_lt {σ T : Tm} (hσ : WNF σ) : ∀ {G : Tm}, WNF G → closedS σ T G = true → Lt G σ
  | .zero, _, h | .one, _, h | .K _, _, h | .plus _ _, _, h | .Om _, _, h | .Xi _ _, _, h => by
    simp [closedS] at h
  | .Psi s ρ w, hG, h => by
    have hP := hG.psi
    simp only [closedS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact lt_psi_targetY hG
    · exact lt_transY hG hP.piF hσ (lt_psi_targetY hG) (closedS_lt hσ hP.piF h)

theorem closedS_ns {σ T : Tm} : ∀ {G : Tm}, closedS σ T G = true → ¬ isSucc G = true
  | .zero, h | .one, h | .K _, h | .plus _ _, h | .Om _, h | .Xi _ _, h => by simp [closedS] at h
  | .Psi s ρ w, _ => by
    rw [isSucc_principal rfl]
    simp

/-- 塔の始点の性質 -/
theorem sStart_spec {σ T c P : Tm} (hσ : WNF σ) (hσ0 : σ ≠ .zero) (hc : WNF c) (hP : WNF P) :
    WNF (sStart σ T c P) ∧ Lt (sStart σ T c P) σ ∧ ¬ isSucc (sStart σ T c P) = true ∧
      ∀ g d, WNF d → inC c g d = true → inC P g d = true → inC (sStart σ T c P) g d = true := by
  unfold sStart
  cases h : maxOpt (maxCl (closedS σ T) c c) (maxCl (closedS σ T) P P) with
  | none => exact ⟨WNF.zero, zero_lt hσ0, by simp [isSucc, summands], fun _ _ _ _ _ => inC_zero _ _⟩
  | some G =>
    rcases maxOpt_cases h with h' | h'
    · obtain ⟨h1, h2, h3⟩ := maxCl_spec h'
      have hG := hc.of_mem_subs h1
      exact ⟨hG, closedS_lt hσ hG h2, closedS_ns h2, fun g d hd hC _ => inC_of_selfVis hG hd hc h3 hC⟩
    · obtain ⟨h1, h2, h3⟩ := maxCl_spec h'
      have hG := hP.of_mem_subs h1
      exact ⟨hG, closedS_lt hσ hG h2, closedS_ns h2, fun g d hd _ hC => inC_of_selfVis hG hd hP h3 hC⟩

/-- 閉じた点が `C(g, d)` に入り `g ≤ T` なら `d` 未満 -/
theorem closedS_inC {σ T g d : Tm} (hT : WNF T) (hg : WNF g) (hd : WNF d) (hgT : Le g T) :
    ∀ {x : Tm}, WNF x → closedS σ T x = true → inC x g d = true → Lt x d
  | .zero, _, h, _ | .one, _, h, _ | .K _, _, h, _ | .plus _ _, _, h, _ | .Om _, _, h, _
  | .Xi _ _, _, h, _ => by simp [closedS] at h
  | .Psi s ρ w, hx, h, hC => by
    have hP := hx.psi
    rcases inC_psi_iff.mp hC with hC | ⟨hρ, -, -, hwg⟩
    · exact hC
    simp only [closedS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨-, hTw⟩ | h
    · exact absurd (lt_of_lt_of_leY hP.aF hg hT hwg hgT)
        (not_lt_of_leY hT hP.aF (le_of_ne_gtY hT hP.aF (leB_iff.mp hTw)))
    · exact lt_transY hx hP.piF hd (lt_psi_targetY hx) (closedS_inC hT hg hd hgT hP.piF h hρ)

/-- `closedPt` 版 -/
theorem closedPt_inC {m : Nat} {T : Tm} {g d : Tm} (hg : WNF g) (hd : WNF d) (hgT : Le g T)
    (hTF : WNF T) : ∀ {x : Tm}, WNF x → closedPt m T x = true → inC x g d = true → Lt x d
  | .zero, _, h, _ | .one, _, h, _ | .K _, _, h, _ | .plus _ _, _, h, _ | .Om _, _, h, _ => by
    simp [closedPt] at h
  | .Xi m' w, hx, h, hC => by
    have hw := hx.xi.2.1
    rcases inC_xi_iff.mp hC with hC | ⟨-, hwg⟩
    · exact hC
    simp only [closedPt, Bool.and_eq_true, beq_iff_eq] at h
    exact absurd (lt_of_lt_of_leY hw hg hTF hwg hgT)
      (not_lt_of_leY hTF hw (le_of_ne_gtY hTF hw (leB_iff.mp h.2)))
  | .Psi s ρ w, hx, h, hC => by
    have hP := hx.psi
    rcases inC_psi_iff.mp hC with hC | ⟨hρ, -, -, -⟩
    · exact hC
    simp only [closedPt] at h
    exact lt_transY hx hP.piF hd (lt_psi_targetY hx) (closedPt_inC hg hd hgT hTF hP.piF h hρ)

theorem maxCl_le {cl : Tm → Bool} {ub G : Tm} : ∀ {e : Tm}, maxCl cl ub e = some G →
    leB G ub = true
  | .zero, h | .one, h | .K _, h => by simp [maxCl] at h
  | .plus a b, h => by
    rcases maxOpt_cases h with h | h
    · exact maxCl_le h
    · exact maxCl_le h
  | .Om a, h => maxCl_le (e := a) h
  | .Xi m' a, h => by
    rcases maxOpt_cases h with h | h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.some.injEq] at hc h
        subst h
        exact hc.1.2
      · cases h
    · exact maxCl_le h
  | .Psi s p a, h => by
    rcases maxOpt_cases h with h | h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.some.injEq] at hc h
        subst h
        exact hc.1.2
      · cases h
    · rcases maxOpt_cases h with h | h
      · exact maxCl_le h
      · rcases maxOpt_cases h with h | h
        · exact maxCl_le h
        · exact maxCl_le h

/-- 調整 `c` の閉じた点が全て種 `P` 未満なら、`P ≤ 始点` から `始点 = P` -/
theorem sStart_eq_P {σ T c P : Tm} (hc : WNF c) (hP : WNF P)
    (hcl : ∀ G, maxCl (closedS σ T) c c = some G → Lt G P)
    (hle : Le P (sStart σ T c P)) : sStart σ T c P = P := by
  unfold sStart at hle ⊢
  cases h : maxOpt (maxCl (closedS σ T) c c) (maxCl (closedS σ T) P P) with
  | none =>
    rw [h] at hle
    rcases hle with e | e
    · exact e.symm
    · exact absurd e (not_lt_zero _)
  | some G =>
    rw [h] at hle
    simp only [Option.getD_some] at hle ⊢
    rcases maxOpt_cases h with h' | h'
    · have hG := hc.of_mem_subs (maxCl_spec h').1
      exact absurd (hcl G h') (not_lt_of_leY hP hG hle)
    · have hG := hP.of_mem_subs (maxCl_spec h').1
      exact le_antisymmY hG hP (le_of_ne_gtY hG hP (leB_iff.mp (maxCl_le h'))) hle

/-- `kStart0` 版 -/
theorem kStart0_eq_P {m : Nat} {T : Tm} {c P : Tm} (hc : WNF c) (hP : WNF P)
    (hcl : ∀ G, maxXiClosed m T c c = some G → Lt G P)
    (hle : Le P (kStart0 m T c P)) : kStart0 m T c P = P := by
  unfold kStart0 at hle ⊢
  cases h : maxOpt (maxXiClosed m T c c) (maxXiClosed m T P P) with
  | none =>
    rw [h] at hle
    rcases hle with e | e
    · exact e.symm
    · exact absurd e (not_lt_zero _)
  | some G =>
    rw [h] at hle
    simp only [Option.getD_some] at hle ⊢
    rcases maxOpt_cases h with h' | h'
    · have hG := hc.of_mem_subs (maxCl_spec h').1
      exact absurd (hcl G h') (not_lt_of_leY hP hG hle)
    · have hG := hP.of_mem_subs (maxCl_spec h').1
      exact le_antisymmY hG hP (le_of_ne_gtY hG hP (leB_iff.mp (maxCl_le h'))) hle

end RTKA.Fund
