import Compact.FS.LadIdx2

/-! Mahlo 添字の塔（続き）：添字の前に `K_1` の並びが付く塔（目標 `Ξ_1(K_1·j)`・`Ξ_1(K_1·j + 1)`）。

* `le_psi_idx'`：同じ目標・引数の崩壊の添字についての単調性（`z ∈ C(A, Ψ^w_π(A))` を仮定、添字は目標以上でもよい）。
* `KB`：加数が全て `K_1` 以下。`KB z` なら `K_1` より大きい主要項は `z` より大きく、`Ξ_1(z)` は標準形。
* `idxC4_of_KB`：`KB` の添字は比較の第 4 の場合を起こさない（`ζ` の加数は `K_1` 未満なら閉包の性質で目標未満、
  `K_1` 以上なら `K_1`）。
* `idx_top_pre`：鎖の端の下界（`ζ₀ = pre ⊕ ζ'`、`ζ' ∈ (γ, γ']`、`LBI γ γ'`）。 -/

namespace RTKA.Fund

open Tm W

/-- 同じ目標・引数の崩壊の、添字についての単調性（`z ∈ C(A, Ψ^w_π(A))` を仮定） -/
theorem le_psi_idx' {π A z w : Tm} (hy : WNF (.Psi z π A)) (hq : WNF (.Psi w π A)) (hzw : Le z w)
    (hzC : inC z A (.Psi w π A) = true) : Le (.Psi z π A) (.Psi w π A) := by
  rcases hzw with e | hlt
  · rw [e]
    exact Or.inl rfl
  · have hne : Tm.Psi z π A ≠ .Psi w π A := fun e => by
      cases e
      exact Lt.irrefl _ hlt
    exact Or.inr ((lt_psi_psiY rfl hne).mpr (Or.inr ⟨lt_psi_targetY hq, lt_psi_targetY hy,
      Or.inr (Or.inr (Or.inl ⟨cmp_self _, rfl, hlt, hzC⟩))⟩))

/-! ### 加数が `K_1` 以下の項 -/

/-- 加数が全て `K_1` 以下 -/
def KB (A : Tm) : Prop := ∀ u, u ∈ summands A → Le u (.K 1)

theorem KB.lt_prin {A s : Tm} (h : KB A) (hA : WNF A) (hsF : WNF s) (hsp : isPrincipal s = true)
    (hKs : Lt (.K 1) s) : Lt A s :=
  lt_prin_of_summands_le hA (WNF.K' (Nat.le_refl 1)) rfl hsF hsp hKs h

theorem KB.lt_succK {A : Tm} (h : KB A) (hA : WNF A) : Lt A (succK 1) :=
  h.lt_prin hA (WNF.succK (Nat.le_refl 1)) rfl (WFY.K_lt_succK (Nat.le_refl 1))

theorem KB.inC_selfK {A : Tm} (h : KB A) (hA : WNF A) : inC A A (.K 1) = true := by
  refine (inC_iff_summands hA).mpr fun u hu => ?_
  have huF := (nfl_summands hA).1 u hu
  rcases h u hu with e | hlt
  · rw [e]
    exact inC_K _ _ _
  · exact WFY.inC_of_ltY _ huF.1 (WNF.K' (Nat.le_refl 1)) hlt

theorem KB.wnf_xi {A : Tm} (h : KB A) (hA : WNF A) (hA0 : A ≠ .zero) : WNF (.Xi 1 A) :=
  wnf_xi_mk (Nat.le_refl 1) hA hA0 (ne_gt_of_le (Or.inr (h.lt_succK hA))) (h.inC_selfK hA)

/-- `K_1` の並びと `K_1` 未満の項の和は `KB` -/
theorem kb_oadd_pre {pre : List Tm} {γ : Tm} (hpreK : ∀ s, s ∈ pre → s = .K 1) (hN : NFL pre) (hγF : WNF γ)
    (hγK : Lt γ (.K 1)) :
    KB (oadd (ofSummands pre) γ) ∧ summands (oadd (ofSummands pre) γ) = pre ++ summands γ := by
  have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands γ → Le u s := fun s hs u hu => by
    rw [hpreK s hs]
    exact Or.inr (lt_of_le_of_ltY ((nfl_summands hγF).1 u hu).1 hγF (WNF.K' (Nat.le_refl 1))
      (summand_le hγF hu) hγK)
  have hsum := summands_oadd_le hN hγF hge
  refine ⟨fun u hu => ?_, hsum⟩
  rw [hsum] at hu
  rcases List.mem_append.mp hu with hu | hu
  · exact Or.inl (hpreK u hu)
  · exact Or.inr (lt_of_le_of_ltY ((nfl_summands hγF).1 u hu).1 hγF (WNF.K' (Nat.le_refl 1))
      (summand_le hγF hu) hγK)

/-- `KB` の添字（目標の階は 1）は比較の第 4 の場合を起こさない -/
theorem idxC4_of_KB {ξ π A : Tm} (hy : WNF (.Psi ξ π A)) (hlev : lev π = 1) (hKB : KB ξ) :
    IdxC4 π ξ (.Psi ξ π A) := by
  intro ζ κ c hk hπκ hζξ hfs
  have hπF := hy.psi.piF
  have hξF := hy.psi.xiF
  have hζF := hk.psi.xiF
  have hκF := hk.psi.piF
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hyκ : Le (.Psi ξ π A) κ := Or.inr (lt_of_lt_of_leY hy hπF hκF (lt_psi_targetY hy) hπκ)
  have hl : 1 ≤ lev κ := by
    have : lev π ≤ lev κ := by
      rcases hπκ with e | h
      · rw [e]
        exact Nat.le_refl _
      · exact lev_le_of_lt_gen h
    omega
  refine (inC_iff_summands hζF).mpr fun s hs => ?_
  have hsN := (nfl_summands hζF).1 s hs
  have hsF := hsN.1
  have hsζ : Le s ζ := summand_le hζF hs
  by_cases hsK : Lt s (.K 1)
  · -- `K_1` 未満の加数：閉包の性質で `κ` 未満、前線は `y` 未満
    have hsκ : Lt s κ := by
      by_cases hom : ∃ d, κ = .Om d
      · obtain ⟨d, rfl⟩ := hom
        have h0 : ζ = .zero := lt_oneY hζF hk.psi.mlt
        rw [h0] at hs
        simp [summands] at hs
      · have hno : ∀ d, κ ≠ .Om d := fun d e => hom ⟨d, e⟩
        have hsC : inC s (mi κ) κ = true := inC_of_mem_summands hζF hk.psi.mC hs
        have hsl := (lt_K_iffY hsF (Nat.le_refl 1)).mp hsK
        exact closure_mi _ κ (Nat.le_refl _) hκF hk.psi.tgt hno s hsF hsC
          ((lt_K_iffY hsF (by omega)).mpr (by omega))
    exact inC_of_fr_lt hsF hκF hy WNF.zero hξF (WFY.inC_of_ltY _ hsF hκF hsκ) hyκ (zero_le ξ)
      fun f hf => hfs f ((mem_fr_iff hζF).mpr ⟨s, hs, hf⟩)
  · -- `K_1` 以上の加数は `K_1`
    have hKs : Le (.K 1) s := le_of_not_ltY hsF hK hsK
    rcases hKs with e | hKs
    · rw [← e]
      exact inC_K _ _ _
    · exfalso
      have hξs := hKB.lt_prin hξF hsF hsN.2 hKs
      exact Lt.asymmY hζF hξF hζξ (lt_of_lt_of_leY hξF hsF hζF hξs hsζ)


/-! ### 鎖の端の下界（添字の前に `K_1` の並び） -/

/-- 後者の和の前者：`ζ₀ = pre ⊕ ζ'`（`ζ'` は後者）なら `ζ₀ - 1 = pre ⊕ (ζ' - 1)` -/
theorem pred_oadd_pre {pre : List Tm} {ζ' ζ₀ : Tm} (hpreN : NFL pre) (hζ'F : WNF ζ') (hζ'0 : ζ' ≠ .zero)
    (hζF : WNF ζ₀) (hsum : summands ζ₀ = pre ++ summands ζ') :
    (isSucc ζ₀ = true → isSucc ζ' = true) ∧ pred ζ₀ = oadd (ofSummands pre) (pred ζ') := by
  have hne : summands ζ' ≠ [] := fun e => hζ'0 (eq_zero_of_summands_nil e)
  have hl : (summands ζ₀).getLast? = (summands ζ').getLast? := by
    rw [hsum, List.getLast?_append, List.getLast?_eq_some_getLast hne]
    rfl
  refine ⟨fun h => ?_, ?_⟩
  · unfold isSucc at h ⊢
    rw [← hl]
    exact h
  · have hpF := wnf_pred hζF
    have hsp : summands (pred ζ₀) = pre ++ (summands ζ').dropLast := by
      unfold pred
      rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hζF) x (List.dropLast_subset _ hx), hsum,
        List.dropLast_append_of_ne_nil hne]
    rw [eq_oadd_of_summands hpF hsp]
    rfl

/-- 鎖の端の下界（`K_1` の並びの接頭辞）：`z = pre ⊕ γ`、`z' = pre ⊕ γ'`、`LBI γ γ'` なら、`ζ₀ ∈ (z, z']` の
    `mcanon(Ψ^{ζ₀}_π(A))` は `Ψ^z_π(A)` 以上 -/
theorem idx_top_pre {π A γ γ' : Tm} {pre : List Tm} (hN : NFL (pre ++ [.K 1])) (hpreK : ∀ s, s ∈ pre → s = .K 1)
    (hyF : WNF (.Psi (oadd (ofSummands pre) γ) π A)) (hγF : WNF γ) (hγK : Lt γ (.K 1))
    (hγ'F : WNF γ') (hγ'π : Lt γ' π) (hπK : Lt π (.K 1)) (hL : LBI γ γ') :
    ∀ ζ₀, WNF (.Psi ζ₀ π A) → ζ₀ ≠ .zero → Lt (oadd (ofSummands pre) γ) ζ₀ →
      Le ζ₀ (oadd (ofSummands pre) γ') →
      Le (.Psi (oadd (ofSummands pre) γ) π A) (mcanon (.Psi ζ₀ π A) π A ζ₀) := by
  intro ζ₀ hk hζ0 h1 h2
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hζF := hk.psi.xiF
  have hzF := hyF.psi.xiF
  have hγ'K : Lt γ' (.K 1) := lt_transY hγ'F hπF hK hγ'π hπK
  have hζK : Lt ζ₀ (oadd (ofSummands pre) (.K 1)) :=
    lt_of_le_of_ltY hζF (wnf_oadd hpreF hγ'F) (wnf_oadd hpreF hK) h2 (oadd_lt_oadd hpreF hγ'F hK hγ'K)
  obtain ⟨ζ', hζ'F, hγζ', -, hζe, hge⟩ := between_pre hN hγF hγK hζF (Or.inr h1) hζK
  have hγζ : Lt γ ζ' := by
    rcases hγζ' with e | h
    · rw [← e] at hζe
      rw [hζe] at h1
      exact absurd h1 (Lt.irrefl _)
    · exact h
  have hζγ' : Le ζ' γ' := by
    refine le_of_not_ltY hγ'F hζ'F fun h => ?_
    have h3 := oadd_lt_oadd hpreF hγ'F hζ'F h
    rw [← hζe] at h3
    exact not_lt_of_leY hζF (wnf_oadd hpreF hγ'F) h2 h3
  have hζ'π : Lt ζ' π := lt_of_le_of_ltY hζ'F hγ'F hπF hζγ' hγ'π
  have hζ'0 : ζ' ≠ .zero := ne_zero_of_lt hγζ
  have hcan0 := (mcanon_le_fund0 (wnf_base_psi hk hζ0)).1
  -- `z ∈ C(A, q)`（`q = Ψ^{pre ⊕ w'}_π(A)`、`γ ≤ w' < π`）
  have hzsum := (kb_oadd_pre hpreK hpreN hγF hγK).2
  have hzC : ∀ w', WNF w' → Le γ w' → Lt w' π → WNF (.Psi (oadd (ofSummands pre) w') π A) →
      inC (oadd (ofSummands pre) γ) A (.Psi (oadd (ofSummands pre) w') π A) = true := by
    intro w' hw'F hγw' hw'π hq
    have hw'C : inC w' A (.Psi (oadd (ofSummands pre) w') π A) = true :=
      inC_of_fr_lt hw'F hπF hq WNF.zero hAF (WFY.inC_of_ltY _ hw'F hπF hw'π) (Or.inr (lt_psi_targetY hq))
        (zero_le A) fun f hf => FWOrder.k2s hq f (fr_oadd_of_right hpreF hw'F hf)
    have hw'q : Lt w' (.Psi (oadd (ofSummands pre) w') π A) := coll_psiY hq w' hw'F hw'C hw'π
    have hγq := lt_of_le_of_ltY hγF hw'F hq hγw' hw'q
    refine (inC_iff_summands hzF).mpr fun u hu => ?_
    rw [hzsum] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · have huF := ((nfl_summands hγF).1 u hu).1
      exact WFY.inC_of_ltY _ huF hq (lt_of_le_of_ltY huF hγF hq (summand_le hγF hu) hγq)
  by_cases h1' : ζ₀ = .one
  · rw [h1'] at h1
    have hz0 := lt_oneY hzF h1
    unfold mcanon
    rw [ite_eq_left h1', ← hz0]
    exact Or.inl rfl
  · have hsumζ : summands ζ₀ = pre ++ summands ζ' := by
      rw [hζe]
      exact summands_oadd_le hpreN hζ'F hge
    obtain ⟨hss, hpe⟩ := pred_oadd_pre hpreN hζ'F hζ'0 hζF hsumζ
    by_cases hs : isSucc ζ₀ = true
    · have e : mcanon (.Psi ζ₀ π A) π A ζ₀ = .Psi (pred ζ₀) π A := by
        unfold mcanon
        rw [ite_eq_right h1', ite_eq_left hs]
      rw [e] at hcan0 ⊢
      have hs' := hss hs
      have hzp : Le (oadd (ofSummands pre) γ) (pred ζ₀) :=
        le_of_lt_succT hzF (wnf_pred hζF) (by rw [succT_pred hζF hs]; exact h1)
      have hp'F := wnf_pred hζ'F
      have hγp : Le γ (pred ζ') := le_of_lt_succT hγF hp'F (by rw [succT_pred hζ'F hs']; exact hγζ)
      have hp'π : Lt (pred ζ') π := lt_transY hp'F hζ'F hπF (pred_lt hζ'F hs') hζ'π
      rw [hpe] at hcan0 hzp ⊢
      exact le_psi_idx' hyF hcan0 hzp (hzC (pred ζ') hp'F hγp hp'π hcan0)
    · rw [mcanon_lim hζF hζ0 h1' hs] at hcan0 ⊢
      have hf0 : fund ζ₀ .zero = oadd (ofSummands pre) (fund ζ' .zero) := by
        rw [hζe]
        exact fund_oadd_pre hpreN hζ'F hζ'0 hge
      have hf'F := fund_wnf hζ'F WNF.zero
      have hγf : Le γ (fund ζ' .zero) := hL ζ' hζ'F hγζ hζγ'
      have hf'π : Lt (fund ζ' .zero) π := lt_of_le_of_ltY hf'F hζ'F hπF (fund_zero_le hζ'F) hζ'π
      rw [hf0] at hcan0 ⊢
      exact le_psi_idx' hyF hcan0 (oadd_le_oadd hpreF hγF hf'F hγf) (hzC _ hf'F hγf hf'π hcan0)


/-! ### 接頭辞つきの `K_1` の塔の閉じた形と梯子 -/

/-- Mahlo 添字の上限が `pre ⊕ K_1`（の後者）の、種 `P` つきの後者の崩壊の列 -/
def sKG (π Y : Tm) (pre : List Tm) (P : Tm) : SeqD := .app π (.idx π Y) pre (.K 1) (info (.K 1)).seq P .zero

/-- その添字の塔 -/
abbrev gKG (π Y : Tm) (pre : List Tm) (P : Tm) : Nat → Tm :=
  gam π (.K 1) (.idx π Y) pre (.K 1) (info (.K 1)).seq .zero P

theorem gKG_argOf {π Y P γ : Tm} {pre : List Tm} (hγ : WNF γ) :
    argOf π (.K 1) (.idx π Y) pre (.K 1) (info (.K 1)).seq .zero P γ = oadd (ofSummands pre) γ := by
  show oadd (ofSummands pre) (nsum .zero (nsum .zero (oadd (base (.K 1)) γ))) = oadd (ofSummands pre) γ
  have hb : base (.K 1) = .zero := rfl
  rw [hb, zero_oadd hγ, zero_nsum γ hγ, zero_nsum γ hγ]

theorem gKG_succ {π Y P : Tm} {pre : List Tm} (k : Nat) (hγ : WNF (gKG π Y pre P k)) :
    gKG π Y pre P (k + 1) =
      if (ltB (col (.K 1) (oadd (ofSummands pre) (gKG π Y pre P k)) k)
            (.Psi (oadd (ofSummands pre) (gKG π Y pre P k)) π Y) &&
          ltB (.Psi (oadd (ofSummands pre) (gKG π Y pre P k)) π Y) (.K 1)) = true
      then .Psi (oadd (ofSummands pre) (gKG π Y pre P k)) π Y
      else col (.K 1) (oadd (ofSummands pre) (gKG π Y pre P k)) k := by
  have e : gKG π Y pre P (k + 1) =
      (let A := argOf π (.K 1) (.idx π Y) pre (.K 1) (info (.K 1)).seq .zero P (gKG π Y pre P k)
       if (ltB (col (.K 1) A k) (Gen.ap (.idx π Y) A) && ltB (Gen.ap (.idx π Y) A) (.K 1)) = true
       then Gen.ap (.idx π Y) A else col (.K 1) A k) := rfl
  rw [e]
  simp only [gKG_argOf hγ, Gen.ap]

theorem sKG_nat {π Y P : Tm} {pre : List Tm} (hlt : ltB (.K 1) π = false) (n : Nat) (hγ : WNF (gKG π Y pre P n)) :
    (sKG π Y pre P).nat n = .Psi (oadd (ofSummands pre) (gKG π Y pre P n)) π Y := by
  have hd : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  have hsc : startCut π (.K 1) (.idx π Y) pre (.K 1) (info (.K 1)).seq .zero P = false := startCut_noseed rfl
  simp only [sKG, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
  rw [gKG_argOf hγ]

/-- 値の帰還：標準形の `Ψ^A_{Ξ_1(q)}(Y)` は `Ξ_1(A)` より大きい -/
theorem xi1_lt_psi_idx {A Y q : Tm} (hq : WNF (.Psi A (.Xi 1 q) Y)) (hxF : WNF (.Xi 1 A)) :
    Lt (.Xi 1 A) (.Psi A (.Xi 1 q) Y) := by
  have hP := hq.psi
  have hC : inC A Y (.Psi A (.Xi 1 q) Y) = true :=
    inC_of_fr_lt hP.xiF hP.piF hq hP.aF hP.aF hP.Cxi (Or.inr (lt_psi_targetY hq)) (Or.inl rfl) (FWOrder.k2s hq)
  exact xi1_lt_psi_q hq hxF hP.mlt hP.mC hC

/-- 接頭辞つきの `K_1` の塔の閉じた形：`γ_0 = P`、`γ_{n+1} = t[n]` -/
theorem sKG_form {q Y P : Tm} {pre : List Tm} (hπF : WNF (.Xi 1 q)) (hKq : Le (.K 1) q)
    (hN : NFL (pre ++ [.K 1])) (hpreK : ∀ s, s ∈ pre → s = .K 1) (hPF : WNF P)
    (hPπ : Lt P (.Xi 1 q)) (hW : ∀ n, WNF ((sKG (.Xi 1 q) Y pre P).nat n)) :
    ∀ n, WNF (gKG (.Xi 1 q) Y pre P n) ∧ Lt (gKG (.Xi 1 q) Y pre P n) (.Xi 1 q) ∧
      gKG (.Xi 1 q) Y pre P (n + 1) = (sKG (.Xi 1 q) Y pre P).nat n := by
  obtain ⟨hπK, hlt⟩ := xi1q_facts hπF
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hqF : WNF q := hπF.xi.2.1
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  -- 塔の 1 段
  have hstep : ∀ k, WNF (gKG (.Xi 1 q) Y pre P k) → Lt (gKG (.Xi 1 q) Y pre P k) (.Xi 1 q) →
      WNF (.Psi (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) (.Xi 1 q) Y) →
      gKG (.Xi 1 q) Y pre P (k + 1) = .Psi (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) (.Xi 1 q) Y := by
    intro k hγF hγπ h1
    rw [gKG_succ k hγF]
    have hγK : Lt (gKG (.Xi 1 q) Y pre P k) (.K 1) := lt_transY hγF hπF hK hγπ hπK
    have hAF := wnf_oadd hpreF hγF
    have hKB := (kb_oadd_pre hpreK hpreN hγF hγK).1
    have hqK : Lt (.Psi (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) (.Xi 1 q) Y) (.K 1) :=
      lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    by_cases hA0 : oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k) = .zero
    · have hc : col (.K 1) (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) k = .Xi 1 .one := by
        show (if oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k) = .zero then Tm.Xi 1 .one
          else if leB (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) (succK 1) = true
            then .Xi 1 (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k))
          else virtK 1 k) = _
        rw [ite_eq_left hA0]
      have h1K : Lt .one (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
      have h1q : Lt .one q := lt_of_lt_of_leY WNF.one hK hqF h1K hKq
      have hq1 := xi1_lt_psi_q h1 (wnf_xi_one (Nat.le_refl 1)) h1q (inC_one _ _) (inC_one _ _)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
    · have hc : col (.K 1) (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) k =
          .Xi 1 (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) := by
        show (if oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k) = .zero then Tm.Xi 1 .one
          else if leB (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k)) (succK 1) = true
            then .Xi 1 (oadd (ofSummands pre) (gKG (.Xi 1 q) Y pre P k))
          else virtK 1 k) = _
        rw [ite_eq_right hA0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr (hKB.lt_succK hAF))))]
      have hq1 := xi1_lt_psi_idx h1 (hKB.wnf_xi hAF hA0)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gKG (.Xi 1 q) Y pre P 0) := hPF
    refine ⟨h0F, hPπ, ?_⟩
    have h0 := hW 0
    rw [sKG_nat hlt 0 h0F] at h0 ⊢
    exact hstep 0 h0F hPπ h0
  | succ n ih =>
    obtain ⟨hnF, -, he⟩ := ih
    have hγF : WNF (gKG (.Xi 1 q) Y pre P (n + 1)) := he ▸ hW n
    have hγπ : Lt (gKG (.Xi 1 q) Y pre P (n + 1)) (.Xi 1 q) := by
      rw [he, sKG_nat hlt n hnF]
      exact lt_psi_targetY ((sKG_nat hlt n hnF) ▸ hW n)
    refine ⟨hγF, hγπ, ?_⟩
    have h1 := hW (n + 1)
    rw [sKG_nat hlt (n + 1) hγF] at h1 ⊢
    exact hstep (n + 1) hγF hγπ h1

/-- 接頭辞つきの `K_1` の塔の梯子：最初の段の添字の区間の下界 `LBI P t[0]` から、全ての段 -/
theorem lbi_sKG {q X P : Tm} {pre : List Tm} (ht : WNF (.Psi .zero (.Xi 1 q) X)) (hKq : Le (.K 1) q)
    (hN : NFL (pre ++ [.K 1])) (hpreK : ∀ s, s ∈ pre → s = .K 1) (hPF : WNF P) (hPπ : Lt P (.Xi 1 q))
    (he : (info (.Psi .zero (.Xi 1 q) X)).seq = sKG (.Xi 1 q) (pred X) pre P)
    (hd : dom (.Psi .zero (.Xi 1 q) X) = .omega)
    (hL0 : LBI P ((sKG (.Xi 1 q) (pred X) pre P).nat 0)) :
    ∀ n, LBI ((sKG (.Xi 1 q) (pred X) pre P).nat n) ((sKG (.Xi 1 q) (pred X) pre P).nat (n + 1)) := by
  have hπF := ht.psi.piF
  obtain ⟨hπK, hlt⟩ := xi1q_facts hπF
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sKG (.Xi 1 q) (pred X) pre P).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sKG_form hπF hKq hN hpreK hPF hPπ hW
  have hnat : ∀ n, (sKG (.Xi 1 q) (pred X) pre P).nat n =
      .Psi (oadd (ofSummands pre) (gKG (.Xi 1 q) (pred X) pre P n)) (.Xi 1 q) (pred X) :=
    fun n => sKG_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sKG (.Xi 1 q) (pred X) pre P).nat n) ((sKG (.Xi 1 q) (pred X) pre P).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  have step : ∀ n, LBI (gKG (.Xi 1 q) (pred X) pre P n) ((sKG (.Xi 1 q) (pred X) pre P).nat n) →
      LBI ((sKG (.Xi 1 q) (pred X) pre P).nat n) ((sKG (.Xi 1 q) (pred X) pre P).nat (n + 1)) := by
    intro n hL
    obtain ⟨hγF, hγπ, hγe⟩ := hF n
    obtain ⟨hγ'F, hγ'π, -⟩ := hF (n + 1)
    have hγK : Lt (gKG (.Xi 1 q) (pred X) pre P n) (.K 1) := lt_transY hγF hπF hK hγπ hπK
    have hγ'K : Lt (gKG (.Xi 1 q) (pred X) pre P (n + 1)) (.K 1) := lt_transY hγ'F hπF hK hγ'π hπK
    have hyF := hW n
    have hy'F := hW (n + 1)
    have hR := hRn n
    rw [hnat n] at hyF hR ⊢
    rw [hnat (n + 1)] at hy'F hR ⊢
    rw [← hγe] at hL
    obtain ⟨hKB, -⟩ := kb_oadd_pre hpreK hpreN hγF hγK
    obtain ⟨-, hs'⟩ := kb_oadd_pre hpreK hpreN hγ'F hγ'K
    have hz'0 : oadd (ofSummands pre) (gKG (.Xi 1 q) (pred X) pre P (n + 1)) ≠ .zero := by
      have hγ'0 : gKG (.Xi 1 q) (pred X) pre P (n + 1) ≠ .zero := by
        rw [hγe, hnat n]
        intro e'
        cases e'
      intro e
      have h0 : summands (oadd (ofSummands pre) (gKG (.Xi 1 q) (pred X) pre P (n + 1))) = [] := by
        rw [e]
        rfl
      rw [hs'] at h0
      exact hγ'0 (eq_zero_of_summands_nil (List.append_eq_nil_iff.mp h0).2)
    refine lbi_idx_core hyF hy'F (fun c e => by cases e) hz'0 hR ?_
      (idxC4_of_KB hyF rfl hKB)
      (idx_top_pre hN hpreK hyF hγF hγK hγ'F hγ'π hπK hL)
    -- `z' = pre ⊕ t[n] ∈ C(X - 1, d)`（`d > t[n]`）
    intro d hdF hyd
    have hdP : ∀ u, u ∈ summands (gKG (.Xi 1 q) (pred X) pre P (n + 1)) → inC u (pred X) d = true := by
      intro u hu
      rw [hγe, hnat n, summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact WFY.inC_of_ltY _ hyF hdF hyd
    refine (inC_iff_summands (wnf_oadd hpreF hγ'F)).mpr fun u hu => ?_
    rw [hs'] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · exact hdP u hu
  intro n
  induction n with
  | zero => exact step 0 hL0
  | succ k ih =>
    refine step (k + 1) ?_
    rw [(hF k).2.2]
    exact ih


/-! ### 接頭辞つきの種の段と、葉の帰着 -/

/-- 種の段（接頭辞つき）：`q = pre ⊕ K_1 ⊕ 1`（`pre` は `K_1` の並び）、`P = Ψ^{q-1}_π(X - 1)` のとき
    `LBI(P, Ψ^{pre ⊕ P}_π(X - 1))`（鎖の端の添字は `(pre ⊕ K_1, pre ⊕ P]` に入れないので空） -/
theorem lbi_seed_idxG {q X : Tm} {pre : List Tm} (ht : WNF (.Psi .zero (.Xi 1 q) X)) (hs : isSucc X = true)
    (hp0 : WNF (.Psi .zero (.Xi 1 q) (pred X)))
    (hsq : summands q = pre ++ [.K 1, .one]) (hpreK : ∀ s, s ∈ pre → s = .K 1)
    (hPF : WNF (.Psi (pred q) (.Xi 1 q) (pred X)))
    (hy'F : WNF (.Psi (oadd (ofSummands pre) (.Psi (pred q) (.Xi 1 q) (pred X))) (.Xi 1 q) (pred X)))
    (hy't : Lt (.Psi (oadd (ofSummands pre) (.Psi (pred q) (.Xi 1 q) (pred X))) (.Xi 1 q) (pred X))
      (.Psi .zero (.Xi 1 q) X)) :
    LBI (.Psi (pred q) (.Xi 1 q) (pred X))
      (.Psi (oadd (ofSummands pre) (.Psi (pred q) (.Xi 1 q) (pred X))) (.Xi 1 q) (pred X)) := by
  have hπF := ht.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  obtain ⟨hπK, -⟩ := xi1q_facts hπF
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hPπ := lt_psi_targetY hPF
  have hPK : Lt (.Psi (pred q) (.Xi 1 q) (pred X)) (.K 1) := lt_transY hPF hπF hK hPπ hπK
  have hNq : NFL (pre ++ [.K 1, .one]) := hsq ▸ nfl_summands hqF
  have hN : NFL (pre ++ [.K 1]) := by
    have : NFL ((pre ++ [.K 1]) ++ [.one]) := by simpa using hNq
    exact nfl_append_left this
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hpqF := wnf_pred hqF
  have hsp : summands (pred q) = pre ++ [.K 1] := by
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hqF) x (List.dropLast_subset _ hx), hsq]
    simp
  have hpqe : pred q = oadd (ofSummands pre) (.K 1) := eq_oadd_of_summands hpqF hsp
  have hKB : KB (pred q) := fun u hu => by
    rw [hsp] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (hpreK u hu)
    · exact Or.inl (List.mem_singleton.mp hu)
  -- `z' = pre ⊕ P` の加数
  have hz'sum := (kb_oadd_pre hpreK hpreN hPF hPK).2
  refine lbi_idx_core hPF hy'F (fun c e => by cases e) ?_ ?_ ?_ (idxC4_of_KB hPF rfl hKB) ?_
  · intro e
    have h0 : summands (oadd (ofSummands pre) (.Psi (pred q) (.Xi 1 q) (pred X))) = [] := by
      rw [e]
      rfl
    rw [hz'sum, summands_principal rfl] at h0
    simp at h0
  · refine regLB_seed ht hs hp0 hPF (fun u hu hX => ?_) hy'F hy't
    exfalso
    have hu' : u ∈ subs (ofSummands (summands (pred q))) := by
      rw [ofSummands_summands _ hpqF]
      exact hu
    rw [hsp] at hu'
    obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands _ hu' hX
    have hxK : x = .K 1 := by
      rcases List.mem_append.mp hx with hx | hx
      · exact hpreK x hx
      · exact List.mem_singleton.mp hx
    rw [hxK] at hux
    simp only [subs, List.mem_singleton] at hux
    subst hux
    rcases hX with ⟨m, q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  · intro d hdF hyd
    refine (inC_iff_summands (wnf_oadd hpreF hPF)).mpr fun u hu => ?_
    rw [hz'sum] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · rw [summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact WFY.inC_of_ltY _ hPF hdF hyd
  · intro ζ₀ hk _ h1 h2
    exfalso
    have hζF := hk.psi.xiF
    have hlt : Lt (oadd (ofSummands pre) (.Psi (pred q) (.Xi 1 q) (pred X))) (pred q) := by
      have h3 := oadd_lt_oadd hpreF hPF hK hPK
      rwa [← hpqe] at h3
    exact not_lt_of_leY hζF (wnf_oadd hpreF hPF) h2 (lt_transY (wnf_oadd hpreF hPF) hpqF hζF hlt h1)

/-- `K_1` の並びの加数の対の並びは、`π ≤ K_1` の判定で全て残る -/
theorem takeWhile_K1 {π : Tm} (h : leB π (.K 1) = true) :
    ∀ (L : List Tm), (∀ x, x ∈ L → x = .K 1) →
      (L.map fun s => (s, (info s).seq)).takeWhile (fun s => leB π s.1) = L.map fun s => (s, (info s).seq)
  | [], _ => rfl
  | a :: l, hL => by
    have ha := hL a List.mem_cons_self
    subst ha
    simp only [List.map_cons, List.takeWhile_cons, h, ↓reduceIte]
    rw [takeWhile_K1 h l fun x hx => hL x (List.mem_cons_of_mem _ hx)]

/-- `SuccIdxRest2` のうち、目標が `Ξ_1(q)`（`q = pre ⊕ K_1` か `pre ⊕ K_1 ⊕ 1`、`pre` は `K_1` の並び）の場合を
    除いたもの -/
def SuccIdxRest3 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (q : Tm) (pre : List Tm), π = .Xi 1 q ∧ (∀ s, s ∈ pre → s = .K 1) ∧
      (summands q = pre ++ [.K 1] ∨ summands q = pre ++ [.K 1, .one])) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest2_of (h : SuccIdxRest3) : SuccIdxRest2 := by
  intro π X s ht hs hval hmi _ _ hcase he hsub
  by_cases hc : ∃ (q : Tm) (pre : List Tm), π = .Xi 1 q ∧ (∀ s, s ∈ pre → s = .K 1) ∧
      (summands q = pre ++ [.K 1] ∨ summands q = pre ++ [.K 1, .one])
  · obtain ⟨q, pre, rfl, hpreK, hsq⟩ := hc
    have hπF := ht.psi.piF
    have hqF : WNF q := hπF.xi.2.1
    obtain ⟨hπK, hlt⟩ := xi1q_facts hπF
    have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
    have hleB : leB (Tm.Xi 1 q) (.K 1) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hπK))
    have hKm : Tm.K 1 ∈ summands q := by
      rcases hsq with hsq | hsq <;> rw [hsq] <;> simp
    have hKq : Le (.K 1) q := summand_le hqF hKm
    have hd' : (info (.Psi .zero (.Xi 1 q) X)).seq.dom = .omega → dom (.Psi .zero (.Xi 1 q) X) = .omega :=
      fun hd => hd
    rcases hsq with hsq | hsq
    · -- `q = pre ⊕ K_1`（極限）：種なし
      have hN : NFL (pre ++ [.K 1]) := hsq ▸ nfl_summands hqF
      have hns : ¬ isSucc q = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
      · exact absurd hsμ hns
      · have hpre : preT (info q).sums = pre := by
          rw [preT_info, hsq]
          simp
        have hR : lastT (info q).sums = .K 1 := by
          rw [lastT_info, hsq]
          simp
        have hr : lastS (info q).sums = (info (.K 1)).seq := by
          rw [lastS_coh (coh_sums q), hR]
        have hse' : s = (mkApp (.Xi 1 q) (.idx (.Xi 1 q) (pred X)) (preT (info q).sums)
            (lastT (info q).sums) (lastS (info q).sums) .zero .zero).getD .none := hse
        rw [hpre, hR, hr, mkApp_idx_zero] at hse'
        have hs1 : s = sKG (.Xi 1 q) (pred X) pre .zero := hse'
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        exact lbi_sKG ht hKq hN hpreK WNF.zero (zero_lt (by intro e; cases e)) he
          (by show (info (Tm.Psi .zero (.Xi 1 q) X)).seq.dom = _; rw [he]; exact hd) (lbi_zero _) n
    · -- `q = pre ⊕ K_1 ⊕ 1`（後者）：種 `P = Ψ^{q-1}_π(X - 1)`
      have hNq : NFL (pre ++ [.K 1, .one]) := hsq ▸ nfl_summands hqF
      have hN : NFL (pre ++ [.K 1]) := by
        have : NFL ((pre ++ [.K 1]) ++ [.one]) := by simpa using hNq
        exact nfl_append_left this
      have hsμ : isSucc q = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨-, pre', R, r, hsp, hmk⟩ | ⟨hns, -⟩
      · have hdl : (info q).sums.dropLast = (pre ++ [Tm.K 1]).map fun s => (s, (info s).seq) := by
          rw [sums_eq q, ← List.map_dropLast, hsq]
          simp
        have hall : ∀ x, x ∈ pre ++ [.K 1] → x = .K 1 := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hpreK x hx
          · exact List.mem_singleton.mp hx
        have hsp' : splitPosD (.Xi 1 q) ((pre ++ [Tm.K 1]).map fun s => (s, (info s).seq)) = some (pre', R, r) := by
          rw [← hdl]
          exact hsp
        unfold splitPosD at hsp'
        rw [takeWhile_K1 hleB _ hall] at hsp'
        simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
          Option.some_or, List.dropLast_concat, Option.some.injEq, Prod.mk.injEq] at hsp'
        obtain ⟨hp', rfl, rfl⟩ := hsp'
        have hpre' : pre' = pre := by
          rw [← hp', List.map_map]
          exact List.map_id'' (fun _ => rfl) pre
        subst hpre'
        have C := mctx_succ ht hs hval
        have hPF : WNF (.Psi (pred q) (.Xi 1 q) (pred X)) := by
          have hμF := C.hμF
          have hsμ' : isSucc (mi (Tm.Xi 1 q)) = true := hsμ
          have h1 : mi (Tm.Xi 1 q) ≠ .one := hmi
          exact C.nfI (wnf_pred hμF) (pred_lt hμF hsμ') h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
        have hPπ := lt_psi_targetY hPF
        have hPK : Lt (.Psi (pred q) (.Xi 1 q) (pred X)) (.K 1) := lt_transY hPF hπF hK hPπ hπK
        have hmk' : mkApp (.Xi 1 q) (.idx (.Xi 1 q) (pred X)) pre' (.K 1) (info (.K 1)).seq
            (.Psi (pred q) (.Xi 1 q) (pred X)) .zero = some s := hmk
        rw [mkApp_idx (Or.inr (ltB_iff.mpr hPK))] at hmk'
        have hs1 : s = sKG (.Xi 1 q) (pred X) pre' (.Psi (pred q) (.Xi 1 q) (pred X)) :=
          (Option.some.inj hmk').symm
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        have hd2 : dom (.Psi .zero (.Xi 1 q) X) = .omega := by
          show (info (Tm.Psi .zero (.Xi 1 q) X)).seq.dom = _
          rw [he]
          exact hd
        have hI := seqI_dom_nat ht hd2
        have h0 := hI.1.good 0
        rw [he, sKG_nat hlt 0 hPF] at h0
        have hL0 : LBI (.Psi (pred q) (.Xi 1 q) (pred X))
            ((sKG (.Xi 1 q) (pred X) pre' (.Psi (pred q) (.Xi 1 q) (pred X))).nat 0) := by
          rw [sKG_nat hlt 0 hPF]
          exact lbi_seed_idxG ht hs C.hw0 hsq hpreK hPF h0.1 h0.2.1
        exact lbi_sKG ht hKq hN hpreK hPF hPπ he hd2 hL0 n
      · exact absurd hsμ hns
  · exact h π X s ht hs hval hmi hc hcase he hsub

/-- 全体の帰着（目標 `Ξ_1(K_1·j)`・`Ξ_1(K_1·j + 1)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves21 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest2)
    (hSA : SuccAppRest6) (hSD : SuccDeadRest) (hSI : SuccIdxRest3) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves20 hI hD hS hSA hSD (succIdxRest2_of hSI) hSM hFS hFL hFM

end RTKA.Fund
