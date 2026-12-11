import Compact.FS.LadIdx4M

/-! Mahlo 添字の塔：目標 `Ξ_m(K_m·j)`・`Ξ_m(K_m·j + 1)`（添字の前に `K_m` の並びが付く塔）。`LadIdx3`（`m = 1`）の
一般化。`m ≥ 2` では `K_m[0] = K_{m-1}` なので、添字は `pre ⊕ K_m[γ_n]`（`γ_0 = P`、`γ_{n+1} = t[n]`）とし、
最初の段の添字の梯子は `lbi_baseK`（種なし）か種の段 `lbi_seed_idxGm`。

* `KBm`：加数が全て `K_m` 以下。`idxC4_of_KBm`：比較の第 4 の場合の除外。`idx_top_preM`：鎖の端の下界。
* `sKGm_form`・`lbi_sKGm`：塔の閉じた形と梯子。`SuccIdxRest6`・`ladderLB_of_leaves39`。 -/

namespace RTKA.Fund

open Tm W

/-! ### 加数が `K_m` 以下の項 -/

/-- 加数が全て `K_m` 以下 -/
def KBm (m : Nat) (A : Tm) : Prop := ∀ u, u ∈ summands A → Le u (.K m)

theorem KBm.lt_prin {m : Nat} (hm : 1 ≤ m) {A s : Tm} (h : KBm m A) (hA : WNF A) (hsF : WNF s)
    (hsp : isPrincipal s = true) (hKs : Lt (.K m) s) : Lt A s :=
  lt_prin_of_summands_le hA (WNF.K' hm) rfl hsF hsp hKs h

theorem KBm.lt_succK {m : Nat} (hm : 1 ≤ m) {A : Tm} (h : KBm m A) (hA : WNF A) : Lt A (succK m) :=
  h.lt_prin hm hA (WNF.succK hm) rfl (WFY.K_lt_succK hm)

theorem KBm.inC_selfK {m : Nat} (hm : 1 ≤ m) {A : Tm} (h : KBm m A) (hA : WNF A) : inC A A (.K m) = true := by
  refine (inC_iff_summands hA).mpr fun u hu => ?_
  have huF := (nfl_summands hA).1 u hu
  rcases h u hu with e | hlt
  · rw [e]
    exact inC_K _ _ _
  · exact WFY.inC_of_ltY _ huF.1 (WNF.K' hm) hlt

theorem KBm.wnf_xi {m : Nat} (hm : 1 ≤ m) {A : Tm} (h : KBm m A) (hA : WNF A) (hA0 : A ≠ .zero) :
    WNF (.Xi m A) :=
  wnf_xi_mk hm hA hA0 (ne_gt_of_le (Or.inr (h.lt_succK hm hA))) (h.inC_selfK hm hA)

/-- `K_m` の並びと `K_m` 未満の項の和は `KBm` -/
theorem kbm_oadd_pre {m : Nat} (hm : 1 ≤ m) {pre : List Tm} {γ : Tm} (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hN : NFL pre) (hγF : WNF γ) (hγK : Lt γ (.K m)) :
    KBm m (oadd (ofSummands pre) γ) ∧ summands (oadd (ofSummands pre) γ) = pre ++ summands γ := by
  have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands γ → Le u s := fun s hs u hu => by
    rw [hpreK s hs]
    exact Or.inr (lt_of_le_of_ltY ((nfl_summands hγF).1 u hu).1 hγF (WNF.K' hm)
      (summand_le hγF hu) hγK)
  have hsum := summands_oadd_le hN hγF hge
  refine ⟨fun u hu => ?_, hsum⟩
  rw [hsum] at hu
  rcases List.mem_append.mp hu with hu | hu
  · exact Or.inl (hpreK u hu)
  · exact Or.inr (lt_of_le_of_ltY ((nfl_summands hγF).1 u hu).1 hγF (WNF.K' hm)
      (summand_le hγF hu) hγK)

/-- `KBm` の添字（目標の階は `m`）は比較の第 4 の場合を起こさない -/
theorem idxC4_of_KBm {m : Nat} (hm : 1 ≤ m) {ξ π A : Tm} (hy : WNF (.Psi ξ π A)) (hlev : lev π = m)
    (hKB : KBm m ξ) : IdxC4 π ξ (.Psi ξ π A) := by
  intro ζ κ c hk hπκ hζξ hfs
  have hπF := hy.psi.piF
  have hξF := hy.psi.xiF
  have hζF := hk.psi.xiF
  have hκF := hk.psi.piF
  have hK : WNF (.K m) := WNF.K' hm
  have hyκ : Le (.Psi ξ π A) κ := Or.inr (lt_of_lt_of_leY hy hπF hκF (lt_psi_targetY hy) hπκ)
  have hl : m ≤ lev κ := by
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
  by_cases hsK : Lt s (.K m)
  · have hsκ : Lt s κ := by
      by_cases hom : ∃ d, κ = .Om d
      · obtain ⟨d, rfl⟩ := hom
        have h0 : ζ = .zero := lt_oneY hζF hk.psi.mlt
        rw [h0] at hs
        simp [summands] at hs
      · have hno : ∀ d, κ ≠ .Om d := fun d e => hom ⟨d, e⟩
        have hsC : inC s (mi κ) κ = true := inC_of_mem_summands hζF hk.psi.mC hs
        have hsl := (lt_K_iffY hsF hm).mp hsK
        exact closure_mi _ κ (Nat.le_refl _) hκF hk.psi.tgt hno s hsF hsC
          ((lt_K_iffY hsF (by omega)).mpr (by omega))
    exact inC_of_fr_lt hsF hκF hy WNF.zero hξF (WFY.inC_of_ltY _ hsF hκF hsκ) hyκ (zero_le ξ)
      fun f hf => hfs f ((mem_fr_iff hζF).mpr ⟨s, hs, hf⟩)
  · have hKs : Le (.K m) s := le_of_not_ltY hsF hK hsK
    rcases hKs with e | hKs
    · rw [← e]
      exact inC_K _ _ _
    · exfalso
      have hξs := hKB.lt_prin hm hξF hsF hsN.2 hKs
      exact Lt.asymmY hζF hξF hζξ (lt_of_lt_of_leY hξF hsF hζF hξs hsζ)

/-! ### 鎖の端の下界（添字の前に `K_m` の並び） -/

/-- 鎖の端の下界（`K_m` の並びの接頭辞）：`z = pre ⊕ γ`、`z' = pre ⊕ γ'`、`LBI γ γ'` なら、`ζ₀ ∈ (z, z']` の
    `mcanon(Ψ^{ζ₀}_π(A))` は `Ψ^z_π(A)` 以上 -/
theorem idx_top_preM {m : Nat} (hm : 1 ≤ m) {π A γ γ' : Tm} {pre : List Tm} (hN : NFL (pre ++ [.K m]))
    (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hyF : WNF (.Psi (oadd (ofSummands pre) γ) π A)) (hγF : WNF γ) (hγK : Lt γ (.K m))
    (hγ'F : WNF γ') (hγ'π : Lt γ' π) (hπK : Lt π (.K m)) (hL : LBI γ γ') :
    ∀ ζ₀, WNF (.Psi ζ₀ π A) → ζ₀ ≠ .zero → Lt (oadd (ofSummands pre) γ) ζ₀ →
      Le ζ₀ (oadd (ofSummands pre) γ') →
      Le (.Psi (oadd (ofSummands pre) γ) π A) (mcanon (.Psi ζ₀ π A) π A ζ₀) := by
  intro ζ₀ hk hζ0 h1 h2
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hK : WNF (.K m) := WNF.K' hm
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hζF := hk.psi.xiF
  have hzF := hyF.psi.xiF
  have hγ'K : Lt γ' (.K m) := lt_transY hγ'F hπF hK hγ'π hπK
  have hζK : Lt ζ₀ (oadd (ofSummands pre) (.K m)) :=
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
  have hzsum := (kbm_oadd_pre hm hpreK hpreN hγF hγK).2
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


/-! ### 接頭辞つきの `K_m` の塔の閉じた形と梯子 -/

/-- Mahlo 添字の上限が `pre ⊕ K_m`（の後者）の、種 `P` つきの後者の崩壊の列 -/
def sKGm (m : Nat) (π Y : Tm) (pre : List Tm) (P : Tm) : SeqD :=
  .app π (.idx π Y) pre (.K m) (info (.K m)).seq P .zero

/-- その添字の塔 -/
abbrev gKGm (m : Nat) (π Y : Tm) (pre : List Tm) (P : Tm) : Nat → Tm :=
  gam π (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P

theorem gKGm_argOf {m : Nat} {π Y P γ : Tm} {pre : List Tm} (hγ : WNF γ) :
    argOf π (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P γ =
      oadd (ofSummands pre) (oadd (base (.K m)) γ) := by
  have hx := wnf_oadd (wnf_base_K m) hγ
  show oadd (ofSummands pre) (nsum .zero (nsum .zero (oadd (base (.K m)) γ))) = _
  rw [zero_nsum _ hx, zero_nsum _ hx]

theorem gKGm_succ {m : Nat} {π Y P : Tm} {pre : List Tm} (k : Nat) (hγ : WNF (gKGm m π Y pre P k)) :
    gKGm m π Y pre P (k + 1) =
      if (ltB (col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) k)
            (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) π Y) &&
          ltB (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) π Y) (.K m)) = true
      then .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) π Y
      else col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) k := by
  have e : gKGm m π Y pre P (k + 1) =
      (let A := argOf π (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P (gKGm m π Y pre P k)
       if (ltB (col (.K m) A k) (Gen.ap (.idx π Y) A) && ltB (Gen.ap (.idx π Y) A) (.K m)) = true
       then Gen.ap (.idx π Y) A else col (.K m) A k) := rfl
  rw [e]
  simp only [gKGm_argOf hγ, Gen.ap]

theorem sKGm_nat {m : Nat} {π Y P : Tm} {pre : List Tm} (hlt : ltB (.K m) π = false) (n : Nat)
    (hγ : WNF (gKGm m π Y pre P n)) :
    (sKGm m π Y pre P).nat n = .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P n))) π Y := by
  have hd : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hsc : startCut π (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P = false := startCut_noseed rfl
  simp only [sKGm, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, and_false]
  rw [gKGm_argOf hγ]

theorem xmq_facts {m : Nat} {q : Tm} (hπF : WNF (.Xi m q)) :
    Lt (.Xi m q) (.K m) ∧ ltB (.K m) (.Xi m q) = false := by
  have hm := hπF.xi.1
  have hK : WNF (.K m) := WNF.K' hm
  have hπK : Lt (.Xi m q) (.K m) := lt_of_lev_lt' (by simp only [lev]; omega)
  exact ⟨hπK, Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF hK hπK (ltB_iff.mp h)⟩

/-- `Ξ_m(b) < Ψ^γ_{Ξ_m(q)}(Y)`（`b < q`、`b ∈ C(q, Ξ_m(q))`、`b ∈ C(Y, Ψ)`） -/
theorem xm_lt_psi_q {m : Nat} {b γ Y q : Tm} (hq : WNF (.Psi γ (.Xi m q) Y)) (hxF : WNF (.Xi m b))
    (hbq : Lt b q) (hbπC : inC b q (.Xi m q) = true)
    (hbC : inC b Y (.Psi γ (.Xi m q) Y) = true) :
    Lt (.Xi m b) (.Psi γ (.Xi m q) Y) := by
  have hπF : WNF (.Xi m q) := hq.psi.piF
  have hne : b ≠ q := fun e => by
    rw [e] at hbq
    exact Lt.irrefl _ hbq
  have hxπ : Lt (.Xi m b) (.Xi m q) := (lt_xi_xi0 hne).mpr (Or.inl ⟨hbq, hbπC⟩)
  rcases triY hxF hq with h | h | h
  · exact h
  · cases h
  · exfalso
    rcases (lt_psi_xiY (show lev (Tm.Xi m q) = m from rfl)).mp h with h' | ⟨-, hn⟩
    · exact not_lt_of_leY hπF hxF (le_of_ne_gtY hπF hxF h') hxπ
    · rw [hbC] at hn
      cases hn

/-- 値の帰還：標準形の `Ψ^A_{Ξ_m(q)}(Y)` は `Ξ_m(A)` より大きい -/
theorem xm_lt_psi_idx {m : Nat} {A Y q : Tm} (hq : WNF (.Psi A (.Xi m q) Y)) (hxF : WNF (.Xi m A)) :
    Lt (.Xi m A) (.Psi A (.Xi m q) Y) := by
  have hP := hq.psi
  have hC : inC A Y (.Psi A (.Xi m q) Y) = true :=
    inC_of_fr_lt hP.xiF hP.piF hq hP.aF hP.aF hP.Cxi (Or.inr (lt_psi_targetY hq)) (Or.inl rfl) (FWOrder.k2s hq)
  exact xm_lt_psi_q hq hxF hP.mlt hP.mC hC

/-- 接頭辞つきの `K_m` の塔の閉じた形：`γ_0 = P`、`γ_{n+1} = t[n]` -/
theorem sKGm_form {m : Nat} {q Y P : Tm} {pre : List Tm} (hπF : WNF (.Xi m q)) (hKq : Le (.K m) q)
    (hN : NFL (pre ++ [.K m])) (hpreK : ∀ s, s ∈ pre → s = .K m) (hPF : WNF P)
    (hPπ : Lt P (.Xi m q)) (hW : ∀ n, WNF ((sKGm m (.Xi m q) Y pre P).nat n)) :
    ∀ n, WNF (gKGm m (.Xi m q) Y pre P n) ∧ Lt (gKGm m (.Xi m q) Y pre P n) (.Xi m q) ∧
      gKGm m (.Xi m q) Y pre P (n + 1) = (sKGm m (.Xi m q) Y pre P).nat n := by
  obtain ⟨hπK, hlt⟩ := xmq_facts hπF
  have hm := hπF.xi.1
  have hK : WNF (.K m) := WNF.K' hm
  have hqF : WNF q := hπF.xi.2.1
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hbF : WNF (base (.K m)) := wnf_base_K m
  -- 塔の 1 段
  have hstep : ∀ k, WNF (gKGm m (.Xi m q) Y pre P k) → Lt (gKGm m (.Xi m q) Y pre P k) (.Xi m q) →
      WNF (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) (.Xi m q) Y) →
      gKGm m (.Xi m q) Y pre P (k + 1) =
        .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) (.Xi m q) Y := by
    intro k hγF hγπ h1
    rw [gKGm_succ k hγF]
    have hγK : Lt (gKGm m (.Xi m q) Y pre P k) (.K m) := lt_transY hγF hπF hK hγπ hπK
    have hxF := wnf_oadd hbF hγF
    have hxK : Lt (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k)) (.K m) :=
      oadd_lt_prin hbF hγF rfl (base_K_lt m) hγK
    have hAF := wnf_oadd hpreF hxF
    have hKB := (kbm_oadd_pre hm hpreK hpreN hxF hxK).1
    have hqK : Lt (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) (.Xi m q) Y)
        (.K m) := lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    by_cases hA0 : oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k)) = .zero
    · have hc : col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) k =
          .Xi m .one := by
        show (if oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k)) = .zero then Tm.Xi m .one
          else if leB (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) (succK m) = true
            then .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k)))
          else virtK m k) = _
        rw [ite_eq_left hA0]
      have h1K : Lt .one (.K m) := lt_of_lev_lt' (by simp only [lev]; omega)
      have h1q : Lt .one q := lt_of_lt_of_leY WNF.one hK hqF h1K hKq
      have hq1 := xm_lt_psi_q h1 (wnf_xi_one hm) h1q (inC_one _ _) (inC_one _ _)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
    · have hc : col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) k =
          .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) := by
        show (if oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k)) = .zero then Tm.Xi m .one
          else if leB (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k))) (succK m) = true
            then .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) Y pre P k)))
          else virtK m k) = _
        rw [ite_eq_right hA0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr (hKB.lt_succK hm hAF))))]
      have hq1 := xm_lt_psi_idx h1 (hKB.wnf_xi hm hAF hA0)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gKGm m (.Xi m q) Y pre P 0) := hPF
    refine ⟨h0F, hPπ, ?_⟩
    have h0 := hW 0
    rw [sKGm_nat hlt 0 h0F] at h0 ⊢
    exact hstep 0 h0F hPπ h0
  | succ n ih =>
    obtain ⟨hnF, -, he⟩ := ih
    have hγF : WNF (gKGm m (.Xi m q) Y pre P (n + 1)) := he ▸ hW n
    have hγπ : Lt (gKGm m (.Xi m q) Y pre P (n + 1)) (.Xi m q) := by
      rw [he, sKGm_nat hlt n hnF]
      exact lt_psi_targetY ((sKGm_nat hlt n hnF) ▸ hW n)
    refine ⟨hγF, hγπ, ?_⟩
    have h1 := hW (n + 1)
    rw [sKGm_nat hlt (n + 1) hγF] at h1 ⊢
    exact hstep (n + 1) hγF hγπ h1

/-- 接頭辞つきの `K_m` の塔の梯子：最初の段の添字の区間の下界 `LBI K_m[P] t[0]` から、全ての段 -/
theorem lbi_sKGm {m : Nat} {q X P : Tm} {pre : List Tm} (ht : WNF (.Psi .zero (.Xi m q) X)) (hKq : Le (.K m) q)
    (hN : NFL (pre ++ [.K m])) (hpreK : ∀ s, s ∈ pre → s = .K m) (hPF : WNF P) (hPπ : Lt P (.Xi m q))
    (he : (info (.Psi .zero (.Xi m q) X)).seq = sKGm m (.Xi m q) (pred X) pre P)
    (hd : dom (.Psi .zero (.Xi m q) X) = .omega)
    (hL0 : LBI (oadd (base (.K m)) P) ((sKGm m (.Xi m q) (pred X) pre P).nat 0)) :
    ∀ n, LBI ((sKGm m (.Xi m q) (pred X) pre P).nat n) ((sKGm m (.Xi m q) (pred X) pre P).nat (n + 1)) := by
  have hπF := ht.psi.piF
  obtain ⟨hπK, hlt⟩ := xmq_facts hπF
  have hm := hπF.xi.1
  have hK : WNF (.K m) := WNF.K' hm
  have hbF : WNF (base (.K m)) := wnf_base_K m
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sKGm m (.Xi m q) (pred X) pre P).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sKGm_form hπF hKq hN hpreK hPF hPπ hW
  have hnat : ∀ n, (sKGm m (.Xi m q) (pred X) pre P).nat n =
      .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m (.Xi m q) (pred X) pre P n))) (.Xi m q) (pred X) :=
    fun n => sKGm_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sKGm m (.Xi m q) (pred X) pre P).nat n)
      ((sKGm m (.Xi m q) (pred X) pre P).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  -- 1 段目以降の添字は `pre ⊕ γ_{n+1}`（`K_m` の底は吸収される）
  have hab : ∀ n, oadd (base (.K m)) (gKGm m (.Xi m q) (pred X) pre P (n + 1)) =
      gKGm m (.Xi m q) (pred X) pre P (n + 1) := by
    intro n
    have hyF : WNF (gKGm m (.Xi m q) (pred X) pre P (n + 1)) := (hF (n + 1)).1
    have hyp : isPrincipal (gKGm m (.Xi m q) (pred X) pre P (n + 1)) = true := by
      rw [(hF n).2.2, hnat n]
      rfl
    by_cases hm1 : m ≤ 1
    · have e : base (.K m) = .zero := by simp [base, hm1]
      rw [e]
      exact zero_oadd hyF
    · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
      have hKF' : WNF (.K (m - 1)) := WNF.K' (by omega)
      have hlt : Lt (.K (m - 1)) (gKGm m (.Xi m q) (pred X) pre P (n + 1)) := by
        have h1 := (hF n).2.2
        rw [hnat n] at h1
        rw [h1] at hyF ⊢
        exact bot_ltY rfl (by simp [lev]; omega) rfl rfl hyF
      rw [e]
      exact oadd_absorb rfl hKF' hyF hyp hlt
  have step : ∀ n, LBI (oadd (base (.K m)) (gKGm m (.Xi m q) (pred X) pre P n))
      ((sKGm m (.Xi m q) (pred X) pre P).nat n) →
      LBI ((sKGm m (.Xi m q) (pred X) pre P).nat n) ((sKGm m (.Xi m q) (pred X) pre P).nat (n + 1)) := by
    intro n hL
    obtain ⟨hγF, hγπ, hγe⟩ := hF n
    obtain ⟨hγ'F, hγ'π, -⟩ := hF (n + 1)
    have hγK : Lt (gKGm m (.Xi m q) (pred X) pre P n) (.K m) := lt_transY hγF hπF hK hγπ hπK
    have hxF := wnf_oadd hbF hγF
    have hxK : Lt (oadd (base (.K m)) (gKGm m (.Xi m q) (pred X) pre P n)) (.K m) :=
      oadd_lt_prin hbF hγF rfl (base_K_lt m) hγK
    have hyF := hW n
    have hy'F := hW (n + 1)
    have hR := hRn n
    rw [hnat n] at hyF hR ⊢
    rw [hnat (n + 1), hab n] at hy'F hR ⊢
    rw [← hγe] at hL
    obtain ⟨hKB, -⟩ := kbm_oadd_pre hm hpreK hpreN hxF hxK
    have hγ'K : Lt (gKGm m (.Xi m q) (pred X) pre P (n + 1)) (.K m) := lt_transY hγ'F hπF hK hγ'π hπK
    obtain ⟨-, hs'⟩ := kbm_oadd_pre hm hpreK hpreN hγ'F hγ'K
    have hz'0 : oadd (ofSummands pre) (gKGm m (.Xi m q) (pred X) pre P (n + 1)) ≠ .zero := by
      have hγ'0 : gKGm m (.Xi m q) (pred X) pre P (n + 1) ≠ .zero := by
        rw [hγe, hnat n]
        intro e'
        cases e'
      intro e
      have h0 : summands (oadd (ofSummands pre) (gKGm m (.Xi m q) (pred X) pre P (n + 1))) = [] := by
        rw [e]
        rfl
      rw [hs'] at h0
      exact hγ'0 (eq_zero_of_summands_nil (List.append_eq_nil_iff.mp h0).2)
    have hL' : LBI (oadd (base (.K m)) (gKGm m (.Xi m q) (pred X) pre P n))
        (gKGm m (.Xi m q) (pred X) pre P (n + 1)) := hL
    refine lbi_idx_core hyF hy'F (fun c e => by cases e) hz'0 hR ?_
      (idxC4_of_KBm hm hyF rfl hKB)
      (idx_top_preM hm hN hpreK hyF hxF hxK hγ'F hγ'π hπK hL')
    intro d hdF hyd
    have hdP : ∀ u, u ∈ summands (gKGm m (.Xi m q) (pred X) pre P (n + 1)) → inC u (pred X) d = true := by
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
    rw [hab k, (hF k).2.2]
    exact ih


/-! ### 接頭辞つきの種の段と、葉の帰着 -/

/-- 種の段（接頭辞つき）：`q = pre ⊕ K_m ⊕ 1`（`pre` は `K_m` の並び）、`P = Ψ^{q-1}_π(X - 1)` のとき
    `LBI(P, Ψ^{pre ⊕ P}_π(X - 1))`（鎖の端の添字は `(pre ⊕ K_m, pre ⊕ P]` に入れないので空） -/
theorem lbi_seed_idxGm {m : Nat} {q X : Tm} {pre : List Tm} (ht : WNF (.Psi .zero (.Xi m q) X))
    (hs : isSucc X = true) (hp0 : WNF (.Psi .zero (.Xi m q) (pred X)))
    (hsq : summands q = pre ++ [.K m, .one]) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hPF : WNF (.Psi (pred q) (.Xi m q) (pred X)))
    (hy'F : WNF (.Psi (oadd (ofSummands pre) (.Psi (pred q) (.Xi m q) (pred X))) (.Xi m q) (pred X)))
    (hy't : Lt (.Psi (oadd (ofSummands pre) (.Psi (pred q) (.Xi m q) (pred X))) (.Xi m q) (pred X))
      (.Psi .zero (.Xi m q) X)) :
    LBI (.Psi (pred q) (.Xi m q) (pred X))
      (.Psi (oadd (ofSummands pre) (.Psi (pred q) (.Xi m q) (pred X))) (.Xi m q) (pred X)) := by
  have hπF := ht.psi.piF
  have hm := hπF.xi.1
  have hqF : WNF q := hπF.xi.2.1
  obtain ⟨hπK, -⟩ := xmq_facts hπF
  have hK : WNF (.K m) := WNF.K' hm
  have hPπ := lt_psi_targetY hPF
  have hPK : Lt (.Psi (pred q) (.Xi m q) (pred X)) (.K m) := lt_transY hPF hπF hK hPπ hπK
  have hNq : NFL (pre ++ [.K m, .one]) := hsq ▸ nfl_summands hqF
  have hN : NFL (pre ++ [.K m]) := by
    have : NFL ((pre ++ [.K m]) ++ [.one]) := by simpa using hNq
    exact nfl_append_left this
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hpqF := wnf_pred hqF
  have hsp : summands (pred q) = pre ++ [.K m] := by
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hqF) x (List.dropLast_subset _ hx), hsq]
    simp
  have hpqe : pred q = oadd (ofSummands pre) (.K m) := eq_oadd_of_summands hpqF hsp
  have hKB : KBm m (pred q) := fun u hu => by
    rw [hsp] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (hpreK u hu)
    · exact Or.inl (List.mem_singleton.mp hu)
  have hz'sum := (kbm_oadd_pre hm hpreK hpreN hPF hPK).2
  refine lbi_idx_core hPF hy'F (fun c e => by cases e) ?_ ?_ ?_ (idxC4_of_KBm hm hPF rfl hKB) ?_
  · intro e
    have h0 : summands (oadd (ofSummands pre) (.Psi (pred q) (.Xi m q) (pred X))) = [] := by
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
    have hxK : x = .K m := by
      rcases List.mem_append.mp hx with hx | hx
      · exact hpreK x hx
      · exact List.mem_singleton.mp hx
    rw [hxK] at hux
    simp only [subs, List.mem_singleton] at hux
    subst hux
    rcases hX with ⟨m', q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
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
    have hlt : Lt (oadd (ofSummands pre) (.Psi (pred q) (.Xi m q) (pred X))) (pred q) := by
      have h3 := oadd_lt_oadd hpreF hPF hK hPK
      rwa [← hpqe] at h3
    exact not_lt_of_leY hζF (wnf_oadd hpreF hPF) h2 (lt_transY (wnf_oadd hpreF hPF) hpqF hζF hlt h1)

/-- `K_m` の並びの加数の対の並びは、`π ≤ K_m` の判定で全て残る -/
theorem takeWhile_Km {m : Nat} {π : Tm} (h : leB π (.K m) = true) :
    ∀ (L : List Tm), (∀ x, x ∈ L → x = .K m) →
      (L.map fun s => (s, (info s).seq)).takeWhile (fun s => leB π s.1) = L.map fun s => (s, (info s).seq)
  | [], _ => rfl
  | a :: l, hL => by
    have ha := hL a List.mem_cons_self
    subst ha
    simp only [List.map_cons, List.takeWhile_cons, h, ↓reduceIte]
    rw [takeWhile_Km h l fun x hx => hL x (List.mem_cons_of_mem _ hx)]

/-- `SuccIdxRest5` のうち、目標が `Ξ_m(q)`（`q = pre ⊕ K_m` か `pre ⊕ K_m ⊕ 1`、`pre` は `K_m` の並び、`m` は任意）の
    場合を除いたもの -/
def SuccIdxRest6 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest5_of (h : SuccIdxRest6) : SuccIdxRest5 := by
  intro π X s ht hs hval hmi _ hπS hcase he hsub
  by_cases hc : ∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])
  · obtain ⟨m, q, pre, rfl, hpreK, hsq⟩ := hc
    have hπF := ht.psi.piF
    have hm := hπF.xi.1
    have hqF : WNF q := hπF.xi.2.1
    obtain ⟨hπK, hlt⟩ := xmq_facts hπF
    have hK : WNF (.K m) := WNF.K' hm
    have hleB : leB (Tm.Xi m q) (.K m) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hπK))
    have hKm : Tm.K m ∈ summands q := by
      rcases hsq with hsq | hsq <;> rw [hsq] <;> simp
    have hKq : Le (.K m) q := summand_le hqF hKm
    rcases hsq with hsq | hsq
    · -- `q = pre ⊕ K_m`（極限）：種なし
      have hN : NFL (pre ++ [.K m]) := hsq ▸ nfl_summands hqF
      have hns : ¬ isSucc q = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
      · exact absurd hsμ hns
      · have hpre : preT (info q).sums = pre := by
          rw [preT_info, hsq]
          simp
        have hR : lastT (info q).sums = .K m := by
          rw [lastT_info, hsq]
          simp
        have hr : lastS (info q).sums = (info (.K m)).seq := by
          rw [lastS_coh (coh_sums q), hR]
        have hse' : s = (mkApp (.Xi m q) (.idx (.Xi m q) (pred X)) (preT (info q).sums)
            (lastT (info q).sums) (lastS (info q).sums) .zero .zero).getD .none := hse
        rw [hpre, hR, hr, mkApp_idx_zero] at hse'
        have hs1 : s = sKGm m (.Xi m q) (pred X) pre .zero := hse'
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        have hd2 : dom (.Psi .zero (.Xi m q) X) = .omega := by
          show (info (Tm.Psi .zero (.Xi m q) X)).seq.dom = _
          rw [he]
          exact hd
        have hI := seqI_dom_nat ht hd2
        have h0 := hI.1.good 0
        rw [he] at h0
        have hL0 : LBI (oadd (base (.K m)) .zero) ((sKGm m (.Xi m q) (pred X) pre .zero).nat 0) := by
          rw [oadd_zero]
          have h0π : Lt ((sKGm m (.Xi m q) (pred X) pre .zero).nat 0) (.Xi m q) :=
            lt_transY h0.1 ht hπF h0.2.1 (lt_psi_targetY ht)
          have h0K : Lt ((sKGm m (.Xi m q) (pred X) pre .zero).nat 0) (.K m) :=
            lt_transY h0.1 hπF hK h0π hπK
          exact lbi_baseK hm h0.1 h0K
        exact lbi_sKGm ht hKq hN hpreK WNF.zero (zero_lt (by intro e; cases e)) he hd2 hL0 n
    · -- `q = pre ⊕ K_m ⊕ 1`（後者）：種 `P = Ψ^{q-1}_π(X - 1)`
      have hNq : NFL (pre ++ [.K m, .one]) := hsq ▸ nfl_summands hqF
      have hN : NFL (pre ++ [.K m]) := by
        have : NFL ((pre ++ [.K m]) ++ [.one]) := by simpa using hNq
        exact nfl_append_left this
      have hsμ : isSucc q = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨-, pre', R, r, hsp, hmk⟩ | ⟨hns, -⟩
      · have hdl : (info q).sums.dropLast = (pre ++ [Tm.K m]).map fun s => (s, (info s).seq) := by
          rw [sums_eq q, ← List.map_dropLast, hsq]
          simp
        have hall : ∀ x, x ∈ pre ++ [.K m] → x = .K m := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hpreK x hx
          · exact List.mem_singleton.mp hx
        have hsp' : splitPosD (.Xi m q) ((pre ++ [Tm.K m]).map fun s => (s, (info s).seq)) =
            some (pre', R, r) := by
          rw [← hdl]
          exact hsp
        unfold splitPosD at hsp'
        rw [takeWhile_Km hleB _ hall] at hsp'
        simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
          Option.some_or, List.dropLast_concat, Option.some.injEq, Prod.mk.injEq] at hsp'
        obtain ⟨hp', rfl, rfl⟩ := hsp'
        have hpre' : pre' = pre := by
          rw [← hp', List.map_map]
          exact List.map_id'' (fun _ => rfl) pre
        subst hpre'
        have C := mctx_succ ht hs hval
        have hPF : WNF (.Psi (pred q) (.Xi m q) (pred X)) := by
          have hμF := C.hμF
          have hsμ' : isSucc (mi (Tm.Xi m q)) = true := hsμ
          have h1 : mi (Tm.Xi m q) ≠ .one := hmi
          exact C.nfI (wnf_pred hμF) (pred_lt hμF hsμ') h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
        have hPπ := lt_psi_targetY hPF
        have hPK : Lt (.Psi (pred q) (.Xi m q) (pred X)) (.K m) := lt_transY hPF hπF hK hPπ hπK
        have hmk' : mkApp (.Xi m q) (.idx (.Xi m q) (pred X)) pre' (.K m) (info (.K m)).seq
            (.Psi (pred q) (.Xi m q) (pred X)) .zero = some s := hmk
        rw [mkApp_idx (Or.inr (ltB_iff.mpr hPK))] at hmk'
        have hs1 : s = sKGm m (.Xi m q) (pred X) pre' (.Psi (pred q) (.Xi m q) (pred X)) :=
          (Option.some.inj hmk').symm
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        have hd2 : dom (.Psi .zero (.Xi m q) X) = .omega := by
          show (info (Tm.Psi .zero (.Xi m q) X)).seq.dom = _
          rw [he]
          exact hd
        have hI := seqI_dom_nat ht hd2
        have h0 := hI.1.good 0
        have hab0 : oadd (base (.K m)) (.Psi (pred q) (.Xi m q) (pred X)) = .Psi (pred q) (.Xi m q) (pred X) := by
          by_cases hm1 : m ≤ 1
          · have e : base (.K m) = .zero := by simp [base, hm1]
            rw [e]
            exact zero_oadd hPF
          · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
            rw [e]
            exact oadd_absorb rfl (WNF.K' (by omega)) hPF rfl (bot_ltY rfl (by simp [lev]; omega) rfl rfl hPF)
        rw [he, sKGm_nat hlt 0 hPF] at h0
        rw [show gKGm m (.Xi m q) (pred X) pre' (.Psi (pred q) (.Xi m q) (pred X)) 0 =
          .Psi (pred q) (.Xi m q) (pred X) from rfl, hab0] at h0
        have hL0 : LBI (oadd (base (.K m)) (.Psi (pred q) (.Xi m q) (pred X)))
            ((sKGm m (.Xi m q) (pred X) pre' (.Psi (pred q) (.Xi m q) (pred X))).nat 0) := by
          rw [sKGm_nat hlt 0 hPF, show gKGm m (.Xi m q) (pred X) pre' (.Psi (pred q) (.Xi m q) (pred X)) 0 =
            .Psi (pred q) (.Xi m q) (pred X) from rfl, hab0]
          exact lbi_seed_idxGm ht hs C.hw0 hsq hpreK hPF h0.1 h0.2.1
        exact lbi_sKGm ht hKq hN hpreK hPF hPπ he hd2 hL0 n
      · exact absurd hsμ hns
  · exact h π X s ht hs hval hmi hc hπS hcase he hsub

/-- 全体の帰着（目標 `Ξ_m(K_m·j)`・`Ξ_m(K_m·j + 1)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves39 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest18) (hSD : SuccDeadRest) (hSI : SuccIdxRest6) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves38 hI hD hS hSA hSD (succIdxRest5_of hSI) hSM hFS hFL hFM

end RTKA.Fund
