import Compact.FS.LadSeedLimP

/-! Mahlo 添字の塔（続き）：目標の閉包と、種つきの `K_1` の塔。

* `closure_mi`：目標の閉包の性質。`Ω` でない目標 `κ` について、`C(m(κ), κ)` の `K_{lev κ}` 未満の元は `κ` 未満
  （`Ξ_m(q)` は `coll_xi0`、Mahlo 型 `Ψ^s_{κ'}(γ)` は `κ'` の性質と `coll_psiY`）。
* `idxC4_of_le_K`：添字が `K_{lev π}` 以下なら比較の第 4 の場合の除外の条件が成り立つ。
* `sKP`・`gKP`・`sKP_form`：目標 `Ξ_1(q)`（`K_1 ≤ q`）、Mahlo 添字の上限が `K_1` を最後の加数に持つ塔 `γ_0 = P`、
  `γ_{n+1} = t[n]`（種 `P` は `0` か `Ψ^{K_1}_π(Y)`）。
* `lbi_seed_idx`：種の段 `LBI(P, Ψ^P_π(Y))`（`P = Ψ^{K_1}_π(Y)`、`lbi_idx_core`、鎖の端は `(K_1, P]` に入れないので空、
  正則項は `gp_succ` の隙間）。
* `lbi_sKP`：塔に沿って `lbi_idx` を繰り返す。`SuccIdxRest2`（目標 `Ξ_1(K_1+1)` を除く）、`ladderLB_of_leaves20`。 -/

namespace RTKA.Fund

open Tm W

/-! ### 目標の閉包 -/

theorem wnf_mi {κ : Tm} (hκ : WNF κ) (ht : IsTgt κ) : WNF (mi κ) := by
  rcases ht with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ', b, rfl, -⟩
  · exact WNF.one
  · exact hκ.xi.2.1
  · exact hκ.psi.xiF

/-- 目標の閉包の性質：`Ω` でない目標 `κ` について、`C(m(κ), κ)` の `K_{lev κ}` 未満の元は `κ` 未満 -/
theorem closure_mi : ∀ (n : Nat) (κ : Tm), κ.size ≤ n → WNF κ → IsTgt κ → (∀ c, κ ≠ .Om c) →
    ∀ x, WNF x → inC x (mi κ) κ = true → Lt x (.K (lev κ)) → Lt x κ := by
  intro n
  induction n with
  | zero =>
    intro κ h
    have := Tm.size_pos κ
    omega
  | succ n ih =>
    intro κ hsz hκ ht hno x hx hC hxK
    rcases ht with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ', b, rfl, hζ⟩
    · exact absurd rfl (hno c)
    · exact coll_xi0 hκ x hx hC hxK
    · have hP := hκ.psi
      have hκ'F := hP.piF
      have hκ'no : ∀ c, κ' ≠ .Om c := fun c e => by
        have h := hP.mlt
        rw [e] at h
        exact hζ (lt_oneY hP.xiF h)
      have hmF := wnf_mi hκ'F hP.tgt
      have hκκ' := lt_psi_targetY hκ
      have hC' : inC x (mi κ') κ' = true :=
        inC_mono x ζ _ (mi κ') _ hC (fun v hv h => lt_transY (hx.of_mem_subs hv) hκ hκ'F h hκκ')
          (fun v hv h => lt_transY (hx.of_mem_subs hv) hP.xiF hmF h hP.mlt)
      have hxκ' : Lt x κ' :=
        ih κ' (by simp only [Tm.size] at hsz; omega) hκ'F hP.tgt hκ'no x hx hC' hxK
      have hCb : inC x b (.Psi ζ κ' b) = true :=
        inC_mono x ζ _ b _ hC (fun v _ h => h)
          (fun v hv h => lt_of_lt_of_leY (hx.of_mem_subs hv) hP.xiF hP.aF h (le_of_ne_gtY hP.xiF hP.aF hP.le))
      exact coll_psiY hκ x hx hCb hxκ'

/-- 添字が `K_{lev π}` 以下なら、比較の第 4 の場合の除外の条件が成り立つ（`ζ < K_{lev κ}` なので閉包の性質で `ζ < κ`） -/
theorem idxC4_of_le_K {ξ π A : Tm} (hy : WNF (.Psi ξ π A)) (hξK : Le ξ (.K (lev π))) :
    IdxC4 π ξ (.Psi ξ π A) := by
  intro ζ κ c hk hπκ hζξ hfs
  have hπF := hy.psi.piF
  have hξF := hy.psi.xiF
  have hζF := hk.psi.xiF
  have hκF := hk.psi.piF
  have hm1 : 1 ≤ lev π := lev_pos_psi hy
  have hKF : WNF (.K (lev π)) := WNF.K' hm1
  have hζK : Lt ζ (.K (lev π)) := lt_of_lt_of_leY hζF hξF hKF hζξ hξK
  have hζκ : Lt ζ κ := by
    by_cases hom : ∃ d, κ = .Om d
    · obtain ⟨d, rfl⟩ := hom
      have h0 : ζ = .zero := lt_oneY hζF hk.psi.mlt
      rw [h0]
      exact zero_lt (by intro e; cases e)
    · have hno : ∀ d, κ ≠ .Om d := fun d e => hom ⟨d, e⟩
      have hl : lev π ≤ lev κ := by
        rcases hπκ with e | h
        · rw [e]
          exact Nat.le_refl _
        · exact lev_le_of_lt_gen h
      have hζl := (lt_K_iffY hζF hm1).mp hζK
      have hζK' : Lt ζ (.K (lev κ)) := (lt_K_iffY hζF (by omega)).mpr (by omega)
      exact closure_mi _ κ (Nat.le_refl _) hκF hk.psi.tgt hno ζ hζF hk.psi.mC hζK'
  exact inC_of_fr_lt hζF hκF hy WNF.zero hξF (WFY.inC_of_ltY _ hζF hκF hζκ)
    (Or.inr (lt_of_lt_of_leY hy hπF hκF (lt_psi_targetY hy) hπκ)) (zero_le ξ) hfs

/-! ### 種つきの `K_1` の塔 -/

/-- Mahlo 添字の上限の最後の加数が `K_1` の、種 `P` つきの後者の崩壊の列 -/
def sKP (π Y P : Tm) : SeqD := .app π (.idx π Y) [] (.K 1) (info (.K 1)).seq P .zero

/-- その添字の塔 -/
abbrev gKP (π Y P : Tm) : Nat → Tm := gam π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero P

theorem gKP_argOf {π Y P γ : Tm} (hγ : WNF γ) :
    argOf π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero P γ = γ := by
  show oadd (ofSummands []) (nsum .zero (nsum .zero (oadd (base (.K 1)) γ))) = γ
  have hb : base (.K 1) = .zero := rfl
  rw [hb, zero_oadd hγ, zero_nsum γ hγ, zero_nsum γ hγ]
  exact zero_oadd hγ

theorem gKP_succ {π Y P : Tm} (k : Nat) (hγ : WNF (gKP π Y P k)) :
    gKP π Y P (k + 1) =
      if (ltB (col (.K 1) (gKP π Y P k) k) (.Psi (gKP π Y P k) π Y) &&
          ltB (.Psi (gKP π Y P k) π Y) (.K 1)) = true
      then .Psi (gKP π Y P k) π Y else col (.K 1) (gKP π Y P k) k := by
  have e : gKP π Y P (k + 1) =
      (let A := argOf π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero P (gKP π Y P k)
       if (ltB (col (.K 1) A k) (Gen.ap (.idx π Y) A) && ltB (Gen.ap (.idx π Y) A) (.K 1)) = true
       then Gen.ap (.idx π Y) A else col (.K 1) A k) := rfl
  rw [e]
  simp only [gKP_argOf hγ, Gen.ap]

theorem sKP_nat {π Y P : Tm} (hlt : ltB (.K 1) π = false) (n : Nat) (hγ : WNF (gKP π Y P n)) :
    (sKP π Y P).nat n = .Psi (gKP π Y P n) π Y := by
  have hd : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  have hsc : startCut π (.K 1) (.idx π Y) [] (.K 1) (info (.K 1)).seq .zero P = false := startCut_noseed rfl
  simp only [sKP, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
  rw [gKP_argOf hγ]

/-- `Ξ_1(b) < Ψ^γ_{Ξ_1(q)}(Y)`（`b < q`、`b ∈ C(q, Ξ_1(q))`、`b ∈ C(Y, Ψ)`） -/
theorem xi1_lt_psi_q {b γ Y q : Tm} (hq : WNF (.Psi γ (.Xi 1 q) Y)) (hxF : WNF (.Xi 1 b))
    (hbq : Lt b q) (hbπC : inC b q (.Xi 1 q) = true)
    (hbC : inC b Y (.Psi γ (.Xi 1 q) Y) = true) :
    Lt (.Xi 1 b) (.Psi γ (.Xi 1 q) Y) := by
  have hπF : WNF (.Xi 1 q) := hq.psi.piF
  have hne : b ≠ q := fun e => by
    rw [e] at hbq
    exact Lt.irrefl _ hbq
  have hxπ : Lt (.Xi 1 b) (.Xi 1 q) := (lt_xi_xi0 hne).mpr (Or.inl ⟨hbq, hbπC⟩)
  rcases triY hxF hq with h | h | h
  · exact h
  · cases h
  · exfalso
    rcases (lt_psi_xiY (show lev (Tm.Xi 1 q) = 1 from rfl)).mp h with h' | ⟨-, hn⟩
    · exact not_lt_of_leY hπF hxF (le_of_ne_gtY hπF hxF h') hxπ
    · rw [hbC] at hn
      cases hn

theorem xi1q_facts {q : Tm} (hπF : WNF (.Xi 1 q)) :
    Lt (.Xi 1 q) (.K 1) ∧ ltB (.K 1) (.Xi 1 q) = false := by
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hπK : Lt (.Xi 1 q) (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
  exact ⟨hπK, Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF hK hπK (ltB_iff.mp h)⟩

/-- 種つきの `K_1` の塔の閉じた形：`γ_0 = P`、`γ_{n+1} = t[n]`（目標 `Ξ_1(q)`、`K_1 ≤ q`、`P < Ξ_1(q)`） -/
theorem sKP_form {q Y P : Tm} (hπF : WNF (.Xi 1 q)) (hKq : Le (.K 1) q) (hPF : WNF P)
    (hPπ : Lt P (.Xi 1 q)) (hW : ∀ n, WNF ((sKP (.Xi 1 q) Y P).nat n)) :
    ∀ n, WNF (gKP (.Xi 1 q) Y P n) ∧ gKP (.Xi 1 q) Y P (n + 1) = (sKP (.Xi 1 q) Y P).nat n := by
  obtain ⟨hπK, hlt⟩ := xi1q_facts hπF
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hqF : WNF q := hπF.xi.2.1
  -- 塔の 1 段：`γ < Ξ_1(q)`、`Ψ^γ_π(Y)` が標準形なら値の帰還が勝つ
  have hstep : ∀ k, WNF (gKP (.Xi 1 q) Y P k) → Lt (gKP (.Xi 1 q) Y P k) (.Xi 1 q) →
      WNF (.Psi (gKP (.Xi 1 q) Y P k) (.Xi 1 q) Y) →
      gKP (.Xi 1 q) Y P (k + 1) = .Psi (gKP (.Xi 1 q) Y P k) (.Xi 1 q) Y := by
    intro k hγF hγπ h1
    rw [gKP_succ k hγF]
    have hγK : Lt (gKP (.Xi 1 q) Y P k) (.K 1) := lt_transY hγF hπF hK hγπ hπK
    have hγq : Lt (gKP (.Xi 1 q) Y P k) q := lt_of_lt_of_leY hγF hK hqF hγK hKq
    have hqK : Lt (.Psi (gKP (.Xi 1 q) Y P k) (.Xi 1 q) Y) (.K 1) :=
      lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    by_cases hγ0 : gKP (.Xi 1 q) Y P k = .zero
    · have hc : col (.K 1) (gKP (.Xi 1 q) Y P k) k = .Xi 1 .one := by
        show (if gKP (.Xi 1 q) Y P k = .zero then Tm.Xi 1 .one
          else if leB (gKP (.Xi 1 q) Y P k) (succK 1) = true then .Xi 1 (gKP (.Xi 1 q) Y P k)
          else virtK 1 k) = _
        rw [ite_eq_left hγ0]
      have h1K : Lt .one (.K 1) := lt_of_lev_lt' (by simp only [lev]; omega)
      have h1q : Lt .one q := lt_of_lt_of_leY WNF.one hK hqF h1K hKq
      have hq1 := xi1_lt_psi_q h1 (wnf_xi_one (Nat.le_refl 1)) h1q (inC_one _ _) (inC_one _ _)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
    · have hγS : Lt (gKP (.Xi 1 q) Y P k) (succK 1) := by
        have hl := (lt_K_iffY hγF (Nat.le_refl 1)).mp hγK
        exact lt_of_lev_lt' (by simp only [succK, lev]; omega)
      have hc : col (.K 1) (gKP (.Xi 1 q) Y P k) k = .Xi 1 (gKP (.Xi 1 q) Y P k) := by
        show (if gKP (.Xi 1 q) Y P k = .zero then Tm.Xi 1 .one
          else if leB (gKP (.Xi 1 q) Y P k) (succK 1) = true then .Xi 1 (gKP (.Xi 1 q) Y P k)
          else virtK 1 k) = _
        rw [ite_eq_right hγ0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr hγS)))]
      have hxF : WNF (.Xi 1 (gKP (.Xi 1 q) Y P k)) :=
        wnf_xi_mk (Nat.le_refl 1) hγF hγ0 (ne_gt_of_le (Or.inr hγS)) (WFY.inC_of_ltY _ hγF hK hγK)
      have hγt := idx_lt_psi h1 hγπ
      have hq1 := xi1_lt_psi_q h1 hxF hγq (WFY.inC_of_ltY _ hγF hπF hγπ) (WFY.inC_of_ltY _ hγF h1 hγt)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gKP (.Xi 1 q) Y P 0) := hPF
    refine ⟨h0F, ?_⟩
    have h0 := hW 0
    rw [sKP_nat hlt 0 h0F] at h0 ⊢
    exact hstep 0 h0F hPπ h0
  | succ n ih =>
    obtain ⟨hnF, he⟩ := ih
    have hγF : WNF (gKP (.Xi 1 q) Y P (n + 1)) := he ▸ hW n
    refine ⟨hγF, ?_⟩
    have h1 := hW (n + 1)
    rw [sKP_nat hlt (n + 1) hγF] at h1 ⊢
    have hγπ : Lt (gKP (.Xi 1 q) Y P (n + 1)) (.Xi 1 q) := by
      rw [he, sKP_nat hlt n hnF]
      exact lt_psi_targetY ((sKP_nat hlt n hnF) ▸ hW n)
    exact hstep (n + 1) hγF hγπ h1

/-- 種つきの `K_1` の塔の梯子：最初の段の添字の区間の下界 `LBI P t[0]` から、全ての段 -/
theorem lbi_sKP {q X P : Tm} (ht : WNF (.Psi .zero (.Xi 1 q) X)) (hKq : Le (.K 1) q) (hPF : WNF P)
    (hPπ : Lt P (.Xi 1 q))
    (he : (info (.Psi .zero (.Xi 1 q) X)).seq = sKP (.Xi 1 q) (pred X) P)
    (hd : dom (.Psi .zero (.Xi 1 q) X) = .omega)
    (hL0 : LBI P ((sKP (.Xi 1 q) (pred X) P).nat 0)) :
    ∀ n, LBI ((sKP (.Xi 1 q) (pred X) P).nat n) ((sKP (.Xi 1 q) (pred X) P).nat (n + 1)) := by
  have hπF := ht.psi.piF
  obtain ⟨-, hlt⟩ := xi1q_facts hπF
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sKP (.Xi 1 q) (pred X) P).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sKP_form hπF hKq hPF hPπ hW
  have hnat : ∀ n, (sKP (.Xi 1 q) (pred X) P).nat n =
      .Psi (gKP (.Xi 1 q) (pred X) P n) (.Xi 1 q) (pred X) := fun n => sKP_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sKP (.Xi 1 q) (pred X) P).nat n) ((sKP (.Xi 1 q) (pred X) P).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  have hzπ : ∀ n, Lt (gKP (.Xi 1 q) (pred X) P n) (.Xi 1 q) := by
    intro n
    cases n with
    | zero => exact hPπ
    | succ k =>
      rw [(hF k).2, hnat k]
      exact lt_psi_targetY (hnat k ▸ hW k)
  have step : ∀ n, LBI (gKP (.Xi 1 q) (pred X) P n) ((sKP (.Xi 1 q) (pred X) P).nat n) →
      LBI ((sKP (.Xi 1 q) (pred X) P).nat n) ((sKP (.Xi 1 q) (pred X) P).nat (n + 1)) := by
    intro n hL
    have hR := hRn n
    have hy'e : (sKP (.Xi 1 q) (pred X) P).nat (n + 1) =
        .Psi ((sKP (.Xi 1 q) (pred X) P).nat n) (.Xi 1 q) (pred X) := by
      rw [hnat (n + 1), (hF n).2]
    have hyF := hW n
    have hy'F := hW (n + 1)
    rw [hy'e] at hR hy'F ⊢
    generalize hyy : (sKP (.Xi 1 q) (pred X) P).nat n = y at hR hy'F hL hyF ⊢
    rw [hnat n] at hyy
    subst hyy
    exact lbi_idx hyF hy'F (fun c e => by cases e) (idx_lt_psi hyF (hzπ n)) (lt_psi_targetY hyF) hR
      (fun d hdF hyd => WFY.inC_of_ltY _ hyF hdF hyd) hL
  intro n
  induction n with
  | zero => exact step 0 hL0
  | succ k ih =>
    refine step (k + 1) ?_
    rw [(hF k).2]
    exact ih


/-! ### 種の段 -/

/-- 後者の引数の種 `P = Ψ^ξ_π(X - 1)` からの区間の正則項の性質：`(P, z]`（`z < t`）の正則項 `w` は `P < base w`
    （`base w ≤ P` なら `P` に目標 `w` の崩壊があり、`w` は `t` の部分項、`gp_succ` の隙間で `w < P`） -/
theorem regLB_seed {π X ξ z : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hp0 : WNF (.Psi .zero π (pred X))) (hP : WNF (.Psi ξ π (pred X)))
    (hξs : ∀ u, u ∈ subs ξ → IsXM u → u ∈ subs π)
    (hzF : WNF z) (hzt : Lt z (.Psi .zero π X)) : RegLB (.Psi ξ π (pred X)) z := by
  intro w hw hreg h1 h2
  obtain ⟨r, hbe, hbF⟩ : ∃ r, base w = .Psi .zero w (sc r) ∧ WNF (.Psi .zero w (sc r)) := by
    rcases hreg with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs'⟩
    · exact ⟨q, rfl, wnf_base_xi hw⟩
    · exact ⟨a, rfl, wnf_base_psi hw hs'⟩
  rw [hbe]
  refine Classical.byContradiction fun hn => ?_
  have hle : Le (.Psi .zero w (sc r)) (.Psi ξ π (pred X)) := le_of_not_ltY hP hbF hn
  obtain ⟨s, a, hm, -⟩ := above_coll hbF _ (Nat.le_refl _) hP h1 hle
  have hwP : w ∈ subs (.Psi ξ π (pred X)) := subs_trans hm (subs_psi_p (self_mem_subs w))
  have hXw : IsXM w := hreg
  have hwt : w ∈ subs (.Psi .zero π X) := by
    simp only [subs, List.mem_cons, List.mem_append] at hwP
    rcases hwP with e | (h | h) | h
    · rw [e] at h1
      exact absurd h1 (Lt.irrefl _)
    · exact subs_psi_p (hξs w h hXw)
    · exact subs_psi_p h
    · have h' : w ∈ subs (ofSummands (summands X).dropLast) := h
      obtain ⟨x, hx, hwx⟩ := xm_subs_ofSummands _ h' hXw
      exact subs_psi_a (subs_trans (mem_subs_of_mem_summands (List.dropLast_subset _ hx)) hwx)
  have hwT : Lt w (.Psi .zero π X) := lt_of_le_of_ltY hw hzF ht h2 hzt
  have hne : w ≠ .Psi .zero π X := fun e => by
    rw [e] at hwT
    exact Lt.irrefl _ hwT
  have hle0 : Le (.Psi .zero π (pred X)) (.Psi ξ π (pred X)) := by
    by_cases hξ0 : ξ = .zero
    · rw [hξ0]
      exact Or.inl rfl
    · exact Or.inr (psi0_lt_idx hp0 hP hξ0)
  have hG := gp_succ ht hs hp0 hP rfl hle0
  exact Lt.asymmY hP hw h1 (hG w hwt hne hwT)

/-- 種の段：`P = Ψ^{K_1}_π(X - 1)`、`π = Ξ_1(K_1 + 1)` のとき `LBI(P, Ψ^P_π(X - 1))`
    （鎖の端の添字は `(K_1, P]` に入れないので端の下界は空、第 4 の場合は `K_1 ≤ K_{lev π}` で除外） -/
theorem lbi_seed_idx {X : Tm} (ht : WNF (.Psi .zero (.Xi 1 (.plus (.K 1) .one)) X)) (hs : isSucc X = true)
    (hp0 : WNF (.Psi .zero (.Xi 1 (.plus (.K 1) .one)) (pred X)))
    (hPF : WNF (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)))
    (hy'F : WNF (.Psi (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)) (.Xi 1 (.plus (.K 1) .one)) (pred X)))
    (hy't : Lt (.Psi (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)) (.Xi 1 (.plus (.K 1) .one)) (pred X))
      (.Psi .zero (.Xi 1 (.plus (.K 1) .one)) X)) :
    LBI (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X))
      (.Psi (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)) (.Xi 1 (.plus (.K 1) .one)) (pred X)) := by
  have hPπ := lt_psi_targetY hPF
  have hπF := hPF.psi.piF
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hπK : Lt (.Xi 1 (.plus (.K 1) .one)) (.K 1) := (xi1q_facts hπF).1
  refine lbi_idx_core hPF hy'F (fun c e => by cases e) (by intro e; cases e)
    (regLB_seed ht hs hp0 hPF (fun u hu hX => by
        simp only [subs, List.mem_singleton] at hu
        subst hu
        rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e) hy'F hy't)
    (fun d hdF hyd => WFY.inC_of_ltY _ hPF hdF hyd) (idxC4_of_le_K hPF (Or.inl rfl)) ?_
  intro ζ₀ hk _ hKζ hζP
  exfalso
  have hζF := hk.psi.xiF
  have hPK : Lt (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)) (.K 1) := lt_transY hPF hπF hK hPπ hπK
  exact not_lt_of_leY hζF hPF hζP (lt_transY hPF hK hζF hPK hKζ)

/-- `SuccIdxRest` のうち、目標が `Ξ_1(K_1 + 1)` の場合を除いたもの -/
def SuccIdxRest2 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    π ≠ .Xi 1 (.K 1) → π ≠ .Xi 1 (.plus (.K 1) .one) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest_of (h : SuccIdxRest2) : SuccIdxRest := by
  intro π X s ht hs hval hmi hπ1 hcase he hsub
  by_cases hπ : π = .Xi 1 (.plus (.K 1) .one)
  · subst hπ
    have hπF := ht.psi.piF
    obtain ⟨hπK, hlt⟩ := xi1q_facts hπF
    have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
    have hμs : isSucc (mi (Tm.Xi 1 (.plus (.K 1) .one))) = true := by decide
    rcases hcase with ⟨-, pre, R, r, hsp, hmk⟩ | ⟨hns, -⟩
    · -- `μ = K_1 + 1`：`pre = []`、`R = K_1`、種 `P = Ψ^{K_1}_π(X - 1)`
      have hleB : leB (Tm.Xi 1 (.plus (.K 1) .one)) (.K 1) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hπK))
      have hsp' : splitPosD (.Xi 1 (.plus (.K 1) .one)) [(.K 1, (info (.K 1)).seq)] = some (pre, R, r) := hsp
      simp only [splitPosD, List.takeWhile, hleB, List.getLast?_singleton, List.dropLast_singleton,
        List.map_nil, Option.some.injEq, Prod.mk.injEq] at hsp'
      obtain ⟨rfl, rfl, rfl⟩ := hsp'
      have hpμ : pred (mi (Tm.Xi 1 (.plus (.K 1) .one))) = .K 1 := rfl
      rw [hpμ] at hmk
      have C := mctx_succ ht hs hval
      have hPF : WNF (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)) := by
        have hμF := C.hμF
        have hsμ : isSucc (mi (Tm.Xi 1 (.plus (.K 1) .one))) = true := hμs
        have := C.nfI (wnf_pred hμF) (pred_lt hμF hsμ) (by intro e; cases e)
          (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
        rwa [hpμ] at this
      have hPπ := lt_psi_targetY hPF
      have hPK : Lt (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)) (.K 1) := lt_transY hPF hπF hK hPπ hπK
      rw [mkApp_idx (Or.inr (ltB_iff.mpr hPK))] at hmk
      have hs1 : s = sKP (.Xi 1 (.plus (.K 1) .one)) (pred X) (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X)) :=
        (Option.some.inj hmk).symm
      subst hs1
      refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero (.Xi 1 (.plus (.K 1) .one)) X) = .omega := by
        show (info _).seq.dom = _
        rw [he]
        exact hd
      have hKq : Le (.K 1) (.plus (.K 1) .one) :=
        Or.inr ((lt_prin_plus_iffY hK rfl hπF.xi.2.1).mpr (Or.inl rfl))
      have hI := seqI_dom_nat ht hd'
      have h0 := (hI.1.good 0)
      rw [he, sKP_nat hlt 0 hPF] at h0
      have hL0 : LBI (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X))
          ((sKP (.Xi 1 (.plus (.K 1) .one)) (pred X) (.Psi (.K 1) (.Xi 1 (.plus (.K 1) .one)) (pred X))).nat 0) := by
        rw [sKP_nat hlt 0 hPF]
        exact lbi_seed_idx ht hs C.hw0 hPF h0.1 h0.2.1
      exact lbi_sKP ht hKq hPF hPπ he hd' hL0 n
    · exact absurd hμs hns
  · exact h π X s ht hs hval hmi hπ1 hπ hcase he hsub

/-- 全体の帰着（目標 `Ξ_1(K_1 + 1)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves20 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest2)
    (hSA : SuccAppRest6) (hSD : SuccDeadRest) (hSI : SuccIdxRest2) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves19 hI hD hS hSA hSD (succIdxRest_of hSI) hSM hFS hFL hFM

end RTKA.Fund
