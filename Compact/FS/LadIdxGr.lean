import Compact.FS.LadFloorM

/-! Mahlo 添字の塔：`Ξ_m` について閉じた目標 `π`（`XiCl m π`）で `mi π = pre ⊕ K_m ⊕ rest`
（`pre` は `K_m` の並び、`rest ≠ []` の加数は目標未満、`mi π` は後者）。`LadIdx5M` の `Ξ_m(q)` の場合を、
Mahlo 型の目標 `Ψ^{K_1 + 2}_{Ξ_1(K_1 + 3)}(K_1 + 4)` などを含む一般の目標に広げる。

* `xm_subs_mi`：`mi π` の `Ξ`・Mahlo 型の部分項は `π` の部分項。
* `lbi_seed_idxGrG`：種の段 `LBI(P, Ψ^{pre ⊕ P}_π(X - 1))`（`P = Ψ^{mi π - 1}_π(X - 1)`）。
* `SuccIdxRest10`・`succIdxRest9_of`・`ladderLB_of_leaves60`。 -/

namespace RTKA.Fund

open Tm W

/-- `mi π` の `Ξ`・Mahlo 型の部分項は `π` の部分項 -/
theorem xm_subs_mi {π u : Tm} (h : u ∈ subs (mi π)) (hX : IsXM u) : u ∈ subs π := by
  cases π with
  | Xi m p => exact subs_xi h
  | Psi ζ ρ a => exact subs_psi_s h
  | Om c =>
    simp only [mi, subs, List.mem_singleton] at h
    subst h
    rcases hX with ⟨m', q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | zero =>
    simp only [mi, subs, List.mem_singleton] at h
    subst h
    rcases hX with ⟨m', q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | one =>
    simp only [mi, subs, List.mem_singleton] at h
    subst h
    rcases hX with ⟨m', q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | K n =>
    simp only [mi, subs, List.mem_singleton] at h
    subst h
    rcases hX with ⟨m', q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | plus a b =>
    simp only [mi, subs, List.mem_singleton] at h
    subst h
    rcases hX with ⟨m', q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e

/-- `Ξ_m` について閉じた `κ` を目標とする Mahlo 型の `Ψ^ζ_κ(γ)`（`ζ ≠ 0`）も `Ξ_m` について閉じる
    （`xiCl_psi` の入れ子への一般化） -/
theorem xiCl_psiG {m : Nat} {ζ κ γ : Tm} (hκ : XiCl m κ) (hπ : WNF (.Psi ζ κ γ)) (hζ : ζ ≠ .zero) :
    XiCl m (.Psi ζ κ γ) where
  hm := hκ.hm
  hπF := hπ
  hπt := Or.inr (Or.inr ⟨ζ, κ, γ, rfl, hζ⟩)
  hπO := fun c e => by cases e
  hπK := lt_transY hπ hκ.hπF (WNF.K' hκ.hm) (lt_psi_targetY hπ) hκ.hπK
  hlev := hκ.hlev
  hcl := by
    intro A hxF hA
    have hκF := hκ.hπF
    have hAF : WNF A := hxF.xi.2.1
    have hμF : WNF (mi κ) := WFY.WNF.mi hκF
    -- `Ξ_m(A) < κ`
    have hAκ : Lt (.Xi m A) κ := by
      refine hκ.hcl A hxF ?_
      rcases hA with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · -- `A < ζ < mi κ`、`A ∈ C(ζ, π) ⊆ C(mi κ, κ)`
        refine Or.inr ⟨lt_transY hAF hπ.psi.xiF hμF h1 hπ.psi.mlt, ?_⟩
        exact inC_mono_d hπ hκF (Or.inr (lt_psi_targetY hπ)) hAF
          (inC_mono A ζ _ (mi κ) _ h2 (fun v _ hv => hv) fun v hv hvζ =>
            lt_transY (hAF.of_mem_subs hv) hπ.psi.xiF hμF hvζ hπ.psi.mlt)
    have hAC : inC A γ (.Psi ζ κ γ) = true := by
      rcases hA with rfl | ⟨h1, h2⟩
      · exact inC_one _ _
      · exact inC_mono A ζ _ γ _ h2 (fun v _ hv => hv) fun v hv hvζ =>
          lt_of_lt_of_leY (hAF.of_mem_subs hv) hπ.psi.xiF hπ.psi.aF hvζ
            (le_of_ne_gtY hπ.psi.xiF hπ.psi.aF hπ.psi.le)
    exact xm_lt_psi_qG hκ hπ hxF hAκ hAC

/-- 種の段（`Ξ_m` について閉じた目標、一般の `rest`）：`mi π = pre ⊕ K_m ⊕ rest`、`P = Ψ^{mi π - 1}_π(X - 1)` のとき
    `LBI(P, Ψ^{pre ⊕ P}_π(X - 1))`（鎖の端の添字は `(mi π - 1, pre ⊕ P]` に入れないので空） -/
theorem lbi_seed_idxGrG {m : Nat} {π q X : Tm} {pre rest : List Tm} (hXc : XiCl m π) (hmq : mi π = q)
    (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true) (hp0 : WNF (.Psi .zero π (pred X)))
    (hsq : summands q = pre ++ .K m :: rest) (hr0 : rest ≠ []) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hrest : ∀ s, s ∈ rest → Lt s π)
    (hPF : WNF (.Psi (pred q) π (pred X)))
    (hy'F : WNF (.Psi (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) π (pred X)))
    (hy't : Lt (.Psi (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) π (pred X))
      (.Psi .zero π X)) :
    LBI (.Psi (pred q) π (pred X))
      (.Psi (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) π (pred X)) := by
  subst hmq
  have hπF := ht.psi.piF
  have hm := hXc.hm
  have hqF : WNF (mi π) := WFY.WNF.mi hXc.hπF
  obtain ⟨hπK, -⟩ := xmq_factsG hXc
  have hK : WNF (.K m) := WNF.K' hm
  have hPπ := lt_psi_targetY hPF
  have hPK : Lt (.Psi (pred (mi π)) π (pred X)) (.K m) := lt_transY hPF hπF hK hPπ hπK
  have hNq : NFL (pre ++ .K m :: rest) := hsq ▸ nfl_summands hqF
  have hN : NFL (pre ++ [.K m]) := by
    have : NFL ((pre ++ [.K m]) ++ rest) := by simpa using hNq
    exact nfl_append_left this
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hpqF := wnf_pred hqF
  have hsp : summands (pred (mi π)) = pre ++ .K m :: rest.dropLast := by
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hqF) x (List.dropLast_subset _ hx), hsq,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil hr0]
  have hle : Le (oadd (ofSummands pre) (.K m)) (pred (mi π)) := top_le hpqF hsp
  have hKB : KBm m (pred (mi π)) := fun u hu => by
    rw [hsp] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (hpreK u hu)
    · rcases List.mem_cons.mp hu with e | hu
      · exact Or.inl e
      · have huq := hrest u (List.dropLast_subset _ hu)
        have huF : WNF u := hqF.of_mem_subs (mem_subs_of_mem_summands (by
          rw [hsq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.dropLast_subset _ hu))))
        exact Or.inr (lt_transY huF hπF hK huq hπK)
  have hz'sum := (kbm_oadd_pre hm hpreK hpreN hPF hPK).2
  refine lbi_idx_core hPF hy'F hXc.hπO ?_ ?_ ?_ (idxC4_of_KBm hm hPF hXc.hlev hKB) ?_
  · intro e
    have h0 : summands (oadd (ofSummands pre) (.Psi (pred (mi π)) π (pred X))) = [] := by
      rw [e]
      rfl
    rw [hz'sum, summands_principal rfl] at h0
    simp at h0
  · exact regLB_seed ht hs hp0 hPF (fun u hu hX => xm_subs_mi (xm_subs_pred hu hX) hX) hy'F hy't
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
    have hlt : Lt (oadd (ofSummands pre) (.Psi (pred (mi π)) π (pred X))) (pred (mi π)) :=
      lt_of_lt_of_leY (wnf_oadd hpreF hPF) (wnf_oadd hpreF hK) hpqF (oadd_lt_oadd hpreF hPF hK hPK) hle
    exact not_lt_of_leY hζF (wnf_oadd hpreF hPF) h2 (lt_transY (wnf_oadd hpreF hPF) hpqF hζF hlt h1)

/-- `SuccIdxRest9` のうち、`Ξ_m` について閉じた目標 `π` で `mi π = pre ⊕ K_m ⊕ rest`（`pre` は `K_m` の並び、
    `rest ≠ []` の加数は目標未満、`mi π` は後者）の場合も除いたもの -/
def SuccIdxRest10 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ¬ (∃ (m : Nat) (q : Tm) (pre rest : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands q = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc q = true) →
    ¬ (∃ q γ, π = .Psi (.K 1) (.Xi 1 q) γ ∧ Le (.K 1) q) →
    ¬ (∃ (m : Nat) (q q' γ : Tm) (pre : List Tm), π = .Psi q (.Xi m q') γ ∧ Le (.K m) q' ∧
      (∀ s, s ∈ pre → s = .K m) ∧ (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    ¬ (∃ (m : Nat) (pre rest : List Tm), XiCl m π ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands (mi π) = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc (mi π) = true) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest9_of (h : SuccIdxRest10) : SuccIdxRest9 := by
  intro π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hcase he hsub
  by_cases hc : ∃ (m : Nat) (pre rest : List Tm), XiCl m π ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands (mi π) = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc (mi π) = true
  · obtain ⟨m, pre, rest, hXc, hpreK, hsq, hr0, hrest, hsμ⟩ := hc
    have hπF := ht.psi.piF
    have hm := hXc.hm
    have hqF : WNF (mi π) := WFY.WNF.mi hπF
    obtain ⟨hπK, hlt⟩ := xmq_factsG hXc
    have hK : WNF (.K m) := WNF.K' hm
    have hleB : leB π (.K m) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hπK))
    have hKm : Tm.K m ∈ summands (mi π) := by rw [hsq]; exact List.mem_append_right _ List.mem_cons_self
    have hKq : Le (.K m) (mi π) := summand_le hqF hKm
    have hNq : NFL (pre ++ .K m :: rest) := hsq ▸ nfl_summands hqF
    have hN : NFL (pre ++ [.K m]) := by
      have : NFL ((pre ++ [.K m]) ++ rest) := by simpa using hNq
      exact nfl_append_left this
    rcases hcase with ⟨-, pre', R, r, hsp, hmk⟩ | ⟨hns, -⟩
    · have hdl : (info (mi π)).sums.dropLast =
          ((pre ++ [Tm.K m]) ++ rest.dropLast).map fun s => (s, (info s).seq) := by
        rw [sums_eq (mi π), ← List.map_dropLast, hsq,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil hr0]
        simp
      have hall : ∀ x, x ∈ pre ++ [.K m] → x = .K m := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hpreK x hx
        · exact List.mem_singleton.mp hx
      have hrB : ∀ x, x ∈ rest.dropLast → leB π x = false := fun x hx => by
        have hxq := hrest x (List.dropLast_subset _ hx)
        have hxF : WNF x := hqF.of_mem_subs (mem_subs_of_mem_summands (by
          rw [hsq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.dropLast_subset _ hx))))
        cases e : leB π x with
        | false => rfl
        | true => exact absurd hxq (not_lt_of_leY hπF hxF (le_of_ne_gtY hπF hxF (leB_iff.mp e)))
      have hsp' : splitPosD π (((pre ++ [Tm.K m]) ++ rest.dropLast).map fun s => (s, (info s).seq)) =
          some (pre', R, r) := by
        rw [← hdl]
        exact hsp
      unfold splitPosD at hsp'
      rw [takeWhile_Km_rest hleB _ hall _ hrB] at hsp'
      simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, List.dropLast_concat, Option.some.injEq, Prod.mk.injEq] at hsp'
      obtain ⟨hp', rfl, rfl⟩ := hsp'
      have hpre' : pre' = pre := by
        rw [← hp', List.map_map]
        exact List.map_id'' (fun _ => rfl) pre
      subst hpre'
      have C := mctx_succ ht hs hval
      have hPF : WNF (.Psi (pred (mi π)) π (pred X)) :=
        C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hsμ) hmi (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
      have hPπ := lt_psi_targetY hPF
      have hPK : Lt (.Psi (pred (mi π)) π (pred X)) (.K m) := lt_transY hPF hπF hK hPπ hπK
      have hmk' : mkApp π (.idx π (pred X)) pre' (.K m) (info (.K m)).seq
          (.Psi (pred (mi π)) π (pred X)) .zero = some s := hmk
      rw [mkApp_idx (Or.inr (ltB_iff.mpr hPK))] at hmk'
      have hs1 : s = sKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X)) :=
        (Option.some.inj hmk').symm
      subst hs1
      refine ladL_of_nat fun hd n => ?_
      have hd2 : dom (.Psi .zero π X) = .omega := by
        show (info (Tm.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      have hI := seqI_dom_nat ht hd2
      have h0 := hI.1.good 0
      have hab0 : oadd (base (.K m)) (.Psi (pred (mi π)) π (pred X)) = .Psi (pred (mi π)) π (pred X) := by
        by_cases hm1 : m ≤ 1
        · have e : base (.K m) = .zero := by simp [base, hm1]
          rw [e]
          exact zero_oadd hPF
        · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
          rw [e]
          exact oadd_absorb rfl (WNF.K' (by omega)) hPF rfl
            (bot_ltY rfl (by simp [lev, hXc.hlev]; omega) rfl rfl hPF)
      rw [he, sKGm_nat hlt 0 hPF] at h0
      rw [show gKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X)) 0 =
        .Psi (pred (mi π)) π (pred X) from rfl, hab0] at h0
      have hL0 : LBI (oadd (base (.K m)) (.Psi (pred (mi π)) π (pred X)))
          ((sKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X))).nat 0) := by
        rw [sKGm_nat hlt 0 hPF, show gKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X)) 0 =
          .Psi (pred (mi π)) π (pred X) from rfl, hab0]
        exact lbi_seed_idxGrG hXc rfl ht hs C.hw0 hsq hr0 hpreK hrest hPF h0.1 h0.2.1
      exact lbi_sKGmG hXc rfl ht hKq hN hpreK hPF hPπ he hd2 hL0 n
    · exact absurd hsμ hns
  · exact h π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hc hcase he hsub

/-- 全体の帰着（`Ξ_m` について閉じた目標の `K_m ⊕ rest` の添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves60 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest10) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves59 hI hD hS hSA hSD (succIdxRest9_of hSI) hSM hFS hFL hFM

/-! ### 入れ子の目標を含む `K_m` の塔（`mi π = pre ⊕ K_m`、`pre ⊕ K_m ⊕ 1`） -/

/-- `SuccIdxRest10` のうち、`Ξ_m` について閉じた一般の目標 `π`（入れ子の Mahlo 型を含む）で
    `mi π = pre ⊕ K_m` または `pre ⊕ K_m ⊕ 1`（`pre` は `K_m` の並び）の場合も除いたもの -/
def SuccIdxRest11 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ¬ (∃ (m : Nat) (q : Tm) (pre rest : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands q = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc q = true) →
    ¬ (∃ q γ, π = .Psi (.K 1) (.Xi 1 q) γ ∧ Le (.K 1) q) →
    ¬ (∃ (m : Nat) (q q' γ : Tm) (pre : List Tm), π = .Psi q (.Xi m q') γ ∧ Le (.K m) q' ∧
      (∀ s, s ∈ pre → s = .K m) ∧ (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    ¬ (∃ (m : Nat) (pre rest : List Tm), XiCl m π ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands (mi π) = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc (mi π) = true) →
    ¬ (∃ (m : Nat) (pre : List Tm), XiCl m π ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands (mi π) = pre ++ [.K m] ∨ summands (mi π) = pre ++ [.K m, .one])) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest10_of (h : SuccIdxRest11) : SuccIdxRest10 := by
  intro π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hcase he hsub
  by_cases hc : ∃ (m : Nat) (pre : List Tm), XiCl m π ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands (mi π) = pre ++ [.K m] ∨ summands (mi π) = pre ++ [.K m, .one])
  · obtain ⟨m, pre, hXc, hpreK, hsq⟩ := hc
    have hπF := ht.psi.piF
    have hm := hXc.hm
    have hqF : WNF (mi π) := WFY.WNF.mi hπF
    obtain ⟨hπK, hlt⟩ := xmq_factsG hXc
    have hK : WNF (.K m) := WNF.K' hm
    have hleB : leB π (.K m) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hπK))
    have hKm : Tm.K m ∈ summands (mi π) := by
      rcases hsq with hsq | hsq <;> rw [hsq] <;> simp
    have hKq : Le (.K m) (mi π) := summand_le hqF hKm
    rcases hsq with hsq | hsq
    · -- `mi π = pre ⊕ K_m`（極限）：種なし
      have hN : NFL (pre ++ [.K m]) := hsq ▸ nfl_summands hqF
      have hns : ¬ isSucc (mi π) = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
      · exact absurd hsμ hns
      · have hpre : preT (info (mi π)).sums = pre := by
          rw [preT_info, hsq]
          simp
        have hR : lastT (info (mi π)).sums = .K m := by
          rw [lastT_info, hsq]
          simp
        have hr : lastS (info (mi π)).sums = (info (.K m)).seq := by
          rw [lastS_coh (coh_sums (mi π)), hR]
        rw [hpre, hR, hr, mkApp_idx_zero] at hse
        have hs1 : s = sKGm m π (pred X) pre .zero := hse
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        have hd2 : dom (.Psi .zero π X) = .omega := by
          show (info (Tm.Psi .zero π X)).seq.dom = _
          rw [he]
          exact hd
        have hI := seqI_dom_nat ht hd2
        have h0 := hI.1.good 0
        rw [he] at h0
        have hL0 : LBI (oadd (base (.K m)) .zero) ((sKGm m π (pred X) pre .zero).nat 0) := by
          rw [oadd_zero]
          have h0π : Lt ((sKGm m π (pred X) pre .zero).nat 0) π :=
            lt_transY h0.1 ht hπF h0.2.1 (lt_psi_targetY ht)
          have h0K : Lt ((sKGm m π (pred X) pre .zero).nat 0) (.K m) :=
            lt_transY h0.1 hπF hK h0π hπK
          exact lbi_baseK hm h0.1 h0K
        have hπ0 : π ≠ .zero := fun e => by
          rcases hXc.hπt with ⟨c, h, -⟩ | ⟨m', q', h⟩ | ⟨s', ρ', a', h, -⟩ <;> rw [e] at h <;> cases h
        exact lbi_sKGmG hXc rfl ht hKq hN hpreK WNF.zero (zero_lt hπ0) he hd2 hL0 n
    · -- `mi π = pre ⊕ K_m ⊕ 1`（後者）：種 `P = Ψ^{mi π - 1}_π(X - 1)`
      have hNq : NFL (pre ++ [.K m, .one]) := hsq ▸ nfl_summands hqF
      have hN : NFL (pre ++ [.K m]) := by
        have : NFL ((pre ++ [.K m]) ++ [.one]) := by simpa using hNq
        exact nfl_append_left this
      have hsμ : isSucc (mi π) = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨-, pre', R, r, hsp, hmk⟩ | ⟨hns, -⟩
      · have hdl : (info (mi π)).sums.dropLast = (pre ++ [Tm.K m]).map fun s => (s, (info s).seq) := by
          rw [sums_eq (mi π), ← List.map_dropLast, hsq]
          simp
        have hall : ∀ x, x ∈ pre ++ [.K m] → x = .K m := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hpreK x hx
          · exact List.mem_singleton.mp hx
        have hsp' : splitPosD π ((pre ++ [Tm.K m]).map fun s => (s, (info s).seq)) = some (pre', R, r) := by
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
        have hPF : WNF (.Psi (pred (mi π)) π (pred X)) :=
          C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hsμ) hmi (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
        have hPπ := lt_psi_targetY hPF
        have hPK : Lt (.Psi (pred (mi π)) π (pred X)) (.K m) := lt_transY hPF hπF hK hPπ hπK
        have hmk' : mkApp π (.idx π (pred X)) pre' (.K m) (info (.K m)).seq
            (.Psi (pred (mi π)) π (pred X)) .zero = some s := hmk
        rw [mkApp_idx (Or.inr (ltB_iff.mpr hPK))] at hmk'
        have hs1 : s = sKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X)) :=
          (Option.some.inj hmk').symm
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        have hd2 : dom (.Psi .zero π X) = .omega := by
          show (info (Tm.Psi .zero π X)).seq.dom = _
          rw [he]
          exact hd
        have hI := seqI_dom_nat ht hd2
        have h0 := hI.1.good 0
        have hab0 : oadd (base (.K m)) (.Psi (pred (mi π)) π (pred X)) = .Psi (pred (mi π)) π (pred X) := by
          by_cases hm1 : m ≤ 1
          · have e : base (.K m) = .zero := by simp [base, hm1]
            rw [e]
            exact zero_oadd hPF
          · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
            rw [e]
            exact oadd_absorb rfl (WNF.K' (by omega)) hPF rfl
              (bot_ltY rfl (by simp [lev, hXc.hlev]; omega) rfl rfl hPF)
        rw [he, sKGm_nat hlt 0 hPF] at h0
        rw [show gKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X)) 0 =
          .Psi (pred (mi π)) π (pred X) from rfl, hab0] at h0
        have hL0 : LBI (oadd (base (.K m)) (.Psi (pred (mi π)) π (pred X)))
            ((sKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X))).nat 0) := by
          rw [sKGm_nat hlt 0 hPF, show gKGm m π (pred X) pre' (.Psi (pred (mi π)) π (pred X)) 0 =
            .Psi (pred (mi π)) π (pred X) from rfl, hab0]
          exact lbi_seed_idxGmG hXc rfl ht hs C.hw0 hsq hpreK hPF h0.1 h0.2.1
        exact lbi_sKGmG hXc rfl ht hKq hN hpreK hPF hPπ he hd2 hL0 n
      · exact absurd hsμ hns
  · exact h π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hc hcase he hsub

/-- 全体の帰着（入れ子の目標を含む `K_m` の塔も証明した後の葉） -/
theorem ladderLB_of_leaves61 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest11) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves60 hI hD hS hSA hSD (succIdxRest10_of hSI) hSM hFS hFL hFM

end RTKA.Fund
