import Compact.FS.LadSeedOutR

/-! Mahlo 添字の塔：目標 `Ξ_m(q)`、`q = pre ⊕ K_m ⊕ rest`（`pre` は `K_m` の並び、`rest ≠ []` の加数は目標未満、`q` は後者）。
`LadIdx3M` の後者の場合（`rest = [1]`）の一般化。`q - 1 = pre ⊕ K_m ⊕ rest'` の加数は `K_m` 以下で、`Ξ`・Mahlo 型の
部分項は目標の部分項なので、種の段 `LBI(P, Ψ^{pre ⊕ P}_π(X - 1))`（`P = Ψ^{q-1}_π(X - 1)`）は同じ証明で出る。
`SuccIdxRest7`・`ladderLB_of_leaves41`。 -/

namespace RTKA.Fund

open Tm W

/-- 種の段（一般の `rest`） -/
theorem lbi_seed_idxGr {m : Nat} {q X : Tm} {pre rest : List Tm} (ht : WNF (.Psi .zero (.Xi m q) X))
    (hs : isSucc X = true) (hp0 : WNF (.Psi .zero (.Xi m q) (pred X)))
    (hsq : summands q = pre ++ .K m :: rest) (hr0 : rest ≠ []) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hrest : ∀ s, s ∈ rest → Lt s (.Xi m q))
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
  have hNq : NFL (pre ++ .K m :: rest) := hsq ▸ nfl_summands hqF
  have hN : NFL (pre ++ [.K m]) := by
    have : NFL ((pre ++ [.K m]) ++ rest) := by simpa using hNq
    exact nfl_append_left this
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hpqF := wnf_pred hqF
  have hsp : summands (pred q) = pre ++ .K m :: rest.dropLast := by
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hqF) x (List.dropLast_subset _ hx), hsq,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil hr0]
  have hle : Le (oadd (ofSummands pre) (.K m)) (pred q) := top_le hpqF hsp
  have hKB : KBm m (pred q) := fun u hu => by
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
  refine lbi_idx_core hPF hy'F (fun c e => by cases e) ?_ ?_ ?_ (idxC4_of_KBm hm hPF rfl hKB) ?_
  · intro e
    have h0 : summands (oadd (ofSummands pre) (.Psi (pred q) (.Xi m q) (pred X))) = [] := by
      rw [e]
      rfl
    rw [hz'sum, summands_principal rfl] at h0
    simp at h0
  · exact regLB_seed ht hs hp0 hPF (fun u hu hX => subs_xi (xm_subs_pred hu hX)) hy'F hy't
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
    have hlt : Lt (oadd (ofSummands pre) (.Psi (pred q) (.Xi m q) (pred X))) (pred q) :=
      lt_of_lt_of_leY (wnf_oadd hpreF hPF) (wnf_oadd hpreF hK) hpqF (oadd_lt_oadd hpreF hPF hK hPK) hle
    exact not_lt_of_leY hζF (wnf_oadd hpreF hPF) h2 (lt_transY (wnf_oadd hpreF hPF) hpqF hζF hlt h1)

/-- `K_m` の並びの後に `π` 未満の加数が続く対の並びは、`π ≤ ·` の判定で `K_m` の並びまで残る -/
theorem takeWhile_Km_rest {m : Nat} {π : Tm} (h : leB π (.K m) = true) :
    ∀ (L : List Tm), (∀ x, x ∈ L → x = .K m) → ∀ (rest : List Tm), (∀ s, s ∈ rest → leB π s = false) →
      ((L ++ rest).map fun s => (s, (info s).seq)).takeWhile (fun s => leB π s.1) =
        L.map fun s => (s, (info s).seq)
  | [], _, rest, hr => by
    cases rest with
    | nil => rfl
    | cons a rest' =>
      have ha := hr a List.mem_cons_self
      simp only [List.nil_append, List.map_cons, List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte,
        List.map_nil]
  | a :: l, hL, rest, hr => by
    have ha := hL a List.mem_cons_self
    subst ha
    simp only [List.cons_append, List.map_cons, List.takeWhile_cons, h, ↓reduceIte]
    rw [takeWhile_Km_rest h l (fun x hx => hL x (List.mem_cons_of_mem _ hx)) rest hr]

/-- `SuccIdxRest6` のうち、目標が `Ξ_m(q)`（`q = pre ⊕ K_m ⊕ rest`、`rest ≠ []` の加数は目標未満、`q` は後者）の場合も
    除いたもの -/
def SuccIdxRest7 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ¬ (∃ (m : Nat) (q : Tm) (pre rest : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands q = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc q = true) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest6_of (h : SuccIdxRest7) : SuccIdxRest6 := by
  intro π X s ht hs hval hmi hn1 hπS hcase he hsub
  by_cases hc : ∃ (m : Nat) (q : Tm) (pre rest : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands q = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc q = true
  · obtain ⟨m, q, pre, rest, rfl, hpreK, hsq, hr0, hrest, hsμ⟩ := hc
    have hπF := ht.psi.piF
    have hm := hπF.xi.1
    have hqF : WNF q := hπF.xi.2.1
    obtain ⟨hπK, hlt⟩ := xmq_facts hπF
    have hK : WNF (.K m) := WNF.K' hm
    have hleB : leB (Tm.Xi m q) (.K m) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hπK))
    have hKm : Tm.K m ∈ summands q := by rw [hsq]; exact List.mem_append_right _ List.mem_cons_self
    have hKq : Le (.K m) q := summand_le hqF hKm
    have hNq : NFL (pre ++ .K m :: rest) := hsq ▸ nfl_summands hqF
    have hN : NFL (pre ++ [.K m]) := by
      have : NFL ((pre ++ [.K m]) ++ rest) := by simpa using hNq
      exact nfl_append_left this
    rcases hcase with ⟨-, pre', R, r, hsp, hmk⟩ | ⟨hns, -⟩
    · have hdl : (info q).sums.dropLast = ((pre ++ [Tm.K m]) ++ rest.dropLast).map fun s => (s, (info s).seq) := by
        rw [sums_eq q, ← List.map_dropLast, hsq,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil hr0]
        simp
      have hall : ∀ x, x ∈ pre ++ [.K m] → x = .K m := fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hpreK x hx
        · exact List.mem_singleton.mp hx
      have hrB : ∀ x, x ∈ rest.dropLast → leB (Tm.Xi m q) x = false := fun x hx => by
        have hxq := hrest x (List.dropLast_subset _ hx)
        have hxF : WNF x := hqF.of_mem_subs (mem_subs_of_mem_summands (by
          rw [hsq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.dropLast_subset _ hx))))
        cases e : leB (Tm.Xi m q) x with
        | false => rfl
        | true => exact absurd hxq (not_lt_of_leY hπF hxF (le_of_ne_gtY hπF hxF (leB_iff.mp e)))
      have hsp' : splitPosD (.Xi m q) (((pre ++ [Tm.K m]) ++ rest.dropLast).map fun s => (s, (info s).seq)) =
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
        exact lbi_seed_idxGr ht hs C.hw0 hsq hr0 hpreK hrest hPF h0.1 h0.2.1
      exact lbi_sKGm ht hKq hN hpreK hPF hPπ he hd2 hL0 n
    · exact absurd hsμ hns
  · exact h π X s ht hs hval hmi hn1 hπS hc hcase he hsub

/-- 全体の帰着（目標 `Ξ_m(pre ⊕ K_m ⊕ rest)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves41 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest19) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves40 hI hD hS hSA hSD (succIdxRest6_of hSI) hSM hFS hFL hFM

end RTKA.Fund
