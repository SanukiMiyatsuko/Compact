import Compact.FS.LadIdxOm

/-! Mahlo 添字の塔で、添字の上限 `mi π` が極限、その最後の加数 `R` が ω 型で、`mi π` 全体が目標 `π` 未満の場合
（前の加数 `pre` は任意）。`LadIdxOm`（`pre` が `K_m` の並び）と同じ流れで、

* 鎖の端の下界は、`R` の列の梯子と和の接頭辞の写し `lbi_oadd_pre` から `idx_top_of_lbi`（添字は `mi π < π` 未満）。
* 第 4 の場合の除外は添字が目標未満なので `idxC4_of_lt`。
* 閉包の条件は、`mi π` の各加数について `LadIdxOm` と同じ前線の議論。 -/

namespace RTKA.Fund

open Tm W

/-- `mi π` の加数は `π` より大きい `d` でも、`y` より大きい `d` でも `C(X - 1, d)` に入る（前線は `y` 未満） -/
theorem inC_mi_summand {π X u d y : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hu : u ∈ summands (mi π)) (hyF : WNF y)
    (hk : ∀ w, w ∈ fr π π → Lt w y) (hdF : WNF d) (hyd : Lt y d) :
    inC u (pred X) d = true := by
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have hYF : WNF (pred X) := C.hYF
  have huF : WNF u := hμF.of_mem_subs (mem_subs_of_mem_summands hu)
  have h0 : inC u (pred X) π = true := inC_of_mem_summands hμF C.hμ1 hu
  by_cases hdπ : Lt π d
  · exact inC_mono_d hπF hdF (Or.inr hdπ) huF h0
  · refine inC_of_fr_lt huF hπF hdF hYF hYF h0 (le_of_not_ltY hπF hdF hdπ) (Or.inl rfl) fun w hw => ?_
    have hwμ : w ∈ fr π (mi π) := (mem_fr_iff hμF).mpr ⟨u, hu, hw⟩
    have hwπ := fr_mi_sub hπt hwμ
    have hwF : WNF w := hπF.of_mem_subs (fr_spec hwπ).1
    exact lt_transY hwF hyF hdF (hk w hwπ) hyd

/-- ω 型の添字の塔の梯子：`mi π = pre ⊕ R`（極限）、`R` は ω 型、`mi π < π`（`pre` は任意） -/
theorem ladL_idxOmLt {π X R : Tm} {pre : List Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hmi : mi π ≠ .one)
    (hsq : summands (mi π) = pre ++ [R]) (hdR : dom R = .omega) (hμπ : Lt (mi π) π)
    (he : (info (.Psi .zero π X)).seq = .app π (.idx π (pred X)) pre R (info R).seq .zero .zero)
    (hsub : SubLad (.Psi .zero π X)) : LadL (info (.Psi .zero π X)).seq := by
  refine ladL_of_nat fun hd n => ?_
  have hd2 : dom (.Psi .zero π X) = .omega := hd
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have hπO : ∀ c, π ≠ .Om c := fun c e => hmi (by rw [e]; rfl)
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have hNμ : NFL (pre ++ [R]) := hsq ▸ nfl_summands hμF
  have hpreN : NFL pre := nfl_append_left hNμ
  have hpreF := wnf_ofSummands hpreN
  have hRmem : R ∈ summands (mi π) := by
    rw [hsq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hRF : WNF R := hμF.of_mem_subs (mem_subs_of_mem_summands hRmem)
  have hIR := seqI_dom_nat hRF hdR
  have hRg := hIR.1.good
  have hnat : ∀ k, (info (.Psi .zero π X)).seq.nat k =
      .Psi (oadd (ofSummands pre) ((info R).seq.nat k)) π (pred X) := by
    intro k
    rw [he]
    exact idxOm_nat hdR k (hRg k).1
  have hI := seqI_dom_nat ht hd2
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  rw [hnat n] at hyF
  rw [hnat (n + 1)] at hy'F
  -- `R` の列の梯子
  have hLR : LBI ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := by
    have hRs : R ∈ subs (.Psi .zero π X) :=
      subs_psi_p (subs_mi_of_tgt hπO hπt (mem_subs_of_mem_summands hRmem))
    have hRne : R ≠ .Psi .zero π X := by
      refine ne_of_size_lt ?_
      have h1 := size_le_of_mem_subs (subs_mi_of_tgt hπO hπt (mem_subs_of_mem_summands hRmem))
      simp only [Tm.size]
      omega
    have h := hsub R hRs hRne
    unfold LadL at h
    rw [show (info R).seq.dom = dom R from rfl, hdR] at h
    exact h n
  obtain ⟨hγF, hγR, hγγ'⟩ := hRg n
  obtain ⟨hγ'F, hγ'R, -⟩ := hRg (n + 1)
  have hNμ' : NFL (pre ++ R :: []) := hNμ
  -- 添字は `mi π` 未満、よって `π` 未満
  have hμe : ofSummands (pre ++ [R]) = mi π := by rw [← hsq]; exact ofSummands_summands _ hμF
  have hzμ : ∀ γ, WNF γ → Lt γ R → Lt (oadd (ofSummands pre) γ) π := fun γ hγ hγR' => by
    have h := oadd_pre_lt hNμ' hγ hγR'
    rw [hμe] at h
    exact lt_transY (wnf_oadd hpreF hγ) hμF hπF h hμπ
  have hzπ := hzμ _ hγF hγR
  have hz'π := hzμ _ hγ'F hγ'R
  -- 接頭辞の写し
  have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat (n + 1)) → Le u s := fun s hs u hu => by
    have hRs : Le R s := le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append hNμ' s hs)
    have huF := ((nfl_summands hγ'F).1 u hu).1
    exact Or.inr (lt_of_lt_of_leY huF hRF (hpreN.1 s hs).1
      (lt_of_le_of_ltY huF hγ'F hRF (summand_le hγ'F hu) hγ'R) hRs)
  have hLz := lbi_oadd_pre hpreN hγF hγ'F (Or.inr hγγ') hge hLR
  rw [hnat n, hnat (n + 1)]
  refine lbi_idx_core hyF hy'F hπO ?_ ?_ ?_ (idxC4_of_lt hyF hzπ)
    (idx_top_of_lbi hyF (wnf_oadd hpreF hγ'F) hz'π hLz)
  · -- 添字は 0 でない
    intro e
    have h0 : summands (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) = [] := by
      rw [e]
      rfl
    rw [summands_oadd_le hpreN hγ'F hge] at h0
    exact hIR.1.pos (n + 1) (eq_zero_of_summands_nil (List.append_eq_nil_iff.mp h0).2)
  · -- 正則項の下界
    intro w hw hreg h1 h2
    rw [← hnat n] at h1 ⊢
    rw [← hnat (n + 1)] at h2
    exact lt_base_of_interval ht hd2 n hw hreg h1 h2
  · -- 閉包の条件
    intro d hdF hyd
    have hk : ∀ w, w ∈ fr π π → Lt w (.Psi (oadd (ofSummands pre) ((info R).seq.nat n)) π (pred X)) :=
      fun w hw => FWOrder.k2t hyF w hw
    have hmC : ∀ u, u ∈ summands (mi π) → inC u (pred X) d = true := fun u hu =>
      inC_mi_summand ht hs hval hu hyF hk hdF hyd
    have hRC : inC R (pred X) d = true := hmC R hRmem
    have hγ'C : inC ((info R).seq.nat (n + 1)) (pred X) d = true := hIR.1.ub (pred X) d (n + 1) C.hYF hdF hRC
    have hpreC : inC (ofSummands pre) (pred X) d = true := (inC_ofSummands pre).mpr fun u hu =>
      hmC u (by rw [hsq]; exact List.mem_append_left _ hu)
    exact inC_oadd hpreF hγ'F hpreC hγ'C

/-- ω 型の添字の塔の梯子（一般形）：`mi π = Ks ⊕ rest ⊕ R`（極限）、`Ks` は `K_m`（`m = lev π`）の並び、`rest` の加数と
    ω 型の `R` は `π` 未満。鎖の端の下界は `Ks` について `idx_top_preM`、`rest` について `lbi_oadd_pre` -/
theorem ladL_idxOmKL {π X R : Tm} {Ks rest : List Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hmi : mi π ≠ .one)
    (hsq : summands (mi π) = Ks ++ rest ++ [R]) (hKs : ∀ s, s ∈ Ks → s = .K (lev π))
    (hrest : ∀ s, s ∈ rest → Lt s π) (hdR : dom R = .omega) (hRπ : Lt R π)
    (he : (info (.Psi .zero π X)).seq = .app π (.idx π (pred X)) (Ks ++ rest) R (info R).seq .zero .zero)
    (hsub : SubLad (.Psi .zero π X)) : LadL (info (.Psi .zero π X)).seq := by
  refine ladL_of_nat fun hd n => ?_
  have hd2 : dom (.Psi .zero π X) = .omega := hd
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have hπp : isPrincipal π = true := hπt.principal
  have hπO : ∀ c, π ≠ .Om c := fun c e => hmi (by rw [e]; rfl)
  have hπ0 : π ≠ .zero := fun e => by
    rw [e] at hπt
    rcases hπt with ⟨c, h, -⟩ | ⟨m', q', h⟩ | ⟨s', ρ', a', h, -⟩ <;> cases h
  have hm : 1 ≤ lev π := lev_posY hπF hπ0
  have hK : WNF (.K (lev π)) := WNF.K' hm
  have hπK : Lt π (.K (lev π)) := lt_of_lev_lt' (by simp only [lev]; omega)
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have hN : NFL (Ks ++ rest ++ [R]) := hsq ▸ nfl_summands hμF
  have hKrN : NFL (Ks ++ rest) := nfl_append_left hN
  have hKsN : NFL Ks := nfl_append_left hKrN
  have hrN : NFL rest := nfl_append_right hKrN
  have hrF := wnf_ofSummands hrN
  have hKsF := wnf_ofSummands hKsN
  have hRmem : R ∈ summands (mi π) := by
    rw [hsq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hRF : WNF R := hμF.of_mem_subs (mem_subs_of_mem_summands hRmem)
  have hIR := seqI_dom_nat hRF hdR
  have hRg := hIR.1.good
  have hnat : ∀ k, (info (.Psi .zero π X)).seq.nat k =
      .Psi (oadd (ofSummands (Ks ++ rest)) ((info R).seq.nat k)) π (pred X) := by
    intro k
    rw [he]
    exact idxOm_nat hdR k (hRg k).1
  -- 加数の順序
  have hN' : NFL (Ks ++ rest ++ R :: []) := hN
  have hge : ∀ k, ∀ s, s ∈ Ks ++ rest → ∀ u, u ∈ summands ((info R).seq.nat k) → Le u s := fun k s hs u hu => by
    obtain ⟨hγF, hγR, -⟩ := hRg k
    have hsF := (hKrN.1 s hs).1
    have hRs : Le R s := le_of_ne_gtY hRF hsF (le_of_nfl_append hN' s hs)
    have huF := ((nfl_summands hγF).1 u hu).1
    exact Or.inr (lt_of_lt_of_leY huF hRF hsF (lt_of_le_of_ltY huF hγF hRF (summand_le hγF hu) hγR) hRs)
  have hassoc : ∀ k, oadd (ofSummands Ks) (oadd (ofSummands rest) ((info R).seq.nat k)) =
      oadd (ofSummands (Ks ++ rest)) ((info R).seq.nat k) := fun k =>
    oadd_assoc_pre hKrN (hRg k).1 (hge k)
  have hgr : ∀ k, ∀ s, s ∈ rest → ∀ u, u ∈ summands ((info R).seq.nat k) → Le u s := fun k s hs u hu =>
    hge k s (List.mem_append_right _ hs) u hu
  have hsumr : ∀ k, summands (oadd (ofSummands rest) ((info R).seq.nat k)) = rest ++ summands ((info R).seq.nat k) :=
    fun k => summands_oadd_le hrN (hRg k).1 (hgr k)
  -- `rest ⊕ R[k] < π`
  have hgπ : ∀ k, Lt (oadd (ofSummands rest) ((info R).seq.nat k)) π := fun k => by
    obtain ⟨hγF, hγR, -⟩ := hRg k
    refine lt_prin_of_summands (wnf_oadd hrF hγF) hπF hπp fun u hu => ?_
    rw [hsumr k] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hrest u hu
    · have huF := ((nfl_summands hγF).1 u hu).1
      exact lt_of_le_of_ltY huF hγF hπF (summand_le hγF hu) (lt_transY hγF hRF hπF hγR hRπ)
  have hI := seqI_dom_nat ht hd2
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  rw [hnat n, ← hassoc n] at hyF
  rw [hnat (n + 1), ← hassoc (n + 1)] at hy'F
  -- `R` の列の梯子
  have hLR : LBI ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := by
    have hRs : R ∈ subs (.Psi .zero π X) :=
      subs_psi_p (subs_mi_of_tgt hπO hπt (mem_subs_of_mem_summands hRmem))
    have hRne : R ≠ .Psi .zero π X := by
      refine ne_of_size_lt ?_
      have h1 := size_le_of_mem_subs (subs_mi_of_tgt hπO hπt (mem_subs_of_mem_summands hRmem))
      simp only [Tm.size]
      omega
    have h := hsub R hRs hRne
    unfold LadL at h
    rw [show (info R).seq.dom = dom R from rfl, hdR] at h
    exact h n
  obtain ⟨hγF, -, hγγ'⟩ := hRg n
  obtain ⟨hγ'F, -, -⟩ := hRg (n + 1)
  have hgF := wnf_oadd hrF hγF
  have hg'F := wnf_oadd hrF hγ'F
  have hgK : Lt (oadd (ofSummands rest) ((info R).seq.nat n)) (.K (lev π)) :=
    lt_transY hgF hπF hK (hgπ n) hπK
  have hg'K : Lt (oadd (ofSummands rest) ((info R).seq.nat (n + 1))) (.K (lev π)) :=
    lt_transY hg'F hπF hK (hgπ (n + 1)) hπK
  have hLg := lbi_oadd_pre hrN hγF hγ'F (Or.inr hγγ') (hgr (n + 1)) hLR
  obtain ⟨hKB, -⟩ := kbm_oadd_pre hm hKs hKsN hgF hgK
  obtain ⟨-, hs'⟩ := kbm_oadd_pre hm hKs hKsN hg'F hg'K
  rw [hnat n, hnat (n + 1), ← hassoc n, ← hassoc (n + 1)]
  refine lbi_idx_core hyF hy'F hπO ?_ ?_ ?_ (idxC4_of_KBm hm hyF rfl hKB)
    (idx_top_preM hm (nfl_preK hm hKs) hKs hyF hgF hgK hg'F (hgπ (n + 1)) hπK hLg)
  · -- 添字は 0 でない
    intro e
    have h0 : summands (oadd (ofSummands Ks) (oadd (ofSummands rest) ((info R).seq.nat (n + 1)))) = [] := by
      rw [e]
      rfl
    rw [hs', hsumr (n + 1)] at h0
    exact hIR.1.pos (n + 1) (eq_zero_of_summands_nil
      (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h0).2).2)
  · -- 正則項の下界
    intro w hw hreg h1 h2
    rw [hassoc n, ← hnat n] at h1 ⊢
    rw [hassoc (n + 1), ← hnat (n + 1)] at h2
    exact lt_base_of_interval ht hd2 n hw hreg h1 h2
  · -- 閉包の条件
    intro d hdF hyd
    have hk : ∀ w, w ∈ fr π π →
        Lt w (.Psi (oadd (ofSummands Ks) (oadd (ofSummands rest) ((info R).seq.nat n))) π (pred X)) :=
      fun w hw => FWOrder.k2t hyF w hw
    have hmC : ∀ u, u ∈ summands (mi π) → inC u (pred X) d = true := fun u hu =>
      inC_mi_summand ht hs hval hu hyF hk hdF hyd
    have hRC : inC R (pred X) d = true := hmC R hRmem
    have hγ'C : inC ((info R).seq.nat (n + 1)) (pred X) d = true := hIR.1.ub (pred X) d (n + 1) C.hYF hdF hRC
    have hrC : inC (ofSummands rest) (pred X) d = true := (inC_ofSummands rest).mpr fun u hu =>
      hmC u (by rw [hsq]; exact List.mem_append_left _ (List.mem_append_right _ hu))
    have hKsC : inC (ofSummands Ks) (pred X) d = true := (inC_ofSummands Ks).mpr fun u hu => by
      rw [hKs u hu]
      exact inC_K _ _ _
    exact inC_oadd hKsF hg'F hKsC (inC_oadd hrF hγ'F hrC hγ'C)

/-- `SuccIdxRest12` のうち、`mi π` が極限で最後の加数が ω 型、`mi π < π` の場合も除いたもの -/
def SuccIdxRest13 : Prop :=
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
    ¬ (¬ isSucc (mi π) = true ∧ ∃ (pre : List Tm) (R : Tm), summands (mi π) = pre ++ [R] ∧
      dom R = .omega ∧ Lt R π ∧ ∀ s, s ∈ pre → s = .K (lev π)) →
    ¬ (¬ isSucc (mi π) = true ∧ ∃ (pre : List Tm) (R : Tm), summands (mi π) = pre ++ [R] ∧
      dom R = .omega ∧ Lt (mi π) π) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest12_of (h : SuccIdxRest13) : SuccIdxRest12 := by
  intro π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hn6 hn7 hcase he hsub
  by_cases hc : ¬ isSucc (mi π) = true ∧ ∃ (pre : List Tm) (R : Tm), summands (mi π) = pre ++ [R] ∧
      dom R = .omega ∧ Lt (mi π) π
  · obtain ⟨hns, pre, R, hsq, hdR, hμπ⟩ := hc
    rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
    · exact absurd hsμ hns
    · have hpre : preT (info (mi π)).sums = pre := by
        rw [preT_info, hsq]
        simp
      have hR : lastT (info (mi π)).sums = R := by
        rw [lastT_info, hsq]
        simp
      have hr : lastS (info (mi π)).sums = (info R).seq := by
        rw [lastS_coh (coh_sums (mi π)), hR]
      rw [hpre, hR, hr, mkApp_idx_zero] at hse
      have hs1 : s = .app π (.idx π (pred X)) pre R (info R).seq .zero .zero := hse
      subst hs1
      have h := ladL_idxOmLt ht hs hval hmi hsq hdR hμπ he hsub
      rwa [he] at h
  · exact h π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hn6 hn7 hc hcase he hsub

/-- 全体の帰着（ω 型の添字の塔で `mi π < π` の場合を証明した後の葉） -/
theorem ladderLB_of_leaves63 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest13) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves62 hI hD hS hSA hSD (succIdxRest12_of hSI) hSM hFS hFL hFM

/-- `SuccIdxRest13` のうち、`mi π` が極限で、加数が `K_m` の並び・`π` 未満の加数・ω 型の最後の加数の場合も除いたもの -/
def SuccIdxRest14 : Prop :=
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
    ¬ (¬ isSucc (mi π) = true ∧ ∃ (pre : List Tm) (R : Tm), summands (mi π) = pre ++ [R] ∧
      dom R = .omega ∧ Lt R π ∧ ∀ s, s ∈ pre → s = .K (lev π)) →
    ¬ (¬ isSucc (mi π) = true ∧ ∃ (pre : List Tm) (R : Tm), summands (mi π) = pre ++ [R] ∧
      dom R = .omega ∧ Lt (mi π) π) →
    ¬ (¬ isSucc (mi π) = true ∧ ∃ (Ks rest : List Tm) (R : Tm), summands (mi π) = Ks ++ rest ++ [R] ∧
      (∀ s, s ∈ Ks → s = .K (lev π)) ∧ (∀ s, s ∈ rest → Lt s π) ∧ dom R = .omega ∧ Lt R π) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest13_of (h : SuccIdxRest14) : SuccIdxRest13 := by
  intro π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hn6 hn7 hn8 hcase he hsub
  by_cases hc : ¬ isSucc (mi π) = true ∧ ∃ (Ks rest : List Tm) (R : Tm), summands (mi π) = Ks ++ rest ++ [R] ∧
      (∀ s, s ∈ Ks → s = .K (lev π)) ∧ (∀ s, s ∈ rest → Lt s π) ∧ dom R = .omega ∧ Lt R π
  · obtain ⟨hns, Ks, rest, R, hsq, hKs, hrest, hdR, hRπ⟩ := hc
    rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
    · exact absurd hsμ hns
    · have hpre : preT (info (mi π)).sums = Ks ++ rest := by
        rw [preT_info, hsq]
        simp
      have hR : lastT (info (mi π)).sums = R := by
        rw [lastT_info, hsq]
        simp
      have hr : lastS (info (mi π)).sums = (info R).seq := by
        rw [lastS_coh (coh_sums (mi π)), hR]
      rw [hpre, hR, hr, mkApp_idx_zero] at hse
      have hs1 : s = .app π (.idx π (pred X)) (Ks ++ rest) R (info R).seq .zero .zero := hse
      subst hs1
      have h := ladL_idxOmKL ht hs hval hmi hsq hKs hrest hdR hRπ he hsub
      rwa [he] at h
  · exact h π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hn6 hn7 hn8 hc hcase he hsub

/-- 全体の帰着（ω 型の添字の塔で、`mi π` の加数が `K_m` の並びと `π` 未満の加数の場合を証明した後の葉） -/
theorem ladderLB_of_leaves64 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest14) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves63 hI hD hS hSA hSD (succIdxRest13_of hSI) hSM hFS hFL hFM

end RTKA.Fund
