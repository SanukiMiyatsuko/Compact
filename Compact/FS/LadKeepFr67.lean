import Compact.FS.LadKeepFr66

/-!
# 前線の保存（67）：Mahlo の生成の列の式、目標 Ψ の族の閉包が Mahlo の生成になる枝
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- Mahlo の生成の `app`（調整・種なし、`r` は `ω` 型）の `k` 番目 -/
theorem nat_app_mahlo0 {ceil ζ τ R : Tm} {pre : List Tm} {r : SeqD} (hd : r.dom = .omega)
    (hx : ∀ k, WNF (r.nat k)) (k : Nat) :
    (SeqD.app ceil (.mahlo ζ τ) pre R r .zero .zero).nat k = .Psi ζ τ (oadd (ofSummands pre) (r.nat k)) := by
  show (match r.dom with
    | .big σ => _
    | _ => Gen.ap (.mahlo ζ τ) (combine (.mahlo ζ τ) pre .zero .zero (r.nat k))) = _
  rw [hd]
  show Tm.Psi ζ τ (oadd (ofSummands pre) (nsum (oadd .zero (r.nat k)) .zero)) = _
  rw [zero_oadd (hx k), nsum_zero _ (hx k)]

end RTKA.Fund

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 `Ψ^ζ_κ(γ)` の族の、種 `p` の閉包が「`ζ` の分割なし → `γ` への挿入が塞がる → Mahlo の生成」の枝を通るとき -/
theorem famSeq_psi_dead {ζ κ γ p : Tm} {s : SeqD} (hz1 : ζ ≠ .one) (hzs : ¬ isSucc ζ = true)
    (hge : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true)
    (hne : ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first ≠ p)
    (hsz : splitGtD p (info ζ).sums = none)
    {t : List Tm × Tm × SeqD} (hsg : splitGtD p (info γ).sums = some t)
    (hlt : ¬ ltB p (lastT (info γ).sums) = true) (hok : idxOK κ p = true)
    (hd1 : (lastS (info γ).sums).dom ≠ .one)
    (hm : mkApp (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums)
      .zero .zero = some s) :
    famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p) = s := by
  have e : (info (.Psi ζ κ γ)).fam = .psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums := rfl
  rw [e, famSeq, mahloSeq, if_neg hz1, if_neg hzs]
  simp only []
  rw [if_neg hge, if_neg hne, hsz, insertAtM]
  obtain ⟨pre, R, r⟩ := t
  rw [hsg]
  simp only []
  have hc : (!ltB p (lastT (info γ).sums) && idxOK κ p) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by simpa using hlt, hok⟩
  rw [if_pos hc, deadSeqM, if_pos hok]
  cases hdd : (lastS (info γ).sums).dom with
  | one => exact absurd hdd hd1
  | zero => simp only []; rw [hm]
  | omega => simp only []; rw [hm]
  | big σ => simp only []; rw [hm]

/-- 目標 `Ψ^ζ_κ(γ)`、引数 `γ + 1` で、列が Mahlo の生成 `Ψ^p_κ(pre ⊕ L[k])`（`ζ` と `p` の前線が等しい）なら、
    落ちる種について前線の性質 -/
theorem lostOK_deadMahlo {m : Nat} {ζ κ γ p : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m)) (hγ0 : γ ≠ .zero)
    (hLd : dom (lastT (info γ).sums) = .omega)
    (hζZ : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) p) (hZζ : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) ζ)
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums)
      (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero) :
    ∀ n, LostOK n m (.Psi ζ κ γ) (succT γ) := by
  intro n ih hn q hq _ hq0
  have hπF := hRF.psi.piF
  have hγF : WNF γ := hπF.psi.aF
  have hKF : WNF (.K m) := WNF.K' hm
  have hs := summands_pre_last hγ0
  have hLm : lastT (info γ).sums ∈ summands γ := by rw [hs]; simp
  have hLF : WNF (lastT (info γ).sums) := (summands_WNF _ hγF _ hLm).1
  have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k =
      .Psi p κ (oadd (ofSummands (preT (info γ).sums)) ((info (lastT (info γ).sums)).seq.nat k)) := by
    intro k
    rw [he, hlast]
    exact nat_app_mahlo0 hLd (fun k => (hLI k).1) k
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hRI := (seqI_dom_nat hRF hd).1.good
  have hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k) (.K m) := fun k =>
    not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hsz : sizeOf (lastT (info γ).sums) ≤ n := by
    have := sizeOf_summand _ γ hLm
    simp only [Tm.Psi.sizeOf_spec] at hn; omega
  have hXq : ∀ f, f ∈ fr (.K m) (succT γ) → f ∈ fr (.K m) γ := fun f h => by rwa [fr_succT] at h
  exact frConcl_dstep ih hsz hm hRK hKk hπK hγF hXq hs hLd hζZ hZζ hst hq hq0

/-- 床：`Ψ^0_{Ψ^ζ_κ(γ)}(X)`、`X` 後者で `X - 1` が引数の下限を満たさないなら `X = γ + 1` -/
theorem floor_eq_succ_psi {ζ κ γ X : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true)
    (hv : validR (.Psi ζ κ γ) (pred X) = false) : X = succT γ := by
  have hP := ht.psi
  have hXF := hP.aF
  have hγF : WNF γ := hP.piF.psi.aF
  have hγX : Lt γ X := by
    rcases inC_psi_iff.mp hP.Cpi with h | ⟨-, -, -, h⟩
    · exact absurd h (Lt.irrefl _)
    · exact h
  have hpF : WNF (pred X) := wnf_pred hXF
  have e := succT_pred hXF hs
  have h1 : Le γ (pred X) := le_of_lt_succT hγF hpF (by rw [e]; exact hγX)
  have h2 : ¬ Lt γ (pred X) := fun h => by
    have : validR (.Psi ζ κ γ) (pred X) = true := validR_of (fun q hq => by cases hq; exact h)
    rw [this] at hv; cases hv
  rcases h1 with h | h
  · rw [← e, ← h]
  · exact absurd h h2

/-- 分割なし（`p` より大きい加数がない）で最後の加数が `p` 以上なら、加数は全て `p` -/
theorem summands_all_eq_of_none {ζ p : Tm} (hζF : WNF ζ) (hζ0 : ζ ≠ .zero) (hpF : WNF p)
    (hsn : splitGtD p (info ζ).sums = none) (hpL : Le p (lastT (info ζ).sums)) :
    ∀ s, s ∈ summands ζ → s = p := by
  have hsum := summands_pre_last hζ0
  have hN := nfl_summands hζF
  intro s hs
  have hLs : Le (lastT (info ζ).sums) s := summand_ge_last hζF hsum (by rw [← hsum]; exact hs)
  cases hsz : summands ζ with
  | nil => rw [hsz] at hs; cases hs
  | cons a l =>
    have hsa : Le s a := nfl_le_head (by rw [← hsz]; exact hN) (by rw [← hsz]; exact hs)
    have hap : ¬ Lt p a := by
      intro h
      have e' : (info ζ).sums.map Prod.fst = a :: l := by rw [info_sums_fst]; exact hsz
      cases hxs : (info ζ).sums with
      | nil => rw [hxs] at e'; cases e'
      | cons q ys =>
        rw [hxs] at e' hsn
        simp only [List.map_cons, List.cons.injEq] at e'
        have h0' := splitGtD_none_head hsn
        rw [e'.1, ltB_iff.mpr h] at h0'
        cases h0'
    have hsF : WNF s := hζF.of_mem_subs (mem_subs_of_mem_summands hs)
    have haF : WNF a := hζF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsz]; simp))
    have hLF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsum]; simp))
    have hap' : Le a p := le_of_not_ltY hpF haF hap
    have h1 : Le s p := le_transY hsF haF hpF hsa hap'
    have h2 : Le p s := le_transY hpF hLF hsF hpL hLs
    exact le_antisymmY hsF hpF h1 h2

/-- 加数が全て `p` なら前線は `p` の前線 -/
theorem fr_iff_of_all_eq {R ζ p : Tm} (hζF : WNF ζ) (hζ0 : ζ ≠ .zero) (hall : ∀ s, s ∈ summands ζ → s = p) :
    ∀ f, f ∈ fr R ζ ↔ f ∈ fr R p := by
  intro f
  rw [mem_fr_iff hζF]
  constructor
  · rintro ⟨s, hs, hf⟩; rw [hall s hs] at hf; exact hf
  · intro hf
    have hsum := summands_pre_last hζ0
    refine ⟨lastT (info ζ).sums, by rw [hsum]; simp, ?_⟩
    have hm : lastT (info ζ).sums ∈ summands ζ := by rw [hsum]; simp
    rw [hall _ hm]; exact hf

/-- 引数 `γ + 1`・目標 `Ψ^ζ_κ(γ)` の Mahlo の生成の形（落ちる種の性質は `lostOK_deadMahlo`） -/
def DeadMahloForm (m : Nat) (π X : Tm) : Prop :=
  ∃ ζ κ γ p, π = .Psi ζ κ γ ∧ X = succT γ ∧ γ ≠ .zero ∧ dom (lastT (info γ).sums) = .omega ∧
    (∀ f, f ∈ fr (.K m) ζ ↔ f ∈ fr (.K m) p) ∧
    (info (.Psi .zero π X)).seq = .app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums)
      (lastS (info γ).sums) .zero .zero

/-- 目標 Ψ の床で、`ζ` の分割なし・`γ` への挿入が塞がり・Mahlo の生成が素の `app` なら `DeadMahloForm` -/
theorem deadMahlo_of_branch {m : Nat} {ζ κ γ X p : Tm} {t : List Tm × Tm × SeqD}
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true) (hv : validR (.Psi ζ κ γ) (pred X) = false)
    (hzs : ¬ isSucc ζ = true) (hz1 : ζ ≠ .one) (hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p)
    (he : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p))
    (hge : ¬ ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).first = true)
    (hsn : splitGtD p (info ζ).sums = none) (hpL : p ∈ fr κ (lastT (info ζ).sums))
    (hsg : splitGtD p (info γ).sums = some t) (hlt : ¬ ltB p (lastT (info γ).sums) = true)
    (hok : idxOK κ p = true) (hLd : dom (lastT (info γ).sums) = .omega)
    (hm : mkApp (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums)
      .zero .zero = some (.app (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums)
        (lastS (info γ).sums) .zero .zero)) :
    DeadMahloForm m (.Psi ζ κ γ) X := by
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h⟩
    · cases e
    · cases e
    · cases e; exact h
  have ht := wnf_base_psi hρ hζ0
  have hne : (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p :=
    floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hzs p (maxL_frt ht hP).2.1
  have hge' : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true := by
    rw [mkApp_idx_zero]; exact hge
  have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
  have hd1 : (lastS (info γ).sums).dom ≠ .one := by rw [hlast]; show dom _ ≠ _; rw [hLd]; intro e; cases e
  have hfam := famSeq_psi_dead hz1 hzs hge' hne hsn hsg hlt hok hd1 hm
  have hγ0 : γ ≠ .zero := by
    rintro rfl
    simp [info, splitGtD] at hsg
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLF.of_mem_subs (fr_spec hpL).1
  have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLF hpF hpL)
  refine ⟨ζ, κ, γ, p, rfl, floor_eq_succ_psi hRF hs hv, hγ0, hLd, fr_iff_of_all_eq hζF hζ0 hall, ?_⟩
  rw [he, hfam]

/-- 葉：`SuccResid5Or` から Mahlo の生成の形を除いたもの -/
def SuccResid6Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid2 m π X → SuccExcl π X → SuccInfo π X →
    SuccResid5 m π X → ¬ DeadMahloForm m π X →
    KeptOr m π X

theorem succResid5Or_of (h : SuccResid6Or) : SuccResid5Or := by
  intro m π X hm hRF hd hs hRK hR0 h2 hE hI hr
  by_cases hc : DeadMahloForm m π X
  · obtain ⟨ζ, κ, γ, p, rfl, rfl, hγ0, hLd, hiff, he⟩ := hc
    exact Or.inr (lostOK_deadMahlo hm hRF hd hRK hγ0 hLd (fun f h => (hiff f).mp h) (fun f h => (hiff f).mpr h) he)
  · exact h m π X hm hRF hd hs hRK hR0 h2 hE hI hr hc

theorem ladderLB_of_leaves186 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid6Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves185 hI hD hS hSA hSD hSI hFL (succResid5Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
