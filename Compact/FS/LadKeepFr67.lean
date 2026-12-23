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

/-- 引数 `γ + 1`・目標 `Ψ^ζ_κ(γ)` の Mahlo の生成の形（落ちる種の性質は `lostOK_deadMahlo`） -/
def DeadMahloForm (m : Nat) (π X : Tm) : Prop :=
  ∃ ζ κ γ p, π = .Psi ζ κ γ ∧ X = succT γ ∧ γ ≠ .zero ∧ dom (lastT (info γ).sums) = .omega ∧
    (∀ f, f ∈ fr (.K m) ζ ↔ f ∈ fr (.K m) p) ∧
    (info (.Psi .zero π X)).seq = .app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums)
      (lastS (info γ).sums) .zero .zero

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
