import Compact.FS.LadKeepFr71

/-!
# 前線の保存（72）：目標 Ψ の族の閉包が γ への種の挿入になる枝、Ψ^0 の生成の app の列の式
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 `Ψ^ζ_κ(γ)` の族の、種 `p` の閉包が「`ζ` の分割なし → `γ` への種の挿入」の枝を通るとき -/
theorem famSeq_psi_ins {ζ κ γ p : Tm} {s : SeqD} (hz1 : ζ ≠ .one) (hzs : ¬ isSucc ζ = true)
    (hge : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true)
    (hne : ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first ≠ p)
    (hsz : splitGtD p (info ζ).sums = none)
    {pre : List Tm} {R : Tm} {r : SeqD} (hsg : splitGtD p (info γ).sums = some (pre, R, r))
    (hc : (!ltB p (lastT (info γ).sums) && idxOK κ p) = false)
    (hm : mkApp (.Psi ζ κ γ) (.psi0 κ) pre R r p .zero = some s) :
    famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p) = s := by
  have e : (info (.Psi ζ κ γ)).fam = .psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums := rfl
  rw [e, famSeq, mahloSeq, if_neg hz1, if_neg hzs]
  simp only []
  rw [if_neg hge, if_neg hne, hsz, insertAtM, hsg]
  simp only []
  rw [hc]
  simp only [Bool.false_eq_true, if_false]
  rw [hm]

end RTKA.Fund

namespace RTKA.Fund
open RTKA.W Tm

/-- `Ψ^0` の生成の `app`（`r` は `ω` 型）の `k` 番目 -/
theorem nat_app_psi0 {ceil τ R P c : Tm} {pre : List Tm} {r : SeqD} (hd : r.dom = .omega) (k : Nat) :
    (SeqD.app ceil (.psi0 τ) pre R r P c).nat k =
      .Psi .zero τ (oadd (ofSummands pre) (nsum (oadd c (r.nat k)) P)) := by
  show (match r.dom with
    | .big σ => _
    | _ => Gen.ap (.psi0 τ) (combine (.psi0 τ) pre c P (r.nat k))) = _
  rw [hd]
  rfl

end RTKA.Fund

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 `Ψ^ζ_κ(γ)` の床で、列が `γ` の最後の加数への種 `p` の素の挿入 -/
def InsPlainForm (π X : Tm) : Prop :=
  ∃ ζ κ γ p, π = .Psi ζ κ γ ∧ X = succT γ ∧ γ ≠ .zero ∧ ζ ≠ .zero ∧ (∀ s, s ∈ summands ζ → s = p) ∧
    Lt p (lastT (info γ).sums) ∧ dom (lastT (info γ).sums) = .omega ∧
    (info (.Psi .zero π X)).seq = .app π (.psi0 κ) (preT (info γ).sums) (lastT (info γ).sums)
      (lastS (info γ).sums) p .zero

theorem lostOK_insPlain {m : Nat} {π X : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hF : InsPlainForm π X) :
    ∀ n, LostOK n m π X := by
  obtain ⟨ζ, κ, γ, p, rfl, rfl, hγ0, hζ0, hall, hpL, hLd, he⟩ := hF
  intro n ih hn q hq _ hq0
  have hπF := hRF.psi.piF
  have hPπ := hπF.psi
  have hγF : WNF γ := hPπ.aF
  have hζF : WNF ζ := hPπ.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hs := summands_pre_last hγ0
  have hLm : lastT (info γ).sums ∈ summands γ := by rw [hs]; simp
  have hLF : WNF (lastT (info γ).sums) := (summands_WNF _ hγF _ hLm).1
  have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
  have hpm : p ∈ summands ζ := by
    have h := summands_pre_last hζ0
    have hm' : lastT (info ζ).sums ∈ summands ζ := by rw [h]; simp
    rw [← hall _ hm']; exact hm'
  have hpF : WNF p := hζF.of_mem_subs (mem_subs_of_mem_summands hpm)
  have hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k =
      .Psi .zero κ (oadd (ofSummands (preT (info γ).sums)) (nsum (oadd .zero ((info (lastT (info γ).sums)).seq.nat k)) p)) := by
    intro k; rw [he, hlast]; exact nat_app_psi0 hLd k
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
  have hπR : ∀ f, f ∈ fr (.K m) (.Psi ζ κ γ) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) (succT γ)) :=
    fun f h => (mem_fr_psi0_K hRK).mpr (Or.inl h)
  have hfrp : ∀ f, f ∈ fr (.K m) ζ ↔ f ∈ fr (.K m) p := fr_iff_of_all_eq hζF hζ0 hall
  have hL0' : Lt .zero (lastT (info γ).sums) := lt_of_le_of_ltY WNF.zero hpF hLF (zero_le _) hpL
  refine frConcl_gstepT (τ := κ) (W := γ) (c := .zero) (P := p) ih hsz hm hKk hγF hs hLd WNF.zero hpF hL0' hpL
    (fun f h => by simp [fr] at h)
    (fun f h => hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inl h))))
    (fun f h => hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inr h))))
    (fun f h => hπR f ((mem_fr_psi_K hπK).mpr (Or.inl ((hfrp f).mpr h)))) ?_ hst hq hq0
  intro f hf
  rcases (mem_fr_psi0_K hRK).mp hf with h | h
  · rcases (mem_fr_psi_K hπK).mp h with h | h | h
    · exact Or.inr (Or.inr ((hfrp f).mp h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [fr_succT] at h; exact Or.inr (Or.inl h)

/-- 葉：`SuccResid8Or` から素の挿入の形を除いたもの -/
def SuccResid9Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → ¬ InsPlainForm π X → SuccResid7 m π X → KeptOr m π X

theorem succResid8Or_of (h : SuccResid9Or) : SuccResid8Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hr
  by_cases hc : InsPlainForm π X
  · exact Or.inr (lostOK_insPlain hm hRF hd hRK hc)
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hc hr

theorem ladderLB_of_leaves189 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid9Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves188 hI hD hS hSA hSD hSI hFL (succResid8Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
