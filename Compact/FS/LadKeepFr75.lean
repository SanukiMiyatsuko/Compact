import Compact.FS.LadKeepFr74

/-!
# 前線の保存（75）：γ の最後の加数（共終数が大きい）への挿入の枝（葉 SuccResid11Or）
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- `γ` の最後の加数（共終数が大きい）への挿入の枝に入らないという仮定 -/
def InsBigNot (π X : Tm) : Prop :=
  ∀ ζ κ γ p, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true → maxL (frB π π) = some p →
    ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true →
    splitGtD p (info ζ).sums = none → p ∈ fr κ (lastT (info ζ).sums) →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) →
    ∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
    ∀ σ, dom R = .big σ → (∀ n, σ ≠ .K n) → ∀ c, WNF c → Lt c R →
    mkApp π (.psi0 κ) pre R r p .zero = some (.app π (.psi0 κ) pre R r p c) → False

/-- 葉：`SuccResid10Or` に、大きい共終数の挿入の枝に入らないという仮定を足したもの -/
def SuccResid11Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → SuccResid7 m π X → KeptOr m π X

theorem succResid10Or_of (hBA : ∀ L, BigKeepAt L) (h : SuccResid11Or) : SuccResid10Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hr
  by_cases hib : InsBigNot π X
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hr
  left
  simp only [InsBigNot, Classical.not_forall, Classical.not_imp] at hib
  obtain ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, he, pre, R, r, hsg, hlt, σ, hRd, hKn, c, hcF, hcR, hm', -⟩ := hib
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have ht := wnf_base_psi hρ hζ0
  have hne : (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p :=
    floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hzs p (maxL_frt ht hP).2.1
  have hge' : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true := by
    rw [mkApp_idx_zero]; exact hl
  have hc : (!ltB p (lastT (info γ).sums) && idxOK κ p) = false := by rw [hlt]; rfl
  have hfam := famSeq_psi_ins hz1 hzs hge' hne hsn hsg hc hm'
  have hX := floor_eq_succ_psi hRF hs hv
  subst hX
  have hγF : WNF γ := hPρ.aF
  have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
  have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
  obtain ⟨hsγ, hr⟩ := split_last_of_lt hγF hγ0 hpF hsg (ltB_iff.mp hlt)
  subst hr
  obtain ⟨-, -, -, -, hpR, -, -⟩ := splitGtD_spec hsg
  exact keptFr_ins_big (rest := []) hm hRF hd hRK hR0 hsγ (fun s hs => by cases hs)
    (fun f hf => (fr_iff_of_all_eq hζF hζ0 hall f).mp hf) hpF (ltB_iff.mp hpR) hRd hKn (hBA R) hcF hcR
    (he.trans hfam)

theorem ladderLB_of_leaves191 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid11Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves190 hI hD hS hSA hSD hSI hFL (succResid10Or_of (bigKeep_of_23 hB) hLS) hLR hB hBK hFM

end RTKA.Fund
