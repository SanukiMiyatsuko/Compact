import Compact.FS.LadKeepFr100

/-!
# 前線の保存（101）：第 4 形の残りで、種 `p` の目標の鎖は `κ` に着く。目標が `κ` そのものなら
族の閉包は種を運ぶ（`famSeq_chain_carries_gen`）ので、残りは種の目標が `κ` より上の場合だけ
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ+1)` で `InsProv` なら、種 `p` は `κ` へ鎖でつながる崩壊 -/
theorem seed_chain_of_insProv {m : Nat} {ζ κ γ p : Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hIP : InsProv (.Psi ζ κ γ) ζ κ γ p) (hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p) :
    ∃ s ρ a, p = .Psi s ρ a ∧ Chain ρ κ := by
  obtain ⟨hz1, hzs, hl, hsn⟩ := hIP
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have hp := (maxL_frt hRF hP).2.1
  have hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by
    unfold s0Of; rw [mkApp_idx_zero]; exact hl
  have hpL : p ∈ fr κ (lastT (info ζ).sums) := by
    apply Classical.byContradiction; intro hpL
    exact hge (ltB_iff.mpr (psi_pre_lt_first hRF hζ0 hzs hp hpL))
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
  have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
  have hpe : lastT (info ζ).sums = p := hall _ hζL
  have hpκ : Lt p κ := (fr_spec hpL).2
  have ht' := wnf_base_psi hρ hζ0
  obtain ⟨A, hfe, hy, -⟩ := psi_key hRF hζ0 hzs hge
  have hmin := psi_seed_minOver ht' hζ0 hzs hpe hpκ
  rw [hfe] at hmin hge
  have hyp : ¬ Lt p (.Psi A κ γ) := fun h => hge (ltB_iff.mpr h)
  have hsh := fr_shape hpL
  have hc : Chain p κ := by
    rcases triY hy hpF with h | h | h
    · rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
      · exact chain_of_minM hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inl ⟨j, a, rfl⟩)) h hpκ hmin
      · by_cases hs : s = .zero
        · subst hs
          by_cases hτ : τ = κ
          · subst hτ; exact Chain.step (Chain.refl _)
          · obtain ⟨hyτ, hτκ, hminτ⟩ := min_tgtM hy hpF hτ h hpκ hmin
            exact Chain.step (chain_of_minM hy _ τ (Nat.le_refl _) hpF.psi.piF hpF.psi.tgt hyτ hτκ hminτ)
        · exact chain_of_minM hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inr ⟨s, τ, a, rfl, hs⟩)) h hpκ hmin
    · rw [← h]
      exact Chain.step (Chain.refl κ)
    · exact absurd h hyp
  cases hc with
  | refl => exact absurd hpκ (Lt.irrefl _)
  | @step s ρ a _ hc' => exact ⟨s, ρ, a, rfl, hc'⟩

/-- 後者の引数の残りの形：`SuccResid7x` で、種の目標が `κ` 以外（`κ` へ鎖でつながる） -/
def SuccResid7y (m : Nat) (π X : Tm) : Prop :=
  ∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
    (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
    (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∧
    ¬ Carries m p (info (.Psi .zero π X)).seq ∧
    ∃ s ρ a, p = .Psi s ρ a ∧ ρ ≠ κ ∧ Chain ρ κ

/-- 葉：`SuccResid36Or` で、残りの形を `SuccResid7y` に狭めたもの -/
def SuccResid37Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7y m π X → KeptOr m π X

theorem succResid36Or_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid37Or) : SuccResid36Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  obtain ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hfam, hc⟩ := hr
  have hXe := floor_eq_succ_psi hRF hs hv
  subst hXe
  obtain ⟨s, ρ, a, hpe, hch⟩ := seed_chain_of_insProv hm hRF hRK hIP hP
  by_cases hρκ : ρ = κ
  · exfalso
    subst hρκ
    have hρ' := hRF.psi.piF
    have hKF : WNF (.K m) := WNF.K' hm
    have hpm := (maxL_frt hRF hP).2.1
    have hpF : WNF p := hρ'.of_mem_subs (fr_spec hpm).1
    have hKπ : Lt (.K m) (.Psi ζ ρ γ) :=
      lt_of_le_of_ltY hKF hRF hρ' (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
    subst hpe
    rcases famSeq_chain_carries_gen m hRF hpF (Chain.step (Chain.refl ρ)) ρ hρ'.psi.piF hρ'.psi.tgt
        (Chain.refl ρ) with hc' | hdg
    · rw [← hfam] at hc'; exact hc hc'
    · rw [← hfam] at hdg
      exact hc (carries_of_diagSeed hm hBK hρ' hpF (fr_spec hpm).2 hKπ hdg)
  · exact h m _ _ hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
      ⟨ζ, κ, γ, p, rfl, hIP, hP, hins, hfam, hc, s, ρ, a, hpe, hρκ, hch⟩

theorem ladderLB_of_leaves217 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid37Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves216 hI hD hS hSA hSD hSI hFL (succResid36Or_of (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
