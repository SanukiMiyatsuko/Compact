import Compact.FS.LadKeepFr75

/-!
# 前線の保存（76）：γ が目標 κ の引数の後者で、種の目標が κ なら、床の前線は種の前線に入る（後者の引数の第 3 形の族の閉包の枝）
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 `κ` の引数の下限：`Ψ^ζ_κ(γ)` で `γ` が後者で `validR κ (γ - 1)` が偽なら、`γ - 1` の前線は `κ` の前線に入る -/
theorem fr_pred_sub_tgt {m : Nat} {ζ κ γ : Tm} (hP : WNF (.Psi ζ κ γ)) (hs : isSucc γ = true)
    (hv : validR κ (pred γ) = false) (hκK : ¬ Lt κ (.K m)) :
    ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) κ := by
  have hPs := hP.psi
  have hγF := hPs.aF
  have hpF : WNF (pred γ) := wnf_pred hγF
  have e := succT_pred hγF hs
  have key : ∀ q, WNF q → Lt q γ → argR? κ = some q → pred γ = q := by
    intro q hqF hqγ ha
    have h1 : Le q (pred γ) := le_of_lt_succT hqF hpF (by rw [e]; exact hqγ)
    rcases h1 with h | h
    · exact h.symm
    · exfalso
      have : validR κ (pred γ) = true := validR_of (fun q' hq' => by rw [ha] at hq'; cases hq'; exact h)
      rw [this] at hv; cases hv
  intro f hf
  rw [← e, fr_succT] at hf
  rcases hPs.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨s', k, δ, rfl, -⟩
  · exact absurd (show validR (.Om c) (pred γ) = true from rfl) (by rw [hv]; decide)
  · have hqF : WNF q := hPs.piF.xi.2.1
    have hqγ : Lt q γ := by
      rcases inC_xi_iff.mp hPs.Cpi with h | ⟨-, h⟩
      · exact absurd h (Lt.irrefl _)
      · exact h
    rw [key q hqF hqγ rfl] at hf
    exact (mem_fr_xi_K hκK).mpr hf
  · have hδF : WNF δ := hPs.piF.psi.aF
    have hδγ : Lt δ γ := by
      rcases inC_psi_iff.mp hPs.Cpi with h | ⟨-, -, -, h⟩
      · exact absurd h (Lt.irrefl _)
      · exact h
    rw [key δ hδF hδγ rfl] at hf
    exact (mem_fr_psi_K hκK).mpr (Or.inr (Or.inr hf))

/-- 床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ+1)` で、`ζ` の加数が全て種 `p = Ψ^s_κ(a)`、`γ` が後者で `validR κ (γ - 1)` が偽なら、
    床の前線は種の前線に入る -/
theorem fr_floor_sub_seed {m : Nat} {ζ κ γ p s a : Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hζ0 : ζ ≠ .zero) (hall : ∀ x, x ∈ summands ζ → x = p) (hs : isSucc γ = true)
    (hv : validR κ (pred γ) = false) (hpe : p = .Psi s κ a) (hpF : WNF p) :
    ∀ f, f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) (succT γ)) → f ∈ fr (.K m) p := by
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hρ hKF (lt_psi_targetY hRF) h)
  have hκK : ¬ Lt κ (.K m) := fun h => hπK (lt_transY hρ hκF hKF (lt_psi_targetY hρ) h)
  have hlev : m < lev p := by
    have : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    subst hpe
    simpa only [lev] using this
  have hκp : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) p := by
    intro f hf
    have hc : Chain p κ := by rw [hpe]; exact Chain.step (Chain.refl κ)
    exact fr_chain hc hpF hm hlev hf
  have hγp : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) p := fun f hf =>
    hκp f (fr_pred_sub_tgt hρ hs hv hκK f hf)
  intro f hf
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with h | h | h
    · exact (fr_iff_of_all_eq hζF hζ0 hall f).mp h
    · exact hκp f h
    · exact hγp f h
  · rw [fr_succT] at hf; exact hγp f hf

/-- 後者の引数の残りの形（`SuccResid7` の第 3 形から、`γ` が `κ` の引数の後者で種の目標が `κ` の場合を除いたもの） -/
def SuccResid7b (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ (isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid11Or` で、残りの形を `SuccResid7b` に狭めたもの -/
def SuccResid12Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → SuccResid7b m π X → KeptOr m π X

theorem succResid11Or_of (h : SuccResid12Or) : SuccResid11Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hr
  apply h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hmk, he, hcar, hnc⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, ?_, hmk, he, hcar, hnc⟩))
    rintro ⟨hγs, hvκ, s, a, hpe⟩
    apply hnc
    have hρ := hRF.psi.piF
    have hPρ := hρ.psi
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hX := floor_eq_succ_psi hRF hs hv
    subst hX
    have hζF := hPρ.xiF
    have hκF := hPρ.piF
    have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
    have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
    have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
    have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
    exact fr_floor_sub_seed hm hRF hRK hζ0 hall hγs hvκ hpe hpF
  · exact Or.inr (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves192 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid12Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves191 hI hD hS hSA hSD hSI hFL (succResid11Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
