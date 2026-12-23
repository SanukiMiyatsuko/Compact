import Compact.FS.LadKeepFr47

/-!
# 前線の保存（48）：二つの `π` への崩壊のあいだの崩壊の目標の鎖

`y = Ψ^0_π(p[0]) < p = Ψ^0_τ(a) < π` なら、`τ` から目標をたどると `π` に着く。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- `MChain` から目標の鎖 -/
theorem chain_of_mchain {π A y τ c₀ : Tm} (h : MChain π A y τ c₀) : Chain τ π := by
  induction h with
  | top _ _ _ => exact Chain.step (Chain.refl _)
  | step _ _ _ ih => exact Chain.step ih

/-- `p` の部分項で `p` 未満のものは `Ψ^0_π(p[0])` 未満 -/
theorem minOver_first {π p : Tm} (hp : WNF p) (hup : isPrincipal p = true) (hd0 : dom p ≠ .zero)
    (hd1 : dom p ≠ .one) (hy : WNF (.Psi .zero π (fund p .zero))) (h2 : Lt p π) :
    MinOver (.Psi .zero π (fund p .zero)) p := by
  intro u hu hne hlt
  have h0F := fund_wnf hp WNF.zero
  have hp0 : p ≠ .zero := fun e => by subst e; exact hd0 rfl
  have h0 : Lt (fund p .zero) p := fund_zero_lt hp hp0
  have h0π : Lt (fund p .zero) π := lt_transY h0F hp hy.psi.piF h0 h2
  have hu0 := gap_first hp hup hd0 hd1 hu hne hlt
  exact lt_transY (hp.of_mem_subs hu) h0F hy hu0 (arg_lt_psi hy h0π)

/-- 二つの崩壊のあいだ：`Ψ^0_π(p[0]) < p = Ψ^0_τ(a) < π` なら `τ` の目標の鎖は `π` に着く -/
theorem chain_between {π τ a : Tm} (hp : WNF (.Psi .zero τ a)) (hd : dom (.Psi .zero τ a) = .omega)
    (hy : WNF (.Psi .zero π (fund (.Psi .zero τ a) .zero)))
    (h1 : Lt (.Psi .zero π (fund (.Psi .zero τ a) .zero)) (.Psi .zero τ a)) (h2 : Lt (.Psi .zero τ a) π) :
    Chain τ π := by
  by_cases hτ : τ = π
  · subst hτ
    exact Chain.refl _
  · have hmin := minOver_first hp rfl (by rw [hd]; intro e; cases e) (by rw [hd]; intro e; cases e) hy h2
    obtain ⟨hyτ, hτπ, hminτ⟩ := min_tgt hy hp hτ h1 h2 hmin
    obtain ⟨c₀, hch⟩ := chain_of_min hy _ τ (Nat.le_refl _) hp.psi.piF hp.psi.tgt hyτ hτπ hminτ
    exact chain_of_mchain hch

/-- 前線の元 `p`（`Ψ^0_π(p[0]) ≤ p < π`）は `π` の前線を含む -/
theorem fr_pi_sub_seed {m : Nat} {π p : Tm} (hm : 1 ≤ m) (hpF : WNF p)
    (hsh : (∃ j a, p = .Xi j a) ∨ ∃ s τ a, p = .Psi s τ a)
    (hy : WNF (.Psi .zero π (fund p .zero))) (hyp : ¬ Lt p (.Psi .zero π (fund p .zero)))
    (hpπ : Lt p π) (hlev : m < lev π) :
    ∀ f, f ∈ fr (.K m) π → f ∈ fr (.K m) p := by
  have hyl : lev (.Psi .zero π (fund p .zero)) = lev π := by simp only [lev]
  have hd : dom p ≠ .zero ∧ dom p ≠ .one := by
    rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
    · rw [dom_xi]; exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
    · by_cases hs : s = .zero
      · subst hs; exact dom_psi0_ne hpF
      · rw [dom_psi, if_neg hs]; exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
  have hup : isPrincipal p = true := by
    rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩ <;> rfl
  have hc : Chain p π ∧ m < lev p := by
    rcases triY hy hpF with h | h | h
    · have hl := lev_le_of_lt_gen h
      refine ⟨?_, by omega⟩
      have hmin := minOver_first hpF hup hd.1 hd.2 hy hpπ
      rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
      · obtain ⟨c₀, hch⟩ := chain_of_min hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inl ⟨j, a, rfl⟩)) h hpπ hmin
        exact chain_of_mchain hch
      · by_cases hs : s = .zero
        · subst hs
          by_cases hτ : τ = π
          · subst hτ; exact Chain.step (Chain.refl _)
          · obtain ⟨hyτ, hτπ, hminτ⟩ := min_tgt hy hpF hτ h hpπ hmin
            obtain ⟨c₀, hch⟩ := chain_of_min hy _ τ (Nat.le_refl _) hpF.psi.piF hpF.psi.tgt hyτ hτπ hminτ
            exact Chain.step (chain_of_mchain hch)
        · obtain ⟨c₀, hch⟩ := chain_of_min hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inr ⟨s, τ, a, rfl, hs⟩))
            h hpπ hmin
          exact chain_of_mchain hch
    · rw [← h]
      exact ⟨Chain.step (Chain.refl π), by rw [hyl]; exact hlev⟩
    · exact absurd h hyp
  exact fun f hf => fr_chain hc.1 hpF hm hc.2 hf

/-- 葉：`LostFrPsiRest35` から、`X = p` の族の閉包で種が運ばれ、`Ψ^0_π(p[0]) ≤ p` の場合を除いたもの -/
def LostFrPsiRest36 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ False) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          splitGtD p (info ζ).sums = none)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        ((p = lastT (info X).sums ∧ ∀ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') →
          idxOK π p = true ∨ dom R' ≠ .omega ∨ mkApp π (.psi0 π) pre' R' r' p .zero = none) ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    (∀ p, summands X = [p] → maxL (frB π X) = some p →
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = true →
      ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = .Psi .zero π (fund p .zero) → WNF (.Psi .zero π (fund p .zero)) → False) →
    KeptOr m π X

theorem rest35_of_rest36 (h : LostFrPsiRest36) : LostFrPsiRest35 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hc : ∃ p, summands X = [p] ∧ maxL (frB π X) = some p ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧ Carries m p (info (.Psi .zero π X)).seq ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = true ∧
      ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = .Psi .zero π (fund p .zero) ∧ WNF (.Psi .zero π (fund p .zero))
  · obtain ⟨p, hsum, hp, -, hcar, hlt, hfe, hyF⟩ := hc
    left
    have hXF := hRF.psi.aF
    have hXp : X = p := by
      have e := ofSummands_summands X hXF
      rw [hsum] at e
      exact e.symm
    have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
    have hpF := (wnf_of_maxL_frB hXF hp).1
    have hpπ : Lt p π := (fr_spec hpX).2
    have hlR : m < lev π := by
      have : m < lev (.Psi .zero π X) := by
        apply Classical.byContradiction; intro hc
        exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
      simpa only [lev] using this
    have hyp : ¬ Lt p (.Psi .zero π (fund p .zero)) := by
      rw [← hfe]; intro h'; exact hlt (ltB_iff.mpr h')
    have hsub := fr_pi_sub_seed hm hpF (fr_shape hpX) hyF hyp hpπ hlR
    refine keptFr_of_carries hd hR0 hcar ?_
    intro f hf
    rcases (mem_fr_psi_K hRK).mp hf with h' | h' | h'
    · simp [fr] at h'
    · exact hsub f h'
    · rw [hXp] at h'; exact h'
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      fun p hs hp hseq hcar hlt hfe hyF => hc ⟨p, hs, hp, hseq, hcar, hlt, hfe, hyF⟩

theorem ladderLB_of_leaves168 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest36) (hB : BigKeepRest23) (hBK : BigKeepKRest21)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves167 hI hD hS hSA hSD hSI hFL (rest35_of_rest36 hLP) hB hBK hFM

end RTKA.Fund
