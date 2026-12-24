import Compact.FS.LadKeepFr90

/-!
# Mahlo 添字つきの崩壊についての鎖と、床の種の前線

`chain_of_min`（`Ψ^0_π(A)` について極小な目標は `π` へ鎖でつながる）を、Mahlo 添字つきの崩壊 `y = Ψ^A_κ(γ)` に
一般化する：`y < τ < κ` の目標 `τ` が `y` について極小なら、`τ` から目標をたどると `κ` に着く。

床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ+1)`（`ζ` 極限）の基本列の 0 番目 `y = Ψ^A_κ(γ)` について、`ζ` の最後の加数 `p` は極小
（真の部分項で `p` 未満のものは `x₀ ≤ A` 未満、`x₀ ∈ C(γ, y)` なので崩壊の性質で `y` 未満）。
したがって `p ≥ y` なら `κ` の前線は `p` の前線に入る（`floor_tgt_sub_seed`）。これで後者の引数の葉の第 3 形の
塞がった挿入の後者の枝（`validR κ (γ - 1)` 偽）は `fr R ⊆ fr p` となって除ける。
-/

namespace RTKA.Fund
open RTKA RTKA.W Tm

/-- `y = Ψ^A_κ(γ)` について極小な、`y` と `κ` の間の目標は `κ` へ鎖でつながる -/
theorem chain_of_minM {A κ γ : Tm} (hy : WNF (.Psi A κ γ)) :
    ∀ (n : Nat) (τ : Tm), τ.size ≤ n → WNF τ → IsTgt τ → Lt (.Psi A κ γ) τ → Lt τ κ →
      MinOver (.Psi A κ γ) τ → Chain τ κ := by
  have hκF := hy.psi.piF
  have hγF := hy.psi.aF
  have hAF := hy.psi.xiF
  intro n
  induction n with
  | zero =>
    intro τ h
    have := Tm.size_pos τ
    omega
  | succ n ih =>
    intro τ hsz hτ ht h1 h2 hmin
    rcases ht with ⟨e, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ', c, rfl, hζ⟩
    · -- `Ω_e`：`e < y` なので `Ω_e ∈ C(γ, y)`、崩壊の性質で `Ω_e < y`
      exfalso
      have heF := hτ.om.1
      have heO : Lt e (.Om e) := hτ.om.2.2
      have hey : Lt e (.Psi A κ γ) :=
        hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
      have hC : inC (.Om e) γ (.Psi A κ γ) = true := by
        rw [inC_om]; exact WFY.inC_of_ltY γ heF hy hey
      exact Lt.asymmY hy hτ h1 (coll_psiY hy _ hτ hC h2)
    · -- `Ξ_m(q)`：`q` は `C(γ, y)` に入る
      exfalso
      have hqF := hτ.xi.2.1
      have hm := hτ.xi.1
      have hKF : WNF (.K m) := WNF.K' hm
      have hl : lev κ = m := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := lev_le_of_lt_gen h2
        simp only [lev] at a1 a2
        omega
      rcases (lt_psi_xiY hl).mp h1 with h | ⟨hqγ, hnC⟩
      · exact not_lt_of_leY hκF hτ (le_of_ne_gtY hκF hτ h) h2
      · have hτK : Lt (.Xi m q) (.K m) := (lt_K_iffY hτ hm).mpr (Nat.le_refl _)
        have hC : inC q γ (.Psi A κ γ) = true :=
          inC_of_fr_lt hqF hKF hy hqF hγF hτ.xi.2.2.2.2 (Or.inr (lt_transY hy hτ hKF h1 hτK)) (Or.inr hqγ)
            fun w hw => hmin w (subs_xi (fr_spec hw).1) (ne_of_size_lt (by
              have := size_le_of_mem_subs (fr_spec hw).1
              simp only [Tm.size]
              omega)) (FWOrder.k2x hτ w hw)
        rw [hC] at hnC
        cases hnC
    · -- `Ψ^ζ_κ'(c)`
      have hP := hτ.psi
      have hκ'F := hP.piF
      have hcF := hP.aF
      have hζF := hP.xiF
      have hl : lev κ = lev κ' := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := lev_le_of_lt_gen h2
        simp only [lev] at a1 a2
        omega
      have hfa : ∀ w, w ∈ fr κ' c → Lt w (.Psi A κ γ) := fun w hw =>
        hmin w (subs_psi_a (fr_spec hw).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hw).1))) (FWOrder.k2 hτ w hw)
      have hfs : ∀ w, w ∈ fr κ' ζ → Lt w (.Psi A κ γ) := fun w hw =>
        hmin w (subs_psi_s (fr_spec hw).1) (ne_of_mem_comp (Or.inl (fr_spec hw).1)) (FWOrder.k2s hτ w hw)
      have hfp : ∀ w, w ∈ fr κ' κ' → Lt w (.Psi A κ γ) := fun w hw =>
        hmin w (subs_psi_p (fr_spec hw).1) (ne_of_mem_comp (Or.inr (Or.inl (fr_spec hw).1))) (FWOrder.k2t hτ w hw)
      rcases triY hκ'F hκF with hκκ | hκκ | hκκ
      · -- `κ' < κ`：`κ'` も極小
        exact Chain.step (ih κ' (by simp only [Tm.size] at hsz; omega) hκ'F hP.tgt
          (lt_transY hy hτ hκ'F h1 (lt_psi_targetY hτ)) hκκ (MinOver.tgt hτ hmin))
      · -- `κ' = κ`
        subst hκκ
        exact Chain.step (Chain.refl _)
      · -- `κ < κ'` は起きない
        exfalso
        have hne : Tm.Psi A κ γ ≠ .Psi ζ κ' c := fun e => by
          cases e
          exact Lt.irrefl _ hκκ
        have hyκ' : Lt (.Psi A κ γ) κ' := lt_transY hy hτ hκ'F h1 (lt_psi_targetY hτ)
        rcases (lt_psi_psiY hl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
        · exact h h2
        · exact Lt.asymmY hτ hκF h2 (coll_psiY hτ κ hκF h.2.2.2 hκκ)
        · have hcγ : Le c γ := le_of_ne_gtY hcF hγF h.1
          apply h.2
          exact ⟨inC_of_fr_lt hcF hκ'F hy hcF hγF hP.Ca (Or.inr hyκ') hcγ hfa,
            inC_of_fr_lt hζF hκ'F hy hcF hγF hP.Cxi (Or.inr hyκ') hcγ hfs,
            inC_of_fr_lt hκ'F hκ'F hy hcF hγF hP.Cpi (Or.inr hyκ') hcγ hfp⟩
        · rw [h.2.1] at hκκ
          exact Lt.irrefl _ hκκ
        · obtain ⟨hζA, hnC⟩ := h
          have hC : inC ζ A (.Psi A κ γ) = true :=
            inC_of_fr_lt hζF hτ hy hζF hAF (FWOrder.ms hτ) (Or.inr h1) (Or.inr hζA) fun w hw =>
              hmin w (subs_psi_s (fr_spec hw).1) (ne_of_mem_comp (Or.inl (fr_spec hw).1)) (fr_spec hw).2
          rw [hC] at hnC
          cases hnC

/-- `min_tgt` の一般化：`y = Ψ^A_κ(γ)` について極小な `Ψ^0_ρ(a)`（`ρ ≠ κ`）の目標は `κ` 未満で極小 -/
theorem min_tgtM {A κ γ ρ a : Tm} (hy : WNF (.Psi A κ γ)) (hw : WNF (.Psi .zero ρ a)) (hρκ : ρ ≠ κ)
    (h1 : Lt (.Psi A κ γ) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) κ)
    (hmin : MinOver (.Psi A κ γ) (.Psi .zero ρ a)) :
    Lt (.Psi A κ γ) ρ ∧ Lt ρ κ ∧ MinOver (.Psi A κ γ) ρ := by
  have hκF := hy.psi.piF
  have hγF := hy.psi.aF
  have hρF := hw.psi.piF
  have haF := hw.psi.aF
  have hyρ : Lt (.Psi A κ γ) ρ := lt_transY hy hw hρF h1 (lt_psi_targetY hw)
  refine ⟨hyρ, ?_, MinOver.tgt hw hmin⟩
  have hl : lev κ = lev ρ := by
    have a1 := lev_le_of_lt_gen h1
    have a2 := lev_le_of_lt_gen h2
    simp only [lev] at a1 a2
    omega
  rcases triY hρF hκF with h | h | hκρ
  · exact h
  · exact absurd h hρκ
  · exfalso
    have hne : Tm.Psi A κ γ ≠ .Psi .zero ρ a := fun e => by
      cases e
      exact hρκ rfl
    have hfa : ∀ w, w ∈ fr ρ a → Lt w (.Psi A κ γ) := fun w hw' =>
      hmin w (subs_psi_a (fr_spec hw').1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hw').1))) (FWOrder.k2 hw w hw')
    have hfp : ∀ w, w ∈ fr ρ ρ → Lt w (.Psi A κ γ) := fun w hw' =>
      hmin w (subs_psi_p (fr_spec hw').1) (ne_of_mem_comp (Or.inr (Or.inl (fr_spec hw').1))) (FWOrder.k2t hw w hw')
    rcases (lt_psi_psiY hl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
    · exact h h2
    · exact Lt.asymmY hw hκF h2 (coll_psiY hw κ hκF h.2.2.2 hκρ)
    · have haγ : Le a γ := le_of_ne_gtY haF hγF h.1
      apply h.2
      exact ⟨inC_of_fr_lt haF hρF hy haF hγF hw.psi.Ca (Or.inr hyρ) haγ hfa, inC_zero _ _,
        inC_of_fr_lt hρF hρF hy haF hγF hw.psi.Cpi (Or.inr hyρ) haγ hfp⟩
    · exact hρκ h.2.1
    · rw [inC_zero] at h
      exact Bool.noConfusion h.2

/-- 種 `p` が `y = Ψ^A_κ(γ)` 以上 `κ` 未満で `y` について極小なら、`κ` の前線は `p` の前線に入る -/
theorem fr_tgt_sub_seedM {m : Nat} {A κ γ p : Tm} (hm : 1 ≤ m) (hpF : WNF p)
    (hsh : (∃ j a, p = .Xi j a) ∨ ∃ s τ a, p = .Psi s τ a)
    (hy : WNF (.Psi A κ γ)) (hmin : MinOver (.Psi A κ γ) p) (hyp : ¬ Lt p (.Psi A κ γ))
    (hpκ : Lt p κ) (hlev : m < lev κ) :
    ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) p := by
  have hyl : lev (.Psi A κ γ) = lev κ := by simp only [lev]
  have hc : Chain p κ ∧ m < lev p := by
    rcases triY hy hpF with h | h | h
    · have hl := lev_le_of_lt_gen h
      refine ⟨?_, by omega⟩
      rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
      · exact chain_of_minM hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inl ⟨j, a, rfl⟩)) h hpκ hmin
      · by_cases hs : s = .zero
        · subst hs
          by_cases hτ : τ = κ
          · subst hτ; exact Chain.step (Chain.refl _)
          · obtain ⟨hyτ, hτκ, hminτ⟩ := min_tgtM hy hpF hτ h hpκ hmin
            exact Chain.step (chain_of_minM hy _ τ (Nat.le_refl _) hpF.psi.piF hpF.psi.tgt hyτ hτκ hminτ)
        · exact chain_of_minM hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inr ⟨s, τ, a, rfl, hs⟩)) h hpκ hmin
    · rw [← h]
      exact ⟨Chain.step (Chain.refl κ), by rw [hyl]; exact hlev⟩
    · exact absurd h hyp
  exact fun f hf => fr_chain hc.1 hpF hm hc.2 hf

/-- 床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ+1)`（`ζ` 極限）で、`ζ` の最後の加数 `p` は、基本列の 0 番目 `Ψ^A_κ(γ)` について極小
    （`p` の真の部分項で `p` 未満のものは `x₀ ≤ A < Ψ^A_κ(γ)`） -/
theorem psi_seed_minOver {ζ κ γ p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) (sc γ))) (hζ0 : ζ ≠ .zero)
    (hs : ¬ isSucc ζ = true) (hpe : lastT (info ζ).sums = p) (hpκ : Lt p κ) :
    MinOver (s0Of (.Psi ζ κ γ) κ γ ζ).first p := by
  have hρ := ht.psi.piF
  have hP := hρ.psi
  have hζF := hP.xiF
  have hκF := hP.piF
  have hγF := hP.aF
  have hc : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain (X := sc γ) ht hc
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) (sc γ)) → u ≠ .Psi .zero (.Psi ζ κ γ) (sc γ) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, hsum, -, -, hRe, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, hz₀μ, -, -, -, hx₀g⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by
    rcases hP₀ with h | h <;> exact h
  subst e0
  rw [hz₀]
  rw [hz₀] at hfF
  have hRp : R = p := hRe.symm.trans hpe
  subst hRp
  have hAF := hfF.psi.xiF
  have hRm : R ∈ summands ζ := by rw [hsum]; simp
  have hpF : WNF R := (summands_WNF _ hζF R hRm).1
  intro v hv hne hlt
  have hvx : Lt v x₀ := hx₀g v hv hne hlt
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hζF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hN)
  have hyF : WNF (nsum x₀ .zero) := wnf_nsum hx₀F WNF.zero
  have hms : inC (approx pre .zero x₀) (approx pre .zero x₀) (.Psi (approx pre .zero x₀) κ γ) = true :=
    FWOrder.ms hfF
  have h1 : inC (nsum x₀ .zero) (approx pre .zero x₀) (.Psi (approx pre .zero x₀) κ γ) = true :=
    (inC_iff_summands hyF).mpr fun q hq => inC_of_mem_summands hAF hms (mem_summands_oadd_right hpreF hyF hq)
  have h2 := inC_nsum_left hx₀F WNF.zero h1
  have hAγ : Le (approx pre .zero x₀) γ :=
    Or.inr (lt_of_lt_of_leY hAF hζF hγF hz₀μ (le_of_ne_gtY hζF hγF hP.le))
  have h3 : inC x₀ γ (.Psi (approx pre .zero x₀) κ γ) = true := WFY.inC_mono_g hx₀F hAF hγF hAγ h2
  have hx₀p : Lt x₀ R := by rw [nsum_zero x₀ hx₀F] at hyR; exact hyR
  have hx₀κ : Lt x₀ κ := lt_transY hx₀F hpF hκF hx₀p hpκ
  have h4 := coll_psiY hfF x₀ hx₀F h3 hx₀κ
  exact lt_transY (hpF.of_mem_subs hv) hx₀F hfF hvx h4


/-- 床 `Ψ^0_{Ψ^ζ_κ(γ)}(X)`（`ζ` 極限）で、`ζ` の最後の加数 `p` が基本列の 0 番目以上で `κ` 未満なら、
    `κ` の前線は `p` の前線に入る -/
theorem floor_tgt_sub_seed {m : Nat} {ζ κ γ X p : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero (.Psi ζ κ γ) X))
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m)) (hζ0 : ζ ≠ .zero) (hzs : ¬ isSucc ζ = true)
    (hpe : lastT (info ζ).sums = p) (hpL : p ∈ fr κ (lastT (info ζ).sums))
    (hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true) :
    ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) p := by
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have ht' := wnf_base_psi hρ hζ0
  obtain ⟨A, hfe, hfF, -⟩ := psi_key hRF hζ0 hzs hge
  have hpκ : Lt p κ := (fr_spec hpL).2
  have hmin := psi_seed_minOver ht' hζ0 hzs hpe hpκ
  rw [hfe] at hmin hge
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
  have hlev : m < lev κ := by
    have : m < lev (.Psi .zero (.Psi ζ κ γ) X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    simpa only [lev] using this
  exact fr_tgt_sub_seedM hm hpF (fr_shape hpL) hfF hmin (fun h => hge (ltB_iff.mpr h)) hpκ hlev

/-- 後者の引数の残りの形（`SuccResid7n` の第 3 形から、γ への挿入が塞がる枝（`p ≥ L`）を全て除いたもの） -/
def SuccResid7o (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      ¬ lev p < j ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ lev p < lev κ ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
        mkApp π (.psi0 κ) pre R r p .zero ≠ none) ∧
      (¬ ltB p (lastT (info γ).sums) = true → (lastS (info γ).sums).dom ≠ .one →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠ none) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega → ∀ c,
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero c)) ∧
      ¬ (isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom = .one → (leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = true → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        ∀ σ, dom (lastT (info γ).sums) = .big σ → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom ≠ .one → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom = .one → validR κ (pred γ) = false) ∧
      idxOK κ p = true ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid26Or` で、残りの形を `SuccResid7o` に狭めたもの -/
def SuccResid27Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7o m π X → KeptOr m π X

theorem succResid26Or_of (h : SuccResid27Or) : SuccResid26Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hNo, hVf, hIdx, hmk, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · apply h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
    refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hNo, hVf, hIdx, ?_, hmk, he, hcar, hnc⟩))
    intro t hsg hlt
    by_cases hd1 : (lastS (info γ).sums).dom = .one
    · have hρ := hRF.psi.piF
      have hPρ := hρ.psi
      have hκF := hPρ.piF
      have hζF := hPρ.xiF
      have hγF := hPρ.aF
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
      have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
      have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
      have hpe : lastT (info ζ).sums = p := hall _ hζL
      have hge0 : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by
        unfold s0Of; rw [mkApp_idx_zero]; exact hl
      have hκp := floor_tgt_sub_seed hm hRF hRK hζ0 hzs hpe hpL hge0
      have hvf := hVf t hsg hlt hIdx hd1
      -- γ は後者
      have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
      have hLm : lastT (info γ).sums ∈ summands γ := by rw [summands_pre_last hγ0]; simp
      obtain ⟨hLF, hLp⟩ := summands_WNF _ hγF _ hLm
      have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
      have hdL : dom (lastT (info γ).sums) = .one := by rw [hlast] at hd1; exact hd1
      have hL1 : lastT (info γ).sums = .one := by
        have := (dom_eq_one_iff hLF).mp hdL
        rw [isSucc_principal hLp] at this
        simpa using this
      have hγs : isSucc γ = true := by
        unfold isSucc; rw [summands_pre_last hγ0, hL1]; simp
      have hX := floor_eq_succ_psi hRF hs hv
      subst hX
      have hKF : WNF (.K m) := WNF.K' hm
      have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hρ hKF (lt_psi_targetY hRF) h)
      have hκK : ¬ Lt κ (.K m) := fun h => hπK (lt_transY hρ hκF hKF (lt_psi_targetY hρ) h)
      have hγp : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) p := fun f hf =>
        hκp f (fr_pred_sub_tgt hρ hγs hvf hκK f hf)
      apply hnc
      intro f hf
      rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
      · rcases (mem_fr_psi_K hπK).mp hf with h' | h' | h'
        · exact (fr_iff_of_all_eq hζF hζ0 hall f).mp h'
        · exact hκp f h'
        · exact hγp f h'
      · rw [fr_succT] at hf; exact hγp f hf
    · exact hNo t hsg hlt hIdx hd1
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr (Or.inr h4)))

theorem ladderLB_of_leaves207 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid27Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves206 hI hD hS hSA hSD hSI hFL (succResid26Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
