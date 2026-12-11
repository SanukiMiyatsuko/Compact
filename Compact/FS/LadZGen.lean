import Compact.FS.LadFirst

/-! 一般の目標の z 側：崩壊 `w = Ψ^0_π(W)` の 0 番目の下界（極限の引数）。

* `plain_le_first`：`W` が極限なら、`w[0]` は素の近似の 0 番目以上。前線の最大 `p` が素の近似の 0 番目以上なら、
  `p` は `w` の真の部分項で `w` 未満なので、隙間（`gap_first`）で `p < w[0]`。
* `mkApp_plain_valid`：`W[0]` が有効（目標の引数の下限を越える）なら、素の近似に調整は入らない
  （調整なしの近似は `W[0]` 以上なので有効）。
* `zside_lim_gen`：`W` が極限で `W[0]` が有効なら、標準形の `q = Ψ^0_π(V) ≤ w[0]` で、`W[0] ≤ V`・
  `W[0] ∈ C(V, q)`・`V` は `W[0]` か後者でない、を満たすものがある。 -/

namespace RTKA.Fund

open Tm W

/-- 極限の引数の崩壊の列 -/
theorem cs_lim {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true) :
    cs π W = limitSeq π (info π).fam π W (info W).sums none := by
  unfold cs cseq
  rw [ite_eq_right hW0]
  have hd := lastS_dom hw.psi.aF hW0
  split
  · rename_i h
    rw [hd] at h
    exact absurd ((dom_eq_one_iff hw.psi.aF).mp h) hs
  · rfl

/-- 極限の引数の列は、素の近似そのものか、素の近似の 0 番目以上の前線を持つ -/
theorem limit_out {π W : Tm} {πf : Fam} (hW : WNF W) {s0 : SeqD}
    (hs0 : (mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero .zero).getD
      .none = s0)
    (hs0F : WNF s0.first) :
    limitSeq π πf π W (info W).sums none = s0 ∨ ∃ p, p ∈ fr π W ∧ Le s0.first p := by
  unfold limitSeq
  dsimp only
  rw [hs0]
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  rw [hmo]
  cases hm : maxL (frB π W) with
  | none => exact Or.inl rfl
  | some p =>
    dsimp only
    have hpm : p ∈ fr π W := by
      have := maxL_mem hm
      rwa [frB_eq_fr] at this
    have hpF : WNF p := hW.of_mem_subs (fr_spec hpm).1
    by_cases h1 : ltB p s0.first = true
    · rw [ite_eq_left h1]
      exact Or.inl rfl
    · exact Or.inr ⟨p, hpm, le_of_not_ltY hpF hs0F fun h => h1 (ltB_iff.mpr h)⟩

/-- 崩壊の引数の前線は、崩壊の 0 番目未満（隙間） -/
theorem fr_lt_fund0 {π W p : Tm} (hw : WNF (.Psi .zero π W)) (hp : p ∈ fr π W) :
    Lt p (fund (.Psi .zero π W) .zero) := by
  have hd := dom_psi0_ne hw
  refine gap_first hw rfl hd.1 hd.2 (subs_psi_a (fr_spec hp).1) (ne_of_size_lt ?_) (FWOrder.k2 hw p hp)
  have := size_le_of_mem_subs (fr_spec hp).1
  simp only [Tm.size]
  omega

/-- 極限の引数：`w[0]` は素の近似の 0 番目以上 -/
theorem plain_le_first {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    {s0 : SeqD}
    (hs0 : mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero .zero
      = some s0) :
    Le s0.first (fund (.Psi .zero π W) .zero) := by
  have hWF := hw.psi.aF
  obtain ⟨hs0F, -⟩ := plain_first_wnf hw hW0 hs hs0
  have hf := fund_wnf hw WNF.zero
  have hs0' : (mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
      .zero).getD .none = s0 := by rw [hs0]; rfl
  rcases limit_out (πf := (info π).fam) hWF hs0' hs0F with e | ⟨p, hpm, hle⟩
  · rw [fund_psi0_first hw, cs_lim hw hW0 hs, e]
    exact Or.inl rfl
  · have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
    exact le_transY hs0F hpF hf hle (Or.inr (fr_lt_fund0 hw hpm))

/-- `W[0]` が有効なら、素の近似に調整は入らない -/
theorem mkApp_plain_valid {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    (hval : ∀ r, argR? π = some r → Lt r (fund W .zero)) :
    mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero .zero =
      some (.app π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        (kAdj π π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums))) := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info W).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info W).sums := ⟨_, rfl⟩
  have hr : lastS (info W).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums W)
  have hsum : summands W = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hW0
  rw [← hpre_def, ← hR_def, hr]
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreN := nfl_append_left hNs
  have hpreF := wnf_ofSummands hpreN
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands W).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have hk0 := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  generalize hk0e : kAdj π π (.psi0 π) pre R (info R).seq = k0 at hk0
  -- `W[0] = pre ⊕ R[0]`
  have hW0e := fund_of_summands_last pre hWF hsum
  have hR0e : fund R .zero = (info R).seq.first := fund_zero_first hd0 hd1
  have hfRF := fund_wnf hRN.1 WNF.zero
  have hkx : WNF (oadd k0 (info R).seq.first) := by
    rw [← hR0e]
    exact wnf_oadd hk0.hF hfRF
  -- 調整なしの近似は `W[0]` 以上
  have happ : Le (fund W .zero) (combine (.psi0 π) pre k0 .zero (info R).seq.first) := by
    show Le (fund W .zero) (oadd (ofSummands pre) (nsum (oadd k0 (info R).seq.first) .zero))
    rw [nsum_zero _ hkx, hW0e, hR0e]
    rw [← hR0e] at hkx ⊢
    exact oadd_le_oadd hpreF hfRF hkx (le_oadd_right hk0.hF hfRF)
  have hvalid : validR π (combine (.psi0 π) pre k0 .zero (info R).seq.first) = true := by
    unfold validR
    cases hra : argR? π with
    | none => rfl
    | some rr =>
      simp only
      have hrrF := wnf_of_argR hπ hra
      have hW0F := fund_wnf hWF WNF.zero
      have hAF : WNF (combine (.psi0 π) pre k0 .zero (info R).seq.first) := by
        show WNF (oadd (ofSummands pre) (nsum (oadd k0 (info R).seq.first) .zero))
        rw [nsum_zero _ hkx]
        exact wnf_oadd hpreF hkx
      exact ltB_iff.mpr (lt_of_lt_of_leY hrrF hW0F hAF (hval rr hra) happ)
  unfold mkApp
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Gen.tgt?]
  rw [hk0e]
  split
  · rfl
  · rename_i rt hrt
    have hne := mkApp_plain_ne_none hWF hW0 hw.psi (ceil := π) (r := (info R).seq)
    rw [← hpre_def, ← hR_def] at hne
    unfold mkApp at hne
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Gen.tgt?] at hne
    rw [hrt] at hne
    simp only at hne ⊢
    split
    · rename_i hle
      rw [ite_eq_left hle] at hne
      exact absurd rfl hne
    · first
      | rfl
      | simp [hvalid]

/-- 極限の引数の z 側：`W[0]` が有効なら、標準形の `q = Ψ^0_π(V) ≤ w[0]` で `W[0] ≤ V`・`W[0] ∈ C(V, q)`・
    `V` は `W[0]` か後者でない、を満たすものがある -/
theorem zside_lim_gen {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    (hval : ∀ r, argR? π = some r → Lt r (fund W .zero)) :
    ∃ V, WNF (.Psi .zero π V) ∧ Le (.Psi .zero π V) (fund (.Psi .zero π W) .zero) ∧
      Le (fund W .zero) V ∧ inC (fund W .zero) V (.Psi .zero π V) = true ∧
      (V = fund W .zero ∨ ¬ isSucc V = true) := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  have hm := mkApp_plain_valid hw hW0 hs hval
  have hle0 := plain_le_first hw hW0 hs hm
  obtain ⟨hfw, -⟩ := plain_first_wnf hw hW0 hs hm
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info W).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info W).sums := ⟨_, rfl⟩
  have hr : lastS (info W).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums W)
  rw [← hpre_def, ← hR_def, hr] at hle0 hfw
  have hsum : summands W = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hW0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreN := nfl_append_left hNs
  have hpreF := wnf_ofSummands hpreN
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands W).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have hk0 := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  generalize hk0e : kAdj π π (.psi0 π) pre R (info R).seq = k0 at hk0 hle0 hfw
  -- 素の近似の 0 番目（調整 `k'` は `k0` か、0 番目を切るとき `0`：`W[0]` は有効）
  obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 π π pre R (info R).seq .zero k0
  obtain ⟨hxF, hRx, hxC⟩ := first_x_spec hRN.1 hd0 hd1 hk0.hF WNF.zero hxd
  rw [hx] at hle0 hfw
  have hW0e := fund_of_summands_last pre hWF hsum
  have hk0n : NodeOrZero k0 := hk0e ▸ kAdj_node _ _ _ _ _ _
  have hk'0 : k' = k0 ∨ k' = .zero := by
    rcases hk' with h | ⟨rfl, -, σ, hd⟩
    · exact Or.inl h
    · obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
      have hz := (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1
      refine Or.inr (adjCut_valid hz hk0.hF ?_)
      have e : combine (.psi0 π) pre .zero .zero ((info R).seq.big .zero) = fund W .zero := by
        rw [hW0e, fund_zero_first hd0 hd1, first_of_big hd]
        show oadd (ofSummands pre) (nsum (oadd .zero _) .zero) = _
        rw [zero_oadd hz, nsum_zero _ hz]
      rw [e]
      unfold validR
      cases hq : argR? π with
      | none => rfl
      | some q => exact ltB_iff.mpr (hval q hq)
  have hk'F : WNF k' := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hF
    · exact WNF.zero
  have hk'R : Lt k' R := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hR
    · exact zero_lt hR0
  have hk'n : NodeOrZero k' := by
    rcases hk'0 with rfl | rfl
    · exact hk0n
    · exact Or.inl rfl
  have hqF : WNF (.Psi .zero π (combine (.psi0 π) pre k' .zero x)) := hfw
  have hkx : WNF (oadd k' x) := wnf_oadd hk'F hxF
  have hVe : combine (.psi0 π) pre k' .zero x = oadd (ofSummands pre) (oadd k' x) := by
    show oadd (ofSummands pre) (nsum (oadd k' x) .zero) = _
    rw [nsum_zero _ hkx]
  -- `x < R`
  have hxR : Lt x R := first_x_lt hRN.1 hd0 hd1 hk0.hF WNF.zero hxd
  have hkxR : Lt (oadd k' x) R := oadd_lt_prin hk'F hxF hRN.2 hk'R hxR
  have hfRF := fund_wnf hRN.1 WNF.zero
  -- `W[0] ≤ V` と `W[0] ∈ C(V, q)`
  have hle : Le (fund W .zero) (combine (.psi0 π) pre k' .zero x) := by
    rw [hW0e, hVe]
    exact oadd_le_oadd hpreF hfRF hkx (le_transY hfRF hxF hkx hRx (le_oadd_right hk'F hxF))
  have hC : inC (fund W .zero) (combine (.psi0 π) pre k' .zero x)
      (.Psi .zero π (combine (.psi0 π) pre k' .zero x)) = true := by
    have hV := inC_arg_psi hqF
    have hV' : inC (oadd (ofSummands pre) (oadd k' x)) (combine (.psi0 π) pre k' .zero x)
        (.Psi .zero π (combine (.psi0 π) pre k' .zero x)) = true := by
      rw [← hVe]; exact hV
    obtain ⟨h1, h2⟩ := inC_oadd_parts hNs hkx hkxR hV'
    have h3 : inC x _ _ = true := (inC_iff_summands hxF).mpr fun s hs => by
      refine inC_of_mem_summands hkx h2 ?_
      cases hsx : summands x with
      | nil => rw [hsx] at hs; cases hs
      | cons h t =>
        rw [summands_oadd hsx (nfl_principal (nfl_summands hk'F)) (nfl_principal (nfl_summands hxF))]
        exact List.mem_append_right _ (hsx ▸ hs)
    rw [hW0e]
    exact inC_oadd hpreF hfRF h1 (hxC _ _ hqF.psi.aF hqF h3)
  -- `V` は `W[0]` そのものか、後者でない
  have hVd : combine (.psi0 π) pre k' .zero x = fund W .zero ∨
      ¬ isSucc (combine (.psi0 π) pre k' .zero x) = true := by
    rw [hVe]
    rcases hxd with ⟨hnb, hxe⟩ | ⟨σ, hd, hxe⟩
    · left
      have hk00 : k' = .zero := by
        rcases hk' with rfl | ⟨-, -, σ, hd⟩
        · rw [← hk0e]; exact kAdj_nat hnb
        · exact absurd hd (hnb σ)
      have hdo : (info R).seq.dom = .omega := by
        cases h : (info R).seq.dom with
        | zero => exact absurd h hd0
        | one => exact absurd h hd1
        | omega => rfl
        | big σ => exact absurd h (hnb σ)
      rw [hk00, zero_oadd hxF, hW0e, hxe, fund_zero_first hd0 hd1, first_of_nat hdo]
    · obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
      obtain ⟨γ, hγ, hγσ, hγns, hxγ⟩ : ∃ γ, WNF γ ∧ Lt γ σ ∧ ¬ isSucc γ = true ∧ x = (info R).seq.big γ := by
        rcases hxe with h | h
        · exact ⟨.zero, WNF.zero, zero_lt hreg.ne_zero, by simp [isSucc, summands], h⟩
        · obtain ⟨hγ, hγσ⟩ := gam0_spec (τ := π) (π := π) (pre := pre) (R := R) (r := (info R).seq)
            hU.hσF hreg.ne_zero hk0.hF WNF.zero
          exact ⟨_, hγ, hγσ, gam0_ns (τ := π) (π := π) (pre := pre) (R := R) (r := (info R).seq)
            hU.hσF hreg.ne_zero hk0.hF WNF.zero, h⟩
      have hxns : ¬ isSucc x = true := by rw [hxγ]; exact hU.ns hRN.2 _ hγ hγσ hγns
      by_cases hx0 : x = .zero
      · by_cases hk00 : k' = .zero
        · left
          have hR00 : fund R .zero = .zero := by
            rcases hRx with e | h
            · rw [e, hx0]
            · rw [hx0] at h
              exact absurd h (not_lt_zero _)
          rw [hk00, hx0, hW0e, hR00]
          rfl
        · right
          rw [hx0, oadd_zero]
          exact not_succ_oadd hpreF hk'F hk00 hk'n.ns
      · right
        have hkx0 : oadd k' x ≠ .zero := fun e => by
          have h1 := le_oadd_right hk'F hxF
          rw [e] at h1
          rcases h1 with h1 | h1
          · exact hx0 h1
          · exact not_lt_zero _ h1
        exact not_succ_oadd hpreF hkx hkx0 (not_succ_oadd hk'F hxF hx0 hxns)
  exact ⟨_, hqF, hle0, hle, hC, hVd⟩

end RTKA.Fund
