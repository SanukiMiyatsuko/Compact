import Compact.FS.LadKeepFr27

/-! 共終数が正則項の崩壊 `Ψ^0_π(X)` のうち、目標 `Ξ_j(q)`・`Ψ^ζ_κ(γ)` の極限の段の素の近似
（`Ξ_j(pre ⊕ (1 # L[ξ]))`・`Ψ^{pre ⊕ L[ξ]}_κ(γ)`）では、`L` の前線は `L[ξ]` に運ばれる（`BigKeepAt`・`BigKeepKAt`）。 -/

namespace RTKA.Fund

open Tm W

theorem fr_keep_core2 {m : Nat} {X L y f : Tm} {pre : List Tm} (hXF : WNF X) (hsum : summands X = pre ++ [L])
    (hLF : WNF L) (hyF : WNF y) (hyL : Lt y L)
    (hL : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) y) (hf : f ∈ fr (.K m) X) :
    f ∈ fr (.K m) (oadd (ofSummands pre) y) := by
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hyF (keep_of_lt hXF hsum hLF hyF hyL) hpre'
  · rw [List.mem_singleton] at hs'; subst hs'
    exact fr_oadd_of_right hpreF hyF (hL f hfs)

/-- 共終数が正則項の項は `1` より大きい -/
theorem one_lt_of_big {L σ : Tm} (hLF : WNF L) (hd : dom L = .big σ) : Lt .one L := by
  rcases le_of_not_ltY hLF WNF.one (fun h => by
    rw [lt_oneY hLF h] at hd; cases hd) with e | h
  · rw [← e] at hd; cases hd
  · exact h

/-- 極限の段の素の近似の共通部分：`seq.dom = big σ` から `r` の共終数と `q ≠ 0` -/
theorem app_big_dom {τ : Tm} {g : Gen} {qs : DL} {P c σ : Tm} {s : SeqD}
    (he : s = .app τ g (preT qs) (lastT qs) (lastS qs) P c) (hd : s.dom = .big σ) :
    (lastS qs).dom = .big σ ∧ ltB σ τ = true := by
  subst he
  revert hd
  simp only [SeqD.dom]
  cases (lastS qs).dom with
  | big σ' =>
    cases h : ltB σ' τ with
    | true => intro e; dsimp only at e; rw [h] at e; simp only [↓reduceIte] at e; cases e; exact ⟨rfl, h⟩
    | false => intro e; dsimp only at e; rw [h] at e; simp at e
  | _ => intro e; cases e

theorem bigKeepK_xi_plain {j : Nat} {q X : Tm} (hIH : BigKeepKAt (lastT (info q).sums)) (hX : X = succT q)
    (he : (info (.Psi .zero (.Xi j q) X)).seq =
      .app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) :
    BigKeepKAt (.Psi .zero (.Xi j q) X) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hπF := hLF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hKnF : WNF (.K n) := dom_big_wnf hLF hd
  have hrd := app_big_dom he hd
  have hq : q ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info q).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info q).sums := ⟨_, rfl⟩
  have hrs : lastS (info q).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums q)
  have hsum : summands q = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH
  rw [hrs] at hrd
  have hLm : L ∈ summands q := by rw [hsum]; simp
  obtain ⟨hL'F, hL'p⟩ := summands_WNF _ hqF L hLm
  have hdL : dom L = .big (.K n) := hrd.1
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 ξ hξF hξ
  have hσπ : Lt (.K n) (.Xi j q) := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) (.Xi j q) := lt_transY hKF hKnF hπF hKn hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero (.Xi j q) X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_of_leY hKF hπF (Or.inr hKπ)
  have hj : m < j := by
    apply Classical.byContradiction; intro hc
    exact hπK ((lt_K_iffY hπF hm).mpr (by simp only [lev]; omega))
  have hBe : (info (.Psi .zero (.Xi j q) X)).seq.big ξ =
      .Xi j (oadd (ofSummands pre) (nsum .one ((info L).seq.big ξ))) := by
    rw [he]
    show Tm.Xi j (oadd (ofSummands pre) (nsum .one (nsum .zero ((info L).seq.big ξ)))) = _
    rw [zero_nsum _ hbF]
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Xi j (oadd (ofSummands pre) (nsum .one ((info L).seq.big ξ)))) (.K m) :=
    not_lt_K_of_lev hm hBF (by simp only [lev]; omega)
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hqF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hyF : WNF (nsum .one ((info L).seq.big ξ)) := wnf_nsum WNF.one hbF
  have hyL : Lt (nsum .one ((info L).seq.big ξ)) L :=
    nsum_lt_prin WNF.one hbF hL'p (one_lt_of_big hL'F hdL) hbL
  refine (mem_fr_xi_K hBK).mpr ?_
  rcases hf with hf | hf
  · have hfq : f ∈ fr (.K m) q := by
      rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
      · exact (mem_fr_xi_K hπK).mp hf
      · rw [hX, fr_succT] at hf; exact hf
    exact fr_keep_core2 hqF hsum hL'F hyF hyL
      (fun f hf => fr_nsum_right' (hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inl hf))) hfq
  · exact fr_oadd_of_right hpreF hyF (fr_nsum_right' (hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inr hf)))

theorem bigKeep_xi_plain {j : Nat} {q X : Tm} (hIH : BigKeepAt (lastT (info q).sums)) (hX : X = succT q)
    (he : (info (.Psi .zero (.Xi j q) X)).seq =
      .app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) :
    BigKeepAt (.Psi .zero (.Xi j q) X) := by
  intro m σ hm hLF hd hKσ f hf
  have hπF := hLF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom he hd
  have hq : q ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info q).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info q).sums := ⟨_, rfl⟩
  have hrs : lastS (info q).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums q)
  have hsum : summands q = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH
  rw [hrs] at hrd
  have hLm : L ∈ summands q := by rw [hsum]; simp
  obtain ⟨hL'F, hL'p⟩ := summands_WNF _ hqF L hLm
  have hdL : dom L = .big σ := hrd.1
  have hσF := dom_big_wnf hL'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hσπ : Lt σ (.Xi j q) := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) (.Xi j q) := lt_transY hKF hσF hπF hKσ hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero (.Xi j q) X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_of_leY hKF hπF (Or.inr hKπ)
  have hj : m < j := by
    apply Classical.byContradiction; intro hc
    exact hπK ((lt_K_iffY hπF hm).mpr (by simp only [lev]; omega))
  have hBe : (info (.Psi .zero (.Xi j q) X)).seq.big .zero =
      .Xi j (oadd (ofSummands pre) (nsum .one ((info L).seq.big .zero))) := by
    rw [he]
    show Tm.Xi j (oadd (ofSummands pre) (nsum .one (nsum .zero ((info L).seq.big .zero)))) = _
    rw [zero_nsum _ hbF]
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Xi j (oadd (ofSummands pre) (nsum .one ((info L).seq.big .zero)))) (.K m) :=
    not_lt_K_of_lev hm hBF (by simp only [lev]; omega)
  have hyF : WNF (nsum .one ((info L).seq.big .zero)) := wnf_nsum WNF.one hbF
  have hyL : Lt (nsum .one ((info L).seq.big .zero)) L :=
    nsum_lt_prin WNF.one hbF hL'p (one_lt_of_big hL'F hdL) hbL
  refine (mem_fr_xi_K hBK).mpr ?_
  have hfq : f ∈ fr (.K m) q := by
    rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
    · exact (mem_fr_xi_K hπK).mp hf
    · rw [hX, fr_succT] at hf; exact hf
  exact fr_keep_core2 hqF hsum hL'F hyF hyL
    (fun f hf => fr_nsum_right' (hIH m σ hm hL'F hdL hKσ f hf)) hfq

theorem bigKeepK_idx_plain {ζ κ γ X : Tm} (hIH : BigKeepKAt (lastT (info ζ).sums)) (hX : X = succT γ)
    (he : (info (.Psi .zero (.Psi ζ κ γ) X)).seq =
      .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) :
    BigKeepKAt (.Psi .zero (.Psi ζ κ γ) X) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hπF := hLF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hKnF : WNF (.K n) := dom_big_wnf hLF hd
  have hrd := app_big_dom he hd
  have hq : ζ ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info ζ).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info ζ).sums := ⟨_, rfl⟩
  have hrs : lastS (info ζ).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums ζ)
  have hsum : summands ζ = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH
  rw [hrs] at hrd
  have hLm : L ∈ summands ζ := by rw [hsum]; simp
  obtain ⟨hL'F, -⟩ := summands_WNF _ hζF L hLm
  have hdL : dom L = .big (.K n) := hrd.1
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 ξ hξF hξ
  have hσπ : Lt (.K n) (.Psi ζ κ γ) := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) (.Psi ζ κ γ) := lt_transY hKF hKnF hπF hKn hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := not_lt_of_leY hKF hπF (Or.inr hKπ)
  have hj : m < lev κ := by
    apply Classical.byContradiction; intro hc
    exact hπK ((lt_K_iffY hπF hm).mpr (by simp only [lev]; omega))
  have hBe : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.big ξ =
      .Psi (oadd (ofSummands pre) ((info L).seq.big ξ)) κ γ := by
    rw [he]
    show Tm.Psi (oadd (ofSummands pre) (nsum .zero (nsum .zero ((info L).seq.big ξ)))) κ γ = _
    rw [zero_nsum _ hbF, zero_nsum _ hbF]
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Psi (oadd (ofSummands pre) ((info L).seq.big ξ)) κ γ) (.K m) :=
    not_lt_K_of_lev hm hBF (by simp only [lev]; omega)
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  refine (mem_fr_psi_K hBK).mpr ?_
  rcases hf with hf | hf
  · rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
    · rcases (mem_fr_psi_K hπK).mp hf with hf | hf | hf
      · exact Or.inl (fr_keep_core2 hζF hsum hL'F hbF hbL
          (fun f hf => hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inl hf)) hf)
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hf)
    · rw [hX, fr_succT] at hf; exact Or.inr (Or.inr hf)
  · exact Or.inl (fr_oadd_of_right hpreF hbF (hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inr hf)))

theorem bigKeep_idx_plain {ζ κ γ X : Tm} (hIH : BigKeepAt (lastT (info ζ).sums)) (hX : X = succT γ)
    (he : (info (.Psi .zero (.Psi ζ κ γ) X)).seq =
      .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) :
    BigKeepAt (.Psi .zero (.Psi ζ κ γ) X) := by
  intro m σ hm hLF hd hKσ f hf
  have hπF := hLF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom he hd
  have hq : ζ ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info ζ).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info ζ).sums := ⟨_, rfl⟩
  have hrs : lastS (info ζ).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums ζ)
  have hsum : summands ζ = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH
  rw [hrs] at hrd
  have hLm : L ∈ summands ζ := by rw [hsum]; simp
  obtain ⟨hL'F, -⟩ := summands_WNF _ hζF L hLm
  have hdL : dom L = .big σ := hrd.1
  have hσF := dom_big_wnf hL'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hσπ : Lt σ (.Psi ζ κ γ) := ltB_iff.mp hrd.2
  have hKπ : Lt (.K m) (.Psi ζ κ γ) := lt_transY hKF hσF hπF hKσ hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := not_lt_of_leY hKF hπF (Or.inr hKπ)
  have hj : m < lev κ := by
    apply Classical.byContradiction; intro hc
    exact hπK ((lt_K_iffY hπF hm).mpr (by simp only [lev]; omega))
  have hBe : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.big .zero =
      .Psi (oadd (ofSummands pre) ((info L).seq.big .zero)) κ γ := by
    rw [he]
    show Tm.Psi (oadd (ofSummands pre) (nsum .zero (nsum .zero ((info L).seq.big .zero)))) κ γ = _
    rw [zero_nsum _ hbF, zero_nsum _ hbF]
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Psi (oadd (ofSummands pre) ((info L).seq.big .zero)) κ γ) (.K m) :=
    not_lt_K_of_lev hm hBF (by simp only [lev]; omega)
  refine (mem_fr_psi_K hBK).mpr ?_
  rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with hf | hf | hf
    · exact Or.inl (fr_keep_core2 hζF hsum hL'F hbF hbL (fun f hf => hIH m σ hm hL'F hdL hKσ f hf) hf)
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  · rw [hX, fr_succT] at hf; exact Or.inr (Or.inr hf)

theorem lastT_size (q : Tm) : (lastT (info q).sums).size ≤ q.size := by
  by_cases hq : q = .zero
  · subst hq; exact Nat.le_refl _
  · have h := summands_pre_last hq
    have hm : lastT (info q).sums ∈ summands q := by rw [h]; simp
    exact size_le_of_mem_summands q _ hm

/-- 葉：`BigKeepRest3` から、目標 `Ξ`・`Ψ` の極限の段の素の近似を除いたもの -/
def BigKeepRest4 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    BigKeepAt (.Psi .zero π X)

theorem bigKeepRest3_of_4 (h : BigKeepRest4) : BigKeepRest3 := by
  intro π X hIH hne
  by_cases hx : ∃ j q, π = .Xi j q ∧ X = succT q ∧ (info (.Psi .zero π X)).seq =
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one
  · obtain ⟨j, q, rfl, hX, he⟩ := hx
    exact bigKeep_xi_plain (hIH _ (by have := lastT_size q; simp only [Tm.size]; omega)) hX he
  by_cases hi : ∃ ζ κ γ, π = .Psi ζ κ γ ∧ X = succT γ ∧ (info (.Psi .zero π X)).seq =
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero
  · obtain ⟨ζ, κ, γ, rfl, hX, he⟩ := hi
    exact bigKeep_idx_plain (hIH _ (by have := lastT_size ζ; simp only [Tm.size]; omega)) hX he
  exact h π X hIH hne (fun j q e hX he => hx ⟨j, q, e, hX, he⟩) (fun ζ κ γ e hX he => hi ⟨ζ, κ, γ, e, hX, he⟩)

/-- 葉：`BigKeepKRest` から、目標 `Ξ`・`Ψ` の極限の段の素の近似を除いたもの -/
def BigKeepKRest2 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepKRest_of_2 (h : BigKeepKRest2) : BigKeepKRest := by
  intro π X hIH hne
  by_cases hx : ∃ j q, π = .Xi j q ∧ X = succT q ∧ (info (.Psi .zero π X)).seq =
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one
  · obtain ⟨j, q, rfl, hX, he⟩ := hx
    exact bigKeepK_xi_plain (hIH _ (by have := lastT_size q; simp only [Tm.size]; omega)) hX he
  by_cases hi : ∃ ζ κ γ, π = .Psi ζ κ γ ∧ X = succT γ ∧ (info (.Psi .zero π X)).seq =
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero
  · obtain ⟨ζ, κ, γ, rfl, hX, he⟩ := hi
    exact bigKeepK_idx_plain (hIH _ (by have := lastT_size ζ; simp only [Tm.size]; omega)) hX he
  exact h π X hIH hne (fun j q e hX he => hx ⟨j, q, e, hX, he⟩) (fun ζ κ γ e hX he => hi ⟨ζ, κ, γ, e, hX, he⟩)

theorem ladderLB_of_leaves148 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest4) (hBK : BigKeepKRest2)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves147 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest3_of_4 hB) (bigKeepKRest_of_2 hBK) hFM

end RTKA.Fund
