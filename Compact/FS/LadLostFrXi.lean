import Compact.FS.LadLostFrPsi2

/-! 目標が `Ξ_n(q)`、引数が `q + 1` のときの族の列（`Ξ_n(pre ⊕ (1 # L[k]))`）で、落ちる種について前線の性質。 -/

namespace RTKA.Fund

open Tm W

theorem mem_fr_xi_K {m n : Nat} {Z f : Tm} (h : ¬ Lt (.Xi n Z) (.K m)) :
    f ∈ fr (.K m) (.Xi n Z) ↔ f ∈ fr (.K m) Z := by
  rw [fr, if_neg h]

theorem leB_one_of_prin {s : Tm} (hs : WNF s) (hsp : isPrincipal s = true) : leB .one s = true := by
  by_cases h1 : s = .one
  · subst h1; exact le_leB (Le.refl _)
  · exact le_leB (Or.inr (one_lt_of_prin hs hsp h1))

/-- Ξ の段：`R[k] = Ξ_n(pre ⊕ (L[k] + 1))`、`q` の加数が `pre ++ [L]`、`R` の引数の前線は `q` の前線 -/
theorem frConcl_xstep {n m j : Nat} {q X L p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero (.Xi j q) X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Xi j q) X)).seq.nat k) (.K m))
    (hπK : ¬ Lt (.Xi j q) (.K m)) (hqF : WNF q)
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) q)
    (hs : summands q = pre ++ [L]) (hLd : dom L = .omega)
    (hst : ∀ k, (info (.Psi .zero (.Xi j q) X)).seq.nat k =
      .Xi j (oadd (ofSummands pre) (succT ((info L).seq.nat k))))
    (hp : p ∈ fr (.K m) (.Psi .zero (.Xi j q) X))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Xi j q) X) p := by
  have hLm : L ∈ summands q := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hqF L hLm
  have hXN : NFL (pre ++ [L]) := by rw [← hs]; exact nfl_summands hqF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hpreS : summands (ofSummands pre) = pre :=
    summands_ofSummands pre fun x hx => (hXN.1 x (List.mem_append_left _ hx)).2
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hsF : ∀ k, WNF (succT ((info L).seq.nat k)) := fun k => succT_WNF (hLI k).1
  have hkeep0 := keep_of_last hqF hs hLF (hLI 0).1 (hLI 0).2.1
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) →
      summands (succT ((info L).seq.nat 0)) = hd :: r → leB hd s = true := by
    intro s hd r hs' hsum
    rw [summands_succT] at hsum
    cases hL0s : summands ((info L).seq.nat 0) with
    | nil =>
      rw [hL0s] at hsum
      simp only [List.nil_append, List.cons.injEq] at hsum
      rw [← hsum.1]
      rw [hpreS] at hs'
      have := hXN.1 s (List.mem_append_left _ hs')
      exact leB_one_of_prin this.1 this.2
    | cons h0 t0 =>
      rw [hL0s, List.cons_append] at hsum
      rw [← (List.cons.inj hsum).1]
      exact hkeep0 s h0 t0 hs' hL0s
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat k) ↔
      f ∈ fr (.K m) (oadd (ofSummands pre) (succT ((info L).seq.nat k))) := fun k f => by
    have := hKk k; rw [hst k] at this ⊢; exact mem_fr_xi_K this
  have hfrk' : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat k) →
      f ∈ fr (.K m) (ofSummands pre) ∨ f ∈ fr (.K m) ((info L).seq.nat k) := fun k f h => by
    rcases mem_fr_oadd hpreF (hsF k) ((hfrk k f).mp h) with h | h
    · exact Or.inl h
    · rw [fr_succT] at h; exact Or.inr h
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (fr_oadd_of_left hpreF (hsF 0) hkeep h)
  have hqR : ∀ f, f ∈ fr (.K m) q → f ∈ fr (.K m) (.Psi .zero (.Xi j q) X) := fun f h =>
    (mem_fr_psi0_K hRK).mpr (Or.inl ((mem_fr_xi_K hπK).mpr h))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero (.Xi j q) X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact hqR f ((mem_fr_iff hqF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩)
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (fr_oadd_of_right hpreF (hsF 0) (by rw [fr_succT]; exact h))
  have hLX : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) (.Psi .zero (.Xi j q) X) := fun f h =>
    hqR f ((mem_fr_iff hqF).mpr ⟨L, hLm, h⟩)
  have hpL : p ∈ fr (.K m) L := by
    have hpq : p ∈ fr (.K m) q := by
      rcases (mem_fr_psi0_K hRK).mp hp with h | h
      · exact (mem_fr_xi_K hπK).mp h
      · exact hXq p h
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hqF).mp hpq
    rw [hs] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · refine absurd (hpre0 p ?_) hp0
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    · rw [List.mem_singleton] at hs'; subst hs'; exact hps
  obtain ⟨hpd, hA, hB⟩ : dom p = .omega ∧
      (∀ k f, f ∈ fr (.K m) ((info L).seq.nat k) →
        (f ∈ fr (.K m) L ∧ f ∈ fr (.K m) ((info L).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
      (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info L).seq.nat 0)) := by
    by_cases hpL' : p = L
    · subst hpL'; exact ⟨hLd, fun _ _ h => Or.inr h, fun _ h => h⟩
    have := ih L p hsz hm hLF hLpr hLd hpL hpL' fun h => hp0 (hL0 p h)
    exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  refine ⟨hpd, fun k => by rw [hst k]; rfl, fun k f hf => ?_, fun f hf => hL0 f (hB f hf)⟩
  rcases hfrk' k f hf with h | h
  · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
  rcases hA k f h with ⟨h1, h2⟩ | h3
  · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
  · exact Or.inr h3


/-- 目標 `Ξ_j(q)`、引数 `q + 1`、列が `Ξ` の生成・調整 `1`・種なしの `app` のとき -/
theorem frConcl_xapp {n m j : Nat} {q L p : Tm} {pre : List Tm} (ih : IHF n m)
    (hn : sizeOf (Tm.Psi .zero (.Xi j q) (succT q)) ≤ n + 1) (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Xi j q) (succT q)))
    (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat k) (.K m))
    (hs : summands q = pre ++ [L]) (hLd : dom L = .omega)
    (he : (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) pre L (info L).seq .zero .one)
    (hp : p ∈ fr (.K m) (.Psi .zero (.Xi j q) (succT q)))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Xi j q) (succT q)) p := by
  have hπF := hRF.psi.piF
  have hqF := hπF.xi.2.1
  have hLm : L ∈ summands q := by rw [hs]; simp
  obtain ⟨hLF, _⟩ := summands_WNF _ hqF L hLm
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hsz : sizeOf L ≤ n := by
    have := sizeOf_summand L q hLm
    simp only [Tm.Psi.sizeOf_spec, Tm.Xi.sizeOf_spec] at hn; omega
  have hπK : ¬ Lt (.Xi j q) (.K m) := fun h => hRK (lt_transY hRF hπF (WNF.K' hm) (lt_psi_targetY hRF) h)
  have hrd : (info L).seq.dom = .omega := hLd
  have hnb : ∀ σ, (info L).seq.dom ≠ .big σ := fun σ e => by rw [hrd] at e; cases e
  have hst : ∀ k, (info (.Psi .zero (.Xi j q) (succT q))).seq.nat k =
      .Xi j (oadd (ofSummands pre) (succT ((info L).seq.nat k))) := fun k => by
    rw [he, app_nat_of_not_big hnb k]
    show Tm.Xi j (oadd (ofSummands pre) (nsum .one (nsum .zero ((info L).seq.nat k)))) = _
    rw [zero_nsum _ (hLI k).1, nsum_one_left (hLI k).1]
  exact frConcl_xstep ih hsz hm hRK hKk hπK hqF (fun f h => by rw [fr_succT] at h; exact h) hs hLd hst hp hp0


/-- 葉：`LostFrPsiRest5` で、さらに目標 `Ξ_j(q)`・引数 `q + 1` の族の列（種なし）でもない場合 -/
def LostFrPsiRest6 : Prop :=
  ∀ (n m : Nat) (π X p : Tm), IHF n m → sizeOf (Tm.Psi .zero π X) ≤ n + 1 →
    1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    FrConcl m (.Psi .zero π X) p

theorem rest5_of_rest6 (h : LostFrPsiRest6) : LostFrPsiRest5 := by
  intro n m π X p ih hn hm hRF hd hX hRK hp hpR hp0 hR0 hne
  by_cases hf : ∃ j q pre L, π = .Xi j q ∧ X = succT q ∧ summands q = pre ++ [L] ∧ dom L = .omega ∧
      (info (.Psi .zero π X)).seq = .app π (.xi j) pre L (info L).seq .zero .one
  · obtain ⟨j, q, pre, L, hπ, hXq, hs, hLd, he⟩ := hf
    subst hπ hXq
    have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hRI := (seqI_dom_nat hRF hd).1.good
    have hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat k) (.K m) := fun k =>
      not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
    exact frConcl_xapp ih hn hm hRF hRK hKk hs hLd he hp hp0
  · exact h n m π X p ih hn hm hRF hd hX hRK hp hpR hp0 hR0 hne
      fun j q pre L hπ hXq hs hLd he => hf ⟨j, q, pre, L, hπ, hXq, hs, hLd, he⟩

theorem ladderLB_of_leaves117 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves116 hI hD hS hSA hSD hSI hFL (rest5_of_rest6 hLP) hFM

end RTKA.Fund
