import Compact.FS.LadLostFrXi

/-! 目標が `Ψ^ζ_κ(γ)`、引数が `γ + 1` のときの族の列（Mahlo 添字が `ζ[k]` を走る `Ψ^{pre ⊕ L[k]}_κ(γ)`）で、
落ちる種について前線の性質。 -/

namespace RTKA.Fund

open Tm W

theorem mem_fr_psi_K {m : Nat} {z κ γ f : Tm} (h : ¬ Lt (.Psi z κ γ) (.K m)) :
    f ∈ fr (.K m) (.Psi z κ γ) ↔ f ∈ fr (.K m) z ∨ f ∈ fr (.K m) κ ∨ f ∈ fr (.K m) γ := by
  rw [fr, if_neg h]
  simp [or_assoc]

/-- 添字の段：`R[k] = Ψ^{pre ⊕ L[k]}_κ(γ)`、`ζ` の加数が `pre ++ [L]` -/
theorem frConcl_istep {n m : Nat} {ζ κ γ X L p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) (.K m))
    (hπK : ¬ Lt (.Psi ζ κ γ) (.K m)) (hζF : WNF ζ)
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) γ)
    (hs : summands ζ = pre ++ [L]) (hLd : dom L = .omega)
    (hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k =
      .Psi (oadd (ofSummands pre) ((info L).seq.nat k)) κ γ)
    (hp : p ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Psi ζ κ γ) X) p := by
  have hLm : L ∈ summands ζ := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hζF L hLm
  have hXN : NFL (pre ++ [L]) := by rw [← hs]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hkeep := keep_of_last hζF hs hLF (hLI 0).1 (hLI 0).2.1
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) ↔
      f ∈ fr (.K m) (oadd (ofSummands pre) ((info L).seq.nat k)) ∨ f ∈ fr (.K m) κ ∨ f ∈ fr (.K m) γ :=
    fun k f => by have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi_K this
  have hπR : ∀ f, f ∈ fr (.K m) (.Psi ζ κ γ) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h => by
    rw [fr, if_neg hRK]; simp [h]
  have hκR : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inl h)))
  have hγR : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inr h)))
  have hζR : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inl h))
  have hκ0 : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inl h))
  have hγ0 : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inr h))
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl (fr_oadd_of_left hpreF (hLI 0).1 hkeep h))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact hζR f ((mem_fr_iff hζF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩)
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl (fr_oadd_of_right hpreF (hLI 0).1 h))
  have hLX : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hζR f ((mem_fr_iff hζF).mpr ⟨L, hLm, h⟩)
  have hpL : p ∈ fr (.K m) L := by
    have hpζ : p ∈ fr (.K m) ζ := by
      rcases (mem_fr_psi0_K hRK).mp hp with h | h
      · rcases (mem_fr_psi_K hπK).mp h with h | h | h
        · exact h
        · exact absurd (hκ0 p h) hp0
        · exact absurd (hγ0 p h) hp0
      · exact absurd (hγ0 p (hXq p h)) hp0
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hζF).mp hpζ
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
  rcases (hfrk k f).mp hf with h | h | h
  · rcases mem_fr_oadd hpreF (hLI k).1 h with h | h
    · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
    rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
    · exact Or.inr h3
  · exact Or.inl ⟨hκR f h, hκ0 f h⟩
  · exact Or.inl ⟨hγR f h, hγ0 f h⟩


/-- 目標 `Ψ^ζ_κ(γ)`、引数 `γ + 1`、列が添字の生成・調整 `0`・種なしの `app` のとき -/
theorem frConcl_iapp {n m : Nat} {ζ κ γ L p : Tm} {pre : List Tm} (ih : IHF n m)
    (hn : sizeOf (Tm.Psi .zero (.Psi ζ κ γ) (succT γ)) ≤ n + 1) (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k) (.K m))
    (hs : summands ζ = pre ++ [L]) (hLd : dom L = .omega)
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq =
      .app (.Psi ζ κ γ) (.idx κ γ) pre L (info L).seq .zero .zero)
    (hp : p ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Psi ζ κ γ) (succT γ)) p := by
  have hπF := hRF.psi.piF
  have hζF := hπF.psi.xiF
  have hLm : L ∈ summands ζ := by rw [hs]; simp
  obtain ⟨hLF, _⟩ := summands_WNF _ hζF L hLm
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hsz : sizeOf L ≤ n := by
    have := sizeOf_summand L ζ hLm
    simp only [Tm.Psi.sizeOf_spec] at hn; omega
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF (WNF.K' hm) (lt_psi_targetY hRF) h)
  have hrd : (info L).seq.dom = .omega := hLd
  have hnb : ∀ σ, (info L).seq.dom ≠ .big σ := fun σ e => by rw [hrd] at e; cases e
  have hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k =
      .Psi (oadd (ofSummands pre) ((info L).seq.nat k)) κ γ := fun k => by
    rw [he, app_nat_of_not_big hnb k]
    show Tm.Psi (oadd (ofSummands pre) (nsum .zero (nsum .zero ((info L).seq.nat k)))) κ γ = _
    rw [zero_nsum _ (hLI k).1, zero_nsum _ (hLI k).1]
  exact frConcl_istep ih hsz hm hRK hKk hπK hζF (fun f h => by rw [fr_succT] at h; exact h) hs hLd hst hp hp0

/-- 葉：`LostFrPsiRest6` で、さらに目標 `Ψ^ζ_κ(γ)`・引数 `γ + 1` の添字の列（調整・種なし）でもない場合 -/
def LostFrPsiRest7 : Prop :=
  ∀ (n m : Nat) (π X p : Tm), IHF n m → sizeOf (Tm.Psi .zero π X) ≤ n + 1 →
    1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    FrConcl m (.Psi .zero π X) p

theorem rest6_of_rest7 (h : LostFrPsiRest7) : LostFrPsiRest6 := by
  intro n m π X p ih hn hm hRF hd hX hRK hp hpR hp0 hR0 hne hne2
  by_cases hf : ∃ ζ κ γ pre L, π = .Psi ζ κ γ ∧ X = succT γ ∧ summands ζ = pre ++ [L] ∧ dom L = .omega ∧
      (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre L (info L).seq .zero .zero
  · obtain ⟨ζ, κ, γ, pre, L, hπ, hXq, hs, hLd, he⟩ := hf
    subst hπ hXq
    have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hRI := (seqI_dom_nat hRF hd).1.good
    have hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k) (.K m) := fun k =>
      not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
    exact frConcl_iapp ih hn hm hRF hRK hKk hs hLd he hp hp0
  · exact h n m π X p ih hn hm hRF hd hX hRK hp hpR hp0 hR0 hne hne2
      fun ζ κ γ pre L hπ hXq hs hLd he => hf ⟨ζ, κ, γ, pre, L, hπ, hXq, hs, hLd, he⟩

theorem ladderLB_of_leaves118 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest7) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves117 hI hD hS hSA hSD hSI hFL (rest6_of_rest7 hLP) hFM

end RTKA.Fund
