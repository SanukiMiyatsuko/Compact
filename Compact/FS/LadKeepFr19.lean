import Compact.FS.LadKeepFr18

/-! 種つきの一般の段の、最後でない加数への一般化：`X = pre ⊕ L ⊕ rest`（`rest` の前線は種 `P` の前線）で
`R[k] = Ψ_0(π, pre ⊕ ((c ⊕ L[k]) # P))`。 -/

namespace RTKA.Fund

open Tm W

theorem frConcl_gstepP2 {n m : Nat} {π X L c P p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m))
    (hXF : WNF X) {rest : List Tm} (hs : summands X = pre ++ L :: rest) (hLd : dom L = .omega)
    (hrest : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P)
    (hcF : WNF c) (hPF : WNF P) (hcL : Lt c L) (hPL : Lt P L)
    (hcπ : ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) (hPX : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X)
    (hst : ∀ k, (info (.Psi .zero π X)).seq.nat k =
      .Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.nat k)) P)))
    (hp : p ∈ fr (.K m) (.Psi .zero π X)) (hp0 : p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0)) :
    FrConcl m (.Psi .zero π X) p := by
  have hLm : L ∈ summands X := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hXF L hLm
  have hXN : NFL (pre ++ L :: rest) := by rw [← hs]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hcL' : ∀ k, WNF (oadd c ((info L).seq.nat k)) := fun k => wnf_oadd hcF (hLI k).1
  have hyF : ∀ k, WNF (nsum (oadd c ((info L).seq.nat k)) P) := fun k => wnf_nsum (hcL' k) hPF
  have hy0L : Lt (nsum (oadd c ((info L).seq.nat 0)) P) L :=
    nsum_lt_prin (hcL' 0) hPF hLpr (oadd_lt_prin hcF (hLI 0).1 hLpr hcL (hLI 0).2.1) hPL
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) → summands (nsum (oadd c ((info L).seq.nat 0)) P) = hd :: r →
      leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN (hyF 0) hy0L s hd r hs' e
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat k) ↔
      f ∈ fr (.K m) π ∨ f ∈ fr (.K m) (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.nat k)) P)) :=
    fun k f => by
      have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi0_K this
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_left hpreF (hyF 0) hkeep h))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero π X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact (mem_fr_psi0_K hRK).mpr (Or.inr ((mem_fr_iff hXF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩))
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_right hpreF (hyF 0)
      (fr_nsum_of_left (hcL' 0) hPF (fr_oadd_of_right hcF (hLI 0).1 h))))
  have hP0 : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_right hpreF (hyF 0) (fr_nsum_of_right (hcL' 0) hPF h)))
  have hLX : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) (.Psi .zero π X) := fun f h =>
    (mem_fr_psi0_K hRK).mpr (Or.inr ((mem_fr_iff hXF).mpr ⟨L, hLm, h⟩))
  have hπ0 : ∀ f, f ∈ fr (.K m) π → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl h)
  have hpL : p ∈ fr (.K m) L := by
    rcases (mem_fr_psi0_K hRK).mp hp with h | h
    · exact absurd (hπ0 p h) hp0
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hXF).mp h
    rw [hs] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · refine absurd (hpre0 p ?_) hp0
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    · rcases List.mem_cons.mp hs' with hs' | hs'
      · subst hs'; exact hps
      · exact absurd (hP0 p (hrest s hs' p hps)) hp0
  obtain ⟨hpd, hA, hB⟩ : dom p = .omega ∧
      (∀ k f, f ∈ fr (.K m) ((info L).seq.nat k) →
        (f ∈ fr (.K m) L ∧ f ∈ fr (.K m) ((info L).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
      (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info L).seq.nat 0)) := by
    by_cases hpL' : p = L
    · subst hpL'; exact ⟨hLd, fun _ _ h => Or.inr h, fun _ h => h⟩
    have := ih L p hsz hm hLF hLpr hLd hpL hpL' fun h => hp0 (hL0 p h)
    exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  refine ⟨hpd, fun k => by rw [hst k]; rfl, fun k f hf => ?_, fun f hf => hL0 f (hB f hf)⟩
  rcases (hfrk k f).mp hf with h | h
  · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inl h), hπ0 f h⟩
  rcases mem_fr_oadd hpreF (hyF k) h with h | h
  · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
  rcases mem_fr_nsum (hcL' k) hPF h with h | h
  · rcases mem_fr_oadd hcF (hLI k).1 h with h | h
    · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inl (hcπ f h)), hπ0 f (hcπ f h)⟩
    rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
    · exact Or.inr h3
  · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inr (hPX f h)), hP0 f h⟩

/-- 葉：`LostFrPsiRest27` の種つきの近似を、最後でない加数（後ろは種の前線）に広げて除く -/
def LostFrPsiRest28 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagRes π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagRes π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        DiagRes π x (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        (p = lastT (info X).sums ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    KeptOr m π X

theorem rest27_of_rest28 (h : LostFrPsiRest28) : LostFrPsiRest27 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hc : ∃ pre L rest c P, summands X = pre ++ L :: rest ∧
      (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) ∧ dom L = .omega ∧ WNF c ∧ WNF P ∧
      Lt c L ∧ Lt P L ∧ (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) ∧ (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre L (info L).seq P c
  · obtain ⟨pre, L, rest, c, P, hs, hrest, hLd, hcF, hPF, hcL, hPL, hcπ, hPX, he⟩ := hc
    refine Or.inr fun n ih hn p hp hpR hp0 => ?_
    have hXF := hRF.psi.aF
    have hLm : L ∈ summands X := by rw [hs]; simp
    have hsz : sizeOf L ≤ n := by
      have := sizeOf_summand L X hLm
      simp only [Tm.Psi.sizeOf_spec] at hn; omega
    have hlR : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hRI := (seqI_dom_nat hRF hd).1.good
    have hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m) := fun k =>
      not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
    have hnb : ∀ σ, (info L).seq.dom ≠ .big σ := fun σ e => by
      have : (info L).seq.dom = .omega := hLd
      rw [this] at e; cases e
    have hst : ∀ k, (info (.Psi .zero π X)).seq.nat k =
        .Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.nat k)) P)) := fun k => by
      rw [he, app_nat_of_not_big hnb k]; rfl
    exact frConcl_gstepP2 ih hsz hm hRK hKk hXF hs hLd hrest hcF hPF hcL hPL hcπ hPX hst hp hp0
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      fun pre L rest c P hs hrest hLd hcF hPF hcL hPL hcπ hPX he =>
        hc ⟨pre, L, rest, c, P, hs, hrest, hLd, hcF, hPF, hcL, hPL, hcπ, hPX, he⟩

theorem ladderLB_of_leaves140 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest28) (hB : BigKeepRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves139 hI hD hS hSA hSD hSI hFL (rest27_of_rest28 hLP) hB hFM

end RTKA.Fund
