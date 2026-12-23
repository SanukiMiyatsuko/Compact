import Compact.FS.LadKeepFr70

/-!
# 前線の保存（71）：目標が一般の種つきの段 Ψ_0(τ, pre ⊕ ((c ⊕ L[k]) # P)) で落ちる種の前線の性質
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 種つきの一般の段（目標 `τ` は一般）：`R[k] = Ψ_0(τ, pre ⊕ ((c ⊕ L[k]) # P))` -/
theorem frConcl_gstepT {n m : Nat} {R τ W L c P p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hKk : ∀ k, ¬ Lt ((info R).seq.nat k) (.K m))
    (hXF : WNF W) (hs : summands W = pre ++ [L]) (hLd : dom L = .omega)
    (hcF : WNF c) (hPF : WNF P) (hcL : Lt c L) (hPL : Lt P L)
    (hcπ : ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) τ)
    (hτR : ∀ f, f ∈ fr (.K m) τ → f ∈ fr (.K m) R) (hWR : ∀ f, f ∈ fr (.K m) W → f ∈ fr (.K m) R)
    (hPR : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) R)
    (hcov : ∀ f, f ∈ fr (.K m) R → f ∈ fr (.K m) τ ∨ f ∈ fr (.K m) W ∨ f ∈ fr (.K m) P)
    (hst : ∀ k, (info R).seq.nat k =
      .Psi .zero τ (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.nat k)) P)))
    (hp : p ∈ fr (.K m) R) (hp0 : p ∉ fr (.K m) ((info R).seq.nat 0)) :
    FrConcl m R p := by
  have hLm : L ∈ summands W := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hXF L hLm
  have hXN : NFL (pre ++ [L]) := by rw [← hs]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hcL' : ∀ k, WNF (oadd c ((info L).seq.nat k)) := fun k => wnf_oadd hcF (hLI k).1
  have hyF : ∀ k, WNF (nsum (oadd c ((info L).seq.nat k)) P) := fun k => wnf_nsum (hcL' k) hPF
  have hy0L : Lt (nsum (oadd c ((info L).seq.nat 0)) P) L :=
    nsum_lt_prin (hcL' 0) hPF hLpr (oadd_lt_prin hcF (hLI 0).1 hLpr hcL (hLI 0).2.1) hPL
  have hkeep := keep_of_lt hXF hs hLF (hyF 0) hy0L
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) ↔
      f ∈ fr (.K m) τ ∨ f ∈ fr (.K m) (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.nat k)) P)) :=
    fun k f => by
      have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi0_K this
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info R).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_left hpreF (hyF 0) hkeep h))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) R := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact hWR f ((mem_fr_iff hXF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩)
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info R).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_right hpreF (hyF 0)
      (fr_nsum_of_left (hcL' 0) hPF (fr_oadd_of_right hcF (hLI 0).1 h))))
  have hP0 : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) ((info R).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_right hpreF (hyF 0) (fr_nsum_of_right (hcL' 0) hPF h)))
  have hLX : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) R := fun f h =>
    hWR f ((mem_fr_iff hXF).mpr ⟨L, hLm, h⟩)
  have hπ0 : ∀ f, f ∈ fr (.K m) τ → f ∈ fr (.K m) ((info R).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl h)
  have hpL : p ∈ fr (.K m) L := by
    rcases hcov p hp with h | h | h
    · exact absurd (hπ0 p h) hp0
    rotate_left
    · exact absurd (hP0 p h) hp0
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hXF).mp h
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
  rcases (hfrk k f).mp hf with h | h
  · exact Or.inl ⟨hτR f h, hπ0 f h⟩
  rcases mem_fr_oadd hpreF (hyF k) h with h | h
  · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
  rcases mem_fr_nsum (hcL' k) hPF h with h | h
  · rcases mem_fr_oadd hcF (hLI k).1 h with h | h
    · exact Or.inl ⟨hτR f (hcπ f h), hπ0 f (hcπ f h)⟩
    rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
    · exact Or.inr h3
  · exact Or.inl ⟨hPR f h, hP0 f h⟩

end RTKA.Fund
