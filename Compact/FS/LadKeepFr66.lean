import Compact.FS.LadKeepFr65

/-!
# 前線の保存（66）：引数の段の列 `Ψ^Z_κ(pre ⊕ L[k])` で落ちる種の前線の性質
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 引数の段：`R[k] = Ψ^Z_κ(pre ⊕ L[k])`、`γ` の加数が `pre ++ [L]`、`Z` と `ζ` の前線が等しい -/
theorem frConcl_dstep {n m : Nat} {ζ κ γ X L Z p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) (.K m))
    (hπK : ¬ Lt (.Psi ζ κ γ) (.K m)) (hγF : WNF γ)
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) γ)
    (hs : summands γ = pre ++ [L]) (hLd : dom L = .omega)
    (hζZ : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) Z) (hZζ : ∀ f, f ∈ fr (.K m) Z → f ∈ fr (.K m) ζ)
    (hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k =
      .Psi Z κ (oadd (ofSummands pre) ((info L).seq.nat k)))
    (hp : p ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Psi ζ κ γ) X) p := by
  have hLm : L ∈ summands γ := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hγF L hLm
  have hXN : NFL (pre ++ [L]) := by rw [← hs]; exact nfl_summands hγF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hkeep := keep_of_last hγF hs hLF (hLI 0).1 (hLI 0).2.1
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) ↔
      f ∈ fr (.K m) Z ∨ f ∈ fr (.K m) κ ∨ f ∈ fr (.K m) (oadd (ofSummands pre) ((info L).seq.nat k)) :=
    fun k f => by have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi_K this
  have hπR : ∀ f, f ∈ fr (.K m) (.Psi ζ κ γ) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h => by
    rw [fr, if_neg hRK]; simp [h]
  have hκR : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inl h)))
  have hγR : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inr h)))
  have hζR : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inl h))
  have hZ0 : ∀ f, f ∈ fr (.K m) Z → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl h)
  have hκ0 : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inl h))
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inr (fr_oadd_of_left hpreF (hLI 0).1 hkeep h)))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact hγR f ((mem_fr_iff hγF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩)
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inr (fr_oadd_of_right hpreF (hLI 0).1 h)))
  have hLX : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hγR f ((mem_fr_iff hγF).mpr ⟨L, hLm, h⟩)
  have hγL : p ∈ fr (.K m) γ → p ∈ fr (.K m) L := fun hpγ => by
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hγF).mp hpγ
    rw [hs] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · refine absurd (hpre0 p ?_) hp0
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    · rw [List.mem_singleton] at hs'; subst hs'; exact hps
  have hpL : p ∈ fr (.K m) L := by
    rcases (mem_fr_psi0_K hRK).mp hp with h | h
    · rcases (mem_fr_psi_K hπK).mp h with h | h | h
      · exact absurd (hZ0 p (hζZ p h)) hp0
      · exact absurd (hκ0 p h) hp0
      · exact hγL h
    · exact hγL (hXq p h)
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
  · exact Or.inl ⟨hζR f (hZζ f h), hZ0 f h⟩
  · exact Or.inl ⟨hκR f h, hκ0 f h⟩
  · rcases mem_fr_oadd hpreF (hLI k).1 h with h | h
    · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
    rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
    · exact Or.inr h3

end RTKA.Fund
