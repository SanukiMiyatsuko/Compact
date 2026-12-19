import Compact.FS.LadKeepFr20

/-! 目標 Ξ・Ψ の極限の段の種つきの近似：`R[k] = Ξ_j(pre ⊕ (P # L[k]))`・`Ψ^{pre ⊕ (P # L[k])}_κ(γ)`
（`L` の後ろの加数の前線は `P` の前線）なら、落ちる種について前線の性質が成り立つ。 -/

namespace RTKA.Fund

open Tm W

theorem frConcl_xstepP {n m j : Nat} {q X L P p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero (.Xi j q) X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Xi j q) X)).seq.nat k) (.K m))
    (hπK : ¬ Lt (.Xi j q) (.K m)) (hqF : WNF q)
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) q)
    {rest : List Tm} (hs : summands q = pre ++ L :: rest) (hLd : dom L = .omega)
    (hrest : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P)
    (hPF : WNF P) (hPL : Lt P L) (hPq : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) q)
    (hst : ∀ k, (info (.Psi .zero (.Xi j q) X)).seq.nat k =
      .Xi j (oadd (ofSummands pre) (nsum P ((info L).seq.nat k))))
    (hp : p ∈ fr (.K m) (.Psi .zero (.Xi j q) X))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Xi j q) X) p := by
  have hLm : L ∈ summands q := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hqF L hLm
  have hXN : NFL (pre ++ L :: rest) := by rw [← hs]; exact nfl_summands hqF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hpreS : summands (ofSummands pre) = pre :=
    summands_ofSummands pre fun x hx => (hXN.1 x (List.mem_append_left _ hx)).2
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hsF : ∀ k, WNF (nsum P ((info L).seq.nat k)) := fun k => wnf_nsum hPF (hLI k).1
  have hy0L : Lt (nsum P ((info L).seq.nat 0)) L := nsum_lt_prin hPF (hLI 0).1 hLpr hPL (hLI 0).2.1
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) →
      summands (nsum P ((info L).seq.nat 0)) = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [hpreS] at hs'
    exact head_le_pre hXN (hsF 0) hy0L s hd r hs' e
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat k) ↔
      f ∈ fr (.K m) (oadd (ofSummands pre) (nsum P ((info L).seq.nat k))) := fun k f => by
    have := hKk k; rw [hst k] at this ⊢; exact mem_fr_xi_K this
  have hfrk' : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat k) →
      f ∈ fr (.K m) (ofSummands pre) ∨ f ∈ fr (.K m) ((info L).seq.nat k) ∨ f ∈ fr (.K m) P := fun k f h => by
    rcases mem_fr_oadd hpreF (hsF k) ((hfrk k f).mp h) with h | h
    · exact Or.inl h
    · rcases mem_fr_nsum hPF (hLI k).1 h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (fr_oadd_of_left hpreF (hsF 0) hkeep h)
  have hqR : ∀ f, f ∈ fr (.K m) q → f ∈ fr (.K m) (.Psi .zero (.Xi j q) X) := fun f h =>
    (mem_fr_psi0_K hRK).mpr (Or.inl ((mem_fr_xi_K hπK).mpr h))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero (.Xi j q) X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact hqR f ((mem_fr_iff hqF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩)
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (fr_oadd_of_right hpreF (hsF 0) (fr_nsum_of_right hPF (hLI 0).1 h))
  have hP0 : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) ((info (.Psi .zero (.Xi j q) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (fr_oadd_of_right hpreF (hsF 0) (fr_nsum_of_left hPF (hLI 0).1 h))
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
  rcases hfrk' k f hf with h | h | h
  · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
  · rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
    · exact Or.inr h3
  · exact Or.inl ⟨hqR f (hPq f h), hP0 f h⟩


theorem frConcl_istepP {n m : Nat} {ζ κ γ X L P p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) (.K m))
    (hπK : ¬ Lt (.Psi ζ κ γ) (.K m)) (hζF : WNF ζ)
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) γ)
    {rest : List Tm} (hs : summands ζ = pre ++ L :: rest) (hLd : dom L = .omega)
    (hrest : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P)
    (hPF : WNF P) (hPL : Lt P L) (hPζ : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) ζ)
    (hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k =
      .Psi (oadd (ofSummands pre) (nsum P ((info L).seq.nat k))) κ γ)
    (hp : p ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Psi ζ κ γ) X) p := by
  have hLm : L ∈ summands ζ := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hζF L hLm
  have hXN : NFL (pre ++ L :: rest) := by rw [← hs]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hsF : ∀ k, WNF (nsum P ((info L).seq.nat k)) := fun k => wnf_nsum hPF (hLI k).1
  have hy0L : Lt (nsum P ((info L).seq.nat 0)) L := nsum_lt_prin hPF (hLI 0).1 hLpr hPL (hLI 0).2.1
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) →
      summands (nsum P ((info L).seq.nat 0)) = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN (hsF 0) hy0L s hd r hs' e
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) ↔
      f ∈ fr (.K m) (oadd (ofSummands pre) (nsum P ((info L).seq.nat k))) ∨ f ∈ fr (.K m) κ ∨ f ∈ fr (.K m) γ :=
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
    fun f h => (hfrk 0 f).mpr (Or.inl (fr_oadd_of_left hpreF (hsF 0) hkeep h))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact hζR f ((mem_fr_iff hζF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩)
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl (fr_oadd_of_right hpreF (hsF 0) (fr_nsum_of_right hPF (hLI 0).1 h)))
  have hP0 : ∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl (fr_oadd_of_right hpreF (hsF 0) (fr_nsum_of_left hPF (hLI 0).1 h)))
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
  rcases (hfrk k f).mp hf with h | h | h
  · rcases mem_fr_oadd hpreF (hsF k) h with h | h
    · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
    rcases mem_fr_nsum hPF (hLI k).1 h with h | h
    · exact Or.inl ⟨hζR f (hPζ f h), hP0 f h⟩
    rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
    · exact Or.inr h3
  · exact Or.inl ⟨hκR f h, hκ0 f h⟩
  · exact Or.inl ⟨hγR f h, hγ0 f h⟩



/-- 目標のない生成の `mkApp` は `app` -/
theorem mkApp_notgt {ceil P c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r s : SeqD} (hg : g.tgt? = none)
    (h : mkApp ceil g pre R r P c = some s) : s = .app ceil g pre R r P c := by
  unfold mkApp at h
  split at h
  · cases h
  · rw [hg] at h
    exact (Option.some.inj h).symm

/-- 種 `p`（最後の加数以下）より大きい加数で分けると、後ろの加数は全て `p` -/
theorem split_rest_p {q p : Tm} (hqF : WNF q) (hq0 : q ≠ .zero) (hpF : WNF p) (hpL : Le p (lastT (info q).sums))
    {pre' : List Tm} {R' : Tm} {r' : SeqD} (hsplit : splitGtD p (info q).sums = some (pre', R', r')) :
    ∃ restL, summands q = pre' ++ R' :: restL ∧ (∀ x, x ∈ restL → x = p) ∧ Lt p R' ∧ r' = (info R').seq := by
  obtain ⟨L0, restD, hys, hL0, hRlt, -, hrst⟩ := splitGtD_spec hsplit
  have hr' := (splitGtD_sums hqF ⟨[], by simp⟩ hsplit).1
  have hsumR : summands q = pre' ++ R' :: restD.map Prod.fst := by
    rw [← info_sums_fst q, hys, ← hL0]; simp
  have hsum := summands_pre_last hq0
  have hXN : NFL (preT (info q).sums ++ [lastT (info q).sums]) := by rw [← hsum]; exact nfl_summands hqF
  have hLm : lastT (info q).sums ∈ summands q := by rw [hsum]; simp
  have hLF := (summands_WNF _ hqF _ hLm).1
  have hge : ∀ x, x ∈ summands q → Le p x := by
    intro x hx
    have hxF := (summands_WNF _ hqF x hx).1
    rw [hsum] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact le_transY hpF hLF hxF hpL (le_of_ne_gtY hLF hxF (le_of_nfl_append (rest := []) hXN x hx))
    · rw [List.mem_singleton] at hx; rw [hx]; exact hpL
  refine ⟨restD.map Prod.fst, hsumR, fun x hx => ?_, ltB_iff.mp hRlt, hr'⟩
  have hxX : x ∈ summands q := by rw [hsumR]; simp [hx]
  have hxF := (summands_WNF _ hqF x hxX).1
  cases hrd : restD with
  | nil => rw [hrd] at hx; cases hx
  | cons q' tl =>
    have hq := hrst q' tl hrd
    have hqX : q'.1 ∈ summands q := by rw [hsumR, hrd]; simp
    have hqF' := (summands_WNF _ hqF q'.1 hqX).1
    have hqp : Le q'.1 p := le_of_not_ltY hpF hqF' fun h' => by rw [ltB_iff.mpr h'] at hq; cases hq
    have hxq : Le x q'.1 := by
      rw [hrd] at hx
      rcases List.mem_cons.mp hx with e | hx
      · rw [e]; exact Le.refl _
      · have hNq : NFL (q'.1 :: tl.map Prod.fst) := by
          have := nfl_summands hqF
          rw [hsumR, hrd] at this
          exact nfl_append_right (L := pre' ++ [R']) (by simpa using this)
        exact le_of_ne_gtY hxF hqF' (le_head_of_nfl hNq x hx)
    exact le_antisymmY hxF hpF (le_transY hxF hqF' hpF hxq hqp) (hge x hxX)

/-- 前線の点は、閾値 `ρ`（`L` 以下）について `L` 以下 -/
theorem le_last_of_fr {ρ L p : Tm} (hρF : WNF ρ) (hLF : WNF L) (hpF : WNF p) (hp : p ∈ fr ρ L) : Le p L := by
  by_cases hLρ : Lt L ρ
  · exact fr_le_of_lt hρF L.size L (Nat.le_refl _) hLF hLρ p hp
  · exact Or.inr (lt_of_lt_of_leY hpF hρF hLF (fr_spec hp).2 (le_of_not_ltY hLF hρF hLρ))

/-- 葉：`LostFrPsiRest29` で、目標 Ξ・Ψ の極限の段の種の挿入で分割の `mkApp` が成功する場合を除く -/
def LostFrPsiRest30 : Prop :=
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
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        ((SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∨
          ∀ pre' R' r', splitGtD p (info q).sums = some (pre', R', r') →
            dom R' ≠ .omega ∨ mkApp π (.xi j) pre' R' r' p .zero = none)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          ∀ pre' R' r', splitGtD p (info ζ).sums = some (pre', R', r') →
            dom R' ≠ .omega ∨ mkApp π (.idx κ γ) pre' R' r' p .zero = none)) →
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
    KeptOr m π X

theorem rest29_of_rest30 (h : LostFrPsiRest30) : LostFrPsiRest29 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hRI := (seqI_dom_nat hRF hd).1.good
  have hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m) := fun k =>
    not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
  have hπK : ¬ Lt π (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  -- Ξ の場合
  by_cases hcx : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j q p pre' R' r' s, π = .Xi j q ∧ q ≠ .one ∧
      ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      ¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧ splitGtD p (info q).sums = some (pre', R', r') ∧ dom R' = .omega ∧
      mkApp π (.xi j) pre' R' r' p .zero = some s
  · obtain ⟨hs, hv, j, q, p, pre', R', r', s, rfl, hq1, hqs, hP, hl, hfe, hpL, hsplit, hRd, hmk⟩ := hcx
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hqF : WNF q := hπF.xi.2.1
    have hq0 : q ≠ .zero := hπF.xi.2.2.1
    have hπK' : ¬ Lt (.Xi j q) (.K m) := hπK
    have hmj : m < j := by simp only [lev] at hlR; exact hlR
    have hKj : Lt (.K m) (.K j) := (lt_K_iffY hKF (by omega)).mpr (by simp only [lev]; omega)
    have hKjF : WNF (.K j) := WNF.K' (by omega)
    have hLm : lastT (info q).sums ∈ summands q := by rw [summands_pre_last hq0]; simp
    have hLF := (summands_WNF _ hqF _ hLm).1
    have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
    have hpF : WNF p := WNF.of_mem_subs hqF (fr_spec hpq).1
    obtain ⟨restL, hsumR, hrestp, hpR', hr'⟩ := split_rest_p hqF hq0 hpF (le_last_of_fr hKjF hLF hpF hpL) hsplit
    have hsc := mkApp_notgt rfl hmk
    rw [hr'] at hsc
    have e : (info (.Psi .zero (.Xi j q) (succT q))).seq = s := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_xi]
      unfold famSeq
      unfold mahloVK
      rw [if_neg hq1, if_neg hqs, hP]
      dsimp only
      rw [if_neg hl, if_neg hfe, hsplit]
      dsimp only
      rw [hmk]
    rw [hsc] at e
    have hRm : R' ∈ summands q := by rw [hsumR]; simp
    obtain ⟨hR'F, -⟩ := summands_WNF _ hqF R' hRm
    have hnb : ∀ σ, (info R').seq.dom ≠ .big σ := fun σ e' => by
      have : (info R').seq.dom = .omega := hRd
      rw [this] at e'; cases e'
    refine Or.inr fun n ih hn p' hp' hpR hp0 => ?_
    have hsz : sizeOf R' ≤ n := by
      have := sizeOf_summand R' q hRm
      simp only [Tm.Psi.sizeOf_spec, Tm.Xi.sizeOf_spec] at hn; omega
    have hst : ∀ k, (info (.Psi .zero (.Xi j q) (succT q))).seq.nat k =
        .Xi j (oadd (ofSummands pre') (nsum p ((info R').seq.nat k))) := fun k => by
      rw [e, app_nat_of_not_big hnb k]
      show Tm.Xi j (oadd (ofSummands pre') (nsum .zero (nsum p ((info R').seq.nat k)))) = _
      rw [zero_nsum _ (wnf_nsum hpF ((seqI_dom_nat hR'F hRd).1.good k).1)]
    have hPq : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) q := fun f hf => by
      by_cases hpK : Lt p (.K m)
      · have hfp : f = p := by
          have := hf
          rcases fr_shape hpq with ⟨a, b, rfl⟩ | ⟨a, b, c', rfl⟩
          · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
          · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
        subst hfp
        exact fr_of_fr hKjF hKF (Or.inr hKj) hqF hpq hpK
      · exact fr_trans_K hm hKjF (Or.inr hKj) hqF hpq hf
    exact frConcl_xstepP ih hsz hm hRK hKk hπK' hqF (fun f hf => by rw [fr_succT] at hf; exact hf) hsumR hRd
      (fun x hx f hf => by rw [hrestp x hx] at hf; exact hf) hpF hpR' hPq hst hp' hp0
  -- Ψ の場合
  by_cases hcp : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ ζ κ γ p pre' R' r' s, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧
      ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      ¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧ splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .omega ∧
      mkApp π (.idx κ γ) pre' R' r' p .zero = some s
  · obtain ⟨hs, hv, ζ, κ, γ, p, pre', R', r', s, rfl, hz1, hzs, hP, hl, hfe, hpL, hsplit, hRd, hmk⟩ := hcp
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hζF : WNF ζ := hπF.psi.xiF
    have hκF : WNF κ := hπF.psi.piF
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hπK' : ¬ Lt (.Psi ζ κ γ) (.K m) := hπK
    have hKκ : Lt (.K m) κ := lt_transY hKF hπF hκF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)) (lt_psi_targetY hπF)
    have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
    have hLF := (summands_WNF _ hζF _ hLm).1
    have hpζ : p ∈ fr κ ζ := (mem_fr_iff hζF).mpr ⟨_, hLm, hpL⟩
    have hpF : WNF p := WNF.of_mem_subs hζF (fr_spec hpζ).1
    obtain ⟨restL, hsumR, hrestp, hpR', hr'⟩ := split_rest_p hζF hζ0 hpF (le_last_of_fr hκF hLF hpF hpL) hsplit
    have hsc := mkApp_notgt rfl hmk
    rw [hr'] at hsc
    have e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = s := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_psi]
      unfold famSeq
      unfold mahloSeq
      rw [if_neg hz1, if_neg hzs]
      dsimp only
      rw [mkApp_idx_zero]
      simp only [Option.getD_some]
      rw [hP]
      dsimp only
      rw [if_neg hl, if_neg hfe, hsplit]
      dsimp only
      rw [hmk]
    rw [hsc] at e
    have hRm : R' ∈ summands ζ := by rw [hsumR]; simp
    obtain ⟨hR'F, -⟩ := summands_WNF _ hζF R' hRm
    have hnb : ∀ σ, (info R').seq.dom ≠ .big σ := fun σ e' => by
      have : (info R').seq.dom = .omega := hRd
      rw [this] at e'; cases e'
    refine Or.inr fun n ih hn p' hp' hpR hp0 => ?_
    have hsz : sizeOf R' ≤ n := by
      have := sizeOf_summand R' ζ hRm
      simp only [Tm.Psi.sizeOf_spec] at hn; omega
    have hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k =
        .Psi (oadd (ofSummands pre') (nsum p ((info R').seq.nat k))) κ γ := fun k => by
      rw [e, app_nat_of_not_big hnb k]
      show Tm.Psi (oadd (ofSummands pre') (nsum .zero (nsum p ((info R').seq.nat k)))) κ γ = _
      rw [zero_nsum _ (wnf_nsum hpF ((seqI_dom_nat hR'F hRd).1.good k).1)]
    have hPζ : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) ζ := fun f hf => by
      by_cases hpK : Lt p (.K m)
      · have hfp : f = p := by
          have := hf
          rcases fr_shape hpζ with ⟨a, b, rfl⟩ | ⟨a, b, c', rfl⟩
          · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
          · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
        subst hfp
        exact fr_of_fr hκF hKF (Or.inr hKκ) hζF hpζ hpK
      · exact fr_trans_K hm hκF (Or.inr hKκ) hζF hpζ hf
    exact frConcl_istepP ih hsz hm hRK hKk hπK' hζF (fun f hf => by rw [fr_succT] at hf; exact hf) hsumR hRd
      (fun x hx f hf => by rw [hrestp x hx] at hf; exact hf) hpF hpR' hPζ hst hp' hp0
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 ?_ ?_ h9 h10
  · intro hs hv j q e hq1 hqs
    rcases h7 hs hv j q e hq1 hqs with hb | ⟨p, hP, hl, hdω, hpL⟩
    · exact Or.inl hb
    refine Or.inr ⟨p, hP, hl, hdω, hpL, ?_⟩
    by_cases hfe : (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p
    · exact Or.inl hfe
    refine Or.inr fun pre' R' r' hsplit => ?_
    by_cases hRd : dom R' = .omega
    · right
      cases hm' : mkApp π (.xi j) pre' R' r' p .zero with
      | none => rfl
      | some s => exact absurd ⟨hs, hv, j, q, p, pre', R', r', s, e, hq1, hqs, hP, hl, hfe, hpL, hsplit, hRd, hm'⟩ hcx
    · exact Or.inl hRd
  · intro hs hv ζ κ γ e hz1 hzs
    rcases h8 hs hv ζ κ γ e hz1 hzs with hb | ⟨p, hP, hl, hdω, hpL⟩
    · exact Or.inl hb
    refine Or.inr ⟨p, hP, hl, hdω, hpL, ?_⟩
    by_cases hfe : (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p
    · exact Or.inl hfe
    refine Or.inr fun pre' R' r' hsplit => ?_
    by_cases hRd : dom R' = .omega
    · right
      cases hm' : mkApp π (.idx κ γ) pre' R' r' p .zero with
      | none => rfl
      | some s => exact absurd ⟨hs, hv, ζ, κ, γ, p, pre', R', r', s, e, hz1, hzs, hP, hl, hfe, hpL, hsplit, hRd, hm'⟩ hcp
    · exact Or.inl hRd

theorem ladderLB_of_leaves142 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest30) (hB : BigKeepRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves141 hI hD hS hSA hSD hSI hFL (rest29_of_rest30 hLP) hB hFM

end RTKA.Fund
