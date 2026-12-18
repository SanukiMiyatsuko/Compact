import Compact.FS.LadLevKeep

/-! 葉 `LostFrPsi` から「列が引数の列に沿う」場合（`R[k] = Ψ_0(π, X[k])`）を取り除く。
この場合、種は `X` の最後の加数 `L` の前線から落ちるので、`Ω_c` の場合と同じく `L` への帰納で
前線の性質が上がる。残る葉 `LostFrPsiRest` は、列がこの形でない場合に前線の性質を直接言う。 -/

namespace RTKA.Fund

open Tm W

/-- `Ψ_0(π, X)` の列が引数の列に沿う -/
def PsiStep (π X : Tm) : Prop :=
  dom X = .omega ∧ ∀ k, (info (.Psi .zero π X)).seq.nat k = .Psi .zero π ((info X).seq.nat k)

/-- 葉：`Ψ_0(π, X)` の前線から落ちる種は、列が引数の列に沿うか、前線の性質を直接満たす -/
def LostFrPsiRest : Prop :=
  ∀ (m : Nat) (π X p : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    PsiStep π X ∨ FrConcl m (.Psi .zero π X) p

/-- 帰納の仮定のもとで、和 `c` の前線から落ちる種の性質（最後の加数への帰着） -/
theorem frSum {n m : Nat} {c p : Tm}
    (ih : ∀ (R p : Tm), sizeOf R ≤ n → 1 ≤ m → WNF R → isPrincipal R = true → dom R = .omega →
      p ∈ fr (.K m) R → p ≠ R → p ∉ fr (.K m) ((info R).seq.nat 0) → FrConcl m R p)
    (hsz : sizeOf c ≤ n) (hcF : WNF c) (hd : dom c = .omega)
    (hpc : p ∈ fr (.K m) c) (hp0 : p ∉ fr (.K m) ((info c).seq.nat 0)) (hm : 1 ≤ m) :
    dom p = .omega ∧
      (∀ k f, f ∈ fr (.K m) ((info c).seq.nat k) →
        (f ∈ fr (.K m) c ∧ f ∈ fr (.K m) ((info c).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
      (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info c).seq.nat 0)) := by
  have hsn : summands c ≠ [] := fun h => by
    rw [eq_zero_of_summands_nil h] at hd; simp [dom, info, SeqD.dom] at hd
  obtain ⟨H, L, hcsum⟩ : ∃ H L, summands c = H ++ [L] :=
    ⟨(summands c).dropLast, (summands c).getLast hsn, (List.dropLast_concat_getLast hsn).symm⟩
  have hLm : L ∈ summands c := by rw [hcsum]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hcF L hLm
  have hLd : dom L = .omega := (dom_of_summands_last H hcF hcsum).symm.trans hd
  have hcN : NFL (H ++ [L]) := by rw [← hcsum]; exact nfl_summands hcF
  have hHF : WNF (ofSummands H) := wnf_ofSummands (nfl_append_left hcN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hk : ∀ k, (info c).seq.nat k = oadd (ofSummands H) ((info L).seq.nat k) :=
    fun k => nat_of_summands_last hcF hcsum hLF hLd k
  have hto0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info c).seq.nat 0) :=
    fun f hf => by rw [hk 0]; exact fr_oadd_of_right hHF (hLI 0).1 hf
  have hkeep := keep_of_last hcF hcsum hLF (hLI 0).1 (hLI 0).2.1
  have hH0 : ∀ f, f ∈ fr (.K m) (ofSummands H) → f ∈ fr (.K m) c ∧ f ∈ fr (.K m) ((info c).seq.nat 0) :=
    fun f h => by
      refine ⟨?_, by rw [hk 0]; exact fr_oadd_of_left hHF (hLI 0).1 hkeep h⟩
      rw [fr_ofSummands, List.mem_flatMap] at h
      obtain ⟨s, hs, hfs⟩ := h
      exact (mem_fr_iff hcF).mpr ⟨s, by rw [hcsum]; simp [hs], hfs⟩
  obtain ⟨s, hs, hps⟩ := (mem_fr_iff hcF).mp hpc
  rw [hcsum] at hs
  rcases List.mem_append.mp hs with hs | hs
  · refine absurd (hH0 p ?_).2 hp0
    rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs, hps⟩
  rw [List.mem_singleton] at hs
  subst hs
  obtain ⟨hpd, hA, hB⟩ : dom p = .omega ∧
      (∀ k f, f ∈ fr (.K m) ((info s).seq.nat k) →
        (f ∈ fr (.K m) s ∧ f ∈ fr (.K m) ((info s).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
      (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info s).seq.nat 0)) := by
    by_cases hpL : p = s
    · subst hpL; exact ⟨hLd, fun _ _ h => Or.inr h, fun _ h => h⟩
    have hsz' := sizeOf_summand s c hLm
    have := ih s p (by omega) hm hLF hLpr hLd hps hpL fun h => hp0 (hto0 p h)
    exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  refine ⟨hpd, fun k f hf => ?_, fun f hf => hto0 f (hB f hf)⟩
  rw [hk k] at hf
  rcases mem_fr_oadd hHF (hLI k).1 hf with h | h
  · exact Or.inl (hH0 f h)
  · rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨(mem_fr_iff hcF).mpr ⟨s, hLm, h1⟩, hto0 f h2⟩
    · exact Or.inr h3

theorem not_lt_K_of_lev {m : Nat} {x : Tm} (hm : 1 ≤ m) (hx : WNF x) (h : m < lev x) : ¬ Lt x (.K m) :=
  fun h' => by have := (lt_K_iffY hx hm).mp h'; omega

theorem frConcl_of_lost2 (hP : LostFrPsiRest) : ∀ (n m : Nat) (R p : Tm), sizeOf R ≤ n → 1 ≤ m →
    WNF R → isPrincipal R = true → dom R = .omega → p ∈ fr (.K m) R → p ≠ R →
    p ∉ fr (.K m) ((info R).seq.nat 0) → FrConcl m R p := by
  intro n
  induction n with
  | zero => intro m R p hn; cases R <;> simp at hn <;> omega
  | succ n ih =>
  intro m R p hn hm hRF hpr hd hp hpR hp0
  have ih' : ∀ (R p : Tm), sizeOf R ≤ n → 1 ≤ m → WNF R → isPrincipal R = true → dom R = .omega →
      p ∈ fr (.K m) R → p ≠ R → p ∉ fr (.K m) ((info R).seq.nat 0) → FrConcl m R p :=
    fun R p => ih m R p
  cases R with
  | zero => simp [dom, info, SeqD.dom] at hd
  | one => simp [dom, info, SeqD.dom] at hd
  | K _ => simp [dom, info, SeqD.dom] at hd
  | plus _ _ => simp [isPrincipal] at hpr
  | Xi _ _ => rw [dom_xi] at hd; cases hd
  | Psi ζ π X =>
    by_cases hζ : ¬ ζ = .zero
    · simp [dom, info, hζ, SeqD.dom] at hd
    have hζ : ζ = .zero := Classical.byContradiction hζ
    subst hζ
    have hRK : ¬ Lt (.Psi .zero π X) (.K m) := fun h => by
      rw [fr, if_pos h] at hp; simp at hp; exact hpR hp
    have hlR : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hRI := (seqI_dom_nat hRF hd).1.good
    have hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m) := fun k =>
      not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
    rcases hP m π X p hm hRF hd hRK hp hpR hp0 (hKk 0) with ⟨hXd, hst⟩ | h
    · have hXF := hRF.psi.aF
      have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat k) ↔
          f ∈ fr (.K m) π ∨ f ∈ fr (.K m) ((info X).seq.nat k) := fun k f => by
        have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi0_K this
      have hpπ : p ∉ fr (.K m) π := fun h => hp0 ((hfrk 0 p).mpr (Or.inl h))
      have hpX : p ∈ fr (.K m) X := ((mem_fr_psi0_K hRK).mp hp).resolve_left hpπ
      have hpX0 : p ∉ fr (.K m) ((info X).seq.nat 0) := fun h => hp0 ((hfrk 0 p).mpr (Or.inr h))
      have hsz : sizeOf X ≤ n := by simp at hn; omega
      obtain ⟨hpd, hA, hB⟩ := frSum ih' hsz hXF hXd hpX hpX0 hm
      refine ⟨hpd, fun k => by rw [hst k]; rfl, fun k f hf => ?_,
        fun f hf => (hfrk 0 f).mpr (Or.inr (hB f hf))⟩
      rcases (hfrk k f).mp hf with h | h
      · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inl h), (hfrk 0 f).mpr (Or.inl h)⟩
      · rcases hA k f h with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inr h1), (hfrk 0 f).mpr (Or.inr h2)⟩
        · exact Or.inr h3
    · exact h
  | Om c =>
    rw [dom_om] at hd
    by_cases hcs : isSucc c = true
    · rw [if_pos hcs] at hd; cases hd
    rw [if_neg hcs] at hd
    have hcF := hRF.om.1
    have hk : ∀ k, (info (.Om c)).seq.nat k = .Om (sc ((info c).seq.nat k)) := fun k => by
      simp [info, hcs, SeqD.nat]
    have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Om c)).seq.nat k) ↔ f ∈ fr (.K m) ((info c).seq.nat k) :=
      fun k f => by rw [hk k]; show f ∈ fr (.K m) (succT _) ↔ _; rw [fr_succT]
    have hsz : sizeOf c ≤ n := by simp at hn; omega
    have hpc : p ∈ fr (.K m) c := hp
    obtain ⟨hpd, hA, hB⟩ := frSum ih' hsz hcF hd hpc (fun h => hp0 ((hfrk 0 p).mpr h)) hm
    refine ⟨hpd, fun k => by rw [hk k]; rfl, fun k f hf => ?_, fun f hf => (hfrk 0 f).mpr (hB f hf)⟩
    rcases hA k f ((hfrk k f).mp hf) with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨h1, (hfrk 0 f).mpr h2⟩
    · exact Or.inr h3

theorem lostFr_of2 (hP : LostFrPsiRest) : LostFr := by
  intro m R p hm hRF hpr hd hp hpR hp0 _
  exact frConcl_of_lost2 hP _ m R p (Nat.le_refl _) hm hRF hpr hd hp hpR hp0

theorem ladderLB_of_leaves112 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves109 hI hD hS hSA hSD hSI hFL (lostFr_of2 hLP) hFM

/-! ### 引数が `0` の場合：種は落ちない -/

theorem fr_omHat {m : Nat} {x p : Tm} (h : p ∈ fr (.K m) x) : p ∈ fr (.K m) (omHat x) := by
  unfold omHat
  split
  · rename_i e; subst e; simp [fr] at h
  · split
    · exact h
    · exact h

theorem not_lost_X0 {m : Nat} {π p : Tm} (hRF : WNF (.Psi .zero π .zero)) (hd : dom (.Psi .zero π .zero) = .omega)
    (hRK : ¬ Lt (.Psi .zero π .zero) (.K m)) (hp : p ∈ fr (.K m) (.Psi .zero π .zero)) :
    p ∈ fr (.K m) ((info (.Psi .zero π .zero)).seq.nat 0) := by
  rcases (mem_fr_psi0_K hRK).mp hp with hp | hp
  · cases π with
    | Om c =>
      have hcF := hRF.psi.piF.om.1
      have hcs : isSucc c = true := by
        obtain ⟨c', e, hcs⟩ | ⟨n, q, e⟩ | ⟨ζ, κ, b, e, -⟩ := hRF.psi.tgt
        · cases e; exact hcs
        · cases e
        · cases e
      have hpc : p ∈ fr (.K m) c := hp
      rw [← succT_pred hcF hcs, fr_succT] at hpc
      have hc1 : c ≠ .one := fun e => by subst e; simp [pred, summands, ofSummands, fr] at hpc
      have hpz : pred c ≠ .zero := fun e => by rw [e] at hpc; simp [fr] at hpc
      have hpF : WNF (pred c) := wnf_pred hcF
      obtain ⟨hyF, hyp⟩ := omHat_wnf hpF hpz
      have e0 : (info (.Psi .zero (.Om c) .zero)).seq.nat 0 = mulNat (omHat (pred c)) 2 := by
        simp [info, cseq, SeqD.nat, hc1]
      rw [e0]
      refine (mem_fr_iff (wnf_mulNat hyF hyp 2)).mpr ⟨omHat (pred c), ?_, fr_omHat hpc⟩
      rw [summands_mulNat hyp]; simp
    | _ => simp [dom, info, cseq, SeqD.dom] at hd
  · simp [fr] at hp

/-- 葉：`LostFrPsiRest` で引数が `0` でない場合 -/
def LostFrPsiRest2 : Prop :=
  ∀ (m : Nat) (π X p : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    PsiStep π X ∨ FrConcl m (.Psi .zero π X) p

theorem lostFrPsiRest_of (h : LostFrPsiRest2) : LostFrPsiRest := by
  intro m π X p hm hRF hd hRK hp hpR hp0 hR0
  by_cases hX : X = .zero
  · subst hX; exact absurd (not_lost_X0 hRF hd hRK hp) hp0
  · exact h m π X p hm hRF hd hX hRK hp hpR hp0 hR0

theorem ladderLB_of_leaves113 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest2) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves112 hI hD hS hSA hSD hSI hFL (lostFrPsiRest_of hLP) hFM

/-- 列が素の近似（調整もずらしもなし）そのものなら、列は引数の列に沿う -/
theorem psiStep_of_app {π X L : Tm} {pre : List Tm} (hXF : WNF X) (hs : summands X = pre ++ [L])
    (hLF : WNF L) (hLd : dom L = .omega)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre L (info L).seq .zero .zero) : PsiStep π X := by
  refine ⟨(dom_of_summands_last pre hXF hs).trans hLd, fun k => ?_⟩
  have hLI := (seqI_dom_nat hLF hLd).1.good k
  have hnb : ∀ σ, (info L).seq.dom ≠ .big σ := fun σ e => by
    rw [show (info L).seq.dom = dom L from rfl, hLd] at e; cases e
  rw [he, app_nat_of_not_big hnb k, nat_of_summands_last hXF hs hLF hLd k]
  show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero ((info L).seq.nat k)) .zero)) = _
  rw [zero_oadd hLI.1, nsum_zero _ hLI.1]

/-- 葉：`LostFrPsiRest2` で、列が素の近似そのものでない場合 -/
def LostFrPsiRest3 : Prop :=
  ∀ (m : Nat) (π X p : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq .zero .zero) →
    FrConcl m (.Psi .zero π X) p

theorem lostFrPsiRest2_of (h : LostFrPsiRest3) : LostFrPsiRest2 := by
  intro m π X p hm hRF hd hX hRK hp hpR hp0 hR0
  by_cases hf : ∃ pre L, summands X = pre ++ [L] ∧ dom L = .omega ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre L (info L).seq .zero .zero
  · obtain ⟨pre, L, hs, hLd, he⟩ := hf
    have hXF := hRF.psi.aF
    have hLF := (summands_WNF _ hXF L (by rw [hs]; simp)).1
    exact Or.inl (psiStep_of_app hXF hs hLF hLd he)
  · exact Or.inr (h m π X p hm hRF hd hX hRK hp hpR hp0 hR0 fun pre L hs hLd he => hf ⟨pre, L, hs, hLd, he⟩)

theorem ladderLB_of_leaves114 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves113 hI hD hS hSA hSD hSI hFL (lostFrPsiRest2_of hLP) hFM

end RTKA.Fund
