import Compact.FS.LadFloorRest25

/-! 葉 `LostFr` から `Ω_c` の場合を取り除く。`R = Ω_c`（`c = H ⊕ L`）なら `R[k] = Ω_{H ⊕ L[k] + 1}` で、
種は `L` の前線から落ちる（または `L` そのもの）。`L` への帰納で前線の性質が上がる。
`L` が `K_m` 以上の `Ψ` のときに葉 `LevKeep`（0 番目も `K_m` 以上）を使う。残る葉は `Ψ_0(π, X)` の場合 `LostFrPsi`。 -/

namespace RTKA.Fund

open Tm W

/-- 前線から落ちる種についての結論 -/
def FrConcl (m : Nat) (R p : Tm) : Prop :=
  dom p = .omega ∧ (∀ k, isPrincipal ((info R).seq.nat k) = true) ∧
    (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) →
      (f ∈ fr (.K m) R ∧ f ∈ fr (.K m) ((info R).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
    (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info R).seq.nat 0))

/-- 葉：`Ψ_0(π, X)` の前線から落ちる種 -/
def LostFrPsi : Prop :=
  ∀ (m : Nat) (π X p : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    FrConcl m (.Psi .zero π X) p

theorem frConcl_of_lost (hLK : LevKeep) (hP : LostFrPsi) : ∀ (n m : Nat) (R p : Tm), sizeOf R ≤ n → 1 ≤ m →
    WNF R → isPrincipal R = true → dom R = .omega → p ∈ fr (.K m) R → p ≠ R →
    p ∉ fr (.K m) ((info R).seq.nat 0) → FrConcl m R p := by
  intro n
  induction n with
  | zero => intro m R p hn; cases R <;> simp at hn <;> omega
  | succ n ih =>
  intro m R p hn hm hRF hpr hd hp hpR hp0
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
    exact hP m π X p hm hRF hd hRK hp hpR hp0 (hLK m _ hm hRF hpr hd hRK)
  | Om c =>
    rw [dom_om] at hd
    by_cases hcs : isSucc c = true
    · rw [if_pos hcs] at hd; cases hd
    rw [if_neg hcs] at hd
    have hcF := hRF.om.1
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
    have hk : ∀ k, (info (.Om c)).seq.nat k = .Om (sc (oadd (ofSummands H) ((info L).seq.nat k))) := by
      intro k
      rw [← nat_of_summands_last hcF hcsum hLF hLd k]
      simp [info, hcs, SeqD.nat]
    have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Om c)).seq.nat k) ↔
        f ∈ fr (.K m) (oadd (ofSummands H) ((info L).seq.nat k)) := fun k f => by
      rw [hk k]; show f ∈ fr (.K m) (succT _) ↔ _; rw [fr_succT]
    have hto0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Om c)).seq.nat 0) :=
      fun f hf => (hfrk 0 f).mpr (fr_oadd_of_right hHF (hLI 0).1 hf)
    have hkeep := keep_of_last hcF hcsum hLF (hLI 0).1 (hLI 0).2.1
    have hH0 : ∀ f, f ∈ fr (.K m) (ofSummands H) → f ∈ fr (.K m) c ∧ f ∈ fr (.K m) ((info (.Om c)).seq.nat 0) :=
      fun f h => by
        refine ⟨?_, (hfrk 0 f).mpr (fr_oadd_of_left hHF (hLI 0).1 hkeep h)⟩
        rw [fr_ofSummands, List.mem_flatMap] at h
        obtain ⟨s, hs, hfs⟩ := h
        exact (mem_fr_iff hcF).mpr ⟨s, by rw [hcsum]; simp [hs], hfs⟩
    have hpc : p ∈ fr (.K m) c := hp
    obtain ⟨s, hs, hps⟩ := (mem_fr_iff hcF).mp hpc
    rw [hcsum] at hs
    rcases List.mem_append.mp hs with hs | hs
    · refine absurd (hH0 p ?_).2 hp0
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs, hps⟩
    rw [List.mem_singleton] at hs
    subst hs
    -- 前線の性質を `L` から得る
    obtain ⟨hpd, hA, hB⟩ : dom p = .omega ∧
        (∀ k f, f ∈ fr (.K m) ((info s).seq.nat k) →
          (f ∈ fr (.K m) s ∧ f ∈ fr (.K m) ((info s).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
        (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info s).seq.nat 0)) := by
      by_cases hpL : p = s
      · subst hpL; exact ⟨hLd, fun _ _ h => Or.inr h, fun _ h => h⟩
      have hsz := sizeOf_summand s c hLm
      have := ih m s p (by simp at hn; omega) hm hLF hLpr hLd hps hpL
        fun h => hp0 (hto0 p h)
      exact ⟨this.1, this.2.2.1, this.2.2.2⟩
    refine ⟨hpd, fun k => by rw [hk k]; rfl, fun k f hf => ?_, fun f hf => hto0 f (hB f hf)⟩
    rw [hfrk k] at hf
    rcases mem_fr_oadd hHF (hLI k).1 hf with h | h
    · exact Or.inl (hH0 f h)
    · rcases hA k f h with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨(mem_fr_iff hcF).mpr ⟨s, hLm, h1⟩, hto0 f h2⟩
      · exact Or.inr h3

theorem lostFr_of (hLK : LevKeep) (hP : LostFrPsi) : LostFr := by
  intro m R p hm hRF hpr hd hp hpR hp0 _
  exact frConcl_of_lost hLK hP _ m R p (Nat.le_refl _) hm hRF hpr hd hp hpR hp0

theorem ladderLB_of_leaves110 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLK : LevKeep) (hLP : LostFrPsi) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves109 hI hD hS hSA hSD hSI hFL (lostFr_of hLK hLP) hFM

end RTKA.Fund
