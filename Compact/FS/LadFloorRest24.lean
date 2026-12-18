import Compact.FS.LadFloorRest23

/-! 葉 `LostSpine` を二つの葉に分ける。

* `LevKeep`：`K_m` 以上の主項（共終数 `ω`）の 0 番目も `K_m` 以上。
* `LostStepPsi`：`Ψ_0(π, X)` の前線から種 `p` が落ちるなら、`X = H ⊕ L` で `R[k] = Ψ_0(π, H ⊕ L[k])`、
  `L` の共終数は `ω`、`p` は `L` の前線にある（背骨の一段）。

`Ω_c` の段（`K_m` 未満でもよい）は列の定義から直接出る。あとは `L` への帰納で背骨が組み上がる。

注意：`LostStepPsi` は偽（`LadFloorRest25` の冒頭の反例）。`Ω` の段と帰納の部分は正しいが、この経路は使わない。 -/

namespace RTKA.Fund

open Tm W

theorem sizeOf_summand (L : Tm) : ∀ x : Tm, L ∈ summands x → sizeOf L ≤ sizeOf x := by
  intro x
  induction x with
  | plus a b _ ihb =>
    intro h
    rw [summands_plus] at h
    rcases List.mem_cons.mp h with e | h
    · subst e; simp; omega
    · have := ihb h; simp; omega
  | zero => intro h; simp [summands] at h
  | _ => intro h; simp [summands] at h; subst h; exact Nat.le_refl _

theorem fund_of_summands_lastG (ξ : Tm) : ∀ (pre : List Tm) {W R : Tm}, WNF W → summands W = pre ++ [R] →
    WNF (fund R ξ) → Le (fund R ξ) R → fund W ξ = oadd (ofSummands pre) (fund R ξ)
  | [], W, R, hW, hs, hy, _ => by
    have hWR : W = R := by
      have := ofSummands_summands W hW
      rw [hs] at this
      exact this.symm
    subst hWR
    exact (zero_oadd hy).symm
  | x :: pre, W, R, hW, hs, hy, hyR => by
    cases W with
    | plus a b =>
      rw [summands_plus] at hs
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨e, hsb⟩ := hs
      subst e
      obtain ⟨ha, hb, -, -⟩ := hW.plus
      rw [fund_plus hW ξ, fund_of_summands_lastG ξ pre hb hsb hy hyR]
      have hN' : NFL ((a :: pre) ++ [R]) := by
        have := nfl_summands hW
        rw [summands_plus, hsb] at this
        simpa using this
      have hNpre : NFL (a :: pre) := nfl_append_left hN'
      have hpreN : NFL pre := nfl_append_left (by have := nfl_summands hb; rwa [hsb] at this)
      have hRF : WNF R := (hN'.1 R (by simp)).1
      have hge : ∀ s, s ∈ a :: pre → ∀ u, u ∈ summands (fund R ξ) → Le u s := by
        intro s hs u hu
        have hsF := (hNpre.1 s hs).1
        have hsR : Le R s := le_of_ne_gtY hRF hsF (le_of_nfl_append (rest := []) hN' s hs)
        have huF := ((nfl_summands hy).1 u hu).1
        exact le_transY huF hy hsF (summand_le hy hu) (le_transY hy hRF hsF hyR hsR)
      have hZF : WNF (oadd (ofSummands pre) (fund R ξ)) := wnf_oadd (wnf_ofSummands hpreN) hy
      have hZs : summands (oadd (ofSummands pre) (fund R ξ)) = pre ++ summands (fund R ξ) :=
        summands_oadd_le hpreN hy fun s hs u hu => hge s (List.mem_cons_of_mem _ hs) u hu
      have hL : summands (oadd a (oadd (ofSummands pre) (fund R ξ))) =
          a :: (pre ++ summands (fund R ξ)) := by
        have h2 := summands_oadd_le (pre := [a]) (y := oadd (ofSummands pre) (fund R ξ))
          (nfl_append_left (l := [a]) (m := pre) (by simpa using hNpre)) hZF (fun s hs u hu => by
            rw [List.mem_singleton] at hs
            subst hs
            rw [hZs] at hu
            rcases List.mem_append.mp hu with hu | hu
            · exact le_head_mem hNpre (List.mem_cons_of_mem _ hu)
            · exact hge s List.mem_cons_self u hu)
        rw [show ofSummands [a] = a from rfl] at h2
        rw [h2, hZs]
        rfl
      have hR' : summands (oadd (ofSummands (a :: pre)) (fund R ξ)) =
          a :: (pre ++ summands (fund R ξ)) := by
        rw [summands_oadd_le hNpre hy hge]
        rfl
      have h1 := ofSummands_summands _ (wnf_oadd ha hZF)
      have h2 := ofSummands_summands _ (wnf_oadd (wnf_ofSummands hNpre) hy)
      rw [hL] at h1
      rw [hR'] at h2
      rw [← h1, ← h2]
    | _ => simp [summands] at hs

theorem dom_of_summands_last : ∀ (pre : List Tm) {W R : Tm}, WNF W → summands W = pre ++ [R] → dom W = dom R
  | [], W, R, hW, hs => by
    have := ofSummands_summands W hW
    rw [hs] at this
    rw [← this]; rfl
  | x :: pre, W, R, hW, hs => by
    cases W with
    | plus a b =>
      rw [summands_plus] at hs
      simp only [List.cons_append, List.cons.injEq] at hs
      rw [dom_plus]
      exact dom_of_summands_last pre hW.plus.2.1 hs.2
    | _ => simp [summands] at hs

/-- 加数が `pre ++ [L]`（`L` の共終数は `ω`）の項の `k` 番目は `pre ⊕ L[k]` -/
theorem nat_of_summands_last {pre : List Tm} {W L : Tm} (hW : WNF W) (hs : summands W = pre ++ [L])
    (hLF : WNF L) (hLd : dom L = .omega) (k : Nat) :
    (info W).seq.nat k = oadd (ofSummands pre) ((info L).seq.nat k) := by
  have hWd : dom W = .omega := (dom_of_summands_last pre hW hs).trans hLd
  have hLI := (seqI_dom_nat hLF hLd).1.good k
  have := fund_of_summands_lastG (ofNatT k) pre hW hs (by rw [fund_omega hLd]; exact hLI.1)
    (by rw [fund_omega hLd]; exact Or.inr hLI.2.1)
  rwa [fund_omega hWd, fund_omega hLd] at this

/-- 葉：`K_m` 以上の主項の 0 番目も `K_m` 以上 -/
def LevKeep : Prop :=
  ∀ (m : Nat) (R : Tm), 1 ≤ m → WNF R → isPrincipal R = true → dom R = .omega → ¬ Lt R (.K m) →
    ¬ Lt ((info R).seq.nat 0) (.K m)

/-- 葉：`Ψ_0(π, X)` の前線から落ちる種は、最後の加数 `L` の列に沿う一段から来る -/
def LostStepPsi : Prop :=
  ∀ (m : Nat) (π X p : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    ∃ (H : List Tm) (L : Tm), summands X = H ++ [L] ∧
      (∀ k, (info (.Psi .zero π X)).seq.nat k = .Psi .zero π (combine (.psi0 π) H .zero .zero ((info L).seq.nat k))) ∧
      dom L = .omega ∧ p ∈ fr (.K m) L

theorem gspine_of_lost (hLK : LevKeep) (hP : LostStepPsi) : ∀ (n m : Nat) (R p : Tm), sizeOf R ≤ n → 1 ≤ m →
    WNF R → isPrincipal R = true → dom R = .omega → p ∈ fr (.K m) R → p ≠ R →
    p ∉ fr (.K m) ((info R).seq.nat 0) → GSpine m p R := by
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
    have hR0 : ∀ f, f ∈ fr (.K m) (oadd (ofSummands H) ((info L).seq.nat 0)) →
        f ∈ fr (.K m) ((info (.Om c)).seq.nat 0) := fun f hf => by
      rw [hk 0]; show f ∈ fr (.K m) (succT _); rw [fr_succT]; exact hf
    have hpc : p ∈ fr (.K m) c := hp
    obtain ⟨s, hs, hps⟩ := (mem_fr_iff hcF).mp hpc
    rw [hcsum] at hs
    rcases List.mem_append.mp hs with hs | hs
    · refine absurd (hR0 p (fr_oadd_of_left hHF (hLI 0).1
        (keep_of_last hcF hcsum hLF (hLI 0).1 (hLI 0).2.1) ?_)) hp0
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs, hps⟩
    rw [List.mem_singleton] at hs
    subst hs
    by_cases hpL : p = s
    · subst hpL; exact GSpine.om hcsum hk hLd GSpine.base
    refine GSpine.om hcsum hk hLd (ih m s p ?_ hm hLF hLpr hLd hps hpL fun h => hp0 (hR0 p (fr_oadd_of_right hHF (hLI 0).1 h)))
    have := sizeOf_summand s c hLm
    simp at hn; omega
  | Psi ζ π X =>
    by_cases hζ : ¬ ζ = .zero
    · simp [dom, info, hζ, SeqD.dom] at hd
    have hζ : ζ = .zero := Classical.byContradiction hζ
    subst hζ
    have hRK : ¬ Lt (.Psi .zero π X) (.K m) := fun h => by
      rw [fr, if_pos h] at hp; simp at hp; exact hpR hp
    have hR0K := hLK m _ hm hRF hpr hd hRK
    obtain ⟨H, L, hX, hk, hLd, hpL⟩ := hP m π X p hm hRF hd hRK hp hpR hp0 hR0K
    have hXF := hRF.psi.aF
    have hXN : NFL (H ++ [L]) := by rw [← hX]; exact nfl_summands hXF
    have hLm : L ∈ summands X := by rw [hX]; simp
    obtain ⟨hLF, hLpr⟩ := summands_WNF _ hXF L hLm
    have hHF : WNF (ofSummands H) := wnf_ofSummands (nfl_append_left hXN)
    have hLI := (seqI_dom_nat hLF hLd).1.good
    by_cases hpL' : p = L
    · subst hpL'; exact GSpine.psi hX hk hLd hRK GSpine.base
    refine GSpine.psi hX hk hLd hRK (ih m L p ?_ hm hLF hLpr hLd hpL hpL' fun h => hp0 ?_)
    · have := sizeOf_summand L X hLm
      simp at hn; omega
    · have hnot : ¬ Lt (.Psi .zero π (combine (.psi0 π) H .zero .zero ((info L).seq.nat 0))) (.K m) := by
        rw [← hk 0]; exact hR0K
      rw [hk 0, mem_fr_psi0_K hnot]
      exact Or.inr (fr_combine_psi0_of_x hHF WNF.zero WNF.zero (hLI 0).1 h)

theorem lostSpine_of (hLK : LevKeep) (hP : LostStepPsi) : LostSpine := by
  intro m R p hm hRF hpr hd hp hpR _ hp0 _
  have h0 : fund R .zero = (info R).seq.nat 0 := fund_omega hd 0
  rw [h0] at hp0
  exact gspine_of_lost hLK hP _ m R p (Nat.le_refl _) hm hRF hpr hd hp hpR hp0

theorem ladderLB_of_leaves108 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLK : LevKeep) (hLP : LostStepPsi) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves107 hI hD hS hSA hSD hSI hFL (lostSpine_of hLK hLP) hFM

end RTKA.Fund
