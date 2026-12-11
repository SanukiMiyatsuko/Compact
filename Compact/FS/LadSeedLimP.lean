import Compact.FS.LadIdx

/-! 極限の引数への種の挿入で、種が大きな引数の崩壊の場合。

* `seed_return_arg`：種の戻りの一般形。`P = Ψ^0_π(V_p)`（`mi π = 1`）、`y = Ψ^0_π(A)` で `A < V_p`、`A` の前線は `P` 以下なら、
  `(P, y)` の主要項 `u` は `P < u[0]`（極小な `u` は `π` への崩壊 `Ψ^0_π(W)` で、`W < V_p` なら `u < P`、`W > V_p` なら
  `A ∈ C(W, u)` で `y ≤ u`）。
* `lbi_seedlim_nat`：種 `p = Ψ^0_π(V_p)`（`H ⊕ R ≤ V_p`）つきの ω 型の近似 `t[n] = Ψ^0_π(H ⊕ (R[n] # p))` の梯子
  （`lbi_seed_gen`、種の戻りは `seed_return_arg`）。
* `SeedLimRest2`・`seedLimRest_of`・`ladderLB_of_leaves19`。 -/

namespace RTKA.Fund

open Tm W

/-- 種の戻りの一般形：`P = Ψ^0_π(V_p)`、`y = Ψ^0_π(A)`（`A < V_p`、`A` の前線は `P` 以下）の間の主要項 `u` は `P < u[0]` -/
theorem seed_return_arg {π Vp A : Tm} (hP : WNF (.Psi .zero π Vp)) (hy : WNF (.Psi .zero π A))
    (hmi : mi π = .one) (hAV : Lt A Vp) (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi .zero π Vp)) :
    ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π Vp) u → Lt u (.Psi .zero π A) →
      Lt (.Psi .zero π Vp) (fund u .zero) := by
  intro u hu hup h1 h2
  have hπF := hP.psi.piF
  have hVF := hP.psi.aF
  have hAF := hy.psi.aF
  have hu1 : u ≠ .one := fun e => by
    rw [e] at h1
    have := lt_oneY hP h1
    cases this
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
  by_cases hmin : MinOver (.Psi .zero π Vp) u
  · exfalso
    have huπ : Lt u π := lt_transY hu hy hπF h2 (lt_psi_targetY hy)
    obtain ⟨W, rfl⟩ := min_band hP hmi hu hup h1 huπ hmin
    have hWF := hu.psi.aF
    have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π Vp) := fun f hf =>
      hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hu f hf)
    have hVW : Lt Vp W := by
      rcases triY hWF hVF with h | h | h
      · exact absurd (psi_lt_psi_of_arg hu hP h hfrW) (Lt.asymmY hP hu h1)
      · rw [h] at h1
        exact absurd h1 (Lt.irrefl _)
      · exact h
    have hAW : Le A W := Or.inr (lt_transY hAF hVF hWF hAV hVW)
    have hAC : inC A W (.Psi .zero π W) = true :=
      inC_of_fr_lt hAF hπF hu hAF hWF hy.psi.Ca (Or.inr (lt_psi_targetY hu)) hAW fun f hf =>
        lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hP hu (hfrA f hf) h1
    exact not_lt_of_leY hy hu (le_psi_of_inC hy hu hAW hAC) h2
  · obtain ⟨v, hv, hne, hlt, hPv⟩ : ∃ v, v ∈ subs u ∧ v ≠ u ∧ Lt v u ∧ ¬ Lt v (.Psi .zero π Vp) :=
      Classical.byContradiction fun hn => hmin fun v hv hne hlt =>
        Classical.byContradiction fun h' => hn ⟨v, hv, hne, hlt, h'⟩
    have hvF := hu.of_mem_subs hv
    exact lt_of_le_of_ltY hP hvF (fund_wnf hu WNF.zero) (le_of_not_ltY hvF hP hPv)
      (gap_first hu hup hd0 hd1 hv hne hlt)

/-- 種 `p = Ψ^0_π(V_p)`（`H ⊕ R ≤ V_p`）つきの ω 型の近似の列 `t[n] = Ψ^0_π(H ⊕ (R[n] # p))` の区間の下界 -/
theorem lbi_seedlim_nat {π X R Vp : Tm} {H L : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hP : WNF (.Psi .zero π Vp)) (hmi : mi π = .one)
    (hsum : summands X = H ++ R :: L) (hPR : Lt (.Psi .zero π Vp) R) (hdR : dom R = .omega)
    (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (hRπ : Le π R) (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi .zero π Vp))
    (hfrR : ∀ n f, f ∈ fr π ((info R).seq.nat n) → Lt f (.Psi .zero π Vp))
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) H R (info R).seq (.Psi .zero π Vp) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hXF := ht.psi.aF
  have hVF := hP.psi.aF
  have hN0 : NFL (H ++ R :: L) := hsum ▸ nfl_summands hXF
  have hNR : NFL (H ++ [R]) := by
    have : NFL ((H ++ [R]) ++ L) := by simpa using hN0
    exact nfl_append_left this
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hRN := hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
    rw [show (info R).seq.dom = dom R from rfl, hdR] at e
    cases e
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero π Vp))) := by
    intro n
    rw [he, app_nat_of_not_big hnb n]
    have hxF := (hU.good n).1
    show Tm.Psi .zero π (oadd (ofSummands H) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd hxF]
  have hfrP : ∀ f, f ∈ fr π (.Psi .zero π Vp) → f = .Psi .zero π Vp := fun f hf => by
    rw [fr] at hf
    simp only [lt_psi_targetY hP, ↓reduceIte, List.mem_singleton] at hf
    exact hf
  have hI := seqI_dom_nat ht hd
  have hG' := hI.1.good
  intro n
  have hy := (hG' n).1
  have hy' := (hG' (n + 1)).1
  rw [hnat n] at hy
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)]
  refine lbi_seed_gen hP hNR (hU.good n).1 (hU.good (n + 1)).1 (hU.pos (n + 1)) (hU.good n).2.1
    (hU.good (n + 1)).2.1 hPR hRπ hVp hfrH (hfrR n) (hfrR (n + 1))
    (seed_split_gen hRN.1 hRN.2 hdR n hP (hfrR n)) (seed_split_gen hRN.1 hRN.2 hdR (n + 1) hP (hfrR (n + 1)))
    (hLR n) ?_ hy hy' ?_ hmi
  · -- 降下列の仮定：`R` の梯子
    intro W' hW'F hrW h2
    have hW'R : Lt W' R := lt_of_le_of_ltY hW'F (wnf_nsum (hU.good (n + 1)).1 hP) hRN.1 h2
      (nsum_lt_prin (hU.good (n + 1)).1 hP hRN.2 (hU.good (n + 1)).2.1 hPR)
    have hC := seqC_all R hRN.1
    unfold SeqC at hC
    rw [show (info R).seq.dom = dom R from rfl, hdR] at hC
    obtain ⟨M, hM⟩ := hC W' hW'F hW'R
    have hmM : n < M := by
      rcases Nat.lt_or_ge n M with h | h
      · exact h
      · exact absurd (lt_transY (hU.good n).1 hW'F (hU.good n).1 hrW (lt_of_lt_of_leY hW'F (hU.good M).1
          (hU.good n).1 hM (nat_mono_le hRN.1 hdR h))) (Lt.irrefl _)
    obtain ⟨j, rfl⟩ : ∃ j, M = n + j + 1 := ⟨M - n - 1, by omega⟩
    have hL : LBI ((info R).seq.nat n) W' := fun z hz hz1 hz2 =>
      lbi_chain hRN.1 hdR hLR hz j n hz1 (Or.inr (lt_of_le_of_ltY hz hW'F (hU.good _).1 hz2 hM))
    exact descT_of_LBI ⟨W', hW'F⟩ (Or.inr hrW) hL
  · -- 種の戻り
    have hxF := (hU.good n).1
    have hnsF := wnf_nsum hxF hP
    have hAV : Lt (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero π Vp))) Vp :=
      lt_of_lt_of_leY (wnf_oadd hHF hnsF) (wnf_oadd hHF hRN.1) hVF
        (oadd_lt_oadd hHF hnsF hRN.1 (nsum_lt_prin hxF hP hRN.2 (hU.good n).2.1 hPR)) hVp
    have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero π Vp))) →
        Le f (.Psi .zero π Vp) := by
      intro f hf
      rcases mem_fr_oadd hHF hnsF hf with h | h
      · exact Or.inr (hfrH f h)
      · rcases mem_fr_nsum hxF hP h with h | h
        · exact Or.inr (hfrR n f h)
        · exact Or.inl (hfrP f h)
    exact seed_return_arg hP hy hmi hAV hfrA

/-- `SeedLimRest` のうち、種が大きな引数の崩壊 `p = Ψ^0_π(V_p)`（`H ⊕ R ≤ V_p`）で、ω 型の近似の場合を除いたもの -/
def SeedLimRest2 : Prop :=
  ∀ π X p, WNF (.Psi .zero π X) → X ≠ .zero → ¬ isSucc X = true → maxL (frB π X) = some p →
    (info (.Psi .zero π X)).seq = insertAtL π (info π).fam π p (info X).sums →
    (info (.Psi .zero π X)).seq ≠ .mul p 2 →
    ¬ (∃ G, (info (.Psi .zero π X)).seq = .tower G ∧ WNF G ∧ (G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G)) →
    ¬ (∃ (H L : List Tm) (R Vp : Tm), summands X = H ++ R :: L ∧ p = .Psi .zero π Vp ∧ mi π = .one ∧ dom R = .omega ∧
      Lt p R ∧ Le π R ∧ Le (oadd (ofSummands H) R) Vp ∧ (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧
      (∀ n f, f ∈ fr π ((info R).seq.nat n) → Lt f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H R (info R).seq p .zero) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem seedLimRest_of (h : SeedLimRest2) : SeedLimRest := by
  intro π X p ht hX0 hs hp he hm hT hIH
  by_cases hc : ∃ (H L : List Tm) (R Vp : Tm), summands X = H ++ R :: L ∧ p = .Psi .zero π Vp ∧ mi π = .one ∧
      dom R = .omega ∧ Lt p R ∧ Le π R ∧ Le (oadd (ofSummands H) R) Vp ∧
      (∀ f, f ∈ fr π (ofSummands H) → Lt f p) ∧ (∀ n f, f ∈ fr π ((info R).seq.nat n) → Lt f p) ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H R (info R).seq p .zero
  · obtain ⟨H, L, R, Vp, hsum, rfl, hmi, hdR, hPR, hRπ, hVp, hfrH, hfrR, hse⟩ := hc
    have hXF := ht.psi.aF
    have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
    have hRne : R ≠ .Psi .zero π X := ne_of_size_lt (by
      have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
      simp only [Tm.size]
      omega)
    have hLR := (hIH R hRs hRne).nat hdR
    have hpm : Tm.Psi .zero π Vp ∈ fr π X := by
      have := maxL_mem hp
      rwa [frB_eq_fr] at this
    have hPF : WNF (.Psi .zero π Vp) := hXF.of_mem_subs (fr_spec hpm).1
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_seedlim_nat ht hd' hPF hmi hsum hPR hdR hLR hRπ hVp hfrH hfrR hse n
  · exact h π X p ht hX0 hs hp he hm hT hc hIH

/-- 全体の帰着（種が大きな引数の崩壊の、極限の引数の ω 型の近似を証明した後の葉） -/
theorem ladderLB_of_leaves19 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest2)
    (hSA : SuccAppRest6) (hSD : SuccDeadRest) (hSI : SuccIdxRest) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves18 hI hD (seedLimRest_of hS) hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
