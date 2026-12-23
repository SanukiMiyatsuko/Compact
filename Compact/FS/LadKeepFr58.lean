import Compact.FS.LadKeepFr57

/-!
# 前線の保存（58）：塞がった挿入の Mahlo 型の列

`deadSeq` の Mahlo 型 `mkApp π (mahlo p π) …` は、最後の加数の前線が添字 `p` に入れば、
共終数（`ω`・`K_n`・それ以外の大きいもの）やずらしによらず前線を保つ。
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem nat0_mahlo_seedK {ζ π P c : Tm} {n : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big (.K n))
    (hlt : ltB (.K n) π = false) :
    ∃ k', (k' = c ∨ k' = adjCut (.mahlo ζ π) pre P (r.big .zero) c) ∧
      (SeqD.app π (.mahlo ζ π) pre R r P c).nat 0 = Tm.Psi ζ π (combine (.mahlo ζ π) pre k' P (r.big .zero)) := by
  cases hcut : startCut π (.K n) (.mahlo ζ π) pre R r c P with
  | true => exact ⟨_, Or.inr rfl, by rw [app_nat_cut hd hlt hcut]; rfl⟩
  | false =>
    refine ⟨c, Or.inl rfl, ?_⟩
    have hco : (canonK (.K n) (.mahlo ζ π) pre R || outsideMode π (.K n) (.mahlo ζ π) pre R) = true := by
      simp only [canonK, outsideMode]
      cases kOld n pre R <;> rfl
    have hg0 : gam π (.K n) (.mahlo ζ π) pre R r c P 0 = .zero := by
      have h := hcut
      unfold startCut at h
      rw [hco, Bool.true_and] at h
      simpa using h
    have hsd : seedN π (.K n) (.mahlo ζ π) pre R r c P = P := by
      unfold seedN
      rw [hcut]
      rfl
    rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
    show Tm.Psi ζ π (argOf π (.K n) (.mahlo ζ π) pre R r c P .zero) = _
    unfold argOf
    by_cases hc : canonK (.K n) (.mahlo ζ π) pre R = true
    · rw [if_pos hc]
    · rw [if_neg hc]
      have ho : outsideMode π (.K n) (.mahlo ζ π) pre R = true := by
        rw [Bool.eq_false_iff.mpr hc, Bool.false_or] at hco
        exact hco
      rw [if_pos ho]

theorem nat0_mahlo_seedBig {ζ π P c σ : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hKn : ∀ n, σ ≠ .K n) (hlt : ltB σ π = false) :
    ∃ k', (k' = c ∨ k' = adjCut (.mahlo ζ π) pre P (r.big .zero) c) ∧
      (SeqD.app π (.mahlo ζ π) pre R r P c).nat 0 = Tm.Psi ζ π (combine (.mahlo ζ π) pre k' P (r.big .zero)) := by
  cases hcut : startCut π σ (.mahlo ζ π) pre R r c P with
  | true => exact ⟨_, Or.inr rfl, by rw [app_nat_cut hd hlt hcut]; rfl⟩
  | false =>
    refine ⟨c, Or.inl rfl, ?_⟩
    have hck : canonK σ (.mahlo ζ π) pre R = false := by cases σ <;> simp_all [canonK]
    have hsd : seedN π σ (.mahlo ζ π) pre R r c P = P := by
      unfold seedN
      rw [hcut]
      rfl
    have hg0 : gam π σ (.mahlo ζ π) pre R r c P 0 = .zero := by
      by_cases ho : outsideMode π σ (.mahlo ζ π) pre R = true
      · have h := hcut
        unfold startCut at h
        rw [hck, ho] at h
        simpa using h
      · simp only [gam, hck, ho]
        cases σ <;> simp_all [seedOut]
    rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
    show Tm.Psi ζ π (argOf π σ (.mahlo ζ π) pre R r c P .zero) = _
    unfold argOf
    by_cases ho : outsideMode π σ (.mahlo ζ π) pre R = true
    · simp [hck, ho]
    · simp [hck, ho, seedOut]

theorem adj_lt_prinM {ζ π c x L P : Tm} {pre : List Tm} (hπF : WNF π) (hcF : WNF c) (hxF : WNF x)
    (hLF : WNF L) (hLp : isPrincipal L = true) (hcL : Lt c L) (hxL : Lt x L) {k' : Tm}
    (hk : k' = c ∨ k' = adjCut (.mahlo ζ π) pre P x c) : WNF k' ∧ Lt (oadd k' x) L := by
  have hcx : Lt (oadd c x) L := oadd_lt_prin hcF hxF hLp hcL hxL
  rcases hk with rfl | rfl
  · exact ⟨hcF, hcx⟩
  · refine ⟨wnf_adjCut (Or.inr rfl : GenPsi (.mahlo ζ π) ζ π) hπF hcF, ?_⟩
    unfold adjCut
    have haF := wnf_adj0 (pre := pre) (P := P) (x := x) (Or.inr rfl : GenPsi (.mahlo ζ π) ζ π) hπF
    by_cases hle : leB (oadd (adj0 (.mahlo ζ π) pre P x) x) (oadd c x) = true
    · rw [ite_eq_left hle]
      exact lt_of_le_of_ltY (wnf_oadd haF hxF) (wnf_oadd hcF hxF) hLF
        (le_of_ne_gtY (wnf_oadd haF hxF) (wnf_oadd hcF hxF) (leB_iff.mp hle)) hcx
    · rw [ite_eq_right hle]; exact hcx

/-- Mahlo 型の前線の保存の核：0 番目が `Ψ^ζ_π(pre ⊕ Y)`（`Y < L`）で、最後の加数 `L` の前線が `ζ` に入る -/
theorem keptFr_mahlo_core {m : Nat} {π X ζ Y L : Tm} {pre : List Tm}
    (hRF : WNF (.Psi .zero π X)) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hsum : summands X = pre ++ [L]) (hζL : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ζ)
    (hYF : WNF Y) (hYL : Lt Y L)
    (hR0e : (info (.Psi .zero π X)).seq.nat 0 = .Psi ζ π (oadd (ofSummands pre) Y)) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hXF L hLm
  rw [hR0e] at hR0
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact Or.inr (Or.inl hf)
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact Or.inr (Or.inr (fr_oadd_of_left hpreF hYF (keep_of_lt hXF hsum hLF hYF hYL) hpre'))
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact Or.inl (hζL f hfs)

/-- 塞がった挿入の Mahlo 型の列で、最後の加数の前線が添字 `p` に入れば前線が保たれる（共終数・ずらしによらない） -/
theorem keptFr_mahlo_gen {m : Nat} {π X p : Tm} {s : SeqD} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hmk : mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s)
    (hfr : ∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p) :
    KeptFr m (.Psi .zero π X) := by
  have hP := hRF.psi
  have hXF := hP.aF
  have hπF := hP.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hsum := summands_pre_last hX0
  have hlast : lastS (info X).sums = (info (lastT (info X).sums)).seq := lastS_coh (coh_sums X)
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = lastT (info X).sums := ⟨_, rfl⟩
  rw [← hpre, ← hR] at hsum
  rw [← hR] at hlast hfr
  rw [← hpre, ← hR, hlast] at hmk
  have hRm : R ∈ summands X := by
    rw [hsum]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands X).getLast? == some one
    rw [hsum, e]
    simp
  have hRF' := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRp := nfl_principal (nfl_summands hXF) R hRm
  have hR0' : R ≠ .zero := by
    intro e
    rw [e] at hRp
    cases hRp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRF' hRp hR1
  have hRI := seqI_all R hRF'
  obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
  have S0 : SeedHyp π X .zero R := seed_zero hP.tgt.ne_zero hR0'
  have hk := kAdj_spec (ceil := π) (g := .mahlo p π) (pre := pre) (r := (info R).seq) hπF hR0' hRF'
    fun σ hd => ⟨(seqI_dom_big hRF' hd).1.hσF, (seqI_dom_big hRF' hd).1.hσle⟩
  have hsum' : summands X = pre ++ R :: [] := hsum
  have hg : GenPsi (.mahlo p π) p π := Or.inr rfl
  obtain ⟨c, adj, -, -, ⟨hse, -⟩ | ⟨hse, hcsv⟩⟩ := mkApp_psi hg hRF hsum' S0 hR1 hx0F hx0R hk hmk
  · rw [hse] at he
    cases hdR : dom R with
    | zero => exact absurd hdR hd0
    | one => exact absurd hdR hd1
    | omega => exact keptFr_mahlo_last hRF hRK hR0 hsum hdR hfr adj.hF adj.hR he
    | big σ =>
      have hdr : (info R).seq.dom = .big σ := hdR
      have hl : ltB σ π = false := by
        cases h : ltB σ π with
        | false => rfl
        | true =>
          have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
          rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
      have hσ0 : σ ≠ .zero := by
        intro e; subst e
        have hle : Le π .zero := le_of_not_ltY WNF.zero hπF (fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
        exact hP.tgt.ne_zero (eq_zero_of_le_zero' hle)
      obtain ⟨hbF, hbL⟩ := (seqI_dom_big hRF' hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
      have key : ∃ k', (k' = c ∨ k' = adjCut (.mahlo p π) pre .zero ((info R).seq.big .zero) c) ∧
          (SeqD.app π (.mahlo p π) pre R (info R).seq .zero c).nat 0 =
            Tm.Psi p π (combine (.mahlo p π) pre k' .zero ((info R).seq.big .zero)) := by
        by_cases hK : ∃ n, σ = .K n
        · obtain ⟨n, rfl⟩ := hK
          exact nat0_mahlo_seedK hdr hl
        · exact nat0_mahlo_seedBig hdr (fun n e => hK ⟨n, e⟩) hl
      obtain ⟨k', hk', hnat⟩ := key
      obtain ⟨hkF, hkxL⟩ := adj_lt_prinM hπF adj.hF hbF hRF' hRp adj.hR hbL hk'
      have hkxF := wnf_oadd hkF hbF
      refine keptFr_mahlo_core hRF hRK hR0 hsum hfr hkxF hkxL ?_
      rw [he, hnat]
      show Tm.Psi p π (oadd (ofSummands pre) (nsum (oadd k' ((info R).seq.big .zero)) .zero)) = _
      rw [nsum_zero _ hkxF]
  · obtain ⟨n, hdn, hlt, hcan, -⟩ := canonSecond_spec hcsv
    have hdR : dom R = .big (.K n) := hdn
    obtain ⟨hU, -⟩ := seqI_dom_big hRF' hdR
    have hRG : BigGap R (.K n) (info R).seq := by
      have h := seqI_all R hRF'
      unfold SeqI at h
      rw [hdn] at h
      exact h.2.1 hRp
    have hn : 1 ≤ n := hU.hσF.k
    have hKnF := WNF.K' hn
    have hπKn : Lt π (.K n) := by
      have hle : Le π (.K n) := le_of_not_ltY hKnF hπF fun h => by rw [ltB_iff.mpr h] at hlt; cases hlt
      rcases hle with e | h
      · exfalso
        have ht := hP.tgt
        rw [e] at ht
        rcases ht with ⟨c', h', -⟩ | ⟨m', q, h'⟩ | ⟨ζ, κ, b, h', -⟩ <;> cases h'
      · exact h
    have hXN : NFL (pre ++ R :: []) := by rw [← hsum']; exact nfl_summands hXF
    have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
    obtain ⟨hGF, hGK, -⟩ := start_spec (T := oadd (ofSummands pre) R) (gn := .mahlo p π) hn adj.hF WNF.zero
    have hT : Lt (oadd (ofSummands pre) R) (succK n) := by
      rw [canonK_psi hg] at hcan
      have h1 : ¬ leB (succK n) (oadd (ofSummands pre) R) = true := by
        intro h
        have h2 : kOld n pre R = true := h
        rw [h2] at hcan
        cases hcan
      refine lt_of_gtY (WNF.succK hn) (wnf_oadd hpreF hRF') ?_
      rw [leB_iff] at h1
      simpa using h1
    have H : KCanon n X pre [] R (info R).seq (kStart n (oadd (ofSummands pre) R) (.mahlo p π) c .zero) :=
      ⟨hn, hXF, inC_mono_d hπF hKnF (Or.inr hπKn) hXF hP.Ca, hsum', ⟨hU, hRG⟩, hT, hGF, hGK⟩
    have hx1F := H.x_F 1
    have hx1R := H.hxR (H.tower 1).1 (H.tower 1).2
    have hkx := wnf_oadd adj.hF hx1F
    have hkxR := oadd_lt_prin adj.hF hx1F hRp adj.hR hx1R
    refine keptFr_mahlo_core hRF hRK hR0 hsum hfr hkx hkxR ?_
    rw [he, hse]
    show (SeqD.app π (.mahlo p π) pre R (info R).seq .zero c).nat (0 + 1) = _
    rw [app_nat_bigS hdn hlt (0 + 1) (Or.inr (Nat.succ_ne_zero 0)), gam_canon hcan, argOf_canon hcan, seedN_zero]
    show Tm.Psi p π (oadd (ofSummands pre) (nsum (oadd c _) .zero)) = _
    rw [nsum_zero _ hkx]

/-- `LimResid4` の Mahlo 型を、最後の加数の前線が添字に入らない場合に狭めたもの -/
def LimResid5 (m : Nat) (π X : Tm) : Prop :=
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagSeed π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ p s, maxL (frB π X) = some p ∧ idxOK π p = true ∧ DeadInfo π X p ∧
      mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s ∧
      (info (.Psi .zero π X)).seq = s ∧
      ¬ (∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p))

/-- 葉：極限の引数で `LimResid5` の形では前線が保たれる -/
def LimResid5Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid5 m π X → KeptFr m (.Psi .zero π X)

theorem limResid4Kept_of (hBK : ∀ L, BigKeepKAt L) (h : LimResid5Kept) : LimResid4Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  rcases hr with hr | hr | ⟨p, s, hp, hi, hdi, hmk, he, -⟩
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inl hr)
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inr (Or.inl hr))
  · by_cases hfr : ∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p
    · exact keptFr_mahlo_gen hm hBK hRF hd hX hs hRK hR0 hmk he hfr
    · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inr (Or.inr ⟨p, s, hp, hi, hdi, hmk, he, hfr⟩))

theorem ladderLB_of_leaves178 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid2Kept) (hLR : LimResid5Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves177 hI hD hS hSA hSD hSI hFL hLS (limResid4Kept_of (bigKeepK_of_21 hBK) hLR) hB hBK hFM

end RTKA.Fund
