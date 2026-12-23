import Compact.FS.LadKeepFr54

/-!
# 前線の保存（55）：種つき近似の共終数が `K_n` 以外の大きいもの

`X = Ω_{π+1} + p` のように、種 `p` を挿入する加数 `R'` の共終数が `K_n` 以外の大きい `σ` でも、
`R'` の列の 0 番目が `R'` の前線を保つ（`BigKeepAt`）ので、近似の 0 番目は前線を保つ。
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem bigKeep_of_23 (h : BigKeepRest23) : ∀ L, BigKeepAt L :=
  bigKeep_all (bigKeepRest_of_2 (bigKeepRest2_of_3 (bigKeepRest3_of_4 (bigKeepRest4_of_5 (bigKeepRest5_of_6
    (bigKeepRest6_of_7 (bigKeepRest7_of_8 (bigKeepRest8_of_9 (bigKeepRest9_of_10 (bigKeepRest10_of_11
    (bigKeepRest11_of_12 (bigKeepRest12_of_14 (bigKeepRest14_of_15 (bigKeepRest15_of_16 (bigKeepRest16_of_17
    (bigKeepRest17_of_18 (bigKeepRest18_of_19 (bigKeepRest19_of_20 (bigKeepRest20_of_21 (bigKeepRest21_of_22
    (bigKeepRest22_of_23 h)))))))))))))))))))))

theorem nat0_psi0_seedBig {π P c σ : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hKn : ∀ n, σ ≠ .K n) (hlt : ltB σ π = false) :
    ∃ k', (k' = c ∨ k' = adjCut (.psi0 π) pre P (r.big .zero) c) ∧
      (SeqD.app π (.psi0 π) pre R r P c).nat 0 = .Psi .zero π (combine (.psi0 π) pre k' P (r.big .zero)) := by
  cases hcut : startCut π σ (.psi0 π) pre R r c P with
  | true => exact ⟨_, Or.inr rfl, by rw [app_nat_cut hd hlt hcut]; rfl⟩
  | false =>
    refine ⟨c, Or.inl rfl, ?_⟩
    have hck : canonK σ (.psi0 π) pre R = false := by cases σ <;> simp_all [canonK]
    have hsd : seedN π σ (.psi0 π) pre R r c P = P := by
      unfold seedN
      rw [hcut]
      rfl
    have hg0 : gam π σ (.psi0 π) pre R r c P 0 = .zero := by
      by_cases ho : outsideMode π σ (.psi0 π) pre R = true
      · have h := hcut
        unfold startCut at h
        rw [hck, ho] at h
        simpa using h
      · simp only [gam, hck, ho]
        cases σ <;> simp_all [seedOut]
    rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
    show Tm.Psi .zero π (argOf π σ (.psi0 π) pre R r c P .zero) = _
    unfold argOf
    by_cases ho : outsideMode π σ (.psi0 π) pre R = true
    · simp [hck, ho]
    · simp [hck, ho, seedOut]

/-- 種を共終数が `K_n` 以外の大きい加数に挿入した列では前線が保たれる -/
theorem keptFr_psi0_seed_big {m : Nat} {π X p R' c σ : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hsumR : summands X = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p)
    (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big σ) (hKn : ∀ n, σ ≠ .K n) (hB : BigKeepAt R') (hcF : WNF c) (hcR : Lt c R')
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre' R' (info R').seq p c) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hRm : R' ∈ summands X := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big σ := hdR
  have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
  have hl : ltB σ π = false := by
    cases h : ltB σ π with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by subst e; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  obtain ⟨k', hk, hnat⟩ := nat0_psi0_seedBig (π := π) (P := p) (c := c) (pre := pre') (R := R') hdr hKn hl
  obtain ⟨hkF, hkxL⟩ := adj_lt_prinP hπF hcF hbF hR'F hR'p hcR hbL hk
  have hkxF := wnf_oadd hkF hbF
  have hyF := wnf_nsum hkxF hpF
  have hyR : Lt (nsum (oadd k' ((info R').seq.big .zero)) p) R' := nsum_lt_prin hkxF hpF hR'p hkxL hpR
  have hR0e : (info (.Psi .zero π X)).seq.nat 0 =
      .Psi .zero π (oadd (ofSummands pre') (nsum (oadd k' ((info R').seq.big .zero)) p)) := by
    rw [he, hnat]; rfl
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') →
      summands (nsum (oadd k' ((info R').seq.big .zero)) p) = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hyF hyR s hd r hs' e
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi0_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact Or.inl hf
  right
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsumR] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hyF hkeep hpre'
  rcases List.mem_cons.mp hs' with hs' | hs'
  · subst hs'
    exact fr_oadd_of_right hpreF hyF (fr_nsum_of_left hkxF hpF (fr_oadd_of_right hkF hbF
      (hB m σ hm hR'F hdR hKσ f hfs)))
  · exact fr_oadd_of_right hpreF hyF (fr_nsum_of_right hkxF hpF (hrestf s hs' f hfs))

/-- 種つき近似で加数の共終数が `K_n` 以外の大きいもの：前線が保たれるか、ずらし -/
theorem keptFr_seeded_big {m : Nat} {π X p R' σ : Tm} {pre' : List Tm} {r' s : SeqD} (hm : 1 ≤ m)
    (hBA : ∀ L, BigKeepAt L) (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hp : maxL (frB π X) = some p) (hsp : splitGtD p (info X).sums = some (pre', R', r'))
    (hmk : mkApp π (.psi0 π) pre' R' r' p .zero = some s) (he : (info (.Psi .zero π X)).seq = s)
    (hdR : dom R' = .big σ) (hKn : ∀ n, σ ≠ .K n) :
    KeptFr m (.Psi .zero π X) ∨ ∃ t, s = .shift t := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt π (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := WNF.of_mem_subs hXF (fr_spec hpX).1
  have hpπ : Lt p π := (fr_spec hpX).2
  obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hXF ⟨[], by simp⟩ hsp
  subst hr
  have hRm : R' ∈ summands X := by rw [hsum]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
  have hrest : ∀ rest', summands X = pre' ++ R' :: rest' → ∀ m s, s ∈ rest' → ∀ f, f ∈ fr (.K m) s →
      f ∈ fr (.K m) p := by
    apply Classical.byContradiction
    intro hbad
    exact seedRestBad_false hRF hX0 hs ⟨p, pre', R', _, hp, hsp, by rw [he]; exact hmk, hbad⟩
  have hpXK : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) X := by
    intro f hf
    by_cases hpK : Lt p (.K m)
    · have hfp : f = p := by
        have := hf
        rcases fr_shape hpX with ⟨j, a, rfl⟩ | ⟨a, b, c', rfl⟩
        · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
        · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
      subst hfp
      exact fr_of_fr hπF hKF (le_of_not_ltY hπF hKF hπK) hXF hpX hpK
    · exact fr_trans_K hm hπF (le_of_not_ltY hπF hKF hπK) hXF hpX hf
  have hp0 : p ≠ .zero := by
    intro e; rw [e] at hpX; rcases fr_shape hpX with ⟨j, a, h⟩ | ⟨a, b, c', h⟩ <;> cases h
  have hR'1 : R' ≠ .one := fun e => by
    rw [e] at hpR
    exact hp0 (lt_oneY hpF hpR)
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hR'F hR'p hR'1
  have hps : ¬ isSucc p = true := by
    rcases fr_shape hpX with ⟨j, a, e⟩ | ⟨a, b, c', e⟩ <;> rw [e] <;> simp [isSucc, summands]
  have S : SeedHyp π X p R' := ⟨hpF, hpR, hpπ, hps⟩
  obtain ⟨hx0F, hx0R⟩ := first_good (seqI_all R' hR'F) hd0 hd1
  have hk := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre') (r := (info R').seq) hπF
    (fun e => by rw [e] at hdR; cases hdR) hR'F
    fun σ hd => ⟨(seqI_dom_big hR'F hd).1.hσF, (seqI_dom_big hR'F hd).1.hσle⟩
  obtain ⟨c, adj, -, -, ⟨hse, -⟩ | ⟨hse, -⟩⟩ :=
    mkApp_psi (genPsi0 π) hRF hsum S hR'1 hx0F hx0R hk hmk
  · exact Or.inl (keptFr_psi0_seed_big hm hRF hd hRK hR0 hsum (hrest rest hsum m) hpF hpR hdR hKn (hBA R')
      adj.hF adj.hR (by rw [he, hse]))
  · exact Or.inr ⟨_, hse⟩

/-- `LimResid` の 4 つ目をずらしだけに狭めたもの -/
def LimResid2 (m : Nat) (π X : Tm) : Prop :=
  (∃ p s0, mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0 ∧
      maxL (frB π X) = some p ∧ s0.first = p) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagSeed π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ p pre' R' r' s t, maxL (frB π X) = some p ∧ splitGtD p (info X).sums = some (pre', R', r') ∧
      mkApp π (.psi0 π) pre' R' r' p .zero = some s ∧ (info (.Psi .zero π X)).seq = s ∧ s = .shift t) ∨
  (∃ p s, maxL (frB π X) = some p ∧ idxOK π p = true ∧ DeadInfo π X p ∧
      mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s ∧
      (info (.Psi .zero π X)).seq = s ∧
      ¬ (dom (lastT (info X).sums) = .omega ∧
        (∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p) ∧
        ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧
          s = .app π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (info (lastT (info X).sums)).seq .zero c))

theorem limResid2_of {m : Nat} {π X : Tm} (hm : 1 ≤ m) (hBA : ∀ L, BigKeepAt L)
    (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (h : LimResid m π X) : KeptFr m (.Psi .zero π X) ∨ LimResid2 m π X := by
  rcases h with h | h | h | ⟨p, pre', R', r', s, hp, hsp, hmk, he, ⟨σ, hdR, hKn⟩ | ⟨t, ht⟩⟩ | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases keptFr_seeded_big hm hBA hRF hd hX0 hs hRK hR0 hp hsp hmk he hdR hKn with hk | ⟨t, ht⟩
    · exact Or.inl hk
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, pre', R', r', s, t, hp, hsp, hmk, he, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, pre', R', r', s, t, hp, hsp, hmk, he, ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- 葉：極限の引数で `LimResid2` の形では前線が保たれる -/
def LimResid2Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid2 m π X → KeptFr m (.Psi .zero π X)

theorem limResidKept_of (hBA : ∀ L, BigKeepAt L) (h : LimResid2Kept) : LimResidKept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  rcases limResid2_of hm hBA hRF hd hX hs hRK hR0 hr with hk | hr
  · exact hk
  · exact h m π X hm hRF hd hX hs hRK hR0 hr

theorem ladderLB_of_leaves175 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResidKept) (hLR : LimResid2Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves174 hI hD hS hSA hSD hSI hFL hLS (limResidKept_of (bigKeep_of_23 hB) hLR) hB hBK hFM

end RTKA.Fund
