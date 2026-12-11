import Compact.FS.Start

/-! 有効性の調整の補題と、0 番目の調整 `adj0`・`adjCut` の仕様。

`Ψ^ξ_π` への近似 `A = pre ⊕ ((c + x) # P)` で、`π` の引数の下限 `q` が `pre ⊕ rt` のとき、調整は `rt` の先頭部分か
`rt + 1`（`adjC`）。塔の始点が 0 でない対角化の 0 番目（`startCut`）は、目標の前線の閉じた点を入れずに計算し直した
調整 `adj0` を使い、`c₀ + R[0]` が列の調整 `c` の `c + R[0]` を越えるときは `c` にする（`adjCut`）。

また、近似の族の 0 番目だけを差し替えた族（`cutF`）の性質を示す。 -/

namespace RTKA.Fund

open Tm W

/-- `q` が `pre` で始まらず `q < pre ++ M` なら `q < pre` -/
theorem cmpList_lt_of_not_prefix : ∀ {pre L M : List Tm}, NFL pre → NFL L →
    cmpList L (pre ++ M) = .lt →
    ¬ (pre.length ≤ L.length ∧ L.take pre.length = pre) → cmpList L pre = .lt
  | [], L, M, _, _, _, hn => absurd ⟨Nat.zero_le _, by simp⟩ hn
  | a :: p, [], M, _, _, _, _ => cmpList_nil_cons _ _
  | a :: p, b :: T, M, hp, hL, h, hn => by
    have ha := hp.1 a List.mem_cons_self
    have hb := hL.1 b List.mem_cons_self
    rw [List.cons_append] at h
    cases e : cmpP b a with
    | lt => rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e]
    | gt =>
      rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at h
      cases h
    | eq =>
      have hab := eq_of_cmpP_eqY hb.1 ha.1 hb.2 ha.2 e
      subst hab
      rw [cmpList_cons_cons_eq _ _ e] at h ⊢
      refine cmpList_lt_of_not_prefix (nfl_tail hp) (nfl_tail hL) h fun h' => hn ?_
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      simp only [List.length_cons, List.take_succ_cons, h'.2]

/-- 下限が `pre` で始まらなければ `pre` 未満 -/
theorem lt_pre_of_tail_none {π X q : Tm} {pre rest : List Tm} {R : Tm} (hπ : WNF π)
    (hq : argR? π = some q) (hnone : tailRaw (argR? π) pre = none) (hX : WNF X)
    (hsum : summands X = pre ++ R :: rest) (hlt : Lt q X) : Lt q (ofSummands pre) := by
  have hqF := wnf_of_argR hπ hq
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hX
  have hp := nfl_append_left hN
  have hn : ¬ (pre.length ≤ (summands q).length ∧ (summands q).take pre.length = pre) := by
    intro h
    rw [hq] at hnone
    simp only [tailRaw] at hnone
    rw [ite_eq_left h] at hnone
    cases hnone
  have h1 : cmpList (summands q) (pre ++ R :: rest) = .lt := by
    have := hlt
    unfold Lt at this
    rwa [cmp_eq, hsum] at this
  unfold Lt
  rw [cmp_eq, summands_ofSummands _ (nfl_principal hp)]
  exact cmpList_lt_of_not_prefix hp (nfl_summands hqF) h1 hn

/-- 下限が `pre` で始まるとき -/
theorem tailRaw_some {π rt : Tm} {pre : List Tm} (hπ : WNF π)
    (h : tailRaw (argR? π) pre = some rt) :
    ∃ q, argR? π = some q ∧ summands q = pre ++ summands rt ∧ WNF rt := by
  cases hq : argR? π with
  | none =>
    rw [hq] at h
    cases h
  | some q =>
    rw [hq] at h
    simp only [tailRaw] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      have hN := nfl_summands (wnf_of_argR hπ hq)
      have e : summands q = pre ++ (summands q).drop pre.length := by
        have := List.take_append_drop pre.length (summands q)
        rw [hc.2] at this
        exact this.symm
      have hdrop : NFL ((summands q).drop pre.length) := by
        have h2 : NFL (pre ++ (summands q).drop pre.length) := by
          rw [← e]
          exact hN
        exact nfl_append_right h2
      refine ⟨q, rfl, ?_, ?_⟩
      · rw [← h, summands_ofSummands _ (nfl_principal hdrop)]
        exact e
      · rw [← h]
        exact wnf_ofSummands hdrop
    · cases h

/-- `adjC` の値 -/
theorem adjC_spec (τ : Tm) (approx : Tm → Tm) (rt : Tm) :
    (∃ k, adjC τ approx rt = ofSummands ((summands rt).take k) ∧
        validR τ (approx (adjC τ approx rt)) = true) ∨ adjC τ approx rt = sc rt := by
  unfold adjC
  cases e : ((List.range ((summands rt).length + 1)).map
      (fun k => ofSummands ((summands rt).take k))).find? (fun c => validR τ (approx c)) with
  | none => exact Or.inr rfl
  | some c =>
    left
    have h1 := List.find?_some e
    obtain ⟨k, -, hk⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    exact ⟨k, hk.symm, h1⟩

theorem ofSummands_take_le {L : List Tm} (hL : NFL L) (k : Nat) :
    NFL (L.take k) ∧ Le (ofSummands (L.take k)) (ofSummands L) := by
  have e : L.take k ++ L.drop k = L := List.take_append_drop k L
  have hT : NFL (L.take k) := by
    have h2 : NFL (L.take k ++ L.drop k) := by
      rw [e]
      exact hL
    exact nfl_append_left h2
  refine ⟨hT, ?_⟩
  have hLF := wnf_ofSummands hL
  apply le_of_ne_gtY (wnf_ofSummands hT) hLF
  rw [cmp_eq, summands_ofSummands _ (nfl_principal hT), summands_ofSummands _ (nfl_principal hL)]
  generalize L.drop k = D at e
  generalize L.take k = T at e
  subst e
  have h3 := cmpList_append_same T [] D
  rw [List.append_nil] at h3
  rw [h3]
  cases D with
  | nil => rw [cmpList_nil_nil]; decide
  | cons _ _ => rw [cmpList_nil_cons]; decide

theorem validR_lt {σ δ q : Tm} (h : validR σ δ = true) (hq : argR? σ = some q) : Lt q δ := by
  unfold validR at h
  rw [hq] at h
  exact ltB_iff.mp h

/-- 下限 `q = pre ⊕ rt` は、`rt < y < R` の近似 `pre ⊕ y` 未満 -/
theorem lt_oadd_of_tail {q rt y R : Tm} {pre rest : List Tm} (hN : NFL (pre ++ R :: rest))
    (hs : summands q = pre ++ summands rt) (hy : WNF y) (hyR : Lt y R) (hlt : Lt rt y) :
    Lt q (oadd (ofSummands pre) y) := by
  unfold Lt
  rw [cmp_eq, hs, summands_oadd_pre (nfl_append_left hN) hy (head_le_pre hN hy hyR),
    cmpList_append_same]
  have := hlt
  unfold Lt at this
  rwa [cmp_eq] at this


/-- `C(g, d)` は `d` について単調 -/
theorem inC_mono_d {g d d' : Tm} (hd : WNF d) (hd' : WNF d') (hle : Le d d') :
    ∀ {x : Tm}, WNF x → inC x g d = true → inC x g d' = true
  | .zero, _, _ => inC_zero _ _
  | .one, _, _ => inC_one _ _
  | .K _, _, _ => inC_K _ _ _
  | .plus a b, hx, h => by
    obtain ⟨ha, hb, -, -⟩ := hx.plus
    rw [inC_plus, Bool.and_eq_true] at h ⊢
    exact ⟨inC_mono_d hd hd' hle ha h.1, inC_mono_d hd hd' hle hb h.2⟩
  | .Om a, hx, h => by
    rw [inC_om] at h ⊢
    exact inC_mono_d hd hd' hle hx.om.1 h
  | .Xi n a, hx, h => by
    rcases inC_xi_iff.mp h with h1 | ⟨h1, h2⟩
    · exact inC_xi_iff.mpr (Or.inl (lt_of_lt_of_leY hx hd hd' h1 hle))
    · exact inC_xi_iff.mpr (Or.inr ⟨inC_mono_d hd hd' hle hx.xi.2.1 h1, h2⟩)
  | .Psi s k a, hx, h => by
    rcases inC_psi_iff.mp h with h1 | ⟨h1, h2, h3, h4⟩
    · exact inC_psi_iff.mpr (Or.inl (lt_of_lt_of_leY hx hd hd' h1 hle))
    · have hP := hx.psi
      exact inC_psi_iff.mpr (Or.inr ⟨inC_mono_d hd hd' hle hP.piF h1,
        inC_mono_d hd hd' hle hP.xiF h2, inC_mono_d hd hd' hle hP.aF h3, h4⟩)

/-- 引数の下限のある項が `d` 未満でなく `C(g, d)` に入るなら、引数は `C(g, d)` に入り `g` 未満 -/
theorem arg_of_inC {σ q g d : Tm} (hq : argR? σ = some q) (h : inC σ g d = true) (hnd : ¬ Lt σ d) :
    inC q g d = true ∧ Lt q g := by
  cases σ with
  | Xi n p =>
    simp only [argR?, Option.some.injEq] at hq
    subst hq
    rcases inC_xi_iff.mp h with h' | h'
    · exact absurd h' hnd
    · exact h'
  | Psi ζ κ b =>
    simp only [argR?, Option.some.injEq] at hq
    subst hq
    rcases inC_psi_iff.mp h with h' | ⟨-, -, h1, h2⟩
    · exact absurd h' hnd
    · exact ⟨h1, h2⟩
  | _ => simp [argR?] at hq

/-- 下限 `q = pre ⊕ rt` が近似 `pre ⊕ y`（`y < R`）未満なら `rt < y` -/
theorem tail_lt_of_lt_oadd {q rt y R : Tm} {pre rest : List Tm} (hN : NFL (pre ++ R :: rest))
    (hs : summands q = pre ++ summands rt) (hy : WNF y) (hyR : Lt y R)
    (hlt : Lt q (oadd (ofSummands pre) y)) : Lt rt y := by
  unfold Lt at hlt ⊢
  rw [cmp_eq, hs, summands_oadd_pre (nfl_append_left hN) hy (head_le_pre hN hy hyR),
    cmpList_append_same] at hlt
  rwa [cmp_eq]

/-- 0 番目の調整 `adj0` の仕様：`R` 未満で目標の成分、かつ 0 番目の近似を有効にする（`rt < R` のとき） -/
theorem adj0_spec {ξ π X P x : Tm} {g : Gen} {pre rest : List Tm} {R : Tm}
    (hg : GenPsi g ξ π) (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ R :: rest)
    (S : SeedHyp π X P R) (hR1 : R ≠ .one) (hx : WNF x) (hxR : Lt x R)
    (hrt : ∀ rt, tailRaw (argR? π) pre = some rt → Lt rt R) :
    AdjHyp π R (adj0 g pre P x) ∧
      ∀ q, argR? π = some q → Lt q (approx pre P (oadd (adj0 g pre P x) x)) := by
  have hπF := ht.psi.piF
  have hX := ht.psi.aF
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hX
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hR0 : R ≠ .zero := fun e => by
    have h1 := hRN.2
    rw [e] at h1
    cases h1
  have hA : ∀ c, WNF c → WNF (approx pre P (oadd c x)) := fun c hc =>
    wnf_oadd hpreF (wnf_nsum (wnf_oadd hc hx) S.hPF)
  unfold adj0
  rw [hg.tgt]
  dsimp only
  cases htl : tailRaw (argR? π) pre with
  | none =>
    refine ⟨AdjHyp.zero hR0, fun q hq => ?_⟩
    have h1 := lt_pre_of_tail_none hπF hq htl hX hsum (arg_lt_of_psi ht hq)
    exact lt_of_lt_of_leY (wnf_of_argR hπF hq) hpreF (hA _ WNF.zero) h1
      (le_oadd_left hpreF (wnf_nsum (wnf_oadd WNF.zero hx) S.hPF))
  | some rt =>
    dsimp only
    obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hπF htl
    have hrtR := hrt rt htl
    by_cases hv0 : validR π (combine g pre .zero P x) = true
    · rw [ite_eq_left hv0]
      refine ⟨AdjHyp.zero hR0, fun q' hq' => ?_⟩
      have := validR_lt hv0 hq'
      rwa [hg.comb] at this
    rw [ite_eq_right hv0]
    have hqC : ∀ g' d, WNF d → Le d π → inC π g' d = true → ∀ u, u ∈ summands rt → inC u g' d = true :=
      fun g' d hd hle' hC u hu =>
        inC_of_mem_summands (wnf_of_argR hπF hq) (arg_of_inC hq hC (not_lt_of_leY hd hπF hle')).1
          (by rw [hsq]; exact List.mem_append_right _ hu)
    have hrtN := nfl_summands hrtF
    rcases adjC_spec π (fun c => combine g pre c P x) rt with ⟨j, hj, hv⟩ | hj
    · obtain ⟨hT, hle'⟩ := ofSummands_take_le hrtN j
      rw [ofSummands_summands rt hrtF] at hle'
      generalize adjC π (fun c => combine g pre c P x) rt = c at hj hv
      have hcF : WNF c := by
        rw [hj]
        exact wnf_ofSummands hT
      refine ⟨⟨hcF, ?_, fun g' d hd hdπ hC => ?_⟩, fun q' hq' => ?_⟩
      · rw [hj]
        exact lt_of_le_of_ltY (wnf_ofSummands hT) hrtF hRN.1 hle' hrtR
      · rw [hj, inC_ofSummands]
        intro u hu
        exact hqC g' d hd hdπ hC u (List.mem_of_mem_take hu)
      · have := validR_lt hv hq'
        rwa [hg.comb] at this
    · generalize adjC π (fun c => combine g pre c P x) rt = c at hj
      subst hj
      have hsF : WNF (sc rt) := succT_WNF hrtF
      have hRns : ¬ isSucc R = true := by
        rw [isSucc_principal hRN.2]
        simpa using hR1
      have hsR : Lt (sc rt) R := succT_lt_of_not_succ hrtF hRN.1 hRns hrtR
      refine ⟨⟨hsF, hsR, fun g' d hd hdπ hC => ?_⟩, fun q' hq' => ?_⟩
      · exact inC_succT ((inC_iff_summands hrtF).mpr (hqC g' d hd hdπ hC))
      · rw [hq] at hq'
        simp only [Option.some.injEq] at hq'
        subst hq'
        have hxF := wnf_oadd hsF hx
        have hyF := wnf_nsum hxF S.hPF
        have hxR' : Lt (oadd (sc rt) x) R := oadd_lt_prin hsF hx hRN.2 hsR hxR
        have hyR := nsum_lt_prin hxF S.hPF hRN.2 hxR' S.hPR
        have h1 : Lt rt (sc rt) := lt_succT rt
        have h2 : Le (sc rt) (nsum (oadd (sc rt) x) P) :=
          le_transY hsF hxF hyF (le_oadd_left hsF hx) (le_nsum_left hxF S.hPF)
        exact lt_oadd_of_tail hN hsq hyF hyR (lt_of_lt_of_leY hrtF hsF hyF h1 h2)

/-- 0 番目の調整 `adjCut` の仕様：`R` 未満で目標の成分、0 番目の近似を有効にし、`c₀ + x ≤ c + x` -/
theorem adjCut_spec {ξ π X P x c : Tm} {g : Gen} {pre rest : List Tm} {R : Tm}
    (hg : GenPsi g ξ π) (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ R :: rest)
    (S : SeedHyp π X P R) (hR1 : R ≠ .one) (hx : WNF x) (hxR : Lt x R) (adj : AdjHyp π R c)
    (hV : ∀ q, argR? π = some q → Lt q (approx pre P (oadd c x))) :
    AdjHyp π R (adjCut g pre P x c) ∧
      (∀ q, argR? π = some q → Lt q (approx pre P (oadd (adjCut g pre P x c) x))) ∧
      Le (oadd (adjCut g pre P x c) x) (oadd c x) := by
  have hπF := ht.psi.piF
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands ht.psi.aF
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hrt : ∀ rt, tailRaw (argR? π) pre = some rt → Lt rt R := fun rt htl => by
    obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hπF htl
    have hcx := wnf_oadd adj.hF hx
    have hyF := wnf_nsum hcx S.hPF
    have hyR : Lt (nsum (oadd c x) P) R :=
      nsum_lt_prin hcx S.hPF hRN.2 (oadd_lt_prin adj.hF hx hRN.2 adj.hR hxR) S.hPR
    exact lt_transY hrtF hyF hRN.1 (tail_lt_of_lt_oadd hN hsq hyF hyR (hV q hq)) hyR
  obtain ⟨A0, V0⟩ := adj0_spec hg ht hsum S hR1 hx hxR hrt
  unfold adjCut
  by_cases hle : leB (oadd (adj0 g pre P x) x) (oadd c x) = true
  · rw [ite_eq_left hle]
    exact ⟨A0, V0, le_of_ne_gtY (wnf_oadd A0.hF hx) (wnf_oadd adj.hF hx) (leB_iff.mp hle)⟩
  · rw [ite_eq_right hle]
    exact ⟨adj, hV, Or.inl rfl⟩

/-- `adj0` は標準形 -/
theorem wnf_adj0 {ξ π P x : Tm} {g : Gen} {pre : List Tm} (hg : GenPsi g ξ π) (hπF : WNF π) :
    WNF (adj0 g pre P x) := by
  unfold adj0
  rw [hg.tgt]
  dsimp only
  cases htl : tailRaw (argR? π) pre with
  | none => exact WNF.zero
  | some rt =>
    dsimp only
    obtain ⟨q, -, -, hrtF⟩ := tailRaw_some hπF htl
    by_cases hv0 : validR π (combine g pre .zero P x) = true
    · rw [ite_eq_left hv0]
      exact WNF.zero
    · rw [ite_eq_right hv0]
      rcases adjC_spec π (fun c => combine g pre c P x) rt with ⟨j, hj, -⟩ | hj
      · rw [hj]
        exact wnf_ofSummands (ofSummands_take_le (nfl_summands hrtF) j).1
      · rw [hj]
        exact succT_WNF hrtF

/-- `adjCut` は標準形 -/
theorem wnf_adjCut {ξ π P x c : Tm} {g : Gen} {pre : List Tm} (hg : GenPsi g ξ π) (hπF : WNF π)
    (hc : WNF c) : WNF (adjCut g pre P x c) := by
  unfold adjCut
  by_cases hle : leB (oadd (adj0 g pre P x) x) (oadd c x) = true
  · rw [ite_eq_left hle]
    exact wnf_adj0 hg hπF
  · rw [ite_eq_right hle]
    exact hc

/-- 0 番目の調整（`c` か `adjCut`）も有効な調整で、`x = r[0]` なら 0 番目の近似を有効にする -/
theorem adj_first {ξ π X P c c' x x0 : Tm} {g : Gen} {pre rest : List Tm} {R : Tm}
    (hg : GenPsi g ξ π) (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ R :: rest)
    (S : SeedHyp π X P R) (hR1 : R ≠ .one) (hx0 : WNF x0) (hx0R : Lt x0 R) (adj : AdjHyp π R c)
    (hV : ∀ q, argR? π = some q → Lt q (approx pre P (oadd c x0)))
    (hc' : c' = c ∨ (c' = adjCut g pre P x0 c ∧ x = x0)) :
    AdjHyp π R c' ∧ (c' = c ∨ ((∀ q, argR? π = some q → Lt q (approx pre P (oadd c' x))) ∧
      Le (oadd c' x) (oadd c x))) := by
  rcases hc' with rfl | ⟨rfl, rfl⟩
  · exact ⟨adj, Or.inl rfl⟩
  · obtain ⟨A, V, L⟩ := adjCut_spec hg ht hsum S hR1 hx0 hx0R adj hV
    exact ⟨A, Or.inr ⟨V, L⟩⟩

/-! ### 0 番目だけ差し替えた近似の族 -/

/-- 0 番目だけ `y0` に差し替えた族 -/
def cutF (y0 : Tm) (x : Nat → Tm) : Nat → Tm
  | 0 => y0
  | k + 1 => x (k + 1)

/-- 近似の族の 0 番目を差し替える：0 番目の近似の仮定・1 番目との単調性・上界があればよい -/
theorem AFam.cut {ξ π X P : Tm} {pre rest : List Tm} {R : Tm} {x : Nat → Tm} {y0 : Tm}
    (F : AFam ξ π X P pre rest R x) (A0 : Approx1 ξ π X P pre rest R y0) (mono0 : Lt y0 (x 1))
    (ub0 : ∀ g d, WNF g → WNF d → Le d π → inC R g d = true → inC (ofSummands pre) g d = true →
      Le (oadd (ofSummands pre) R) g → inC π g d = true → inC P g d = true → inC y0 g d = true)
    (ub20 : ∀ g d, WNF g → WNF d → Le d π → inC (x 1) g d = true → inC π g d = true →
      inC (ofSummands pre) g d = true → inC P g d = true → Lt (approx pre P y0) g →
      inC y0 g d = true) :
    AFam ξ π X P pre rest R (cutF y0 x) where
  A n := by
    cases n with
    | zero => exact A0
    | succ k => exact F.A (k + 1)
  mono n := by
    cases n with
    | zero => exact mono0
    | succ k => exact F.mono (k + 1)
  ub g d n := by
    cases n with
    | zero => exact ub0 g d
    | succ k => exact F.ub g d (k + 1)
  ub2 g d n := by
    cases n with
    | zero => exact ub20 g d
    | succ k => exact F.ub2 g d (k + 1)

/-! ### 自然な和と最後の加数 -/

/-- 並びの元は先頭以下（`Adj0` 版） -/
theorem le_head_mem0 {h u : Tm} {l : List Tm} (hN : NFL (h :: l)) (hu : u ∈ h :: l) : Le u h := by
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Or.inl rfl
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hu
    have hN' : NFL ((h :: s) ++ u :: t) := by simpa using hN
    exact le_of_ne_gtY (hN'.1 u (by simp)).1 (hN'.1 h (by simp)).1 (le_of_nfl_append hN' h List.mem_cons_self)

/-- 主要項 `z` 未満の項の加数は全て `z` 未満 -/
theorem summands_lt_prin {P z : Tm} (hP : WNF P) (hz : WNF z) (hzp : isPrincipal z = true) (h : Lt P z) :
    ∀ u, u ∈ summands P → Lt u z := by
  have hN := nfl_summands hP
  intro u hu
  cases hs : summands P with
  | nil => rw [hs] at hu; cases hu
  | cons a l =>
    rw [hs] at hN hu
    have haN := hN.1 a List.mem_cons_self
    have hal : Lt a z := by
      unfold Lt at h ⊢
      rw [cmp_eq, hs, summands_principal hzp] at h
      rw [cmp_principal haN.2 hzp]
      by_cases hc : cmpP a z = .eq
      · rw [cmpList_cons_cons_eq _ _ hc] at h
        cases l with
        | nil => rw [cmpList_nil_nil] at h; cases h
        | cons _ _ => rw [cmpList_cons_nil] at h; cases h
      · rwa [cmpList_cons_cons_ne _ _ hc] at h
    exact lt_of_le_of_ltY (hN.1 u hu).1 haN.1 hz (le_head_mem0 hN hu) hal

/-- 最後の元 `z` より小さい元だけの並びを混ぜても、`H ++ [z]` 未満のまま -/
theorem cmpList_merge_last : ∀ (H : List Tm) {A Y : List Tm} {z : Tm}, NFL A → NFL Y → NFL (H ++ [z]) →
    (∀ y, y ∈ Y → Lt y z) → cmpList A (H ++ [z]) = .lt → cmpList (merge A Y) (H ++ [z]) = .lt
  | [], A, Y, z, hA, hY, hH, hYz, h => by
    have hzN := hH.1 z (by simp)
    rw [List.nil_append] at h ⊢
    cases hm : merge A Y with
    | nil => exact cmpList_nil_cons _ _
    | cons w rest =>
      have hwN := (nfl_merge hA hY).1 w (by rw [hm]; exact List.mem_cons_self)
      have hw : Lt w z := by
        rcases merge_head hm with e | e
        · cases A with
          | nil => cases e
          | cons a A' =>
            simp only [List.head?_cons, Option.some.injEq] at e
            subst e
            unfold Lt
            rw [cmp_principal hwN.2 hzN.2]
            by_cases hc : cmpP a z = .eq
            · rw [cmpList_cons_cons_eq _ _ hc] at h
              cases A' with
              | nil => rw [cmpList_nil_nil] at h; cases h
              | cons _ _ => rw [cmpList_cons_nil] at h; cases h
            · rwa [cmpList_cons_cons_ne _ _ hc] at h
        · cases Y with
          | nil => cases e
          | cons y Y' =>
            simp only [List.head?_cons, Option.some.injEq] at e
            subst e
            exact hYz _ List.mem_cons_self
      refine cmpList_head_lt _ _ ?_
      have := hw
      unfold Lt at this
      rwa [cmp_principal hwN.2 hzN.2] at this
  | h :: H', A, Y, z, hA, hY, hH, hYz, hlt => by
    have hhN := hH.1 h List.mem_cons_self
    have hzN := hH.1 z (by simp)
    have hzh : Le z h := le_of_ne_gtY hzN.1 hhN.1
      (le_of_nfl_append (L := h :: H') (rest := []) hH h List.mem_cons_self)
    have hYh : ∀ y, y ∈ Y → cmpP y h = .lt := fun y hy => by
      have hyN := hY.1 y hy
      have h1 := lt_of_lt_of_leY hyN.1 hzN.1 hhN.1 (hYz y hy) hzh
      unfold Lt at h1
      rwa [cmp_principal hyN.2 hhN.2] at h1
    rw [List.cons_append] at hlt ⊢
    cases A with
    | nil =>
      rw [merge.eq_1]
      cases Y with
      | nil => exact cmpList_nil_cons _ _
      | cons y Y' => exact cmpList_head_lt _ _ (hYh y List.mem_cons_self)
    | cons a A' =>
      have haN := hA.1 a List.mem_cons_self
      cases hc : cmpP a h with
      | lt =>
        cases Y with
        | nil => rw [merge.eq_2]; exact cmpList_head_lt _ _ hc
        | cons y Y' =>
          rw [merge.eq_3]
          split
          · exact cmpList_head_lt _ _ hc
          · exact cmpList_head_lt _ _ (hYh y List.mem_cons_self)
      | eq =>
        have hah : a = h := eq_of_cmpP_eqY haN.1 hhN.1 haN.2 hhN.2 hc
        rw [cmpList_cons_cons_eq _ _ hc] at hlt
        cases Y with
        | nil =>
          rw [merge.eq_2, cmpList_cons_cons_eq _ _ hc]
          exact hlt
        | cons y Y' =>
          have hyN := hY.1 y List.mem_cons_self
          have hle : leB y a = true := by
            rw [leB_iff]
            have := hYh y List.mem_cons_self
            rw [← hah] at this
            rw [cmp_principal hyN.2 haN.2, this]
            decide
          rw [merge.eq_3, ite_eq_left hle, cmpList_cons_cons_eq _ _ hc]
          exact cmpList_merge_last H' (nfl_tail hA) hY (nfl_tail hH) hYz hlt
      | gt =>
        rw [cmpList_cons_cons_ne _ _ (by rw [hc]; decide), hc] at hlt
        cases hlt

/-- 最後の加数が `z` の項 `D` 未満の `a` に、`z` 未満の加数だけの `y` を自然に足しても `D` 未満 -/
theorem nsum_lt_last {a y D z : Tm} {H : List Tm} (ha : WNF a) (hy : WNF y) (hD : WNF D)
    (hs : summands D = H ++ [z]) (hyz : ∀ u, u ∈ summands y → Lt u z) (h : Lt a D) :
    Lt (nsum a y) D := by
  unfold Lt at h ⊢
  rw [cmp_eq] at h ⊢
  rw [summands_nsum ha hy, hs]
  rw [hs] at h
  have hN := nfl_summands hD
  rw [hs] at hN
  exact cmpList_merge_last H (nfl_summands ha) (nfl_summands hy) hN hyz h

/-- 0 番目に `y0` を付け足す：1 番目以降は与えられた族（形の種 `Q`） -/
theorem AFamQ.cons {ξ π X P Q : Tm} {pre rest : List Tm} {R : Tm} {x : Nat → Tm} {y0 : Tm}
    (F : AFamQ ξ π X P Q pre rest R (fun n => x (n + 1))) (A0 : Approx1 ξ π X Q pre rest R y0)
    (mono0 : Lt y0 (x 1))
    (ub0 : ∀ g d, WNF g → WNF d → Le d π → inC R g d = true → inC (ofSummands pre) g d = true →
      Le (oadd (ofSummands pre) R) g → inC π g d = true → inC P g d = true → inC y0 g d = true)
    (ub20 : ∀ g d, WNF g → WNF d → Le d π → inC (x 1) g d = true → inC π g d = true →
      inC (ofSummands pre) g d = true → inC Q g d = true → Lt (approx pre Q y0) g →
      inC y0 g d = true) :
    AFamQ ξ π X P Q pre rest R (cutF y0 x) where
  A n := by
    cases n with
    | zero => exact A0
    | succ k => exact F.A k
  mono n := by
    cases n with
    | zero => exact mono0
    | succ k => exact F.mono k
  ub g d n := by
    cases n with
    | zero => exact ub0 g d
    | succ k => exact F.ub g d k
  ub2 g d n := by
    cases n with
    | zero => exact ub20 g d
    | succ k => exact F.ub2 g d k

end RTKA.Fund
