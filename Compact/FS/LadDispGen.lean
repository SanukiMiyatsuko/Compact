import Compact.FS.LadDiagIn

/-! 一般の目標の崩壊 `Ψ^0_π(X)` の列の振り分け。

`cs π X` を次に分ける：
* `X = 0`：目標が `Ω_c` なら種の倍数（`ladL_mul`）、それ以外は列なし。
* `X` が後者：`W - 1` が有効なら `mahloSeq`（仮定 `SuccCaseGen`）、有効でなければ族の閉包（仮定 `FloorCaseGen`）。
* `X` が極限：`limitSeq` の出力は素の近似（一つずらしたものを含む）か種の挿入（仮定 `SeedLimCaseGen`）。
  素の近似は `mkApp` の出力 `app π (psi0 π) pre R r 0 c`（または一つずらしたもの）で、最後の加数 `R` が
  - `ω` 型で調整 `c = 0`：`lbi_plain_gen`。調整がある場合は仮定 `AdjCaseGen`。
  - big 型で共終数が `π` 未満：列は big 型で `LadL` は自明。
  - big 型で共終数が `π` 以上（対角化）：`R = π`・調整なし・ずらしなしなら `lbi_diag_self`、それ以外は仮定 `DiagCaseGen`。 -/

namespace RTKA.Fund

open Tm W

/-- 列の記述を `j` 回ずらす -/
def shiftN : Nat → SeqD → SeqD
  | 0, s => s
  | j + 1, s => .shift (shiftN j s)

theorem shiftN_dom : ∀ (j : Nat) (s : SeqD), (shiftN j s).dom = s.dom
  | 0, _ => rfl
  | j + 1, s => shiftN_dom j s

theorem shiftN_nat : ∀ (j : Nat) (s : SeqD) (n : Nat), (shiftN j s).nat n = s.nat (n + j)
  | 0, _, _ => rfl
  | j + 1, s, n => by
    show (shiftN j s).nat (n + 1) = s.nat (n + (j + 1))
    rw [shiftN_nat j s (n + 1)]
    congr 1
    omega

/-- 部分項の下界の仮定 -/
def SubLad (t : Tm) : Prop := ∀ u, u ∈ subs t → u ≠ t → LadL (info u).seq

/-- 調整つきの素の近似の列の場合の仮定（調整 `c` は目標の引数の下限 `pre ⊕ T` の `T` の接頭辞） -/
def AdjCaseGen : Prop :=
  ∀ π X (pre : List Tm) R c j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .omega → c ≠ .zero →
    (∃ r T k, argR? π = some r ∧ summands r = pre ++ T ∧ c = ofSummands (T.take k)) →
    dom (.Psi .zero π X) = .omega →
    (∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c ((info R).seq.nat (n + j))))) →
    SubLad (.Psi .zero π X) →
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1))

/-- 対角化の場合の仮定（目標そのものへの、調整・ずらしなしの対角化を除く） -/
def DiagCaseGen : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = π ∧ c = .zero ∧ i = 0 ∧ j = 0) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

/-- 極限の引数への種の挿入の場合の仮定 -/
def SeedLimCaseGen : Prop :=
  ∀ π X p, WNF (.Psi .zero π X) → X ≠ .zero → ¬ isSucc X = true → maxL (frB π X) = some p →
    (info (.Psi .zero π X)).seq = insertAtL π (info π).fam π p (info X).sums →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

/-- 後者の引数（`X - 1` が有効）の場合の仮定 -/
def SuccCaseGen : Prop :=
  ∀ π X, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

/-- 底（`X - 1` が有効でない）の場合の仮定 -/
def FloorCaseGen : Prop :=
  ∀ π X, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = false →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

/-- 素の近似の列（`mkApp` の出力、`i`・`j` 回ずらしたもの）の場合 -/
theorem ladL_app_plain (hA : AdjCaseGen) (hD : DiagCaseGen) {π X : Tm} (ht : WNF (.Psi .zero π X))
    (hs : ¬ isSucc X = true) {pre : List Tm} {R : Tm} (hsum : summands X = pre ++ [R]) {c : Tm} (hcF : WNF c)
    (i j : Nat)
    (he : (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c))
    (hcT : dom R = .omega → c ≠ .zero →
      ∃ r T k, argR? π = some r ∧ summands r = pre ++ T ∧ c = ofSummands (T.take k))
    (hIH : SubLad (.Psi .zero π X)) : LadL (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands X).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  have hRne : R ≠ .Psi .zero π X := ne_of_size_lt (by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
    simp only [Tm.size]
    omega)
  have hLR := hIH R hRs hRne
  cases hdR : dom R with
  | zero => exact absurd hdR hd0
  | one => exact absurd hdR hd1
  | omega =>
    have hnb : ∀ σ, (shiftN j (info R).seq).dom ≠ .big σ := fun σ e => by
      rw [shiftN_dom, show (info R).seq.dom = dom R from rfl, hdR] at e
      cases e
    refine ladL_of_nat fun hdt n => ?_
    have hdt' : dom (.Psi .zero π X) = .omega := hdt
    have hU := (seqI_dom_nat hRN.1 hdR).1
    have hs' : ∀ n, (info (.Psi .zero π X)).seq.nat n =
        .Psi .zero π (oadd (ofSummands pre) (oadd c ((info R).seq.nat (n + (i + j))))) := by
      intro n
      rw [he, shiftN_nat, app_nat_of_not_big hnb, shiftN_nat]
      show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info R).seq.nat (n + i + j))) .zero)) = _
      rw [nsum_zero _ (wnf_oadd hcF (hU.good _).1)]
      have e : n + i + j = n + (i + j) := by omega
      rw [e]
    by_cases hc : c = .zero
    · subst hc
      have hs'' : ∀ n, (info (.Psi .zero π X)).seq.nat n =
          .Psi .zero π (oadd (ofSummands pre) ((info R).seq.nat (n + (i + j)))) := fun n => by
        rw [hs' n, zero_oadd (hU.good _).1]
      exact lbi_plain_gen ht hsum hdR (hLR.nat hdR) (i + j) hdt' hs'' n
    · exact hA π X pre R c (i + j) ht hs hsum hdR hc (hcT hdR hc) hdt' hs' hIH n
  | big σ =>
    cases hl : ltB σ π with
    | true =>
      refine ladL_of_not_omega ?_
      rw [he, shiftN_dom]
      have hd' : (shiftN j (info R).seq).dom = .big σ := by
        rw [shiftN_dom]
        exact hdR
      rw [app_dom_big_lt hd' hl]
      intro e
      cases e
    | false =>
      by_cases hself : R = π ∧ c = .zero ∧ i = 0 ∧ j = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hself
        exact ladL_of_nat fun hdt n => lbi_diag_self ht hdt hsum he n
      · exact hD π X pre R σ c i j ht hs hsum hdR hl he hself hIH

/-- `limitSeq` の出力は、素の近似、一つずらした素の近似、種の挿入のどれか -/
theorem limitSeq_cases {π X : Tm} {πf : Fam} {s0 s1 : SeqD}
    (hs0 : (mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
      .none = s0)
    (hs1 : (mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (.shift (lastS (info X).sums)) .zero
      .zero).getD .none = s1) :
    limitSeq π πf π X (info X).sums none = s0 ∨ limitSeq π πf π X (info X).sums none = s1 ∨
      ∃ p, maxL (frB π X) = some p ∧ limitSeq π πf π X (info X).sums none = insertAtL π πf π p (info X).sums := by
  unfold limitSeq
  dsimp only
  rw [hs0]
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  rw [hmo]
  cases hm : maxL (frB π X) with
  | none => exact Or.inl rfl
  | some p =>
    dsimp only
    by_cases h1 : ltB p s0.first = true
    · rw [ite_eq_left h1]
      exact Or.inl rfl
    · rw [ite_eq_right h1]
      by_cases h2 : s0.first = p
      · rw [ite_eq_left h2, hs1]
        exact Or.inr (Or.inl rfl)
      · rw [ite_eq_right h2]
        exact Or.inr (Or.inr ⟨p, rfl, rfl⟩)

/-- 素の近似の `mkApp` の出力の形：調整 `c`（標準形）と、高々一回のずらし -/
theorem mkApp_plain_form {π X : Tm} (ht : WNF (.Psi .zero π X)) {pre : List Tm} {R : Tm}
    (hsum : summands X = pre ++ [R]) (hR1 : R ≠ .one) (j : Nat) (hj : j ≤ 1) {s : SeqD}
    (h : mkApp π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero = some s) :
    ∃ c i, WNF c ∧ s = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) := by
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hRI := seqI_all R hRN.1
  have hsum' : summands X = pre ++ R :: [] := hsum
  -- 0 番目の性質
  have hfirst : WNF (shiftN j (info R).seq).first ∧ Lt (shiftN j (info R).seq).first R := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact first_good hRI hd0 hd1
    · cases hdR : dom R with
      | zero => exact absurd hdR hd0
      | one => exact absurd hdR hd1
      | omega =>
        have hU := (seqI_dom_nat hRN.1 hdR).1
        have e : (shiftN 1 (info R).seq).first = (info R).seq.nat 1 := by
          show (SeqD.shift (info R).seq).first = _
          unfold SeqD.first
          rw [show (SeqD.shift (info R).seq).dom = dom R from rfl, hdR]
          rfl
        rw [e]
        exact ⟨(hU.good 1).1, (hU.good 1).2.1⟩
      | big σ =>
        have e : (shiftN 1 (info R).seq).first = (info R).seq.first := by
          show (SeqD.shift (info R).seq).first = _
          unfold SeqD.first
          rw [show (SeqD.shift (info R).seq).dom = dom R from rfl, hdR]
          show (info R).seq.big .zero = (match (info R).seq.dom with
            | .big _ => (info R).seq.big .zero
            | _ => (info R).seq.nat 0)
          rw [show (info R).seq.dom = dom R from rfl, hdR]
        rw [e]
        exact first_good hRI hd0 hd1
  have hk : AdjHyp π R (kAdj π π (.psi0 π) pre R (shiftN j (info R).seq)) := by
    have hk0 := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπF hR0 hRN.1
      fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hk0
    · show AdjHyp π R (kAdj π π (.psi0 π) pre R (.shift (info R).seq))
      rw [kAdj_shift]
      exact hk0
  obtain ⟨c, adj, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ :=
    mkApp_psi (genPsi0 π) ht hsum' (seed_zero ht.psi.tgt.ne_zero hR0) hR1 hfirst.1 hfirst.2 hk h
  · exact ⟨c, 0, adj.hF, rfl⟩
  · exact ⟨c, 1, adj.hF, rfl⟩

/-- `adjC` の値（`sc rt` になるのは、全ての接頭辞が有効でない場合） -/
theorem adjC_spec2 (τ : Tm) (approx : Tm → Tm) (rt : Tm) :
    (∃ k, adjC τ approx rt = ofSummands ((summands rt).take k)) ∨
      (adjC τ approx rt = sc rt ∧ ∀ k, k ≤ (summands rt).length →
        validR τ (approx (ofSummands ((summands rt).take k))) = false) := by
  unfold adjC
  cases e : ((List.range ((summands rt).length + 1)).map
      (fun k => ofSummands ((summands rt).take k))).find? (fun c => validR τ (approx c)) with
  | some c =>
    left
    obtain ⟨k, -, hk⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    exact ⟨k, hk.symm⟩
  | none =>
    right
    refine ⟨rfl, fun k hk => ?_⟩
    have h1 := List.find?_eq_none.mp e (ofSummands ((summands rt).take k))
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
    simpa using h1

/-- ω 型の素の近似の調整は目標の引数の下限 `pre ⊕ T` の `T` の接頭辞（全体の `T` で有効なので `T + 1` にはならない） -/
theorem mkApp_omega_adj {π X : Tm} (ht : WNF (.Psi .zero π X)) {pre : List Tm} {R : Tm}
    (hsum : summands X = pre ++ [R]) (hdR : dom R = .omega) (j : Nat) (hj : j ≤ 1) {s : SeqD}
    (h : mkApp π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero = some s) {c : Tm} {i : Nat}
    (hs : s = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c)) (hc0 : c ≠ .zero) :
    ∃ r T k, argR? π = some r ∧ summands r = pre ++ T ∧ c = ofSummands (T.take k) := by
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hrd : (shiftN j (info R).seq).dom = .omega := by rw [shiftN_dom]; exact hdR
  have hk0 : kAdj π π (.psi0 π) pre R (shiftN j (info R).seq) = .zero := by
    unfold kAdj
    rw [hrd]
  have hcs : ∀ k, canonSecondValid π π (.psi0 π) pre R (shiftN j (info R).seq) .zero k = false := by
    intro k
    unfold canonSecondValid
    rw [hrd]
  have hx0e : (shiftN j (info R).seq).first = (info R).seq.nat j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact first_of_nat hdR
    · show (SeqD.shift (info R).seq).first = (info R).seq.nat 1
      unfold SeqD.first
      rw [show (SeqD.shift (info R).seq).dom = dom R from rfl, hdR]
      rfl
  have hx0F : WNF ((info R).seq.nat j) := (hU.good j).1
  have hx0R : Lt ((info R).seq.nat j) R := (hU.good j).2.1
  have hx00 : (info R).seq.nat j ≠ .zero := hU.pos j
  -- `c` を `app` から取り出す
  have hcx : ∀ c', s = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c' → c = c' := by
    intro c' e
    rw [hs] at e
    cases i with
    | zero =>
      have e' : SeqD.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c =
          .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c' := e
      injection e' with _ _ _ _ _ _ h7
    | succ i =>
      have e' : SeqD.shift (shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c)) =
          .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c' := e
      cases e'
  unfold mkApp at h
  rw [show (Gen.psi0 π).tgt? = some π from rfl] at h
  dsimp only at h
  rw [ite_eq_right (by simp)] at h
  rw [hk0] at h
  cases htl : tailRaw (argR? π) pre with
  | none =>
    rw [htl] at h
    simp only [Option.some.injEq] at h
    exact absurd (hcx _ h.symm) hc0
  | some rt =>
    rw [htl] at h
    dsimp only at h
    obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hπF htl
    by_cases hle : leB R rt = true
    · rw [ite_eq_left hle] at h
      cases h
    rw [ite_eq_right hle] at h
    have hrtR : Lt rt R := by
      apply lt_of_gtY hRN.1 hrtF
      rw [leB_iff] at hle
      simpa using hle
    by_cases hv0 : validR π (combine (.psi0 π) pre .zero .zero (shiftN j (info R).seq).first) = true
    · rw [ite_eq_left hv0] at h
      simp only [Option.some.injEq] at h
      exact absurd (hcx _ h.symm) hc0
    rw [ite_eq_right hv0, hcs] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have hc := hcx _ h.symm
    rw [oadd_zero] at hc
    rcases adjC_spec2 π (fun c => combine (.psi0 π) pre (oadd c .zero) .zero (shiftN j (info R).seq).first) rt
      with ⟨k, hk⟩ | ⟨-, hnv⟩
    · exact ⟨q, summands rt, k, hq, hsq, hc.trans hk⟩
    · exfalso
      have hv := hnv (summands rt).length (Nat.le_refl _)
      rw [List.take_length, ofSummands_summands rt hrtF] at hv
      have e : combine (.psi0 π) pre (oadd rt .zero) .zero (shiftN j (info R).seq).first =
          oadd (ofSummands pre) (oadd rt ((info R).seq.nat j)) := by
        show oadd (ofSummands pre) (nsum (oadd (oadd rt .zero) (shiftN j (info R).seq).first) .zero) = _
        rw [oadd_zero, hx0e, nsum_zero _ (wnf_oadd hrtF hx0F)]
      rw [e] at hv
      unfold validR at hv
      rw [hq] at hv
      dsimp only at hv
      have hlt := lt_oadd_of_tail hN hsq (wnf_oadd hrtF hx0F) (oadd_lt_prin hrtF hx0F hRN.2 hrtR hx0R)
        (lt_oadd_left hrtF hx0F hx00)
      rw [ltB_iff.mpr hlt] at hv
      cases hv

/-- 極限の引数の崩壊の列の振り分け -/
theorem ladL_lim_gen (hA : AdjCaseGen) (hD : DiagCaseGen) (hS : SeedLimCaseGen) {π X : Tm}
    (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hIH : SubLad (.Psi .zero π X)) : LadL (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have hne := summands_ne_nil hX0
  obtain ⟨pre, R, hsum⟩ : ∃ pre R, summands X = pre ++ [R] :=
    ⟨(summands X).dropLast, (summands X).getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hpre : (summands X).dropLast = pre := by rw [hsum]; simp
  have hRe : (summands X).getLast?.getD .zero = R := by rw [hsum]; simp
  have hlast : lastS (info X).sums = (info R).seq := by rw [lastS_coh (coh_sums X), lastT_info, hRe]
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands X).getLast? == some one
    rw [hsum, e]
    simp
  have he : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0]
    exact cs_lim ht hX0 hs
  cases hs0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero with
  | none => exact absurd hs0 (mkApp_plain_ne_none hXF hX0 ht.psi π _)
  | some s0 =>
    cases hs1 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (.shift (lastS (info X).sums))
        .zero .zero with
    | none => exact absurd hs1 (mkApp_plain_ne_none hXF hX0 ht.psi π _)
    | some s1 =>
      rcases limitSeq_cases (πf := (info π).fam) (by rw [hs0]) (by rw [hs1]) with h | h | ⟨p, hp, h⟩
      · rw [preT_info, lastT_info, hpre, hRe, hlast] at hs0
        obtain ⟨c, i, hcF, hc⟩ := mkApp_plain_form ht hsum hR1 0 (by omega) hs0
        have hcT := fun hdR hc0 => mkApp_omega_adj ht hsum hdR 0 (by omega) hs0 hc hc0
        rw [hc] at h
        exact ladL_app_plain hA hD ht hs hsum hcF i 0 (he.trans h) hcT hIH
      · rw [preT_info, lastT_info, hpre, hRe, hlast] at hs1
        obtain ⟨c, i, hcF, hc⟩ := mkApp_plain_form ht hsum hR1 1 (by omega) hs1
        have hcT := fun hdR hc0 => mkApp_omega_adj ht hsum hdR 1 (by omega) hs1 hc hc0
        rw [hc] at h
        exact ladL_app_plain hA hD ht hs hsum hcF i 1 (he.trans h) hcT hIH
      · exact hS π X p ht hX0 hs hp (he.trans h) hIH

/-- 五つの場合の仮定から、一般の目標の崩壊の場合（`PsiCase`） -/
theorem psiCase_of (hA : AdjCaseGen) (hD : DiagCaseGen) (hS : SeedLimCaseGen) (hSu : SuccCaseGen)
    (hF : FloorCaseGen) : PsiCase := by
  intro π X ht hIH
  by_cases hX0 : X = .zero
  · subst hX0
    cases π with
    | Om c =>
      rw [info_seq_psi0, cs_om_zero]
      have hcs : isSucc c = true := (WNF.psiOm ht).2.2.1
      exact ladL_mul (omBase_wnf ht.psi.piF hcs).1 (omBase_wnf ht.psi.piF hcs).2 2
    | _ =>
      refine ladL_of_not_omega ?_
      rw [info_seq_psi0]
      unfold cs cseq
      simp [SeqD.dom]
  · by_cases hs : isSucc X = true
    · cases hv : validR π (pred X) with
      | true => exact hSu π X ht hs hv hIH
      | false => exact hF π X ht hs hv hIH
    · exact ladL_lim_gen hA hD hS ht hX0 hs hIH

end RTKA.Fund
