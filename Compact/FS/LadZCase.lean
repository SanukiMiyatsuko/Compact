import Compact.FS.LadSeedTool

/-! z 側の 0 番目の場合分け（目標 `Ω_c`、極限の引数 `W`）。

`w = Ψ^0_{Ω_c}(W)` の 0 番目は、素の近似（一つずらしたものを含む）の 0 番目 `q = Ψ^0(V)` 以上で前線が全て `q` 以下か、
最大の前線 `p` が `q` より大きく、`w[0]` は `p` の 2 倍（全ての加数が `p` 以下）か `Ψ^0(H ⊕ ((k ⊕ x) # p))`
（`W` の加数は `H ++ R :: L`、`p < R`、`L` は `p` 以下、`x ≥ R[0]`）。`zside_om_lim` の場合分けを細かくしたもの。 -/

namespace RTKA.Fund

open Tm W

/-- 節点は自然数以下にならない -/
theorem node_not_le_nat {p : Tm} (hpF : WNF p) (hp : (∃ m a, p = .Xi m a) ∨ ∃ s q a, p = .Psi s q a) :
    ∀ k, ¬ Le p (ofNatT k)
  | 0, h => by
    rcases h with e | h
    · rcases hp with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases e
    · exact not_lt_zero _ h
  | 1, h => by
    rcases h with e | h
    · rcases hp with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases e
    · have := lt_oneY hpF h
      rcases hp with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases this
  | k + 2, h => by
    have e : ofNatT (k + 2) = .plus .one (ofNatT (k + 1)) := rfl
    have hpp : isPrincipal p = true := by rcases hp with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
    have hF : WNF (Tm.plus .one (ofNatT (k + 1))) := by rw [← e]; exact wnf_ofNatT _
    rw [e] at h
    rcases h with e' | h
    · rcases hp with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases e'
    · exact node_not_le_nat hpF hp 1 ((lt_prin_plus_iffY hpF hpp hF).mp h)

/-- `app` の 0 番目は後者でない -/
theorem app_first_ns (τ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (P c : Tm) :
    ¬ isSucc (SeqD.app τ g pre R r P c).first = true := by
  have h := homog_app_first τ g pre R r P c
  rw [isSucc_principal h]
  unfold SeqD.first
  split
  · cases g <;> simp [Gen.ap, SeqD.big]
  · rename_i hd
    show ¬ (SeqD.nat (.app τ g pre R r P c) 0 == Tm.one) = true
    unfold SeqD.nat
    split
    · rename_i σ hσ
      split
      · rename_i hl
        exfalso
        exact hd σ (by simp [SeqD.dom, hσ, hl])
      · split <;> cases g <;> simp [Gen.ap]
    · cases g <;> simp [Gen.ap]

/-- 一つずらした `app` の 0 番目は後者でない -/
theorem shift_app_first_ns (τ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (P c : Tm) :
    ¬ isSucc (SeqD.shift (.app τ g pre R r P c)).first = true := by
  unfold SeqD.first
  split
  · show ¬ isSucc (g.ap _) = true
    rw [isSucc_principal (gen_ap_principal _ _)]
    cases g <;> simp [Gen.ap]
  · rename_i hd
    show ¬ isSucc (SeqD.nat (.app τ g pre R r P c) 1) = true
    unfold SeqD.nat
    split
    · rename_i σ hσ
      split
      · rename_i hl
        exfalso
        exact hd σ (by simp [SeqD.dom, hσ, hl])
      · split <;>
        · rw [isSucc_principal (gen_ap_principal _ _)]
          cases g <;> simp [Gen.ap]
    · rw [isSucc_principal (gen_ap_principal _ _)]
      cases g <;> simp [Gen.ap]

/-- ω 型の主要項の 0 番目が後者なら、列は `1` の倍数 -/
theorem seq_mul_one_of_first_succ {S : Tm} (hS : WNF S) (hp : isPrincipal S = true) (hd : dom S = .omega)
    (hs : isSucc (fund S .zero) = true) : (info S).seq = .mul .one 2 := by
  have hd0 : dom S ≠ .zero := by rw [hd]; intro e; cases e
  have hd1 : dom S ≠ .one := by rw [hd]; intro e; cases e
  have hF := fund_wnf hS WNF.zero
  rw [fund_zero_first hd0 hd1] at hs hF
  have hdom : (info S).seq.dom = .omega := hd
  cases S with
  | zero => cases hp
  | one => simp [info, SeqD.dom] at hdom
  | plus a b => cases hp
  | K m => simp [info, SeqD.dom] at hdom
  | Om c =>
    by_cases hc : isSucc c = true
    · have e : (info (.Om c)).seq = .reg (.Om c) (base (.Om c)) := by simp [info, hc]
      rw [e] at hdom
      simp [SeqD.dom] at hdom
    · have e : (info (.Om c)).seq = .om (info c).seq := by simp [info, hc]
      rw [e] at hs
      unfold SeqD.first at hs
      split at hs <;> simp [SeqD.big, SeqD.nat, isSucc, summands] at hs
  | Xi m q => simp [info, SeqD.dom] at hdom
  | Psi ζ π X =>
    by_cases hζ : ζ = .zero
    · subst hζ
      rw [info_seq_psi0] at hs hF hdom ⊢
      have hC : (cs π X).isC2 = true := cseq_isC2 π (info π).fam X (info X).sums
      generalize cs π X = s at hs hF hdom hC ⊢
      cases s with
      | none => simp [SeqD.dom] at hdom
      | tower G => simp [SeqD.first, SeqD.dom, SeqD.nat, tower, isSucc, summands] at hs
      | app τ g pre R r P c => exact absurd hs (app_first_ns τ g pre R r P c)
      | mul B k =>
        have hk : k = 2 := by simpa [SeqD.isC2] using hC
        subst hk
        have e : (SeqD.mul B 2).first = .plus B B := rfl
        rw [e] at hs hF
        have hBp := hF.plus.2.2.1
        have hB0 : B ≠ .zero := hF.plus.2.2.2
        rw [isSucc_plus hB0, isSucc_principal hBp] at hs
        have : B = .one := by simpa using hs
        rw [this]
      | shift s =>
        cases s with
        | app τ g pre R r P c => exact absurd hs (shift_app_first_ns τ g pre R r P c)
        | _ => simp [SeqD.isC2] at hC
      | _ => simp [SeqD.isC2] at hC
    · have e : (info (.Psi ζ π X)).seq = .reg (.Psi ζ π X) (base (.Psi ζ π X)) := by simp [info, hζ]
      rw [e] at hdom
      simp [SeqD.dom] at hdom

/-- 節点より大きい ω 型の主要項の 0 番目は後者でない -/
theorem first_ns_of_node_lt {S p : Tm} (hS : WNF S) (hpS : isPrincipal S = true) (hd : dom S = .omega)
    (hpF : WNF p) (hp : (∃ m a, p = .Xi m a) ∨ ∃ s q a, p = .Psi s q a) (hlt : Lt p S) :
    ¬ isSucc (fund S .zero) = true := by
  intro hs
  have e := seq_mul_one_of_first_succ hS hpS hd hs
  have hC := seqC_all S hS
  unfold SeqC at hC
  rw [show (info S).seq.dom = dom S from rfl, hd] at hC
  obtain ⟨n, hn⟩ := hC p hpF hlt
  rw [e] at hn
  exact node_not_le_nat hpF hp (n + 2) (Or.inr hn)

/-- 挿入の 0 番目の形：`p` の 2 倍（全ての加数が `p` 以下）か `Ψ^0(H ⊕ ((k ⊕ x) # p))` -/
def InsZ (c W p z : Tm) : Prop :=
  ((∀ s, s ∈ summands W → Le s p) ∧ z = mulNat p 2) ∨
  ∃ HW RW LW k x, summands W = HW ++ RW :: LW ∧ Lt p RW ∧ (∀ s, s ∈ LW → Le s p) ∧
    z = .Psi .zero (.Om c) (oadd (ofSummands HW) (nsum (oadd k x) p)) ∧
    WNF k ∧ NodeOrZero k ∧ WNF x ∧ Le (fund RW .zero) x ∧ Lt (oadd k x) RW ∧
    (∀ g d, WNF g → WNF d → inC x g d = true → inC (fund RW .zero) g d = true) ∧ ¬ isSucc x = true

/-- 目標 `Ω_c` で種 `p` を挿入した列の 0 番目の形 -/
theorem insZ_insertAtL {c W p : Tm} (hw : WNF (.Psi .zero (.Om c) W)) (hpF : WNF p) (hp0 : p ≠ .zero)
    (hpn : (∃ m a, p = .Xi m a) ∨ ∃ s q a, p = .Psi s q a) :
    InsZ c W p (insertAtL (.Om c) .om (.Om c) p (info W).sums).first := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  unfold insertAtL
  cases hsp : splitGtD p (info W).sums with
  | none =>
    left
    have hfst : (famSeq .om (.Om c) (some p)).first = mulNat p 2 := by unfold famSeq; rfl
    refine ⟨?_, hfst⟩
    intro s hs
    have hN := nfl_summands hWF
    rw [← info_sums_fst W] at hs hN
    cases hxs : (info W).sums with
    | nil => rw [hxs] at hs; cases hs
    | cons q ys =>
      rw [hxs] at hsp hs hN
      have h0 := splitGtD_none_head hsp
      have hqF := (hN.1 q.1 List.mem_cons_self).1
      have hqp : Le q.1 p := le_of_not_ltY hpF hqF fun h => by rw [ltB_iff.mpr h] at h0; cases h0
      exact le_transY (hN.1 s hs).1 hqF hpF (le_head_mem hN hs) hqp
  | some q =>
    obtain ⟨HW, RW, rW⟩ := q
    dsimp only
    rw [idxOK_om hpF hp0, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hWF ⟨[], by simp⟩ hsp
    subst hr
    have hNs : NFL (HW ++ RW :: rest) := hsum ▸ nfl_summands hWF
    have hRN := hNs.1 RW (List.mem_append_right _ List.mem_cons_self)
    have hR1 : RW ≠ .one := fun e => by
      rw [e] at hpR
      exact hp0 (lt_oneY hpF hpR)
    obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
    have hR0 : RW ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
    have hk := kAdj_spec (ceil := .Om c) (g := .psi0 (.Om c)) (pre := HW) (r := (info RW).seq) hπ hR0 hRN.1
      fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
    have hrest : ∀ s, s ∈ rest → Le s p := splitGtD_rest_le hsp hNs (by rw [info_sums_fst W]; exact hsum) hpF
    rw [mkApp_noArg (by rfl) (Or.inr (ltB_iff.mpr hpR))]
    generalize hk0e : kAdj (.Om c) (.Om c) (.psi0 (.Om c)) HW RW (info RW).seq = k0 at hk
    obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 (.Om c) (.Om c) HW RW (info RW).seq p k0
    obtain ⟨hxF, hRx, hxC⟩ := first_x_spec hRN.1 hd0 hd1 hk.hF hpF hxd
    have hk'0 := first_adj_om hRN.1 hk.hF hk'
    have hk'F : WNF k' := by
      rcases hk'0 with rfl | rfl
      · exact hk.hF
      · exact WNF.zero
    have hk'R : Lt k' RW := by
      rcases hk'0 with rfl | rfl
      · exact hk.hR
      · exact zero_lt hR0
    have hk'n : NodeOrZero k' := by
      rcases hk'0 with rfl | rfl
      · rw [← hk0e]; exact kAdj_node _ _ _ _ _ _
      · exact Or.inl rfl
    -- `x < RW` と `x` は後者でない
    have hxR : Lt x RW ∧ ¬ isSucc x = true := by
      rcases hxd with ⟨hnb, rfl⟩ | ⟨σ, hd, rfl | rfl⟩
      · have hdo : dom RW = .omega := by
          cases h : dom RW with
          | zero => exact absurd h hd0
          | one => exact absurd h hd1
          | omega => rfl
          | big σ => exact absurd h (hnb σ)
        refine ⟨((seqI_dom_nat hRN.1 hdo).1.good 0).2.1, ?_⟩
        have h1 := first_ns_of_node_lt hRN.1 hRN.2 hdo hpF hpn hpR
        rwa [fund_zero_first hd0 hd1, first_of_nat hdo] at h1
      · obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
        exact ⟨(hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).2,
          hU.ns hRN.2 .zero WNF.zero (zero_lt hreg.ne_zero) (by simp [isSucc, summands])⟩
      · obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
        obtain ⟨hγ, hγσ⟩ := gam0_spec (τ := .Om c) (π := .Om c) (pre := HW) (R := RW) (r := (info RW).seq)
          hU.hσF hreg.ne_zero hk.hF hpF
        exact ⟨(hU.good.1 _ hγ hγσ).2, hU.ns hRN.2 _ hγ hγσ (gam0_ns hU.hσF hreg.ne_zero hk.hF hpF)⟩
    have hkxR : Lt (oadd k' x) RW := oadd_lt_prin hk'F hxF hRN.2 hk'R hxR.1
    right
    exact ⟨HW, RW, rest, k', x, hsum, hpR, hrest, hx, hk'F, hk'n, hxF, hRx, hkxR, hxC, hxR.2⟩

/-- z 側の 0 番目の場合分け（目標 `Ω_c`、極限の引数）：素の近似（ずらしを含む）の 0 番目 `q = Ψ^0(V)` は
    `W[0] ≤ V`・`W[0] ∈ C(V, q)` を満たし、`q ≤ w[0]` で前線は全て `q` 以下か、最大の前線 `p` が `q` より大きく
    `w[0]` は挿入の形 -/
theorem zcase_om_lim {c W : Tm} (hw : WNF (.Psi .zero (.Om c) W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true) :
    ∃ V, WNF (.Psi .zero (.Om c) V) ∧ Le (fund W .zero) V ∧ inC (fund W .zero) V (.Psi .zero (.Om c) V) = true ∧
      (V = fund W .zero ∨ ¬ isSucc V = true) ∧ Lt V W ∧
      ((Le (.Psi .zero (.Om c) V) (fund (.Psi .zero (.Om c) W) .zero) ∧
          ∀ f, f ∈ fr (.Om c) W → Le f (.Psi .zero (.Om c) V)) ∨
        ∃ p, p ∈ fr (.Om c) W ∧ (∀ f, f ∈ fr (.Om c) W → Le f p) ∧ Lt (.Psi .zero (.Om c) V) p ∧
          Lt p (fund (.Psi .zero (.Om c) W) .zero) ∧ InsZ c W p (fund (.Psi .zero (.Om c) W) .zero)) := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info W).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info W).sums := ⟨_, rfl⟩
  have hr : lastS (info W).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums W)
  have hsum : summands W = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hW0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreN := nfl_append_left hNs
  have hpreF := wnf_ofSummands hpreN
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands W).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have hk0 := kAdj_spec (ceil := .Om c) (g := .psi0 (.Om c)) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  generalize hk0e : kAdj (.Om c) (.Om c) (.psi0 (.Om c)) pre R (info R).seq = k0 at hk0
  -- 素の近似の 0 番目（調整 `k'` は `k0` か、0 番目を切るとき `0`）
  obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 (.Om c) (.Om c) pre R (info R).seq .zero k0
  obtain ⟨hxF, hRx, hxC⟩ := first_x_spec hRN.1 hd0 hd1 hk0.hF WNF.zero hxd
  have hk0n : NodeOrZero k0 := hk0e ▸ kAdj_node _ _ _ _ _ _
  have hk'0 : k' = k0 ∨ k' = .zero := by
    rcases hk' with h | ⟨rfl, -, σ, hd⟩
    · exact Or.inl h
    · obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
      exact Or.inr (adjCut_om (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 hk0.hF)
  have hk'F : WNF k' := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hF
    · exact WNF.zero
  have hk'R : Lt k' R := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hR
    · exact zero_lt hR0
  have hk'n : NodeOrZero k' := by
    rcases hk'0 with rfl | rfl
    · exact hk0n
    · exact Or.inl rfl
  have hplain : (mkApp (.Om c) (.psi0 (.Om c)) (preT (info W).sums) (lastT (info W).sums)
      (lastS (info W).sums) .zero .zero).getD .none = .app (.Om c) (.psi0 (.Om c)) pre R (info R).seq .zero k0 := by
    rw [hr, ← hpre_def, ← hR_def, mkApp_om_plain, hk0e]
    rfl
  have hqF : WNF (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) := by
    obtain ⟨hfw, -⟩ := plain_first_wnf hw hW0 hs (mkApp_om_plain _ _ _ _ _)
    have e : (SeqD.app (.Om c) (.psi0 (.Om c)) (preT (info W).sums) (lastT (info W).sums)
        (lastS (info W).sums) .zero (kAdj (.Om c) (.Om c) (.psi0 (.Om c)) (preT (info W).sums)
          (lastT (info W).sums) (lastS (info W).sums))) = .app (.Om c) (.psi0 (.Om c)) pre R (info R).seq .zero k0 := by
      rw [hr, ← hpre_def, ← hR_def, hk0e]
    rw [e, hx] at hfw
    exact hfw
  have hkx : WNF (oadd k' x) := wnf_oadd hk'F hxF
  have hVe : combine (.psi0 (.Om c)) pre k' .zero x = oadd (ofSummands pre) (oadd k' x) := by
    show oadd (ofSummands pre) (nsum (oadd k' x) .zero) = _
    rw [nsum_zero _ hkx]
  -- `x < R`
  have hxR : Lt x R := first_x_lt hRN.1 hd0 hd1 hk0.hF WNF.zero hxd
  have hkxR : Lt (oadd k' x) R := oadd_lt_prin hk'F hxF hRN.2 hk'R hxR
  have hW0e := fund_of_summands_last pre hWF hsum
  have hfRF := fund_wnf hRN.1 WNF.zero
  -- `W[0] ≤ V` と `W[0] ∈ C(V, q)`
  have hle : Le (fund W .zero) (combine (.psi0 (.Om c)) pre k' .zero x) := by
    rw [hW0e, hVe]
    exact oadd_le_oadd hpreF hfRF hkx (le_transY hfRF hxF hkx hRx (le_oadd_right hk'F hxF))
  have hC : inC (fund W .zero) (combine (.psi0 (.Om c)) pre k' .zero x)
      (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) = true := by
    have hV := inC_arg_psi hqF
    have hV' : inC (oadd (ofSummands pre) (oadd k' x)) (combine (.psi0 (.Om c)) pre k' .zero x)
        (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) = true := by
      rw [← hVe]; exact hV
    obtain ⟨h1, h2⟩ := inC_oadd_parts hNs hkx hkxR hV'
    have h3 : inC x _ _ = true := (inC_iff_summands hxF).mpr fun s hs => by
      refine inC_of_mem_summands hkx h2 ?_
      cases hsx : summands x with
      | nil => rw [hsx] at hs; cases hs
      | cons h t =>
        rw [summands_oadd hsx (nfl_principal (nfl_summands hk'F)) (nfl_principal (nfl_summands hxF))]
        exact List.mem_append_right _ (hsx ▸ hs)
    rw [hW0e]
    exact inC_oadd hpreF hfRF h1 (hxC _ _ hqF.psi.aF hqF h3)
  -- `V` は `W[0]` そのものか、後者でない
  have hVd : combine (.psi0 (.Om c)) pre k' .zero x = fund W .zero ∨
      ¬ isSucc (combine (.psi0 (.Om c)) pre k' .zero x) = true := by
    rw [hVe]
    rcases hxd with ⟨hnb, hxe⟩ | ⟨σ, hd, hxe⟩
    · left
      have hk00 : k' = .zero := by
        rcases hk' with rfl | ⟨-, -, σ, hd⟩
        · rw [← hk0e]; exact kAdj_nat hnb
        · exact absurd hd (hnb σ)
      have hdo : (info R).seq.dom = .omega := by
        cases h : (info R).seq.dom with
        | zero => exact absurd h hd0
        | one => exact absurd h hd1
        | omega => rfl
        | big σ => exact absurd h (hnb σ)
      rw [hk00, zero_oadd hxF, hW0e, hxe, fund_zero_first hd0 hd1, first_of_nat hdo]
    · obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
      obtain ⟨γ, hγ, hγσ, hγns, hxγ⟩ : ∃ γ, WNF γ ∧ Lt γ σ ∧ ¬ isSucc γ = true ∧ x = (info R).seq.big γ := by
        rcases hxe with h | h
        · exact ⟨.zero, WNF.zero, zero_lt hreg.ne_zero, by simp [isSucc, summands], h⟩
        · obtain ⟨hγ, hγσ⟩ := gam0_spec (τ := .Om c) (π := .Om c) (pre := pre) (R := R) (r := (info R).seq)
            hU.hσF hreg.ne_zero hk0.hF WNF.zero
          exact ⟨_, hγ, hγσ, gam0_ns (τ := .Om c) (π := .Om c) (pre := pre) (R := R) (r := (info R).seq)
            hU.hσF hreg.ne_zero hk0.hF WNF.zero, h⟩
      have hxns : ¬ isSucc x = true := by rw [hxγ]; exact hU.ns hRN.2 _ hγ hγσ hγns
      by_cases hx0 : x = .zero
      · by_cases hk00 : k' = .zero
        · left
          have hR00 : fund R .zero = .zero := by
            rcases hRx with e | h
            · rw [e, hx0]
            · rw [hx0] at h
              exact absurd h (not_lt_zero _)
          rw [hk00, hx0, hW0e, hR00]
          rfl
        · right
          rw [hx0, oadd_zero]
          exact not_succ_oadd hpreF hk'F hk00 hk'n.ns
      · right
        have hkx0 : oadd k' x ≠ .zero := fun e => by
          have h1 := le_oadd_right hk'F hxF
          rw [e] at h1
          rcases h1 with h1 | h1
          · exact hx0 h1
          · exact not_lt_zero _ h1
        exact not_succ_oadd hpreF hkx hkx0 (not_succ_oadd hk'F hxF hx0 hxns)
  have hVW : Lt (combine (.psi0 (.Om c)) pre k' .zero x) W := by
    rw [hVe, eq_oadd_last hWF hsum]
    exact oadd_lt_oadd hpreF hkx hRN.1 hkxR
  refine ⟨_, hqF, hle, hC, hVd, hVW, ?_⟩
  have hlim : cs (.Om c) W = limitSeq (.Om c) .om (.Om c) W (info W).sums none := by
    unfold cs cseq
    rw [ite_eq_right hW0]
    have hd := lastS_dom hWF hW0
    split
    · rename_i h
      rw [hd] at h
      exact absurd ((dom_eq_one_iff hWF).mp h) hs
    · rfl
  have hfrW : ∀ f, f ∈ frB (.Om c) W → WNF f := fun f hf => by
    rw [frB_eq_fr] at hf
    exact hWF.of_mem_subs (fr_spec hf).1
  have hf := fund_wnf hw WNF.zero
  rw [fund_psi0_first hw, hlim] at hf ⊢
  unfold limitSeq at hf ⊢
  dsimp only at hf ⊢
  rw [hplain] at hf ⊢
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  rw [hmo] at hf ⊢
  cases hm : maxL (frB (.Om c) W) with
  | none =>
    left
    dsimp only
    rw [hx]
    refine ⟨Or.inl rfl, fun f hf' => ?_⟩
    rw [← frB_eq_fr, maxL_none hm] at hf'
    cases hf'
  | some p =>
    rw [hm] at hf
    dsimp only at hf ⊢
    have hpm : p ∈ fr (.Om c) W := by
      have := maxL_mem hm
      rwa [frB_eq_fr] at this
    have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
    have hfp : ∀ f, f ∈ fr (.Om c) W → Le f p := fun f hf' =>
      le_maxL hfrW hm (by rw [frB_eq_fr]; exact hf')
    by_cases h1 : ltB p (SeqD.app (.Om c) (.psi0 (.Om c)) pre R (info R).seq .zero k0).first = true
    · -- 素の近似：種は 0 番目未満
      left
      rw [ite_eq_left h1]
      rw [hx]
      have hpq : Lt p (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) := by
        rw [hx] at h1
        exact ltB_iff.mp h1
      exact ⟨Or.inl rfl, fun f hf' => le_transY (hWF.of_mem_subs (fr_spec hf').1) hpF hqF (hfp f hf')
        (Or.inr hpq)⟩
    rw [ite_eq_right h1] at hf ⊢
    by_cases h2 : (SeqD.app (.Om c) (.psi0 (.Om c)) pre R (info R).seq .zero k0).first = p
    · -- 一つずらした素の近似
      left
      rw [ite_eq_left h2] at hf ⊢
      rw [hr, ← hpre_def, ← hR_def, mkApp_om_plain, Option.getD_some, kAdj_shift, hk0e] at hf ⊢
      obtain ⟨k'', x', hx', hk'', hxd'⟩ := first_app_psi0 (.Om c) (.Om c) pre R (.shift (info R).seq) .zero k0
      rw [hx'] at hf ⊢
      have hqle : Le (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x))
          (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k'' .zero x')) := by
        rcases hxd' with ⟨hnb', hx'e⟩ | ⟨σ, hd', -⟩
        · have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => hnb' σ e
          have hxe : x = (info R).seq.nat 0 := by
            rcases hxd with ⟨-, h⟩ | ⟨σ, hd, -⟩
            · exact h
            · exact absurd hd (hnb σ)
          have hk00 : k0 = .zero := by rw [← hk0e]; exact kAdj_nat hnb
          have hk'e : k' = k0 := by
            rcases hk' with h | ⟨-, -, σ, hd⟩
            · exact h
            · exact absurd hd (hnb σ)
          have hk''e : k'' = k0 := by
            rcases hk'' with h | ⟨-, -, σ, hd⟩
            · exact h
            · exact absurd hd (hnb' σ)
          have hdo : dom R = .omega := by
            cases h : dom R with
            | zero => exact absurd h hd0
            | one => exact absurd h hd1
            | omega => rfl
            | big σ => exact absurd h (hnb σ)
          have hU := (seqI_dom_nat hRN.1 hdo).1
          have hx'e' : x' = (info R).seq.nat 1 := hx'e
          obtain rfl : k' = .zero := hk'e.trans hk00
          obtain rfl : k'' = .zero := hk''e.trans hk00
          subst hxe hx'e'
          have h0F := (hU.good 0).1
          have h1F := (hU.good 1).1
          have h1R : Lt ((info R).seq.nat 1) R := (hU.good 1).2.1
          have hV0 : combine (.psi0 (.Om c)) pre .zero .zero ((info R).seq.nat 0) =
              oadd (ofSummands pre) ((info R).seq.nat 0) := by
            show oadd (ofSummands pre) (nsum (oadd .zero _) .zero) = _
            rw [zero_oadd h0F, nsum_zero _ h0F]
          have hV1 : combine (.psi0 (.Om c)) pre .zero .zero ((info R).seq.nat 1) =
              oadd (ofSummands pre) ((info R).seq.nat 1) := by
            show oadd (ofSummands pre) (nsum (oadd .zero _) .zero) = _
            rw [zero_oadd h1F, nsum_zero _ h1F]
          refine le_psi_of_inC hqF hf ?_ ?_
          · rw [hV0, hV1]
            exact Or.inr (oadd_lt_oadd hpreF h0F h1F (hU.good 0).2.2)
          · have hC1 := inC_arg_psi hf
            have hC1' : inC (oadd (ofSummands pre) ((info R).seq.nat 1))
                (combine (.psi0 (.Om c)) pre .zero .zero ((info R).seq.nat 1))
                (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre .zero .zero ((info R).seq.nat 1))) = true := by
              rw [← hV1]; exact hC1
            obtain ⟨h1, h2⟩ := inC_oadd_parts hNs h1F h1R hC1'
            rw [hV0]
            exact inC_oadd hpreF h0F h1 (hU.ub2 _ _ 0 hf.psi.aF hf h2)
        · have hd : (info R).seq.dom = .big σ := hd'
          refine Or.inl ?_
          rw [← hx, ← hx', first_app_shift hd]
      refine ⟨hqle, fun f hf' => ?_⟩
      have hpq : p = .Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x) := by rw [← h2, hx]
      rw [← hpq]
      exact hfp f hf'
    · -- 種の挿入
      right
      rw [ite_eq_right h2] at hf ⊢
      have hp0 : p ≠ .zero := fun e => by
        rcases fr_node hpm with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> rw [e'] at e <;> cases e
      have hqp : Lt (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) p := by
        rw [hx] at h1 h2
        rcases le_of_not_ltY hpF hqF (fun h => h1 (ltB_iff.mpr h)) with e | h
        · exact absurd e h2
        · exact h
      have hpfr : p ∈ fr (.Om c) p := mem_fr_self (fr_node hpm) (fr_spec hpm).2
      exact ⟨p, hpm, hfp, hqp, seed_lt_insertAtL hw hpF hp0 hpfr hf, insZ_insertAtL hw hpF hp0 (fr_node hpm)⟩

end RTKA.Fund
