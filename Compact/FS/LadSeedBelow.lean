import Compact.FS.LadZGen

/-! 目標の族の閉包の列は種より上にある：種 `p` を入れた `insertAtM`・`deadSeqM`・`famSeq`・`mahloVK`・`mahloSeq` の
列の項は全て `p` より大きく、`mahloSeq` の項は最初の近似 `mcanon` 以上、`mahloVK` の項は `xcanon` 以上。

列の不変量の証明（`Spec.lean` の `insert_specG`・`dead_spec`・`mahlo_spec`、`Xi.lean` の `vk_spec`、`FamRec.lean` の
`fam_rec`）と同じ場合分けをたどり、葉では列の出力の形（`Pack.seed`・`Pack.idx`・`IdxOut.form`・`XiOut.form`、Ω の塔）
から種の下界を読む。隙間の仮定（`Dom` など）は要らない。後者の引数の崩壊の 0 番目（z 側）と、別の目標への崩壊の
0 番目の評価に使う。 -/

namespace RTKA.Fund

open Tm W

/-- 列の項は全て `p` より大きい -/
def SeedBelow (s : SeqD) (p : Tm) : Prop := ∀ y, InSeq s y → WNF y ∧ Lt p y

/-- 種の倍数の列 -/
theorem seedBelow_mul {p : Tm} (hp : WNF p) (hpp : isPrincipal p = true) : SeedBelow (.mul p 2) p := by
  rintro y (⟨-, n, rfl⟩ | ⟨σ, η, hd, -⟩)
  · exact ⟨wnf_mulNat hp hpp (n + 2), lt_plus_leftY (wnf_mulNat hp hpp (n + 2))⟩
  · cases hd

/-- Ω の塔の列は始点より上 -/
theorem seedBelow_tower {G : Tm} (hG : WNF G) : SeedBelow (.tower G) G := by
  rintro y (⟨-, n, rfl⟩ | ⟨σ, η, hd, -⟩)
  · refine ⟨wnf_tower hG (n + 1), ?_⟩
    show Lt G (tower G (n + 1))
    induction n with
    | zero => exact tower_mono hG 0
    | succ k ih => exact lt_transY hG (wnf_tower hG _) (wnf_tower hG _) ih (tower_mono hG (k + 1))
  · cases hd

/-- 種の比較による持ち上げ -/
theorem SeedBelow.of_le {s : SeqD} {p q : Tm} (h : SeedBelow s q) (hp : WNF p) (hq : WNF q) (hle : Le p q) :
    SeedBelow s p := fun y hy =>
  ⟨(h y hy).1, lt_of_le_of_ltY hp hq (h y hy).1 hle (h y hy).2⟩

/-- Mahlo 添字の閉包（`deadSeqM` の添字の分岐） -/
theorem idxm_below {π X τ Y μ p : Tm} {T : Tm → Tm → Prop} {τf : Fam} (C : MCtx π X τ Y μ T)
    (M : MPar π X τ τf) (Sp : SeedP π X p)
    (hs : isSucc Y = true) (h1 : Le τ (mi τ)) (h3 : validR τ (pred Y) = true) :
    SeedBelow (match splitGtD p τf.mdl with
      | some (pre, R, r) => .app π (.idx τ (pred Y)) pre R r p .zero
      | none => famSeq τf π (some p)) p := by
  have ht := C.ht
  have hτF := C.hτF
  have C' := C.down hs h3 M.hσ
  have hpτ : Lt p τ := lt_of_lt_of_leY Sp.hF C.hπF hτF (Sp.hπ ht) C.hle
  have hτp : isPrincipal τ = true := by
    rcases C.hτt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨ζ, κ, b, e, -⟩ <;> rw [e] <;> rfl
  rw [M.hf]
  cases hsp : splitGtD p (info (mi τ)).sums with
  | none => exact absurd hsp (idx_split_some Sp hτF hτp C'.hμF hpτ h1)
  | some q =>
    obtain ⟨pre, R, r⟩ := q
    obtain ⟨rfl, hpR, hR1, rest, hsum⟩ := idx_split Sp hsp
    simp only
    have o := mahlo_out C' M.hS M.hs p pre rest R hsum hR1 hpR (fun _ => Sp) Sp.hF
    intro y hy
    obtain ⟨P', x, -, rfl, hyF, -, -, -, -, hPy, -, -⟩ := o.form y hy
    exact ⟨hyF, hPy (by rcases Sp.hn with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> rw [e'] <;> simp)⟩

/-- 塞がった挿入 -/
theorem dead_below {π X τ Y μ p : Tm} {T : Tm → Tm → Prop} {τf : Fam}
    (C : MCtx π X τ Y μ T) (M : MPar π X τ τf) (hS : ∀ u, u ∈ summands Y → u ≠ .one → SeqI u (info u).seq)
    (hY0 : Y ≠ .zero) (Sp : SeedP π X p)
    (hyp : Le (.Psi .zero τ Y) p)
    (hpre : ∀ pre R, summands Y = pre ++ [R] → Le p (ofSummands pre))
    (hfam : idxOK τ p = true → isSucc Y = true → validR τ (pred Y) = false →
      SeedBelow (famSeq τf π (some p)) p)
    (hfam2 : idxOK τ p = false → SeedBelow (famSeq τf π (some p)) p) :
    SeedBelow (deadSeqM τ τf π p Y (info Y).sums) p := by
  have ht := C.ht
  have hY := C.hYF
  have hτF := C.hτF
  have hpπ := Sp.hπ ht
  have hpτ : Lt p τ := lt_of_lt_of_leY Sp.hF C.hπF hτF hpπ C.hle
  unfold deadSeqM
  by_cases hc : idxOK τ p = true
  · rw [ite_eq_left hc]
    have hc₀ := hc
    unfold idxOK at hc
    simp only [Bool.and_eq_true] at hc
    rw [mOfT_tgt C.hτt] at hc
    split
    · rename_i hone
      rw [lastS_dom hY hY0] at hone
      have hs : isSucc Y = true := (dom_eq_one_iff hY).mp hone
      have hYK : Le τ (mi τ) ∧ (validR τ (pred Y) = true → Le τ (pred Y)) :=
        idx_tgt_le C Sp.hF hyp (ltB_iff.mp hc.1)
      by_cases hv : validR τ (pred Y) = true
      · have e : (leB τ (mOfT τ) && leB τ (pred Y) && validR τ (pred Y)) = true := by
          rw [mOfT_tgt C.hτt, leB_iff.mpr (ne_gt_of_le hYK.1), leB_iff.mpr (ne_gt_of_le (hYK.2 hv)), hv]
          rfl
        rw [ite_eq_left e]
        exact idxm_below C M Sp hs hYK.1 hv
      · have e : ¬ (leB τ (mOfT τ) && leB τ (pred Y) && validR τ (pred Y)) = true := fun h => by
          simp only [Bool.and_eq_true] at h
          exact hv h.2
        rw [ite_eq_right e]
        exact hfam hc₀ hs (by simpa using hv)
    · rename_i hone
      have hsum := summands_pre_last hY0
      have hlast : lastS (info Y).sums = (info (lastT (info Y).sums)).seq := lastS_coh (coh_sums Y)
      have hne1 : ¬ isSucc Y = true := fun h => by
        apply hone
        rw [lastS_dom hY hY0]
        exact (dom_eq_one_iff hY).mpr h
      obtain ⟨pre, hpr⟩ : ∃ pre, pre = preT (info Y).sums := ⟨_, rfl⟩
      obtain ⟨R, hR⟩ : ∃ R, R = lastT (info Y).sums := ⟨_, rfl⟩
      rw [← hpr, ← hR] at hsum
      rw [← hR] at hlast
      rw [← hpr, ← hR, hlast]
      have hRm : R ∈ summands Y := by
        rw [hsum]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have hRne : R ≠ .one := by
        intro e
        apply hne1
        show (summands Y).getLast? == some one
        rw [hsum, e]
        simp
      have hRF := hY.of_mem_subs (mem_subs_of_mem_summands hRm)
      have hRp := nfl_principal (nfl_summands hY) R hRm
      have hR0 : R ≠ .zero := by
        intro e
        rw [e] at hRp
        cases hRp
      obtain ⟨h0, h1⟩ := dom_ne_of_principal hRF hRp hRne
      have hRI := hS R hRm hRne
      obtain ⟨hx0F, hx0R⟩ := first_good hRI h0 h1
      have hsum' := summands_sc (rest₀ := []) hsum
      have S0 : SeedHyp τ (sc Y) .zero R := seed_zero C.hτt.ne_zero hR0
      have hI : IdxHyp p τ (sc Y) := ⟨Sp.hF, hpτ, ltB_iff.mp hc.1, hc.2⟩
      cases hm3 : mkApp π (.mahlo p τ) pre R (info R).seq .zero .zero with
      | some s =>
        have pk := pack_mkApp (Or.inr rfl : GenPsi (.mahlo p τ) p τ) C.hv hsum' S0 hRne hx0F hx0R hm3 hI
          (hpre pre R hsum) hRI h0 h1 hRp C.hπF C.hle
          (fun σ hσt _ hB hστ hσπ => C.low Sp hyp hRm hB hσt hστ hσπ) (C.τK)
          (fun _ hd => dom_ne_succK hd) (fun h => absurd rfl h)
        simp only
        exact fun y hy => ⟨pk.wnf hy, pk.idx (Sp.self_fr hpτ) hy⟩
      | none => exact absurd rfl (mkApp_none rfl C.hw0 hsum (zero_lt hR0) hm3).2
  · rw [ite_eq_right hc]
    exact hfam2 (by simpa using hc)

/-- 後者の崩壊への種の挿入 -/
theorem insert_below {π X τ Y μ p : Tm} {T : Tm → Tm → Prop} {τf : Fam}
    (C : MCtx π X τ Y μ T) (M : MPar π X τ τf) (hS : ∀ u, u ∈ summands Y → u ≠ .one → SeqI u (info u).seq)
    (Sp : SeedP π X p) (hyp : Le (.Psi .zero τ Y) p)
    (hfam : SeedBelow (famSeq τf π (some p)) p) :
    SeedBelow (insertAtM τ τf π p Y (info Y).sums) p := by
  have hY0' : ∀ {R : Tm}, R ∈ summands Y → Y ≠ .zero := fun hRm e => by
    rw [e] at hRm
    cases hRm
  have ht := C.ht
  have hY := C.hYF
  have hτF := C.hτF
  have hpπ := Sp.hπ ht
  have hpτ : Lt p τ := lt_of_lt_of_leY Sp.hF C.hπF hτF hpπ C.hle
  unfold insertAtM
  cases hsp : splitGtD p (info Y).sums with
  | none => exact hfam
  | some q =>
    obtain ⟨pre, R, r⟩ := q
    obtain ⟨L, rest, hys, hL, hpR₂, -, -⟩ := splitGtD_spec hsp
    have hpR : Lt p R := ltB_iff.mp hpR₂
    have hsumY : summands Y = pre ++ R :: rest.map Prod.fst := by
      rw [← info_sums_fst, hys, List.map_append, hL, List.map_cons]
    have hrc : r = (info R).seq := by
      have hm' : (R, r) ∈ (info Y).sums := by
        rw [hys]
        simp
      exact coh_sums Y (R, r) hm'
    subst hrc
    have hRm : R ∈ summands Y := by
      rw [hsumY]
      exact List.mem_append_right _ List.mem_cons_self
    have hRne : R ≠ .one := by
      intro e
      rw [e] at hpR
      exact Sp.ne_one (lt_oneY Sp.hF hpR ▸ absurd (lt_oneY Sp.hF hpR) (by
        rcases Sp.hn with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> rw [e'] <;> simp))
    have hRF := hY.of_mem_subs (mem_subs_of_mem_summands hRm)
    have hRp := nfl_principal (nfl_summands hY) R hRm
    obtain ⟨h0, h1⟩ := dom_ne_of_principal hRF hRp hRne
    have hRI := hS R hRm hRne
    obtain ⟨hx0F, hx0R⟩ := first_good hRI h0 h1
    have hsum' := summands_sc hsumY
    have S' : SeedHyp τ (sc Y) p R := ⟨Sp.hF, hpR, hpτ, Sp.ns⟩
    dsimp only
    by_cases hC : (!ltB p (lastT (info Y).sums) && idxOK τ p) = true
    · rw [ite_eq_left hC]
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hC
      refine dead_below C M hS (hY0' hRm) Sp hyp (fun pre' R' e => ?_) (fun _ _ _ => hfam) fun _ => hfam
      have hR'p : ¬ Lt p R' := by
        have hl : lastT (info Y).sums = R' := by
          have h9 := summands_pre_last (hY0' hRm)
          rw [e] at h9
          have h10 := (List.append_inj' h9 rfl).2
          simp only [List.cons.injEq, and_true] at h10
          exact h10.symm
        intro h
        rw [hl, ltB_iff.mpr h] at hC
        cases hC.1
      have hm2 : R ∈ pre' := by
        have h3 : R ∈ pre' ++ [R'] := by
          rw [← e]
          exact hRm
        rcases List.mem_append.mp h3 with h | h
        · exact h
        · rw [List.mem_singleton.mp h] at hpR
          exact absurd hpR hR'p
      have hN := nfl_summands hY
      rw [e] at hN
      have hpN := nfl_append_left hN
      exact Or.inr (lt_of_lt_of_leY Sp.hF hRF (wnf_ofSummands hpN) hpR (le_ofSummands_of_mem hpN hm2))
    rw [ite_eq_right hC]
    cases hm : mkApp π (.psi0 τ) pre R (info R).seq p .zero with
    | some s =>
      have pk := pack_mkApp (genPsi0 τ) C.hv hsum' S' hRne hx0F hx0R hm (IdxHyp.zero C.hv) (zero_le _) hRI
        h0 h1 hRp C.hπF C.hle (fun σ hσt _ hB hστ hσπ => C.low Sp hyp hRm hB hσt hστ hσπ) (C.τK)
        (fun _ hd => dom_ne_succK hd) (fun _ => ⟨.zero, _, C.hw0, hyp⟩)
      simp only
      exact fun y hy => ⟨pk.wnf hy, pk.seed (Sp.self_fr hpτ) hy⟩
    | none =>
      simp only
      have hnone := mkApp_none rfl C.hw0 hsumY hpR hm
      refine dead_below C M hS (hY0' hRm) Sp hyp (fun pre' R' e => ?_) (fun _ _ _ => hfam) fun _ => hfam
      have hm2 : R ∈ pre' := mem_pre_of_split (by rw [← e, hsumY]) hnone.2
      have hN := nfl_summands hY
      rw [e] at hN
      have hpN := nfl_append_left hN
      exact Or.inr (lt_of_lt_of_leY Sp.hF hRF (wnf_ofSummands hpN) hpR (le_ofSummands_of_mem hpN hm2))

/-- `mahloSeq` の種の分岐 -/
theorem mtail_below {π X τ Y μ p : Tm} {T : Tm → Tm → Prop} {τf : Fam} (C : MCtx π X τ Y μ T)
    (M : MPar π X τ τf)
    (hSY : ∀ u, u ∈ summands Y → u ≠ .one → SeqI u (info u).seq)
    (hSμ : ∀ u, u ∈ summands μ → u ≠ .one → SeqI u (info u).seq)
    (hμs : ∀ u, u ∈ summands μ → u ≠ .one → u ∈ subs (.Psi .zero π X) ∧ u.size < π.size)
    (Sp : SeedP π X p) (hyp : Le (.Psi .zero τ Y) p)
    (hfam : SeedBelow (famSeq τf π (some p)) p) :
    SeedBelow (mTail π τ τf Y μ p) p := by
  have hins := insert_below C M hSY Sp hyp hfam
  unfold mTail
  cases hsp : splitGtD p (info μ).sums with
  | none => exact hins
  | some q =>
    obtain ⟨pre₂, R₂, r₂⟩ := q
    obtain ⟨L, rest, hys, hL, hpR₂, -, -⟩ := splitGtD_spec hsp
    have hsum₂ : summands μ = pre₂ ++ R₂ :: rest.map Prod.fst := by
      rw [← info_sums_fst, hys, List.map_append, hL, List.map_cons]
    have hrc : r₂ = (info R₂).seq := by
      have hm' : (R₂, r₂) ∈ (info μ).sums := by
        rw [hys]
        simp
      exact coh_sums μ (R₂, r₂) hm'
    subst hrc
    have hpR' : Lt p R₂ := ltB_iff.mp hpR₂
    have hR₂1 : R₂ ≠ .one := by
      intro e
      rw [e] at hpR'
      have e0 := lt_oneY Sp.hF hpR'
      rcases Sp.hn with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> rw [e0] at e' <;> cases e'
    dsimp only
    rw [mkApp_idx (Or.inr hpR₂)]
    simp only
    have o := mahlo_out C hSμ hμs p pre₂ _ R₂ hsum₂ hR₂1 hpR' (fun _ => Sp) Sp.hF
    intro y hy
    obtain ⟨P', x, -, rfl, hyF, -, -, -, -, hPy, -, -⟩ := o.form y hy
    exact ⟨hyF, hPy (by rcases Sp.hn with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> rw [e'] <;> simp)⟩

/-- `mahloSeq` の列の項は最初の近似 `mcanon` 以上で、種より大きい -/
theorem mahlo_below {π X τ Y μ : Tm} {T : Tm → Tm → Prop} {τf : Fam} {P : Option Tm}
    (C : MCtx π X τ Y μ T) (M : MPar π X τ τf) (hμ0 : μ ≠ .zero)
    (hSY : ∀ u, u ∈ summands Y → u ≠ .one → SeqI u (info u).seq)
    (hSμ : ∀ u, u ∈ summands μ → u ≠ .one → SeqI u (info u).seq)
    (hμs : ∀ u, u ∈ summands μ → u ≠ .one → u ∈ subs (.Psi .zero π X) ∧ u.size < π.size)
    (hP : ∀ p, P = some p → SeedP π X p)
    (hne : ∀ p, P = some p → ¬ isSucc μ = true → μ ≠ .one →
      IdxOut π X τ Y μ .zero (preT (info μ).sums) (lastT (info μ).sums) (s0Of π τ Y μ) →
      (s0Of π τ Y μ).first ≠ p)
    (hfam : ∀ p', SeedP π X p' → Le (.Psi .zero τ Y) p' → SeedBelow (famSeq τf π (some p')) p') :
    ∀ y, InSeq (mahloSeq τ τf π Y (info Y).sums μ (info μ).sums P) y →
      WNF y ∧ Le (mcanon π τ Y μ) y ∧ ∀ p, P = some p → Lt p y := by
  have ht := C.ht
  have hY := C.hYF
  have hτF := C.hτF
  have hπF := C.hπF
  have hμF := C.hμF
  have hw0 := C.hw0
  have hout := mahlo_out C hSμ hμs
  unfold mahloSeq
  by_cases h1 : μ = .one
  · rw [ite_eq_left h1]
    have hc : mcanon π τ Y μ = .Psi .zero τ Y := by
      unfold mcanon
      rw [ite_eq_left h1]
    obtain ⟨S1, S2, S3⟩ := maxO_seed (C.seed0 hμ0) hP
    have hins := insert_below C M hSY S1 S2 (hfam _ S1 S2)
    intro y hy
    obtain ⟨hyF, hlt⟩ := hins y hy
    refine ⟨hyF, ?_, fun p e => lt_of_le_of_ltY (hP p e).hF S1.hF hyF (S3 p e) hlt⟩
    rw [hc]
    exact Or.inr (lt_of_le_of_ltY hw0 S1.hF hyF S2 hlt)
  rw [ite_eq_right h1]
  by_cases hs : isSucc μ = true
  · rw [ite_eq_left hs]
    have hc : mcanon π τ Y μ = .Psi (pred μ) τ Y := by
      unfold mcanon
      rw [ite_eq_right h1, ite_eq_left hs]
    have hpμ : Lt (pred μ) μ := pred_lt hμF hs
    have hpF := wnf_pred hμF
    have hpne : pred μ ≠ .zero := by
      intro e
      apply h1
      rw [← succT_pred hμF hs, e]
      rfl
    have hy₁ : WNF (.Psi (pred μ) τ Y) := C.nfI hpF hpμ h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
    have Sx : SeedP π X (.Psi (pred μ) τ Y) := C.seedI hy₁ hpμ
      (fun g d h => inC_pred_of hμF (C.hT g d h).2.2.2.2.2.2.2)
      (fun g d h => inC_pred_of hμF (C.comp g d h).2.2.2.2)
    obtain ⟨S1, S2, S3⟩ := maxO_seed Sx hP
    have hfin : ∀ y, WNF y → Lt (maxO P (.Psi (pred μ) τ Y)) y →
        WNF y ∧ Le (mcanon π τ Y μ) y ∧ ∀ p, P = some p → Lt p y := fun y hyF hlt =>
      ⟨hyF, by rw [hc]; exact Or.inr (lt_of_le_of_ltY hy₁ S1.hF hyF S2 hlt),
        fun p e => lt_of_le_of_ltY (hP p e).hF S1.hF hyF (S3 p e) hlt⟩
    have hyp₁ := le_transY hw0 hy₁ S1.hF (Or.inr (psi0_lt_idx hw0 hy₁ hpne)) S2
    have hins := insert_below C M hSY S1 hyp₁ (hfam _ S1 hyp₁)
    cases hsp : splitPosD π (info μ).sums.dropLast with
    | none =>
      intro y hy
      exact hfin y (hins y hy).1 (hins y hy).2
    | some q =>
      obtain ⟨pre, R, r⟩ := q
      obtain ⟨⟨rest, hsum⟩, rfl, hπR⟩ := split_pos hs hsp
      have hRm : R ∈ summands μ := by
        rw [hsum]
        exact List.mem_append_right _ List.mem_cons_self
      have hRF := hμF.of_mem_subs (mem_subs_of_mem_summands hRm)
      have hπR' : Le π R := le_of_ne_gtY hπF hRF (leB_iff.mp hπR)
      have hpR : Lt (maxO P (.Psi (pred μ) τ Y)) R := lt_of_lt_of_leY S1.hF hπF hRF (S1.hπ ht) hπR'
      have hR1 : R ≠ .one := by
        intro e
        rw [e] at hpR
        have e0 := lt_oneY S1.hF hpR
        rcases S1.hn with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> rw [e0] at e' <;> cases e'
      dsimp only
      rw [mkApp_idx (Or.inr (ltB_iff.mpr hpR))]
      simp only
      have o := hout _ pre rest R hsum hR1 hpR (fun _ => S1) S1.hF
      intro y hy
      obtain ⟨P', x, -, rfl, hyF, -, -, -, -, hPy, -, -⟩ := o.form y hy
      exact hfin _ hyF (hPy (by rcases S1.hn with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> rw [e'] <;> simp))
  · rw [ite_eq_right hs]
    have hc : mcanon π τ Y μ = (s0Of π τ Y μ).first := by
      unfold mcanon
      rw [ite_eq_right h1, ite_eq_right hs]
    have hsum := summands_pre_last hμ0
    have hlast : lastS (info μ).sums = (info (lastT (info μ).sums)).seq := lastS_coh (coh_sums μ)
    obtain ⟨pre, hpr⟩ : ∃ pre, pre = preT (info μ).sums := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = lastT (info μ).sums := ⟨_, rfl⟩
    rw [← hpr, ← hR] at hsum
    rw [← hR] at hlast
    have hRm : R ∈ summands μ := by
      rw [hsum]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hR1 : R ≠ .one := by
      intro e
      apply hs
      show (summands μ).getLast? == some one
      rw [hsum, e]
      simp
    have hRp := nfl_principal (nfl_summands hμF) R hRm
    have hR0 : R ≠ .zero := by
      intro e
      rw [e] at hRp
      cases hRp
    have hs0 : s0Of π τ Y μ = .app π (.idx τ Y) pre R (info R).seq .zero .zero := by
      unfold s0Of
      rw [← hpr, ← hR, hlast, mkApp_idx (Or.inl rfl)]
      rfl
    have o0 := hout .zero pre [] R hsum hR1 (zero_lt hR0) (fun h => absurd rfl h) WNF.zero
    rw [← hs0] at o0
    obtain ⟨P₀, x₀, -, hz₀, hfF, -, -, -, -, -, -, -⟩ := o0.form _ o0.mem
    generalize approx pre P₀ x₀ = z₀ at hz₀
    have hne' : ∀ p, P = some p → (s0Of π τ Y μ).first ≠ p := fun p e =>
      hne p e hs h1 (by rw [← hpr, ← hR]; exact o0)
    rw [← hpr, ← hR, hlast]
    dsimp only
    rw [mkApp_idx (Or.inl rfl)]
    simp only [Option.getD_some]
    rw [← hs0]
    have hle0 : Le (.Psi .zero τ Y) (s0Of π τ Y μ).first := by
      rw [hz₀]
      by_cases hz0 : z₀ = .zero
      · rw [hz0]
        exact Or.inl rfl
      · rw [hz₀] at hfF
        exact Or.inr (psi0_lt_idx hw0 hfF hz0)
    cases P with
    | none =>
      intro y hy
      obtain ⟨P', x, -, rfl, hyF, -, -, -, hle, -, -, -⟩ := o0.form y hy
      exact ⟨hyF, by rw [hc]; exact hle, fun p e => by cases e⟩
    | some p =>
      have Sp := hP p rfl
      simp only
      by_cases h2 : ltB p (s0Of π τ Y μ).first = true
      · rw [ite_eq_left h2]
        intro y hy
        obtain ⟨P', x, -, rfl, hyF, -, -, -, hle, -, -, -⟩ := o0.form y hy
        refine ⟨hyF, by rw [hc]; exact hle, fun p' e => ?_⟩
        cases e
        exact lt_of_lt_of_leY Sp.hF hfF hyF (ltB_iff.mp h2) hle
      · rw [ite_eq_right h2, ite_eq_right (hne' p rfl)]
        have hlt : Lt (s0Of π τ Y μ).first p := by
          rcases triY hfF Sp.hF with h | h | h
          · exact h
          · exact absurd h (hne' p rfl)
          · exact absurd (ltB_iff.mpr h) h2
        have hyp : Le (.Psi .zero τ Y) p := Or.inr (lt_of_le_of_ltY hw0 hfF Sp.hF hle0 hlt)
        have ht' := mtail_below C M hSY hSμ hμs Sp hyp (hfam p Sp hyp)
        intro y hy
        obtain ⟨hyF, hpy⟩ := ht' y hy
        refine ⟨hyF, ?_, fun p' e => ?_⟩
        · rw [hc]
          exact Or.inr (lt_transY hfF Sp.hF hyF hlt hpy)
        · cases e
          exact hpy

/-- `mahloVK` の種の分岐 -/
theorem vtail_below {π X q p : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hc : Chain π (.Xi m q))
    (hS : ∀ u, u ∈ summands q → u ≠ .one → SeqI u (info u).seq)
    (hqs : ∀ u, u ∈ summands q → u ≠ .one → u ∈ subs (.Psi .zero π X) ∧ u.size < π.size)
    (hqσ : ∀ σ, WNF σ → Le π σ → inC q q σ = true) (Sp : SeedP π X p) :
    SeedBelow (vTail π m q p) p := by
  have hne0 : p ≠ .zero := by
    rcases Sp.hn with ⟨m', a, e'⟩ | ⟨s, q'', a, e'⟩ <;> rw [e'] <;> simp
  have hins : SeedBelow (.tower p) p := seedBelow_tower Sp.hF
  unfold vTail
  cases hsp : splitGtD p (info q).sums with
  | none => exact hins
  | some q' =>
    obtain ⟨pre₂, R₂, r₂⟩ := q'
    obtain ⟨L, rest, hys, hL, hpR₂, -, -⟩ := splitGtD_spec hsp
    have hpR : Lt p R₂ := ltB_iff.mp hpR₂
    have hsum₂ : summands q = pre₂ ++ R₂ :: rest.map Prod.fst := by
      rw [← info_sums_fst, hys, List.map_append, hL, List.map_cons]
    have hrc : r₂ = (info R₂).seq := by
      have hm' : (R₂, r₂) ∈ (info q).sums := by
        rw [hys]
        simp
      exact coh_sums q (R₂, r₂) hm'
    subst hrc
    have hR₂1 : R₂ ≠ .one := by
      intro e
      rw [e] at hpR
      have e0 := lt_oneY Sp.hF hpR
      exact hne0 e0
    dsimp only
    rw [mkApp_xi (Or.inr hpR₂)]
    simp only
    have o := vk_out ht hc hS hqs hqσ p .zero pre₂ _ R₂ hsum₂ hR₂1 hpR (fun _ => Sp) Sp.hF (Or.inl rfl)
      fun _ => hne0
    intro y hy
    obtain ⟨P', x, -, rfl, hyF, -, -, -, -, hPy, -, -⟩ := o.form y hy
    exact ⟨hyF, hPy hne0⟩

/-- `mahloVK` の列の項は最初の近似 `xcanon` 以上で、種より大きい -/
theorem vk_below {π X q : Tm} {m : Nat} {P : Option Tm} (ht : WNF (.Psi .zero π X))
    (hc : Chain π (.Xi m q))
    (hS : ∀ u, u ∈ summands q → u ≠ .one → SeqI u (info u).seq)
    (hqs : ∀ u, u ∈ summands q → u ≠ .one → u ∈ subs (.Psi .zero π X) ∧ u.size < π.size)
    (hqσ : ∀ σ, WNF σ → Le π σ → inC q q σ = true)
    (hP : ∀ p, P = some p → SeedP π X p)
    (hne : ∀ p, P = some p → ¬ isSucc q = true → q ≠ .one →
      XiOut π X m q .zero .one (preT (info q).sums) (lastT (info q).sums) (s0X π m q) →
      (s0X π m q).first ≠ p) :
    ∀ y, InSeq (mahloVK m q (info q).sums π P) y →
      WNF y ∧ Le (xcanon π m q) y ∧ ∀ p, P = some p → Lt p y := by
  have hπF := ht.psi.piF
  have hρ : WNF (.Xi m q) := hc.wnf hπF
  have hm : 1 ≤ m := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hq0 : q ≠ .zero := hρ.xi.2.2.1
  have hqC := hρ.xi.2.2.2.2
  have hKF : WNF (.K m) := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have hqρ : inC q q (.Xi m q) = true :=
    inC_of_fr_lt hqF hKF hρ hqF hqF hqC (Or.inr hρK) (Or.inl rfl) fun w hw => FWOrder.k2x hρ w hw
  have hout := vk_out ht hc hS hqs hqσ
  unfold mahloVK
  by_cases h1 : q = .one
  · rw [ite_eq_left h1]
    have hc' : xcanon π m q = floorLev m := by
      unfold xcanon
      rw [ite_eq_left h1]
    obtain ⟨hfF, -, -⟩ := floorLev_lt ht (hc.lev_eq.trans rfl) hm
    have hG0 : WNF (maxO P (floorLev m)) ∧ Le (floorLev m) (maxO P (floorLev m)) ∧
        ∀ p, P = some p → Le p (maxO P (floorLev m)) := by
      cases P with
      | none => exact ⟨hfF, Or.inl rfl, fun p e => by cases e⟩
      | some p =>
        have Sp := hP p rfl
        unfold maxO
        by_cases h : ltB p (floorLev m) = true
        · simp only [h, ↓reduceIte]
          refine ⟨hfF, Or.inl rfl, fun p' e => ?_⟩
          cases e
          exact Or.inr (ltB_iff.mp h)
        · simp only [h, ↓reduceIte]
          refine ⟨Sp.hF, ?_, fun p' e => ?_⟩
          · exact le_of_not_ltY Sp.hF hfF fun h' => h (ltB_iff.mpr h')
          · cases e
            exact Or.inl rfl
    obtain ⟨g1, g4, g5⟩ := hG0
    intro y hy
    obtain ⟨hyF, hlt⟩ := seedBelow_tower g1 y hy
    refine ⟨hyF, ?_, fun p e => lt_of_le_of_ltY (hP p e).hF g1 hyF (g5 p e) hlt⟩
    rw [hc']
    exact Or.inr (lt_of_le_of_ltY hfF g1 hyF g4 hlt)
  rw [ite_eq_right h1]
  by_cases hs : isSucc q = true
  · rw [ite_eq_left hs]
    have hc' : xcanon π m q = .Xi m (pred q) := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_left hs]
    have hpq : Lt (pred q) q := pred_lt hqF hs
    have hpF := wnf_pred hqF
    have hpne : pred q ≠ .zero := by
      intro e
      apply h1
      rw [← succT_pred hqF hs, e]
      rfl
    have hy₁ : WNF (.Xi m (pred q)) := wnf_xi_mk hm hpF hpne
      (ne_gt_of_le (le_transY hpF hqF (WNF.succK hm) (Or.inr hpq) (le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1)))
      (inC_pred_self hqF hs hqC)
    have Sx : SeedP π X (.Xi m (pred q)) := seedX ht hc hy₁
      ((lt_xi_xi0 hpq.ne).mpr (Or.inl ⟨hpq, inC_pred_of hqF hqρ⟩)) hpq fun g d h => inC_pred_of hqF h
    obtain ⟨S1, S2, S3⟩ := maxO_seed Sx hP
    have hfin : ∀ y, WNF y → Lt (maxO P (.Xi m (pred q))) y →
        WNF y ∧ Le (xcanon π m q) y ∧ ∀ p, P = some p → Lt p y := fun y hyF hlt =>
      ⟨hyF, by rw [hc']; exact Or.inr (lt_of_le_of_ltY hy₁ S1.hF hyF S2 hlt),
        fun p e => lt_of_le_of_ltY (hP p e).hF S1.hF hyF (S3 p e) hlt⟩
    have hins := seedBelow_tower S1.hF
    cases hsp : splitPosD π (info q).sums.dropLast with
    | none =>
      intro y hy
      exact hfin y (hins y hy).1 (hins y hy).2
    | some q' =>
      obtain ⟨pre, R, r⟩ := q'
      obtain ⟨⟨rest, hsum⟩, rfl, hπR⟩ := split_pos hs hsp
      have hRm : R ∈ summands q := by
        rw [hsum]
        exact List.mem_append_right _ List.mem_cons_self
      have hRF := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
      have hπR' : Le π R := le_of_ne_gtY hπF hRF (leB_iff.mp hπR)
      have hpR : Lt (maxO P (.Xi m (pred q))) R := lt_of_lt_of_leY S1.hF hπF hRF (S1.hπ ht) hπR'
      have hR1 : R ≠ .one := by
        intro e
        rw [e] at hpR
        have e0 := lt_oneY S1.hF hpR
        rcases S1.hn with ⟨m', a, e'⟩ | ⟨s, q'', a, e'⟩ <;> rw [e0] at e' <;> cases e'
      have hne0 : maxO P (.Xi m (pred q)) ≠ .zero := by
        rcases S1.hn with ⟨m', a, e'⟩ | ⟨s, q'', a, e'⟩ <;> rw [e'] <;> simp
      dsimp only
      rw [mkApp_xi (Or.inr (ltB_iff.mpr hpR))]
      simp only
      have o := hout _ .zero pre rest R hsum hR1 hpR (fun _ => S1) S1.hF (Or.inl rfl) fun _ => hne0
      intro y hy
      obtain ⟨P', x, -, rfl, hyF, -, -, -, -, hPy, -, -⟩ := o.form y hy
      exact hfin _ hyF (hPy hne0)
  · rw [ite_eq_right hs]
    have hc' : xcanon π m q = (s0X π m q).first := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_right hs]
    have hsum := summands_pre_last hq0
    have hlast : lastS (info q).sums = (info (lastT (info q).sums)).seq := lastS_coh (coh_sums q)
    obtain ⟨pre, hpr⟩ : ∃ pre, pre = preT (info q).sums := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = lastT (info q).sums := ⟨_, rfl⟩
    rw [← hpr, ← hR] at hsum
    rw [← hR] at hlast
    have hRm : R ∈ summands q := by
      rw [hsum]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hR1 : R ≠ .one := by
      intro e
      apply hs
      show (summands q).getLast? == some one
      rw [hsum, e]
      simp
    have hRp := nfl_principal (nfl_summands hqF) R hRm
    have hR0 : R ≠ .zero := by
      intro e
      rw [e] at hRp
      cases hRp
    have hs0 : s0X π m q = .app π (.xi m) pre R (info R).seq .zero .one := by
      unfold s0X
      rw [← hpr, ← hR, hlast]
    have o0 := hout .zero .one pre [] R hsum hR1 (zero_lt hR0) (fun h => absurd rfl h) WNF.zero (Or.inr rfl)
      (fun e => by cases e)
    rw [← hs0] at o0
    obtain ⟨P₀, x₀, -, -, hfF, -, -, -, -, -, -, -⟩ := o0.form _ o0.mem
    have hne' : ∀ p, P = some p → (s0X π m q).first ≠ p := fun p e =>
      hne p e hs h1 (by rw [← hpr, ← hR]; exact o0)
    dsimp only
    rw [← hpr, ← hR, hlast, ← hs0]
    cases P with
    | none =>
      intro y hy
      obtain ⟨P', x, -, rfl, hyF, -, -, -, hle, -, -, -⟩ := o0.form y hy
      exact ⟨hyF, by rw [hc']; exact hle, fun p e => by cases e⟩
    | some p =>
      have Sp := hP p rfl
      simp only
      by_cases h2 : ltB p (s0X π m q).first = true
      · rw [ite_eq_left h2]
        intro y hy
        obtain ⟨P', x, -, rfl, hyF, -, -, -, hle, -, -, -⟩ := o0.form y hy
        refine ⟨hyF, by rw [hc']; exact hle, fun p' e => ?_⟩
        cases e
        exact lt_of_lt_of_leY Sp.hF hfF hyF (ltB_iff.mp h2) hle
      · rw [ite_eq_right h2, ite_eq_right (hne' p rfl)]
        have hlt : Lt (s0X π m q).first p := by
          rcases triY hfF Sp.hF with h | h | h
          · exact h
          · exact absurd h (hne' p rfl)
          · exact absurd (ltB_iff.mpr h) h2
        have ht' := vtail_below ht hc hS hqs hqσ Sp
        intro y hy
        obtain ⟨hyF, hpy⟩ := ht' y hy
        refine ⟨hyF, ?_, fun p' e => ?_⟩
        · rw [hc']
          exact Or.inr (lt_transY hfF Sp.hF hyF hlt hpy)
        · cases e
          exact hpy

/-- 目標の族の閉包の列は種より上にある（Ω でない目標） -/
theorem fam_below {π X : Tm} (ht : WNF (.Psi .zero π X))
    (hIH : ∀ u, u ∈ subs (.Psi .zero π X) → u ≠ .Psi .zero π X → SeqI u (info u).seq) :
    ∀ ρ, Chain π ρ → (∀ c, ρ ≠ .Om c) → ∀ p W, SeedP π X p →
      WNF (.Psi .zero ρ W) → Le (.Psi .zero ρ W) p →
      SeedBelow (famSeq (info ρ).fam π (some p)) p
  | .Xi m q, hc, _, p, W, Sp, hw, hle => by
    have hπF := ht.psi.piF
    have hρ : WNF (.Xi m q) := hc.wnf hπF
    have hqF := hρ.xi.2.1
    have hq0 := hρ.xi.2.2.1
    have e : (info (.Xi m q)).fam = .xi m q (info q).sums := rfl
    rw [e, famSeq]
    obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
    have h := vk_below (P := some p) ht hc hS hqs hqσ (fun p' e' => by cases e'; exact Sp)
      (fun p' e' _ _ o => by
        cases e'
        intro ef
        have hWF := hw.psi.aF
        have hwρ : Lt (.Psi .zero (.Xi m q) W) (.Xi m q) := lt_psi_targetY hw
        have hC0 : inC (.Xi m q) W (.Psi .zero (.Xi m q) W) = true :=
          inC_tgt_of_k2t hw fun v hv => FWOrder.k2t hw v hv
        rcases inC_xi_iff.mp hC0 with h' | ⟨h2, h3⟩
        · exact absurd h' (Lt.asymmY hw hρ hwρ)
        have h0 : Lt .zero W := lt_transY WNF.zero hqF hWF (zero_lt hq0) h3
        have hπρ := hc.le hπF
        have hC := o.ubF W _ hWF hw h0 (fun v hv hvπ hvC =>
          coll_psiY hw v (hqF.of_mem_subs hv) hvC (lt_of_lt_of_leY (hqF.of_mem_subs hv) hπF hρ hvπ hπρ)) h2 h3
          (inC_zero _ _)
        obtain ⟨P₀, x₀, -, -, hfF, -⟩ := o.form _ o.mem
        have hf := coll_psiY hw _ hfF hC (lt_of_lt_of_leY hfF hπF hρ o.ltπ hπρ)
        rw [ef] at hf
        exact not_lt_of_leY hw Sp.hF hle hf)
    exact fun y hy => ⟨(h y hy).1, (h y hy).2.2 p rfl⟩
  | .Psi ζ κ γ, hc, _, p, W, Sp, hw, hle => by
    have hπF := ht.psi.piF
    have hρ : WNF (.Psi ζ κ γ) := hc.wnf hπF
    have hP := hρ.psi
    have hζ0 : ζ ≠ .zero := by
      rcases hw.psi.tgt with ⟨c, e, -⟩ | ⟨n, p', e⟩ | ⟨ζ', κ', b, e, h⟩
      · cases e
      · cases e
      · cases e
        exact h
    have C := mctx_chain (X := X) ht hc
    have e : (info (.Psi ζ κ γ)).fam = .psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums := rfl
    rw [e, famSeq]
    obtain ⟨hSY, hSμ, hμs⟩ := psi_parts hIH hc
    have hfam : ∀ p', SeedP π X p' → Le (.Psi .zero κ γ) p' →
        SeedBelow (famSeq (info κ).fam π (some p')) p' := fun p' S' hle' =>
      fam_below ht hIH κ (hc.snoc rfl) (tgt_not_om hρ hζ0) p' γ S' C.hw0 hle'
    have M := mpar_chain ht hIH (hc.snoc rfl) hP.tgt
    have h := mahlo_below (P := some p) C M hζ0 hSY hSμ hμs (fun p' e' => by cases e'; exact Sp)
      (fun p' e' _ _ o => by
        cases e'
        intro ef
        have hWF := hw.psi.aF
        have hwρ : Lt (.Psi .zero (.Psi ζ κ γ) W) (.Psi ζ κ γ) := lt_psi_targetY hw
        have hC0 : inC (.Psi ζ κ γ) W (.Psi .zero (.Psi ζ κ γ) W) = true :=
          inC_tgt_of_k2t hw fun v hv => FWOrder.k2t hw v hv
        rcases inC_psi_iff.mp hC0 with h' | ⟨h1, h2, h3, h4⟩
        · exact absurd h' (Lt.asymmY hw hρ hwρ)
        have hγ0 : Lt .zero γ := by
          have h5 : Lt .zero ζ := zero_lt hζ0
          exact lt_of_lt_of_leY WNF.zero hP.xiF hP.aF h5 (le_of_ne_gtY hP.xiF hP.aF hP.le)
        have h0 : Lt .zero W := lt_transY WNF.zero hP.aF hWF hγ0 h4
        have hπρ := hc.le hπF
        have hC := o.ubF W _ hWF hw h0 (fun v hv hvπ hvC =>
          coll_psiY hw v (hP.xiF.of_mem_subs hv) hvC (lt_of_lt_of_leY (hP.xiF.of_mem_subs hv) hπF hρ hvπ hπρ))
          h1 h3 h4 h2 (inC_zero _ _)
        obtain ⟨P₀, x₀, -, -, hfF, -⟩ := o.form _ o.mem
        have hf := coll_psiY hw _ hfF hC (lt_of_lt_of_leY hfF hπF hρ o.ltπ hπρ)
        rw [ef] at hf
        exact not_lt_of_leY hw Sp.hF hle hf) hfam
    exact fun y hy => ⟨(h y hy).1, (h y hy).2.2 p rfl⟩
  | .Om c, _, h, _, _, _, _, _ => absurd rfl (h c)
  | .zero, _, _, _, _, _, hw, _ => (not_tgt_zero hw.psi.tgt).elim
  | .one, _, _, _, _, _, hw, _ => (not_tgt_one hw.psi.tgt).elim
  | .K _, _, _, _, _, _, hw, _ => (not_tgt_K hw.psi.tgt).elim
  | .plus _ _, _, _, _, _, _, hw, _ => (not_tgt_plus hw.psi.tgt).elim

/-- 目標の族の閉包の列は種より上にある（全ての目標） -/
theorem fam_below_all {π X : Tm} (ht : WNF (.Psi .zero π X))
    (hIH : ∀ u, u ∈ subs (.Psi .zero π X) → u ≠ .Psi .zero π X → SeqI u (info u).seq)
    (ρ : Tm) (hc : Chain π ρ) (p W : Tm) (Sp : SeedP π X p)
    (hw : WNF (.Psi .zero ρ W)) (hle : Le (.Psi .zero ρ W) p) :
    SeedBelow (famSeq (info ρ).fam π (some p)) p := by
  by_cases hn : ∃ c, ρ = .Om c
  · obtain ⟨c, rfl⟩ := hn
    have e : (info (.Om c)).fam = .om := rfl
    rw [e, famSeq]
    exact seedBelow_mul Sp.hF Sp.prin
  · exact fam_below ht hIH ρ hc (fun c e => hn ⟨c, e⟩) p W Sp hw hle

end RTKA.Fund
