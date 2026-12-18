import Compact.FS.LadFloorKsp2
import Compact.FS.LadXiSeed
import Compact.FS.LadZOm
import Compact.FS.LadZGen
import Compact.FS.LadMahloFam
import Compact.FS.LadDispOm
import Compact.FS.LadFloorIns5

/-! `FloorXiSuccApp5` は空：`Ξ_m(q)` の `q` の加数で `K_m < R < K_m⁺`、`dom R = big σ`、`Ξ_m(q) ≤ σ` なら
`σ = K_m` で `R` は `K_m` を底にした素の背骨。

* `fr_le_of_lt`：`x < R` なら `x` の `R` についての前線の元は `x` 以下。
* `arg_lt_psi`：目標未満の引数は崩壊未満。
* `lt_psi_of_fund0_le`：`R' = Ψ^0_τ(Y')`（`Y' < τ`）は、`R'[0] ≤ B` なら `Ψ^0_τ(B)` 未満。 -/

namespace RTKA.Fund

open Tm W

/-- `x < R` なら `x` の前線（`R` について）の元は `x` 以下 -/
theorem fr_le_of_lt {R : Tm} (hR : WNF R) :
    ∀ (n : Nat) (x : Tm), x.size ≤ n → WNF x → Lt x R → ∀ p, p ∈ fr R x → Le p x := by
  intro n
  induction n with
  | zero =>
    intro x hn
    cases x <;> simp only [Tm.size] at hn <;> omega
  | succ n ih =>
    intro x hn hx hxR p hp
    obtain ⟨s, hs, hps⟩ := (mem_fr_iff hx).mp hp
    have hsF := hx.of_mem_subs (mem_subs_of_mem_summands hs)
    have hsx := summand_le hx hs
    have hsR := lt_of_le_of_ltY hsF hx hR hsx hxR
    have hsn : s.size ≤ n + 1 := Nat.le_trans (size_le_of_mem_subs (mem_subs_of_mem_summands hs)) hn
    have hpF : WNF p := hsF.of_mem_subs (fr_spec hps).1
    suffices h : Le p s from le_transY hpF hsF hx h hsx
    cases s with
    | zero => simp [fr] at hps
    | one => simp [fr] at hps
    | K _ => simp [fr] at hps
    | plus a b =>
      have := (nfl_summands hx).1 _ hs
      cases this.2
    | Om c =>
      rw [fr] at hps
      have hc := hsF.om
      have hcO : Lt c (.Om c) := hc.2.2
      have hcR := lt_transY hc.1 hsF hR hcO hsR
      exact le_transY hpF hc.1 hsF
        (ih c (by simp only [Tm.size] at hsn; omega) hc.1 hcR p hps) (Or.inr hcO)
    | Xi m a =>
      rw [fr, ite_eq_left hsR] at hps
      rw [List.mem_singleton.mp hps]
      exact Or.inl rfl
    | Psi z k a =>
      rw [fr, ite_eq_left hsR] at hps
      rw [List.mem_singleton.mp hps]
      exact Or.inl rfl

/-- 目標未満の引数は崩壊未満 -/
theorem arg_lt_psi {ξ π B : Tm} (hu : WNF (.Psi ξ π B)) (hBπ : Lt B π) : Lt B (.Psi ξ π B) :=
  lt_psi_of_below_tgt hu hu.psi.aF hBπ (WFY.inC_of_ltY _ hu.psi.aF hu.psi.piF hBπ) (FWOrder.k2 hu)

/-- `R' = Ψ^0_τ(Y')`（`Y' < τ`）は、`R'[0] ≤ B`（`B < τ`）なら `Ψ^0_τ(B)` 未満 -/
theorem lt_psi_of_fund0_le {τ Y' B : Tm} (hR : WNF (.Psi .zero τ Y')) (hYτ : Lt Y' τ)
    (hB : WNF (.Psi .zero τ B)) (hBτ : Lt B τ) (hle : Le (fund (.Psi .zero τ Y') .zero) B) :
    Lt (.Psi .zero τ Y') (.Psi .zero τ B) := by
  have hYF := hR.psi.aF
  have hBF := hB.psi.aF
  have hYR := arg_lt_psi hR hYτ
  have hd := dom_psi0_ne hR
  have hYf : Lt Y' (fund (.Psi .zero τ Y') .zero) := by
    refine gap_first hR rfl hd.1 hd.2 (subs_psi_a (self_mem_subs Y')) (ne_of_size_lt ?_) hYR
    simp only [Tm.size]
    omega
  have hfF := fund_wnf hR WNF.zero
  have hBΨ := arg_lt_psi hB hBτ
  refine psi_lt_psi_of_arg hR hB (lt_of_lt_of_leY hYF hfF hBF hYf hle) fun w hw => ?_
  have hwF : WNF w := hYF.of_mem_subs (fr_spec hw).1
  exact lt_transY hwF hBF hB (lt_of_lt_of_leY hwF hfF hBF (fr_lt_fund0 hR hw) hle) hBΨ

/-- 上限未満の共終数なら調整は `0` -/
theorem kAdj_lt {τ ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {σ : Tm}
    (hd : r.dom = .big σ) (hlt : ltB σ ceil = true) : kAdj τ ceil g pre R r = .zero := by
  unfold kAdj
  rw [hd]
  cases σ <;> simp [hlt]

/-- `0` か主要項か標準形なら `(0 + y) # 0 = y` -/
theorem nsum_oadd_zero_self {y : Tm} (hy : isPrincipal y = true ∨ WNF y) :
    nsum (oadd .zero y) .zero = y := by
  rcases hy with hp | hW
  · have hs := summands_principal hp
    have e1 : oadd .zero y = y := by
      unfold oadd
      rw [hs]
      rfl
    rw [e1]
    unfold nsum
    rw [hs]
    show ofSummands (merge [y] []) = y
    rw [merge.eq_2]
    rfl
  · rw [zero_oadd hW, nsum_zero _ hW]

/-- `Ψ^0_{K_m⁺}(Y)`（`Y < K_m⁺`）で `Y` が `0` か後者なら共終数は大きくない -/
theorem dom_psiKp_not_big {m : Nat} {Y : Tm} (hw : WNF (.Psi .zero (succK m) Y)) (hYτ : Lt Y (succK m))
    (hY : Y = .zero ∨ isSucc Y = true) (σ : Tm) : dom (.Psi .zero (succK m) Y) ≠ .big σ := by
  have hw' : WNF (.Psi .zero (.Om (plus (.K m) .one)) Y) := hw
  rw [dom_psi0]
  show (cs (.Om (plus (.K m) .one)) Y).dom ≠ _
  rcases hY with rfl | hs
  · rw [cs_om_zero]
    simp [SeqD.dom]
  · have hYF := hw.psi.aF
    have hτF := hw.psi.piF
    have hp := wnf_psi_om_pred hw' hs
    have hpF := wnf_pred hYF
    have hpτ : Lt (pred Y) (succK m) := lt_transY hpF hYF hτF (pred_lt hYF hs) hYτ
    have hpΨ := arg_lt_psi hp hpτ
    have hnone : splitGtD (.Psi .zero (.Om (plus (.K m) .one)) (pred Y)) (info Y).sums.dropLast = none :=
      splitGtD_none_of_head fun q tl e => by
        have hm : q.1 ∈ summands (pred Y) := by
          rw [summands_pred_sums hYF, e]
          simp
        exact ltB_false_of_le_lt hp (hpF.of_mem_subs (mem_subs_of_mem_summands hm)) hpF
          (summand_le hpF hm) hpΨ
    rw [cs_om_succ_mul hw' hs hnone]
    simp [SeqD.dom]

/-- `Ψ^0_{K_m⁺}(Y)`（`Y` 極限、`Y < K_m⁺`、`Y ∈ C(g, K_m)`、`g ≤ K_m⁺`）の列は素の近似 -/
theorem psiKp_lim_plain {m : Nat} {Y g : Tm} (hm : 1 ≤ m) (hw : WNF (.Psi .zero (succK m) Y))
    (hY0 : Y ≠ .zero) (hs : ¬ isSucc Y = true) (hYτ : Lt Y (succK m)) (hYC : inC Y g (.K m) = true)
    (hgF : WNF g) (hg : Le g (succK m)) :
    ∃ pre R', summands Y = pre ++ [R'] ∧
      cs (succK m) Y = .app (succK m) (.psi0 (succK m)) pre R' (info R').seq .zero
        (kAdj (succK m) (succK m) (.psi0 (succK m)) pre R' (info R').seq) := by
  have hw' : WNF (.Psi .zero (.Om (plus (.K m) .one)) Y) := hw
  have hYF := hw.psi.aF
  have hτF : WNF (.Om (plus (.K m) .one)) := hw.psi.piF
  have hKF := WNF.K' hm
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info Y).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info Y).sums := ⟨_, rfl⟩
  have hr : lastS (info Y).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums Y)
  have hsum : summands Y = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hY0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hYF
  have hRm : R ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hRF := hRN.1
  have hpreN := nfl_append_left hNs
  have hpreF := wnf_ofSummands hpreN
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands Y).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRF hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have hk0 := kAdj_spec (ceil := .Om (plus (.K m) .one)) (g := .psi0 (.Om (plus (.K m) .one))) (pre := pre)
    (r := (info R).seq) hτF hR0 hRF
    fun σ hd => ⟨(seqI_dom_big hRF hd).1.hσF, (seqI_dom_big hRF hd).1.hσle⟩
  generalize hk0e : kAdj (.Om (plus (.K m) .one)) (.Om (plus (.K m) .one)) (.psi0 (.Om (plus (.K m) .one))) pre R
    (info R).seq = k0 at hk0
  obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 (.Om (plus (.K m) .one)) (.Om (plus (.K m) .one)) pre R
    (info R).seq .zero k0
  obtain ⟨hxF, hRx, -⟩ := first_x_spec hRF hd0 hd1 hk0.hF WNF.zero hxd
  have hk'0 : k' = k0 ∨ k' = .zero := by
    rcases hk' with h | ⟨rfl, -, σ, hd⟩
    · exact Or.inl h
    · obtain ⟨hU, hreg⟩ := seqI_dom_big hRF hd
      exact Or.inr (adjCut_om (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 hk0.hF)
  have hk'F : WNF k' := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hF
    · exact WNF.zero
  have hk'R : Lt k' R := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hR
    · exact zero_lt hR0
  have hplain : (mkApp (.Om (plus (.K m) .one)) (.psi0 (.Om (plus (.K m) .one))) (preT (info Y).sums)
      (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero).getD .none =
      .app (.Om (plus (.K m) .one)) (.psi0 (.Om (plus (.K m) .one))) pre R (info R).seq .zero k0 := by
    rw [hr, ← hpre_def, ← hR_def, mkApp_om_plain, hk0e]
    rfl
  have hqF : WNF (.Psi .zero (.Om (plus (.K m) .one)) (combine (.psi0 (.Om (plus (.K m) .one))) pre k' .zero x)) := by
    obtain ⟨hfw, -⟩ := plain_first_wnf hw' hY0 hs (mkApp_om_plain _ _ _ _ _)
    have e : (SeqD.app (.Om (plus (.K m) .one)) (.psi0 (.Om (plus (.K m) .one))) (preT (info Y).sums)
        (lastT (info Y).sums) (lastS (info Y).sums) .zero (kAdj (.Om (plus (.K m) .one)) (.Om (plus (.K m) .one))
          (.psi0 (.Om (plus (.K m) .one))) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums))) =
        .app (.Om (plus (.K m) .one)) (.psi0 (.Om (plus (.K m) .one))) pre R (info R).seq .zero k0 := by
      rw [hr, ← hpre_def, ← hR_def, hk0e]
    rw [e, hx] at hfw
    exact hfw
  have hkx : WNF (oadd k' x) := wnf_oadd hk'F hxF
  have hAF : WNF (oadd (ofSummands pre) (oadd k' x)) := wnf_oadd hpreF hkx
  have hVe : combine (.psi0 (.Om (plus (.K m) .one))) pre k' .zero x = oadd (ofSummands pre) (oadd k' x) := by
    show oadd (ofSummands pre) (nsum (oadd k' x) .zero) = _
    rw [nsum_zero _ hkx]
  have hxR : Lt x R := first_x_lt hRF hd0 hd1 hk0.hF WNF.zero hxd
  have hkxR : Lt (oadd k' x) R := oadd_lt_prin hk'F hxF hRN.2 hk'R hxR
  refine ⟨pre, R, hsum, ?_⟩
  show cs (.Om (plus (.K m) .one)) Y = _
  rw [cs_lim hw' hY0 hs]
  have hs0F : WNF ((mkApp (.Om (plus (.K m) .one)) (.psi0 (.Om (plus (.K m) .one))) (preT (info Y).sums)
      (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero).getD .none).first := by
    rw [hplain, hx]; exact hqF
  rcases limit_out hYF rfl hs0F with h | ⟨p, hp, hle⟩
  · rw [h, hplain, ← hk0e]
    rfl
  · exfalso
    rw [hplain, hx] at hle
    have hpF : WNF p := hYF.of_mem_subs (fr_spec hp).1
    refine not_lt_of_leY hqF hpF hle ?_
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hYF).mp hp
    rw [hsum] at hs'
    rcases List.mem_append.mp hs' with hsp | hsR
    · have hge := ge_of_last hNs hRF hkx hkxR
      have hsumA : summands (oadd (ofSummands pre) (oadd k' x)) = pre ++ summands (oadd k' x) :=
        summands_oadd_le hpreN hkx hge
      have hpA : p ∈ fr (.Om (plus (.K m) .one)) (combine (.psi0 (.Om (plus (.K m) .one))) pre k' .zero x) := by
        rw [hVe]
        exact (mem_fr_iff hAF).mpr ⟨s, by rw [hsumA]; exact List.mem_append_left _ hsp, hps⟩
      exact FWOrder.k2 hqF p hpA
    · rw [List.mem_singleton.mp hsR] at hps
      have hRτ : Lt R (.Om (plus (.K m) .one)) := lt_of_le_of_ltY hRF hYF hτF (summand_le hYF hRm) hYτ
      have hKq : Lt (.K m) (.Psi .zero (.Om (plus (.K m) .one))
          (combine (.psi0 (.Om (plus (.K m) .one))) pre k' .zero x)) := K_lt_psiKp hm hqF
      by_cases hRK : Lt R (.K m)
      · have hpR := fr_le_of_lt hτF R.size R (Nat.le_refl _) hRF hRτ p hps
        exact lt_of_le_of_ltY hpF hRF hqF hpR (lt_transY hRF hKF hqF hRK hKq)
      · rcases le_of_not_ltY hRF hKF hRK with e | hKR
        · rw [← e] at hps
          simp [fr] at hps
        · obtain ⟨⟨Y', hY'⟩, -, -⟩ := between_K_succK hm hRF hRN.2 hKR hRτ
          have hY'' : R = .Psi .zero (.Om (plus (.K m) .one)) Y' := hY'
          have hRC : inC R g (.K m) = true := inC_of_mem_summands hYF hYC hRm
          rw [hY''] at hRC hRF hRτ hps hRx hKR
          have hY'F := hRF.psi.aF
          have hY'g : Lt Y' g := by
            rcases inC_psi_iff.mp hRC with h | ⟨-, -, -, h⟩
            · exact absurd h (Lt.asymmY hKF hRF hKR)
            · exact h
          have hY'τ : Lt Y' (.Om (plus (.K m) .one)) := lt_of_lt_of_leY hY'F hgF hτF hY'g hg
          rw [fr, ite_eq_left hRτ, List.mem_singleton] at hps
          rw [hps]
          have hYe : Y = oadd (ofSummands pre) R := eq_oadd_of_sum hYF hsum
          have hAY : Lt (oadd (ofSummands pre) (oadd k' x)) Y := by
            rw [hYe]
            exact oadd_lt_oadd hpreF hkx hRN.1 hkxR
          have hAτ : Lt (combine (.psi0 (.Om (plus (.K m) .one))) pre k' .zero x) (.Om (plus (.K m) .one)) := by
            rw [hVe]
            exact lt_transY hAF hYF hτF hAY hYτ
          have hfRF := fund_wnf hRF WNF.zero
          refine lt_psi_of_fund0_le hRF hY'τ hqF hAτ ?_
          rw [hVe]
          exact le_transY hfRF hxF hAF hRx
            (le_transY hxF hkx hAF (le_oadd_right hk'F hxF) (le_oadd_right hpreF hkx))

/-- 分類：`Ξ_m(V)` を前線の上界とし、`K_m < R < K_m⁺`、`R ∈ C(g, K_m)`（`g ≤ K_m⁺`）、`dom R = big σ`、`Ξ_m(V) ≤ σ`
    なら `σ = K_m` で `R` は `K_m` を底にした素の背骨 -/
theorem ksp_classify {m : Nat} {V g : Tm} (hm : 1 ≤ m) (hP : WNF (.Xi m V)) (hgF : WNF g)
    (hg : Le g (succK m)) :
    ∀ (n : Nat) (R σ : Tm), R.size ≤ n → WNF R → isPrincipal R = true → Lt (.K m) R → Lt R (succK m) →
      inC R g (.K m) = true → (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m V)) → dom R = .big σ →
      Le (.Xi m V) σ → σ = .K m ∧ PSpine (.K m) R := by
  have hKF := WNF.K' hm
  have hτF := WNF.succK hm
  intro n
  induction n with
  | zero =>
    intro R σ hn
    cases R <;> simp only [Tm.size] at hn <;> omega
  | succ n ih =>
    intro R σ hn hRF hRp hKR hRτ hRC hgood hd hLσ
    obtain ⟨⟨Y, rfl⟩, -, -⟩ := between_K_succK hm hRF hRp hKR hRτ
    have hYF := hRF.psi.aF
    have hYC : inC Y g (.K m) = true ∧ Lt Y g := by
      rcases inC_psi_iff.mp hRC with h | ⟨-, -, h1, h2⟩
      · exact absurd h (Lt.asymmY hKF hRF hKR)
      · exact ⟨h1, h2⟩
    have hYτ : Lt Y (succK m) := lt_of_lt_of_leY hYF hgF hτF hYC.2 hg
    by_cases hY0 : Y = .zero
    · exact absurd hd (dom_psiKp_not_big hRF hYτ (Or.inl hY0) σ)
    by_cases hs : isSucc Y = true
    · exact absurd hd (dom_psiKp_not_big hRF hYτ (Or.inr hs) σ)
    obtain ⟨pre, R', hsum, hcs⟩ := psiKp_lim_plain hm hRF hY0 hs hYτ hYC.1 hgF hg
    have hd' : (info R').seq.dom = .big σ ∧ ltB σ (succK m) = true := by
      have e : dom (.Psi .zero (succK m) Y) = SeqD.dom (.app (succK m) (.psi0 (succK m)) pre R' (info R').seq .zero
          (kAdj (succK m) (succK m) (.psi0 (succK m)) pre R' (info R').seq)) := by
        rw [dom_psi0, hcs]
      rw [hd] at e
      simp only [SeqD.dom] at e
      cases hD : (info R').seq.dom with
      | big σ' =>
        rw [hD] at e
        dsimp only at e
        by_cases hl : ltB σ' (succK m) = true
        · rw [if_pos hl] at e
          cases e
          exact ⟨rfl, hl⟩
        · rw [if_neg hl] at e
          cases e
      | _ => rw [hD] at e; dsimp only at e; cases e
    have hNs : NFL (pre ++ R' :: []) := hsum ▸ nfl_summands hYF
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'N := hNs.1 R' (List.mem_append_right _ List.mem_cons_self)
    have hR'F := hR'N.1
    have hR'τ : Lt R' (succK m) := lt_of_le_of_ltY hR'F hYF hτF (summand_le hYF hR'm) hYτ
    have hdR' : dom R' = .big σ := hd'.1
    have hgood' : ∀ f, f ∈ fr (.K m) R' → Lt f (.Xi m V) := by
      intro f hf
      apply hgood
      have hRK : ¬ Lt (.Psi .zero (succK m) Y) (.K m) := fun h => Lt.asymmY hKF hRF hKR h
      rw [fr, if_neg hRK]
      exact List.mem_append_right _ ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf⟩)
    -- 背骨の段
    have hstep : PSpine (.K m) R' → (∀ ζ, WNF ζ → isPrincipal ((info R').seq.big ζ) = true ∨
        WNF ((info R').seq.big ζ)) → σ = .K m → σ = .K m ∧ PSpine (.K m) (.Psi .zero (succK m) Y) := by
      intro hsp hy hσ
      subst hσ
      refine ⟨rfl, PSpine.psi hsum (WFY.K_lt_succK hm) hd (fun ζ hζ => ?_) hsp⟩
      show (cs (succK m) Y).big ζ = _
      rw [hcs, kAdj_lt hd'.1 hd'.2]
      show Tm.Psi .zero (succK m) (oadd (ofSummands pre) (nsum (oadd .zero ((info R').seq.big ζ)) .zero)) = _
      rw [nsum_oadd_zero_self (hy ζ hζ)]
    by_cases hR'K : Lt R' (.K m)
    · exfalso
      have hσle := (seqI_dom_big hR'F hdR').1.hσle
      have hσF := (seqI_dom_big hR'F hdR').1.hσF
      obtain ⟨f, hf, hLf⟩ := front_ge_xi hP hR'F (le_transY hP hσF hR'F hLσ hσle) hR'K
      have hfF : WNF f := hR'F.of_mem_subs (fr_spec hf).1
      exact not_lt_of_leY hP hfF hLf (hgood' f hf)
    rcases le_of_not_ltY hR'F hKF hR'K with e | hKR'
    · subst e
      have hσ : σ = .K m := by
        rw [dom_K] at hdR'
        cases hdR'
        rfl
      exact hstep PSpine.base (fun ζ hζ => Or.inr (by rw [info_K_big]; exact wnf_oadd (wnf_base_K m) hζ)) hσ
    · have hsz : R'.size ≤ n := by
        have h1 := size_le_of_mem_subs (mem_subs_of_mem_summands hR'm)
        simp only [Tm.size] at hn
        omega
      have hR'C : inC R' g (.K m) = true := inC_of_mem_summands hYF hYC.1 hR'm
      obtain ⟨hσ, hsp⟩ := ih R' σ hsz hR'F hR'N.2 hKR' hR'τ hR'C hgood' hdR' hLσ
      have hR'ne : R' ≠ .K m := fun e => by rw [e] at hKR'; exact Lt.irrefl _ hKR'
      exact hstep hsp (fun ζ hζ => Or.inl (hsp.prinK hR'ne hζ)) hσ

/-- `FloorXiSuccApp5` は空（`σ = K_m` で素の背骨の場合しか起きない） -/
theorem floorXiSuccApp5_holds : FloorXiSuccApp5 := by
  intro m q pre R σ ht h1 hq hsp hRK hdR hl hk
  exfalso
  apply hk
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  obtain ⟨⟨rest, hsum⟩, -, hleB⟩ := split_pos hq hsp
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRN := (nfl_summands hqF).1 R hRm
  have hRF := hRN.1
  have hπR : Le (.Xi m q) R := le_of_ne_gtY hρ hRF (leB_iff.mp hleB)
  have hR1 : R ≠ .one := fun e => by
    rw [e] at hπR
    rcases hπR with e' | h
    · cases e'
    · have := lt_oneY hρ h
      cases this
  have hy₁ := wnf_xi_pred_of hρ hq h1
  have hpF := hy₁.xi.2.1
  have hKR : Lt (.K m) R := by
    have hKR' : Le (.K m) R := by
      refine le_of_not_ltY hRF hKF fun hRK' => ?_
      obtain ⟨f, hf, hPf⟩ := front_ge_xi hρ hRF hπR hRK'
      have hfq : f ∈ fr (.K m) q := (mem_fr_iff hqF).mpr ⟨R, hRm, hf⟩
      exact not_lt_of_leY hρ (hqF.of_mem_subs (fr_spec hfq).1) hPf (FWOrder.k2x hρ f hfq)
    rcases hKR' with e | h
    · exact absurd e.symm hRK
    · exact h
  have hrest : rest ≠ [] := fun e => by
    rw [e] at hsum
    have h2 : (summands q).getLast? = some .one := by simpa [isSucc] using hq
    rw [hsum] at h2
    simp at h2
    exact hR1 h2
  have hsp' : summands (pred q) = pre ++ R :: rest.dropLast := by
    unfold pred
    rw [summands_ofSummands _ (fun s hs => nfl_principal (nfl_summands hqF) s (List.dropLast_subset _ hs)), hsum,
      List.dropLast_append_cons, List.dropLast_cons_of_ne_nil hrest]
  have hRp : Le R (pred q) :=
    summand_le hpF (by rw [hsp']; exact List.mem_append_right _ List.mem_cons_self)
  have hqS : Le q (succK m) := le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1
  have hRS : Lt R (succK m) := lt_of_le_of_ltY hRF hpF (WNF.succK hm) hRp
    (lt_of_lt_of_leY hpF hqF (WNF.succK hm) (pred_lt hqF hq) hqS)
  have hRC : inC R q (.K m) = true := inC_of_mem_summands hqF hρ.xi.2.2.2.2 hRm
  have hgood : ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m q) := fun f hf =>
    FWOrder.k2x hρ f ((mem_fr_iff hqF).mpr ⟨R, hRm, hf⟩)
  have hσF := (seqI_dom_big hRF hdR).1.hσF
  have hLσ : Le (.Xi m q) σ := le_of_not_ltY hσF hρ fun h => by rw [ltB_iff.mpr h] at hl; cases hl
  exact ksp_classify hm hρ hqF hqS R.size R σ (Nat.le_refl _) hRF hRN.2 hKR hRS hRC hgood hdR hLσ

/-- 全体の帰着（`FloorXiSuccApp5` を証明した後の 8 個の葉） -/
theorem ladderLB_of_leaves89 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves88 hI hD hS hSA hSD hSI floorXiSuccApp5_holds hFL hFM

/-- `Ξ_m(q)` の `q` の加数 `R`（`R ≠ K_m, K_m⁺`）の共終数 `σ` が `Ξ_m(q)` 以上なら、`σ = K_m` で `R` は素の背骨 -/
theorem ksp_of_summand {m : Nat} {q R σ : Tm} (hρ : WNF (.Xi m q)) (hRm : R ∈ summands q) (hRK : R ≠ .K m)
    (hRS' : R ≠ succK m) (hdR : dom R = .big σ) (hl : ltB σ (.Xi m q) = false) :
    σ = .K m ∧ PSpine (.K m) R := by
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  have hRN := (nfl_summands hqF).1 R hRm
  have hRF := hRN.1
  have hσF := (seqI_dom_big hRF hdR).1.hσF
  have hσR := (seqI_dom_big hRF hdR).1.hσle
  have hLσ : Le (.Xi m q) σ := le_of_not_ltY hσF hρ fun h => by rw [ltB_iff.mpr h] at hl; cases hl
  have hπR : Le (.Xi m q) R := le_transY hρ hσF hRF hLσ hσR
  have hKR : Lt (.K m) R := by
    have hKR' : Le (.K m) R := by
      refine le_of_not_ltY hRF hKF fun hRK' => ?_
      obtain ⟨f, hf, hPf⟩ := front_ge_xi hρ hRF hπR hRK'
      have hfq : f ∈ fr (.K m) q := (mem_fr_iff hqF).mpr ⟨R, hRm, hf⟩
      exact not_lt_of_leY hρ (hqF.of_mem_subs (fr_spec hfq).1) hPf (FWOrder.k2x hρ f hfq)
    rcases hKR' with e | h
    · exact absurd e.symm hRK
    · exact h
  have hqS : Le q (succK m) := le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1
  have hRS : Lt R (succK m) := by
    rcases le_transY hRF hqF (WNF.succK hm) (summand_le hqF hRm) hqS with e | h
    · exact absurd e hRS'
    · exact h
  have hRC : inC R q (.K m) = true := inC_of_mem_summands hqF hρ.xi.2.2.2.2 hRm
  have hgood : ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m q) := fun f hf =>
    FWOrder.k2x hρ f ((mem_fr_iff hqF).mpr ⟨R, hRm, hf⟩)
  exact ksp_classify hm hρ hqF hqS R.size R σ (Nat.le_refl _) hRF hRN.2 hKR hRS hRC hgood hdR hLσ

/-- 底の場合（`q` 極限）の残り：`FloorXiLimRest6` から対角化の場合（空）を除いたもの -/
def FloorXiLimRest7 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) →
    (∃ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p ∧ Lt (s0X (.Xi m q) m q).first p ∧
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) ∧
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p ∧
      ¬ (∃ V, p = .Xi m V ∧ summands q = pre₂ ++ [R₂, .Xi m V] ∧ (dom R₂ = .omega ∨ R₂ = .K m))) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest6_of (h : FloorXiLimRest7) : FloorXiLimRest6 := by
  intro m q pre R ht hs hsum hIH hc
  rcases hc with ⟨σ, hdR, hl, hRK, hRS, hk, -⟩ | hc
  · have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    exact absurd (ksp_of_summand ht.psi.piF hRm hRK hRS hdR hl) hk
  · exact h m q pre R ht hs hsum hIH hc

/-- 全体の帰着（`FloorXiLimRest6` の対角化の場合を除いた後の 8 個の葉） -/
theorem ladderLB_of_leaves90 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest7) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves89 hI hD hS hSA hSD hSI (floorXiLimRest6_of hFL) hFM

end RTKA.Fund
