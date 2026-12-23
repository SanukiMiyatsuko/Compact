import Compact.FS.LadKeepFr48

/-!
# 前線の保存（49）：極限の引数の素の近似を K の対角化で一つずらした場合

`Ψ^0_π(X)`（`X` 極限）の列が素の近似 `mkApp …` のずらし `shift (app …)` なら、
1 番目の近似 `Ψ^0_π(pre ⊕ (c + L[γ₁]))` に前線が残る（`L` の前線は `BigKeepKAt` で `L[γ₁]` に残る）。
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem keptFr_plain_shift {m : Nat} {π X : Tm} (hm' : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hw : WNF (.Psi .zero π X)) (hW0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hR0K : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m)) {s0 t : SeqD}
    (h0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0)
    (he : (info (.Psi .zero π X)).seq = s0) (hsh : s0 = .shift t) :
    KeptFr m (.Psi .zero π X) := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  have hKmF : WNF (.K m) := WNF.K' hm'
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info X).sums := ⟨_, rfl⟩
  have hr : lastS (info X).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hW0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands X).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  rw [← hpre_def, ← hR_def, hr] at h0
  have hRI := seqI_all R hRN.1
  obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
  have hk := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  have hsum' : summands X = pre ++ R :: [] := hsum
  obtain ⟨c, adj, -, -, ⟨rfl, -⟩ | ⟨rfl, hcsv⟩⟩ :=
    mkApp_psi (genPsi0 π) hw hsum' (seed_zero hw.psi.tgt.ne_zero hR0) hR1 hx0F hx0R hk h0
  · cases hsh
  obtain ⟨n, hd, hlt, hcan, -⟩ := canonSecond_spec hcsv
  obtain ⟨hU, -⟩ := seqI_dom_big hRN.1 hd
  have hRG : BigGap R (.K n) (info R).seq := by
    have h := seqI_all R hRN.1
    unfold SeqI at h
    rw [hd] at h
    exact h.2.1 hRN.2
  have hn : 1 ≤ n := hU.hσF.k
  have hKF := WNF.K' hn
  have hπK : Lt π (.K n) := by
    have hle : Le π (.K n) := le_of_not_ltY hKF hπ fun h => by rw [ltB_iff.mpr h] at hlt; cases hlt
    rcases hle with e | h
    · exfalso
      have ht := hw.psi.tgt
      rw [e] at ht
      rcases ht with ⟨c', h', -⟩ | ⟨m', q, h'⟩ | ⟨ζ, κ, b, h', -⟩ <;> cases h'
    · exact h
  obtain ⟨hGF, hGK, -⟩ := start_spec hn adj.hF WNF.zero
  have hpreF := wnf_ofSummands (nfl_append_left hNs)
  have hT : Lt (oadd (ofSummands pre) R) (succK n) := by
    rw [canonK_psi (genPsi0 π)] at hcan
    have h1 : ¬ leB (succK n) (oadd (ofSummands pre) R) = true := by
      intro h
      have h2 : kOld n pre R = true := h
      rw [h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hn) (wnf_oadd hpreF hRN.1) ?_
    rw [leB_iff] at h1
    simpa using h1
  have H : KCanon n X pre [] R (info R).seq (kStart n (oadd (ofSummands pre) R) (.psi0 π) c .zero) :=
    ⟨hn, hWF, inC_mono_d hπ hKF (Or.inr hπK) hWF hw.psi.Ca, hsum', ⟨hU, hRG⟩, hT, hGF, hGK⟩
  have hx1F := H.x_F 1
  have hx1R : Lt ((info R).seq.big (kTow n pre (info R).seq (kStart n (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) R :=
    H.hxR (H.tower 1).1 (H.tower 1).2
  have hkx : WNF (oadd c ((info R).seq.big (kTow n pre (info R).seq (kStart n (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1))) :=
    wnf_oadd adj.hF hx1F
  have hfirst : (SeqD.shift (.app π (.psi0 π) pre R (info R).seq .zero c)).nat 0 =
      .Psi .zero π (oadd (ofSummands pre)
        (oadd c ((info R).seq.big (kTow n pre (info R).seq (kStart n (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)))) := by
    show (SeqD.app π (.psi0 π) pre R (info R).seq .zero c).nat (0 + 1) = _
    rw [app_nat_bigS hd hlt (0 + 1) (Or.inr (Nat.succ_ne_zero 0)), gam_canon hcan, argOf_canon hcan,
      seedN_zero]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c _) .zero)) = _
    rw [nsum_zero _ hkx]
  rw [he, hfirst] at hR0K
  have hKmn : Lt (.K m) (.K n) :=
    lt_transY hKmF hπ hKF (lt_of_le_of_ltY hKmF hw hπ (le_of_not_ltY hw hKmF hRK) (lt_psi_targetY hw)) hπK
  have hLk : ∀ f, f ∈ fr (.K m) R → f ∈ fr (.K m)
      ((info R).seq.big (kTow n pre (info R).seq (kStart n (oadd (ofSummands pre) R) (.psi0 π) c .zero) 1)) :=
    fun f hf => hBK R m n _ hm' hRN.1 hd hKmn (H.tower 1).1 (H.tower 1).2 f (Or.inl hf)
  intro f hf
  rw [he, hfirst]
  refine (mem_fr_psi0_K hR0K).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (fr_keep_core hWF hsum hRN.1 adj.hF hx1F (oadd_lt_prin adj.hF hx1F hRN.2 adj.hR hx1R) hLk hf)

/-- 葉：`LostFrPsiRest36` から、極限の引数の素の近似のずらしを除いたもの -/
def LostFrPsiRest37 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ False) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          splitGtD p (info ζ).sums = none)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        ((p = lastT (info X).sums ∧ ∀ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') →
          idxOK π p = true ∨ dom R' ≠ .omega ∨ mkApp π (.psi0 π) pre' R' r' p .zero = none) ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    (∀ p, summands X = [p] → maxL (frB π X) = some p →
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = true →
      ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = .Psi .zero π (fund p .zero) → WNF (.Psi .zero π (fund p .zero)) → False) →
    (∀ s0 t, ¬ isSucc X = true →
      mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0 →
      (info (.Psi .zero π X)).seq = s0 → s0 = .shift t → False) →
    KeptOr m π X

theorem rest36_of_rest37 (hBK : ∀ L, BigKeepKAt L) (h : LostFrPsiRest37) : LostFrPsiRest36 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  by_cases hc : ∃ s0 t, ¬ isSucc X = true ∧
      mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0 ∧
      (info (.Psi .zero π X)).seq = s0 ∧ s0 = .shift t
  · obtain ⟨s0, t, hs, h0, he, hsh⟩ := hc
    exact Or.inl (keptFr_plain_shift hm hBK hRF hX hs hRK hR0 h0 he hsh)
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      fun s0 t hs h0 he hsh => hc ⟨s0, t, hs, h0, he, hsh⟩

theorem bigKeepK_of_21 (hBK : BigKeepKRest21) : ∀ L, BigKeepKAt L :=
  bigKeepK_all (bigKeepKRest_of_2 (bigKeepKRest2_of_3 (bigKeepKRest3_of_4 (bigKeepKRest4_of_5 (bigKeepKRest5_of_6 (bigKeepKRest6_of_7 (bigKeepKRest7_of_8 (bigKeepKRest8_of_9 (bigKeepKRest9_of_10 (bigKeepKRest10_of_12 (bigKeepKRest12_of_13 (bigKeepKRest13_of_14 (bigKeepKRest14_of_15 (bigKeepKRest15_of_16 (bigKeepKRest16_of_17 (bigKeepKRest17_of_18 (bigKeepKRest18_of_19 (bigKeepKRest19_of_20 (bigKeepKRest20_of_21 hBK)))))))))))))))))))

theorem ladderLB_of_leaves169 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest37) (hB : BigKeepRest23) (hBK : BigKeepKRest21)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves168 hI hD hS hSA hSD hSI hFL (rest36_of_rest37 (bigKeepK_of_21 hBK) hLP) hB hBK hFM

end RTKA.Fund
