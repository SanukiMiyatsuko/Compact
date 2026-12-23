import Compact.FS.LadKeepFr56

/-!
# 前線の保存（57）：種つき近似のずらし

種 `p` を共終数 `K_n` の加数 `R'` に挿入した近似を K の正準な塔で一つずらした列でも、前線は保たれる：
1 番目の近似 `Ψ^0_π(pre ⊕ (c + R'[γ₁]) # p)`、または塔の始点が種のとき `Ψ^0_π(pre ⊕ (c + R'[γ₁]))`
（`γ₁ = Ξ_n(pre ⊕ R'[p])` が種の前線を持つ）。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 前線の保存の核：0 番目の近似が `Ψ^0_π(pre ⊕ Y)` で、`Y < R'` が `R'` と後ろの加数の前線を持つ -/
theorem keptFr_core {m : Nat} {π X R' Y : Tm} {pre' rest : List Tm}
    (hRF : WNF (.Psi .zero π X))
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hsumR : summands X = pre' ++ R' :: rest) (hYF : WNF Y) (hYR : Lt Y R')
    (hR0e : (info (.Psi .zero π X)).seq.nat 0 = .Psi .zero π (oadd (ofSummands pre') Y))
    (hRY : ∀ f, f ∈ fr (.K m) R' → f ∈ fr (.K m) Y)
    (hrestY : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) Y) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') → summands Y = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hYF hYR s hd r hs' e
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
    exact fr_oadd_of_left hpreF hYF hkeep hpre'
  rcases List.mem_cons.mp hs' with hs' | hs'
  · subst hs'
    exact fr_oadd_of_right hpreF hYF (hRY f hfs)
  · exact fr_oadd_of_right hpreF hYF (hrestY s hs' f hfs)

/-- 種つき近似のずらしでは前線が保たれる -/
theorem keptFr_seeded_shift {m : Nat} {π X p R' : Tm} {pre' : List Tm} {r' s t : SeqD} (hm : 1 ≤ m)
    (hBK : ∀ L, BigKeepKAt L) (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hp : maxL (frB π X) = some p) (hsp : splitGtD p (info X).sums = some (pre', R', r'))
    (hmk : mkApp π (.psi0 π) pre' R' r' p .zero = some s) (he : (info (.Psi .zero π X)).seq = s)
    (hst : s = .shift t) :
    KeptFr m (.Psi .zero π X) := by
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
    (fun e => by rw [e] at hR'p; cases hR'p) hR'F
    fun σ hd => ⟨(seqI_dom_big hR'F hd).1.hσF, (seqI_dom_big hR'F hd).1.hσle⟩
  obtain ⟨c, adj, -, -, ⟨hse, -⟩ | ⟨hse, hcsv⟩⟩ :=
    mkApp_psi (genPsi0 π) hRF hsum S hR'1 hx0F hx0R hk hmk
  · rw [hse] at hst; cases hst
  obtain ⟨n, hdn, hlt, hcan, -⟩ := canonSecond_spec hcsv
  have hdR : dom R' = .big (.K n) := hdn
  obtain ⟨hU, -⟩ := seqI_dom_big hR'F hdR
  have hRG : BigGap R' (.K n) (info R').seq := by
    have h := seqI_all R' hR'F
    unfold SeqI at h
    rw [hdn] at h
    exact h.2.1 hR'p
  have hn : 1 ≤ n := hU.hσF.k
  have hKnF := WNF.K' hn
  have hπKn : Lt π (.K n) := by
    have hle : Le π (.K n) := le_of_not_ltY hKnF hπF fun h => by rw [ltB_iff.mpr h] at hlt; cases hlt
    rcases hle with e | h
    · exfalso
      have ht := hRF.psi.tgt
      rw [e] at ht
      rcases ht with ⟨c', h', -⟩ | ⟨m', q, h'⟩ | ⟨ζ, κ, b, h', -⟩ <;> cases h'
    · exact h
  have hpKn : Lt p (.K n) := lt_transY hpF hπF hKnF hpπ hπKn
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  obtain ⟨hGF, hGK, -⟩ := start_spec (T := oadd (ofSummands pre') R') (gn := .psi0 π) hn adj.hF hpF
  have hT : Lt (oadd (ofSummands pre') R') (succK n) := by
    rw [canonK_psi (genPsi0 π)] at hcan
    have h1 : ¬ leB (succK n) (oadd (ofSummands pre') R') = true := by
      intro h
      have h2 : kOld n pre' R' = true := h
      rw [h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hn) (wnf_oadd hpreF hR'F) ?_
    rw [leB_iff] at h1
    simpa using h1
  have H : KCanon n X pre' rest R' (info R').seq (kStart n (oadd (ofSummands pre') R') (.psi0 π) c p) :=
    ⟨hn, hXF, inC_mono_d hπF hKnF (Or.inr hπKn) hXF hRF.psi.Ca, hsum, ⟨hU, hRG⟩, hT, hGF, hGK⟩
  have hx1F := H.x_F 1
  have hx1R := H.hxR (H.tower 1).1 (H.tower 1).2
  have hkx : WNF (oadd c ((info R').seq.big (kTow n pre' (info R').seq
      (kStart n (oadd (ofSummands pre') R') (.psi0 π) c p) 1))) := wnf_oadd adj.hF hx1F
  have hkxR := oadd_lt_prin adj.hF hx1F hR'p adj.hR hx1R
  have hKmn : Lt (.K m) (.K n) :=
    lt_transY hKF hπF hKnF (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)) hπKn
  have hLk : ∀ f, f ∈ fr (.K m) R' → f ∈ fr (.K m) (oadd c ((info R').seq.big (kTow n pre' (info R').seq
      (kStart n (oadd (ofSummands pre') R') (.psi0 π) c p) 1))) := fun f hf =>
    fr_oadd_of_right adj.hF hx1F (hBK R' m n _ hm hR'F hdR hKmn (H.tower 1).1 (H.tower 1).2 f (Or.inl hf))
  have hnat : ∀ P', seedN π (.K n) (.psi0 π) pre' R' (info R').seq c p = P' →
      (info (.Psi .zero π X)).seq.nat 0 = .Psi .zero π (oadd (ofSummands pre') (nsum (oadd c ((info R').seq.big
        (kTow n pre' (info R').seq (kStart n (oadd (ofSummands pre') R') (.psi0 π) c p) 1))) P')) := by
    intro P' hP'
    rw [he, hse]
    show (SeqD.app π (.psi0 π) pre' R' (info R').seq p c).nat (0 + 1) = _
    rw [app_nat_bigS hdn hlt (0 + 1) (Or.inr (Nat.succ_ne_zero 0)), gam_canon hcan, argOf_canon hcan, hP']
    rfl
  rcases seedN_cases π (.K n) (.psi0 π) pre' R' (info R').seq c p with hsN | hsN
  · -- 種を足す：`pre ⊕ (c + R'[γ₁]) # p`
    have hyF := wnf_nsum hkx hpF
    have hyR := nsum_lt_prin hkx hpF hR'p hkxR hpR
    exact keptFr_core hRF hRK hR0 hsum hyF hyR (hnat p hsN)
      (fun f hf => fr_nsum_of_left hkx hpF (hLk f hf))
      (fun s hs f hf => fr_nsum_of_right hkx hpF (hrest rest hsum m s hs f hf))
  · -- 種を足さない：塔の始点が種そのもの
    have hG : kStart n (oadd (ofSummands pre') R') (.psi0 π) c p = p := by
      unfold seedN at hsN
      split at hsN
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have h0 := gam_canon (τ := π) (c := c) (P := p) (r := (info R').seq) hcan 0
        rw [hc.2] at h0
        exact h0.symm
      · exact absurd hsN hp0
    have hyR : Lt (nsum (oadd c ((info R').seq.big (kTow n pre' (info R').seq
        (kStart n (oadd (ofSummands pre') R') (.psi0 π) c p) 1))) .zero) R' := by
      rw [nsum_zero _ hkx]; exact hkxR
    have hyF := wnf_nsum hkx WNF.zero
    -- `γ₁ = Ξ_n(pre ⊕ R'[p])` は種の前線を持つ
    have hbF : WNF ((info R').seq.big p) := (hU.good.1 p hpF hpKn).1
    have hbR : Lt ((info R').seq.big p) R' := (hU.good.1 p hpF hpKn).2
    have hδF := wnf_oadd hpreF hbF
    have hδT : Lt (oadd (ofSummands pre') ((info R').seq.big p)) (oadd (ofSummands pre') R') :=
      oadd_lt_oadd hpreF hbF hR'F hbR
    have hb0 : (info R').seq.big p ≠ .zero := by
      intro e
      have hall := hU.pos p hpF hpKn e
      have hKR : Tm.K n = R' := hall _ hU.hσs
      have h2 : (info R').seq.big p = oadd (base (.K n)) p := by rw [← hKR]; rfl
      rw [h2] at e
      exact hp0 (eq_zero_of_le_zero' (e ▸ le_oadd_right (wnf_base_K n) hpF))
    have hδ0 : oadd (ofSummands pre') ((info R').seq.big p) ≠ .zero := fun e =>
      hb0 (eq_zero_of_le_zero' (e ▸ le_oadd_right hpreF hbF))
    have hγ1 : kTow n pre' (info R').seq (kStart n (oadd (ofSummands pre') R') (.psi0 π) c p) 1 =
        .Xi n (oadd (ofSummands pre') ((info R').seq.big p)) := by
      rw [hG]
      show col (.K n) (oadd (ofSummands pre') ((info R').seq.big p)) 0 = _
      have hle : leB (oadd (ofSummands pre') ((info R').seq.big p)) (succK n) = true :=
        leB_iff.mpr (ne_gt_of_le (Or.inr (lt_transY hδF (wnf_oadd hpreF hR'F) (WNF.succK hn) hδT hT)))
      simp only [col, hδ0, hle, if_false, if_true]
    have hγF := (H.tower 1).1
    rw [hγ1] at hγF
    have hmn : m + 1 ≤ n := by
      have := (lt_K_iffY hKF hn).mp hKmn
      simpa [lev] using this
    have hKγ : ¬ Lt (.Xi n (oadd (ofSummands pre') ((info R').seq.big p))) (.K m) :=
      fun h => Lt.asymmY hKF hγF (K_lt_xi hγF hmn) h
    have hpγ : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) (kTow n pre' (info R').seq
        (kStart n (oadd (ofSummands pre') R') (.psi0 π) c p) 1) := by
      intro f hf
      rw [hγ1, fr, if_neg hKγ]
      exact fr_oadd_of_right hpreF hbF (hBK R' m n p hm hR'F hdR hKmn hpF hpKn f (Or.inr hf))
    exact keptFr_core hRF hRK hR0 hsum hyF hyR (hnat .zero hsN)
      (fun f hf => by rw [nsum_zero _ hkx]; exact hLk f hf)
      (fun s hs f hf => by
        rw [nsum_zero _ hkx]
        exact fr_oadd_of_right adj.hF hx1F (hBK R' m n _ hm hR'F hdR hKmn (H.tower 1).1 (H.tower 1).2 f
          (Or.inr (hpγ f (hrest rest hsum m s hs f hf)))))

/-- `LimResid3` の 2・3・5 つ目 -/
def LimResid4 (m : Nat) (π X : Tm) : Prop :=
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagSeed π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ p s, maxL (frB π X) = some p ∧ idxOK π p = true ∧ DeadInfo π X p ∧
      mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s ∧
      (info (.Psi .zero π X)).seq = s ∧
      ¬ (dom (lastT (info X).sums) = .omega ∧
        (∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p) ∧
        ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧
          s = .app π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (info (lastT (info X).sums)).seq .zero c))

/-- 葉：極限の引数で `LimResid4` の形では前線が保たれる -/
def LimResid4Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid4 m π X → KeptFr m (.Psi .zero π X)

theorem limResid3Kept_of (hBK : ∀ L, BigKeepKAt L) (h : LimResid4Kept) : LimResid3Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  rcases hr with hr | hr | ⟨p, pre', R', r', s, t, hp, hsp, hmk, he, hst⟩ | hr
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inl hr)
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inr (Or.inl hr))
  · exact keptFr_seeded_shift hm hBK hRF hd hX hs hRK hR0 hp hsp hmk he hst
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inr (Or.inr hr))

theorem ladderLB_of_leaves177 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid2Kept) (hLR : LimResid4Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves176 hI hD hS hSA hSD hSI hFL hLS (limResid3Kept_of (bigKeepK_of_21 hBK) hLR) hB hBK hFM

end RTKA.Fund
