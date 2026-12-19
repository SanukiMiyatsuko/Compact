import Compact.FS.LadKeepFr15

/-! 調整 `c`（`c < L`）つきの素の対角化：前線は保たれる（極限の引数・`BigKeepAt` の崩壊の両方）。 -/

namespace RTKA.Fund

open Tm W

/-- 種 0 で切らない対角化の添字の始点は 0 -/
theorem gam0_of_cut {τ σ c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD}
    (hcut : startCut τ σ g pre R r c .zero = false) : gam τ σ g pre R r c .zero 0 = .zero := by
  by_cases h : (canonK σ g pre R || outsideMode τ σ g pre R) = true
  · unfold startCut at hcut
    rw [h, Bool.true_and] at hcut
    simpa using hcut
  · have h1 : canonK σ g pre R = false := by
      cases e : canonK σ g pre R <;> simp_all
    have h2 : outsideMode τ σ g pre R = false := by
      cases e : outsideMode τ σ g pre R <;> simp_all
    unfold gam
    rw [h1, h2]
    simp only [Bool.false_eq_true, ite_false]
    cases σ <;> (try rfl) <;> cases seedOut g <;> rfl

/-- 種 0 の ψ への対角化の 0 番目：調整は `c` か `adjCut` -/
theorem nat0_psi0_adj {π σ c : Tm} {pre : List Tm} {L : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hlt : ltB σ π = false) :
    ∃ k', (k' = c ∨ k' = adjCut (.psi0 π) pre .zero (r.big .zero) c) ∧
      (SeqD.app π (.psi0 π) pre L r .zero c).nat 0 = .Psi .zero π (combine (.psi0 π) pre k' .zero (r.big .zero)) := by
  cases hcut : startCut π σ (.psi0 π) pre L r c .zero with
  | false =>
    refine ⟨c, Or.inl rfl, ?_⟩
    rw [app_nat_big hd hlt 0 (Or.inl hcut), gam0_of_cut hcut, argOf_zeroP]
    rfl
  | true => exact ⟨_, Or.inr rfl, app_nat_cut hd hlt hcut⟩

/-- 調整 `k'` と `x` の和は、主要項 `L` 未満 -/
theorem adj_lt_prin {π c x L : Tm} {pre : List Tm} (hπF : WNF π) (hcF : WNF c) (hxF : WNF x)
    (hLF : WNF L) (hLp : isPrincipal L = true) (hcL : Lt c L) (hxL : Lt x L) {k' : Tm}
    (hk : k' = c ∨ k' = adjCut (.psi0 π) pre .zero x c) : WNF k' ∧ Lt (oadd k' x) L := by
  have hcx : Lt (oadd c x) L := oadd_lt_prin hcF hxF hLp hcL hxL
  rcases hk with rfl | rfl
  · exact ⟨hcF, hcx⟩
  · refine ⟨wnf_adjCut (genPsi0 π) hπF hcF, ?_⟩
    unfold adjCut
    have haF := wnf_adj0 (pre := pre) (P := .zero) (x := x) (genPsi0 π) hπF
    by_cases hle : leB (oadd (adj0 (.psi0 π) pre .zero x) x) (oadd c x) = true
    · rw [ite_eq_left hle]
      exact lt_of_le_of_ltY (wnf_oadd haF hxF) (wnf_oadd hcF hxF) hLF
        (le_of_ne_gtY (wnf_oadd haF hxF) (wnf_oadd hcF hxF) (leB_iff.mp hle)) hcx
    · rw [ite_eq_right hle]; exact hcx

/-- 前線の核心：`X = pre ++ [L]`、`y < L`、`L` の前線が `x` に残り `x` が `y` の右端なら、`X` の前線は `pre ⊕ y` に残る -/
theorem fr_keep_core {m : Nat} {X L k' x f : Tm} {pre : List Tm} (hXF : WNF X) (hsum : summands X = pre ++ [L])
    (hLF : WNF L) (hkF : WNF k') (hxF : WNF x) (hyL : Lt (oadd k' x) L)
    (hL : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) x) (hf : f ∈ fr (.K m) X) :
    f ∈ fr (.K m) (oadd (ofSummands pre) (oadd k' x)) := by
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hyF := wnf_oadd hkF hxF
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hyF (keep_of_lt hXF hsum hLF hyF hyL) hpre'
  · rw [List.mem_singleton] at hs'; subst hs'
    exact fr_oadd_of_right hpreF hyF (fr_oadd_of_right hkF hxF (hL f hfs))


/-- 極限の引数で最後の加数が対角化型の、調整 `c < L` つきの素の対角化では、前線は保たれる -/
theorem keptFr_big_adj {m : Nat} {π X σ c : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X)) (hX : X ≠ .zero)
    (hd : dom (.Psi .zero π X) = .omega) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hdL : dom (lastT (info X).sums) = .big σ) (hB : BigKeepAt (lastT (info X).sums))
    (hcF : WNF c) (hcL : Lt c (lastT (info X).sums))
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info X).sums := ⟨_, rfl⟩
  have hrs : lastS (info X).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hX
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hB hdL hcL
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hXF L hLm
  have hσF := dom_big_wnf hLF hdL
  have hdr : (info L).seq.dom = .big σ := hdL
  have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
  have hl : ltB σ π = false := by
    cases h : ltB σ π with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  obtain ⟨k', hk, hnat⟩ := nat0_psi0_adj (L := L) (c := c) (pre := pre) hdr hl
  obtain ⟨hkF, hyL⟩ := adj_lt_prin hπF hcF hbF hLF hLp hcL hbL hk
  have hR0e : (info (.Psi .zero π X)).seq.nat 0 =
      .Psi .zero π (oadd (ofSummands pre) (oadd k' ((info L).seq.big .zero))) := by
    rw [he, hnat]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd k' ((info L).seq.big .zero)) .zero)) = _
    rw [nsum_zero _ (wnf_oadd hkF hbF)]
  rw [hR0e] at hR0
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi0_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (fr_keep_core hXF hsum hLF hkF hbF hyL (fun f hf => hB m σ hm hLF hdL hKσ f hf) hf)

/-- 調整 `c < L` つきの素の対角化の崩壊：最後の加数で成り立てば崩壊でも成り立つ -/
theorem bigKeep_psi0_adj {π X c : Tm} (hIH : BigKeepAt (lastT (info X).sums)) (hcF : WNF c)
    (hcL : Lt c (lastT (info X).sums))
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) :
    BigKeepAt (.Psi .zero π X) := by
  intro m σ hm hLF hd hKσ f hf
  have hXF := hLF.psi.aF
  have hπF := hLF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  have hrd : (lastS (info X).sums).dom = .big σ ∧ ltB σ π = true := by
    rw [he] at hd'
    revert hd'
    simp only [SeqD.dom]
    cases (lastS (info X).sums).dom with
    | big σ' =>
      cases h : ltB σ' π with
      | true => intro e; dsimp only at e; rw [h] at e; simp only [↓reduceIte] at e; cases e; exact ⟨rfl, h⟩
      | false => intro e; dsimp only at e; rw [h] at e; simp at e
    | _ => intro e; cases e
  have hX : X ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info X).sums := ⟨_, rfl⟩
  have hrs : lastS (info X).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hX
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH hcL
  rw [hrs] at hrd
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hL'F, hL'p⟩ := summands_WNF _ hXF L hLm
  have hdL : dom L = .big σ := hrd.1
  have hσπ : Lt σ π := ltB_iff.mp hrd.2
  have hσF := dom_big_wnf hL'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hKπ : Lt (.K m) π := lt_of_lt_of_leY hKF hσF hπF hKσ (Or.inr hσπ)
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hBe : (info (.Psi .zero π X)).seq.big .zero =
      .Psi .zero π (oadd (ofSummands pre) (oadd c ((info L).seq.big .zero))) := by
    rw [he]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.big .zero)) .zero)) = _
    rw [nsum_zero _ (wnf_oadd hcF hbF)]
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Psi .zero π (oadd (ofSummands pre) (oadd c ((info L).seq.big .zero)))) (.K m) :=
    not_lt_of_leY hKF hBF (Or.inr (K_lt_psi hBF hKπ))
  refine (mem_fr_psi0_K hBK).mpr ?_
  rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (fr_keep_core hXF hsum hL'F hcF hbF (oadd_lt_prin hcF hbF hL'p hcL hbL)
      (fun f hf => hIH m σ hm hL'F hdL hKσ f hf) hf)

/-- 葉：調整 `c < L` つきの素の対角化でもない崩壊 `Ψ^0_π(X)`（小さい項では成り立つと仮定） -/
def BigKeepRest3 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    BigKeepAt (.Psi .zero π X)

theorem bigKeepRest2_of_3 (h : BigKeepRest3) : BigKeepRest2 := by
  intro π X hIH hne
  by_cases hc : ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧ (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c
  · obtain ⟨c, hcF, hcL, he⟩ := hc
    refine bigKeep_psi0_adj ?_ hcF hcL he
    by_cases hX : X = .zero
    · subst hX
      intro m σ _ _ hd; cases hd
    refine hIH _ ?_
    have hm : lastT (info X).sums ∈ summands X := by rw [summands_pre_last hX]; simp
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hm)
    simp only [Tm.size]; omega
  · exact h π X hIH fun c hcF hcL he => hc ⟨c, hcF, hcL, he⟩

def LostFrPsiRest25 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagRes π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagRes π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        DiagRes π x (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums)) →
    KeptOr m π X

theorem rest24_of_rest25 (hB3 : BigKeepRest3) (h : LostFrPsiRest25) : LostFrPsiRest24 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases hca : ¬ isSucc X = true ∧ (∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧ (info (.Psi .zero π X)).seq =
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c
  · obtain ⟨-, ⟨σ, hdL⟩, c, hcF, hcL, he⟩ := hca
    exact Or.inl (keptFr_big_adj hm hRF hX hd hRK hR0 hdL (bigKeep_all (bigKeepRest_of_2 (bigKeepRest2_of_3 hB3)) _) hcF hcL he)
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 fun hs => ?_
  rcases h9 hs with ⟨hb, -⟩ | hp
  · exact Or.inl ⟨hb, fun c hcF hcL he => hca ⟨hs, hb, c, hcF, hcL, he⟩⟩
  · exact Or.inr hp

theorem ladderLB_of_leaves137 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest25) (hB : BigKeepRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves136 hI hD hS hSA hSD hSI hFL (rest24_of_rest25 hB hLP) (bigKeepRest2_of_3 hB) hFM

end RTKA.Fund
