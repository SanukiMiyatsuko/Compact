import Compact.FS.LadKeepFr49

/-!
# 前線の保存（50）：極限の引数で、種を共終数 `K_n` の加数に挿入した場合

`Ψ^0_π(X)` の列が `app π (psi0 π) pre' R' (info R').seq p c`（`R'` の共終数が `K_n`、`R'` の後ろの加数はすべて `p`）なら、
0 番目は `Ψ^0_π(pre' ⊕ ((k' + R'[0]) # p))` で、前線は保たれる。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 調整 `k'` と `x` の和は主要項 `L` 未満（種 `P` つき） -/
theorem adj_lt_prinP {π c x L P : Tm} {pre : List Tm} (hπF : WNF π) (hcF : WNF c) (hxF : WNF x)
    (hLF : WNF L) (hLp : isPrincipal L = true) (hcL : Lt c L) (hxL : Lt x L) {k' : Tm}
    (hk : k' = c ∨ k' = adjCut (.psi0 π) pre P x c) : WNF k' ∧ Lt (oadd k' x) L := by
  have hcx : Lt (oadd c x) L := oadd_lt_prin hcF hxF hLp hcL hxL
  rcases hk with rfl | rfl
  · exact ⟨hcF, hcx⟩
  · refine ⟨wnf_adjCut (genPsi0 π) hπF hcF, ?_⟩
    unfold adjCut
    have haF := wnf_adj0 (pre := pre) (P := P) (x := x) (genPsi0 π) hπF
    by_cases hle : leB (oadd (adj0 (.psi0 π) pre P x) x) (oadd c x) = true
    · rw [ite_eq_left hle]
      exact lt_of_le_of_ltY (wnf_oadd haF hxF) (wnf_oadd hcF hxF) hLF
        (le_of_ne_gtY (wnf_oadd haF hxF) (wnf_oadd hcF hxF) (leB_iff.mp hle)) hcx
    · rw [ite_eq_right hle]; exact hcx

/-- `K_n` の対角化（ψ 型）の 0 番目：`Ψ^0_π(pre ⊕ ((k' + R[0]) # P))` -/
theorem nat0_psi0_seedK {π P c : Tm} {n : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big (.K n))
    (hlt : ltB (.K n) π = false) :
    ∃ k', (k' = c ∨ k' = adjCut (.psi0 π) pre P (r.big .zero) c) ∧
      (SeqD.app π (.psi0 π) pre R r P c).nat 0 = .Psi .zero π (combine (.psi0 π) pre k' P (r.big .zero)) := by
  cases hcut : startCut π (.K n) (.psi0 π) pre R r c P with
  | true => exact ⟨_, Or.inr rfl, by rw [app_nat_cut hd hlt hcut]; rfl⟩
  | false =>
    refine ⟨c, Or.inl rfl, ?_⟩
    have hco : (canonK (.K n) (.psi0 π) pre R || outsideMode π (.K n) (.psi0 π) pre R) = true := by
      simp only [canonK, outsideMode]
      cases kOld n pre R <;> rfl
    have hg0 : gam π (.K n) (.psi0 π) pre R r c P 0 = .zero := by
      have h := hcut
      unfold startCut at h
      rw [hco, Bool.true_and] at h
      simpa using h
    have hsd : seedN π (.K n) (.psi0 π) pre R r c P = P := by
      unfold seedN
      rw [hcut]
      rfl
    rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
    show Tm.Psi .zero π (argOf π (.K n) (.psi0 π) pre R r c P .zero) = _
    unfold argOf
    by_cases hc : canonK (.K n) (.psi0 π) pre R = true
    · rw [if_pos hc]
    · rw [if_neg hc]
      have ho : outsideMode π (.K n) (.psi0 π) pre R = true := by
        rw [Bool.eq_false_iff.mpr hc, Bool.false_or] at hco
        exact hco
      rw [if_pos ho]

/-- 極限の引数で、種を共終数 `K_n` の加数に挿入した列では前線が保たれる -/
theorem keptFr_psi0_seed_K {m n : Nat} {π X p R' c : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hsumR : summands X = pre' ++ R' :: rest) (hrestp : ∀ x, x ∈ rest → x = p) (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big (.K n)) (hB : BigKeepKAt R') (hcF : WNF c) (hcR : Lt c R')
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre' R' (info R').seq p c) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hRm : R' ∈ summands X := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big (.K n) := hdR
  have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
  have hl : ltB (.K n) π = false := by
    cases h : ltB (.K n) π with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) (.K n) :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : Tm.K n ≠ .zero := fun e => by cases e
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  obtain ⟨k', hk, hnat⟩ := nat0_psi0_seedK (π := π) (P := p) (c := c) (pre := pre') (R := R') hdr hl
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
      (hB m n .zero hm hR'F hdR hKσ WNF.zero (zero_lt hσ0) f (Or.inl hfs))))
  · rw [hrestp s hs'] at hfs
    exact fr_oadd_of_right hpreF hyF (fr_nsum_of_right hkxF hpF hfs)

/-- 葉：`LostFrPsiRest37` から、種を共終数 `K_n` の加数に挿入した列を除いたもの -/
def LostFrPsiRest38 : Prop :=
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
    (∀ n p R' c pre' rest, summands X = pre' ++ R' :: rest → (∀ x, x ∈ rest → x = p) → WNF p → Lt p R' →
      dom R' = .big (.K n) → WNF c → Lt c R' →
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre' R' (info R').seq p c → False) →
    KeptOr m π X

theorem rest37_of_rest38 (hBK : ∀ L, BigKeepKAt L) (h : LostFrPsiRest38) : LostFrPsiRest37 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  by_cases hc : ∃ n p R' c pre' rest, summands X = pre' ++ R' :: rest ∧ (∀ x, x ∈ rest → x = p) ∧ WNF p ∧
      Lt p R' ∧ dom R' = .big (.K n) ∧ WNF c ∧ Lt c R' ∧
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre' R' (info R').seq p c
  · obtain ⟨n, p, R', c, pre', rest, hs, hr, hpF, hpR, hdR, hcF, hcR, he⟩ := hc
    exact Or.inl (keptFr_psi0_seed_K hm hRF hd hRK hR0 hs hr hpF hpR hdR (hBK R') hcF hcR he)
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      fun n p R' c pre' rest hs hr hpF hpR hdR hcF hcR he => hc ⟨n, p, R', c, pre', rest, hs, hr, hpF, hpR, hdR, hcF, hcR, he⟩

theorem ladderLB_of_leaves170 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest38) (hB : BigKeepRest23) (hBK : BigKeepKRest21)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves169 hI hD hS hSA hSD hSI hFL (rest37_of_rest38 (bigKeepK_of_21 hBK) hLP) hB hBK hFM

end RTKA.Fund
