import Compact.FS.LadKeepFr50

/-!
# 前線の保存（51）：極限の引数の Mahlo の塞がった挿入

`Ψ^0_π(X)`（`X = pre ++ [L]`、`L` の共終数 `ω`）の列が `app π (mahlo ζ π) pre L (info L).seq 0 c` で、
`L` の前線が添字 `ζ` の前線に入るなら、0 番目 `Ψ^ζ_π(pre ⊕ (c + L[0]))` に前線が残る。
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem keptFr_mahlo_last {m : Nat} {π X ζ c L : Tm} {pre : List Tm}
    (hRF : WNF (.Psi .zero π X)) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hsum : summands X = pre ++ [L]) (hdL : dom L = .omega)
    (hζL : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ζ) (hcF : WNF c) (hcL : Lt c L)
    (he : (info (.Psi .zero π X)).seq = .app π (.mahlo ζ π) pre L (info L).seq .zero c) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hXF L hLm
  have hdr : (info L).seq.dom = .omega := hdL
  obtain ⟨hxF, hxL⟩ := first_good (seqI_all L hLF) (by rw [hdr]; intro e; cases e) (by rw [hdr]; intro e; cases e)
  rw [first_of_nat hdr] at hxF hxL
  have hyF := wnf_oadd hcF hxF
  have hyL : Lt (oadd c ((info L).seq.nat 0)) L := oadd_lt_prin hcF hxF hLp hcL hxL
  have hR0e : (info (.Psi .zero π X)).seq.nat 0 =
      .Psi ζ π (oadd (ofSummands pre) (oadd c ((info L).seq.nat 0))) := by
    rw [he]
    show (match (info L).seq.dom with
      | .big σ => _
      | _ => Gen.ap (.mahlo ζ π) (combine (.mahlo ζ π) pre c .zero ((info L).seq.nat 0))) = _
    rw [hdr]
    show Tm.Psi ζ π (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.nat 0)) .zero)) = _
    rw [nsum_zero _ hyF]
  rw [hR0e] at hR0
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact Or.inr (Or.inl hf)
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact Or.inr (Or.inr (fr_oadd_of_left hpreF hyF (keep_of_lt hXF hsum hLF hyF hyL) hpre'))
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact Or.inl (hζL f hfs)

/-- 葉：`LostFrPsiRest38` から、Mahlo の塞がった挿入（最後の加数の前線が添字に入る）を除いたもの -/
def LostFrPsiRest39 : Prop :=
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
    (∀ ζ c L pre, summands X = pre ++ [L] → dom L = .omega → (∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ζ) →
      WNF c → Lt c L → (info (.Psi .zero π X)).seq = .app π (.mahlo ζ π) pre L (info L).seq .zero c → False) →
    KeptOr m π X

theorem rest38_of_rest39 (h : LostFrPsiRest39) : LostFrPsiRest38 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  by_cases hc : ∃ ζ c L pre, summands X = pre ++ [L] ∧ dom L = .omega ∧ (∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ζ) ∧
      WNF c ∧ Lt c L ∧ (info (.Psi .zero π X)).seq = .app π (.mahlo ζ π) pre L (info L).seq .zero c
  · obtain ⟨ζ, c, L, pre, hs, hdL, hζ, hcF, hcL, he⟩ := hc
    exact Or.inl (keptFr_mahlo_last hRF hRK hR0 hs hdL hζ hcF hcL he)
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      fun ζ c L pre hs hdL hζ hcF hcL he => hc ⟨ζ, c, L, pre, hs, hdL, hζ, hcF, hcL, he⟩

theorem ladderLB_of_leaves171 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest39) (hB : BigKeepRest23) (hBK : BigKeepKRest21)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves170 hI hD hS hSA hSD hSI hFL (rest38_of_rest39 hLP) hB hBK hFM

/-- 葉：`LostFrPsiRest39` から、族の閉包が種を運び、`R` の前線が種の前線に入る場合を除いたもの -/
def LostFrPsiRest40 : Prop :=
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
    (∀ ζ c L pre, summands X = pre ++ [L] → dom L = .omega → (∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ζ) →
      WNF c → Lt c L → (info (.Psi .zero π X)).seq = .app π (.mahlo ζ π) pre L (info L).seq .zero c → False) →
    (∀ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
      (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) → False) →
    KeptOr m π X

theorem rest39_of_rest40 (h : LostFrPsiRest40) : LostFrPsiRest39 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  by_cases hc : ∃ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)
  · obtain ⟨p, -, hcar, hsub⟩ := hc
    exact Or.inl (keptFr_of_carries hd hR0 hcar hsub)
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      fun p he hcar hsub => hc ⟨p, he, hcar, hsub⟩

theorem ladderLB_of_leaves172 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest40) (hB : BigKeepRest23) (hBK : BigKeepKRest21)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves171 hI hD hS hSA hSD hSI hFL (rest39_of_rest40 hLP) hB hBK hFM

end RTKA.Fund
