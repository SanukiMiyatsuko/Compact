import Compact.FS.LadKeepFr11

/-! 極限の引数で最後の加数が正則な節点（`K`・後者の `Ω`・`Ξ`・`Ψ^ζ`（`ζ ≠ 0`））の素の対角化：前線は保たれる。 -/

namespace RTKA.Fund

open Tm W

/-- 正則な節点（列は `reg`） -/
def RegNode (L : Tm) : Prop :=
  (∃ n, L = .K n) ∨ (∃ c, L = .Om c ∧ isSucc c = true) ∨ (∃ j q, L = .Xi j q) ∨
    ∃ ζ κ γ, L = .Psi ζ κ γ ∧ ζ ≠ .zero

theorem regNode_seq {L : Tm} (h : RegNode L) : (info L).seq = .reg L (base L) := by
  rcases h with ⟨n, rfl⟩ | ⟨c, rfl, hc⟩ | ⟨j, q, rfl⟩ | ⟨ζ, κ, γ, rfl, hζ⟩
  · rfl
  · simp [info, hc]
  · rfl
  · simp [info, hζ]

/-- 種・調整 0 の対角化の添字の始点は 0 -/
theorem gam0_zero (τ σ π : Tm) (pre : List Tm) (R : Tm) (r : SeqD) :
    gam τ σ (.psi0 π) pre R r .zero .zero 0 = .zero := by
  unfold gam
  split
  · cases σ with
    | K m => simp [kStart, kStart0, maxXiClosed, maxCl, maxOpt, Gen.tgt?]
    | _ => rfl
  · split
    · cases σ with
      | K _ => rfl
      | _ => simp [seedOut, sStart, maxCl, maxOpt]
    · cases σ <;> rfl

/-- 正則な節点 `L > K_m` の前線は、底 `base L` の前線に入る -/
theorem fr_reg_base {m : Nat} {L f : Tm} (hm : 1 ≤ m) (hLF : WNF L) (hr : RegNode L) (hKL : Lt (.K m) L)
    (hf : f ∈ fr (.K m) L) : f ∈ fr (.K m) (base L) := by
  have hLK : ¬ Lt L (.K m) := not_lt_of_leY (WNF.K' hm) hLF (Or.inr hKL)
  rcases hr with ⟨n, rfl⟩ | ⟨c, rfl, hc⟩ | ⟨j, q, rfl⟩ | ⟨ζ, κ, γ, rfl, hζ⟩
  · simp [fr] at hf
  · have hbF := wnf_base_om hLF hc
    have hbK : ¬ Lt (.Psi .zero (.Om c) .zero) (.K m) :=
      not_lt_of_leY (WNF.K' hm) hbF (Or.inr (K_lt_psi hbF hKL))
    show f ∈ fr (.K m) (.Psi .zero (.Om c) .zero)
    rw [fr]; simp only [hbK, ite_false, List.mem_append]
    left; right; exact hf
  · have hbF := wnf_base_xi hLF
    have hbK : ¬ Lt (.Psi .zero (.Xi j q) (sc q)) (.K m) :=
      not_lt_of_leY (WNF.K' hm) hbF (Or.inr (K_lt_psi hbF hKL))
    show f ∈ fr (.K m) (.Psi .zero (.Xi j q) (sc q))
    rw [fr]; simp only [hbK, ite_false, List.mem_append]
    left; right; exact hf
  · have hbF := wnf_base_psi hLF hζ
    have hbK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (sc γ)) (.K m) :=
      not_lt_of_leY (WNF.K' hm) hbF (Or.inr (K_lt_psi hbF hKL))
    show f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) (sc γ))
    rw [fr]; simp only [hbK, ite_false, List.mem_append]
    left; right; exact hf

/-- 極限の引数で最後の加数が正則な節点の素の対角化（種・調整 0）では、前線は保たれる -/
theorem keptFr_big_reg {m : Nat} {π X : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X)) (hX : X ≠ .zero)
    (hd : dom (.Psi .zero π X) = .omega) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hr : RegNode (lastT (info X).sums))
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info X).sums := ⟨_, rfl⟩
  have hrs : lastS (info X).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hX
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hr
  rw [regNode_seq hr] at he
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hLF, -⟩ := summands_WNF _ hXF L hLm
  have hL0 : L ≠ .zero := fun e => by
    rcases hr with ⟨n, h⟩ | ⟨c, h, -⟩ | ⟨j, q, h⟩ | ⟨ζ, κ, γ, h, -⟩ <;> rw [h] at e <;> cases e
  have hdL : dom L = .big L := by show (info L).seq.dom = _; rw [regNode_seq hr]; rfl
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 .zero WNF.zero (zero_lt hL0)
  have hb : (SeqD.reg L (base L)).big .zero = base L := rfl
  rw [regNode_seq hr, hb] at hbF hbL
  have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
  have hl : ¬ ltB L π = true := fun hl => by rw [he] at hd'; simp [SeqD.dom, hl] at hd'
  have hKL : Lt (.K m) L :=
    lt_of_lt_of_leY hKF hπF hLF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hLF hπF fun h => hl (ltB_iff.mpr h))
  -- 0 番目
  have hd0 : (SeqD.app π (.psi0 π) pre L (.reg L (base L)) .zero .zero).dom = .omega := by rw [← he]; exact hd'
  obtain ⟨k', x, hfirst, hk', hx⟩ := first_app_psi0 π π pre L (.reg L (base L)) .zero .zero
  have hxe : x = base L := by
    rcases hx with ⟨hnb, -⟩ | ⟨σ, -, hx⟩
    · exact absurd rfl (hnb L)
    · rcases hx with rfl | rfl
      · rfl
      · rw [gam0_zero]; rfl
  subst hxe
  have hkx : oadd k' (base L) = base L := by
    rcases hk' with rfl | ⟨rfl, -, -⟩
    · exact zero_oadd hbF
    · show oadd (adjCut (.psi0 π) pre .zero (base L) .zero) (base L) = base L
      unfold adjCut
      have haF := wnf_adj0 (pre := pre) (P := .zero) (x := base L) (genPsi0 π) hπF
      by_cases hle : leB (oadd (adj0 (.psi0 π) pre .zero (base L)) (base L)) (oadd .zero (base L)) = true
      · rw [ite_eq_left hle]
        rw [zero_oadd hbF] at hle
        exact le_antisymmY (wnf_oadd haF hbF) hbF (le_of_ne_gtY (wnf_oadd haF hbF) hbF (leB_iff.mp hle))
          (le_oadd_right haF hbF)
      · rw [ite_eq_right hle]; exact zero_oadd hbF
  have hR0e : (info (.Psi .zero π X)).seq.nat 0 = .Psi .zero π (oadd (ofSummands pre) (base L)) := by
    rw [he, ← first_of_nat hd0, hfirst]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd k' (base L)) .zero)) = _
    rw [hkx, nsum_zero _ hbF]
  rw [hR0e] at hR0
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  intro f hf
  rw [hR0e, fr]
  simp only [hR0, ite_false, List.mem_append]
  rw [fr] at hf
  simp only [hRK, ite_false, List.mem_append] at hf
  rcases hf with (hf | hf) | hf
  · simp [fr] at hf
  · exact Or.inl (Or.inr hf)
  right
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hbF (keep_of_lt hXF hsum hLF hbF hbL) hpre'
  · rw [List.mem_singleton] at hs'; subst hs'
    exact fr_oadd_of_right hpreF hbF (fr_reg_base hm hLF hr hKL hfs)

def LostFrPsiRest22 : Prop :=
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
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ¬ (RegNode (lastT (info X).sums) ∧ (info (.Psi .zero π X)).seq =
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero)) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums)) →
    KeptOr m π X

theorem rest21_of_rest22 (h : LostFrPsiRest22) : LostFrPsiRest21 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases hc : ¬ isSucc X = true ∧ RegNode (lastT (info X).sums) ∧ (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero
  · exact Or.inl (keptFr_big_reg hm hRF hX hd hRK hR0 hc.2.1 hc.2.2)
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 fun hs => ?_
  rcases h9 hs with hb | hp
  · exact Or.inl ⟨hb, fun hr => hc ⟨hs, hr⟩⟩
  · exact Or.inr hp

theorem ladderLB_of_leaves133 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest22) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves132 hI hD hS hSA hSD hSI hFL (rest21_of_rest22 hLP) hFM

end RTKA.Fund
