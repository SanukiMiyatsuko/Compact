import Compact.FS.LadKeepFr12

/-! 目標 Ξ・Ψ の極限の段（`X - 1` 無効、`q`・`ζ` が極限）で、最後の加数が正則な節点の素の対角化：前線は保たれる。 -/

namespace RTKA.Fund

open Tm W

/-- 種を外に足さない生成の、種 0 の対角化の添字の始点は 0 -/
theorem gam0_noseed {τ σ c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD}
    (hc : canonK σ g pre R = false) (hs : seedOut g = false) :
    gam τ σ g pre R r c .zero 0 = .zero := by
  unfold gam
  rw [hc]
  simp only [Bool.false_eq_true, ite_false, hs]
  split
  · cases σ <;> rfl
  · cases σ <;> rfl

theorem argOf_zeroP (τ σ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (c γ : Tm) :
    argOf τ σ g pre R r c .zero γ = combine g pre c .zero (r.big γ) := by
  unfold argOf
  split
  · rfl
  · split
    · rfl
    · cases seedOut g <;> cases (γ == .zero) <;> rfl

/-- 種を外に足さない生成の、種 0 の対角化の 0 番目 -/
theorem nat0_noseed {τ σ c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hlt : ltB σ τ = false) (hc : canonK σ g pre R = false) (hs : seedOut g = false) :
    (SeqD.app τ g pre R r .zero c).nat 0 = g.ap (combine g pre c .zero (r.big .zero)) := by
  have hg := gam0_noseed (τ := τ) (c := c) (r := r) hc hs
  have hcut : startCut τ σ g pre R r c .zero = false := by
    unfold startCut; rw [hg]; simp
  rw [app_nat_big hd hlt 0 (Or.inl hcut), hg, argOf_zeroP]

theorem isSucc_reg {L : Tm} (hr : RegNode L) : isSucc L = false := by
  rcases hr with ⟨n, rfl⟩ | ⟨c, rfl, -⟩ | ⟨j, q, rfl⟩ | ⟨ζ, κ, γ, rfl, -⟩ <;> rfl

theorem succT_lt_reg {L b : Tm} (hr : RegNode L) (hLF : WNF L) (hbF : WNF b) (hbL : Lt b L) :
    Lt (succT b) L := by
  rcases succT_le_of_lt hbF hLF hbL with e | h
  · have := isSucc_succT b
    rw [e, isSucc_reg hr] at this
    cases this
  · exact h

/-- 目標 `Ξ_j(q)`（`q` 極限）で最後の加数が正則な節点の素の対角化では、前線は保たれる -/
theorem keptFr_xi_big_reg {m j : Nat} {q : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero (.Xi j q) (succT q)))
    (hd : dom (.Psi .zero (.Xi j q) (succT q)) = .omega) (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0) (.K m))
    (hr : RegNode (lastT (info q).sums))
    (he : (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) (preT (info q).sums)
      (lastT (info q).sums) (lastS (info q).sums) .zero .one) :
    KeptFr m (.Psi .zero (.Xi j q) (succT q)) := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hq0 : q ≠ .zero := hπF.xi.2.2.1
  have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info q).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info q).sums := ⟨_, rfl⟩
  have hrs : lastS (info q).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums q)
  have hsum : summands q = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq0
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hr
  rw [regNode_seq hr] at he
  have hLm : L ∈ summands q := by rw [hsum]; simp
  obtain ⟨hLF, -⟩ := summands_WNF _ hqF L hLm
  have hL0 : L ≠ .zero := fun e => by
    rcases hr with ⟨n, h⟩ | ⟨c, h, -⟩ | ⟨j, q, h⟩ | ⟨ζ, κ, γ, h, -⟩ <;> rw [h] at e <;> cases e
  have hdL : dom L = .big L := by show (info L).seq.dom = _; rw [regNode_seq hr]; rfl
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 .zero WNF.zero (zero_lt hL0)
  have hb : (SeqD.reg L (base L)).big .zero = base L := rfl
  rw [regNode_seq hr, hb] at hbF hbL
  have hd' : (info (.Psi .zero (.Xi j q) (succT q))).seq.dom = .omega := hd
  have hl : ltB L (.Xi j q) = false := by
    cases h : ltB L (.Xi j q) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, h] at hd'
  have hsF := succT_WNF hbF
  have hR0e : (info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0 =
      .Xi j (oadd (ofSummands pre) (succT (base L))) := by
    rw [he, nat0_noseed (σ := L) rfl hl (by cases L <;> rfl) rfl]
    show Tm.Xi j (oadd (ofSummands pre) (nsum .one (nsum .zero (oadd (base L) .zero)))) = _
    rw [oadd_zero, zero_nsum _ hbF, nsum_one_left hbF]
  rw [hR0e] at hR0
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hqF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  intro f hf
  have hfq := fr_R_xi hRK hπK hf
  rw [hR0e]
  refine (mem_fr_xi_K hR0).mpr ?_
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hqF).mp hfq
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hsF (keep_of_lt hqF hsum hLF hsF (succT_lt_reg hr hLF hbF hbL)) hpre'
  · rw [List.mem_singleton] at hs'; subst hs'
    have hKL : Lt (.K m) s :=
      lt_of_lt_of_leY (WNF.K' hm) hπF hLF (lt_of_le_of_ltY (WNF.K' hm) hRF hπF
        (le_of_not_ltY hRF (WNF.K' hm) hRK) (lt_psi_targetY hRF))
        (le_of_not_ltY hLF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
    refine fr_oadd_of_right hpreF hsF ?_
    rw [fr_succT]
    exact fr_reg_base hm hLF hr hKL hfs

/-- 目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）で最後の加数が正則な節点の素の対角化では、前線は保たれる -/
theorem keptFr_psi_big_reg {m : Nat} {ζ κ γ : Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) (.K m))
    (hr : RegNode (lastT (info ζ).sums))
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
      (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
  have hπF := hRF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  have hζ0 : ζ ≠ .zero := by
    intro e
    have : (lastT (info ζ).sums) = .zero := by rw [e]; rfl
    rw [this] at hr
    rcases hr with ⟨n, h⟩ | ⟨c, h, -⟩ | ⟨j, q, h⟩ | ⟨a, b, c, h, -⟩ <;> cases h
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info ζ).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info ζ).sums := ⟨_, rfl⟩
  have hrs : lastS (info ζ).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums ζ)
  have hsum : summands ζ = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hζ0
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hr
  rw [regNode_seq hr] at he
  have hLm : L ∈ summands ζ := by rw [hsum]; simp
  obtain ⟨hLF, -⟩ := summands_WNF _ hζF L hLm
  have hL0 : L ≠ .zero := fun e => by
    rcases hr with ⟨n, h⟩ | ⟨c, h, -⟩ | ⟨j, q, h⟩ | ⟨a, b, c, h, -⟩ <;> rw [h] at e <;> cases e
  have hdL : dom L = .big L := by show (info L).seq.dom = _; rw [regNode_seq hr]; rfl
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 .zero WNF.zero (zero_lt hL0)
  have hb : (SeqD.reg L (base L)).big .zero = base L := rfl
  rw [regNode_seq hr, hb] at hbF hbL
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
  have hl : ltB L (.Psi ζ κ γ) = false := by
    cases h : ltB L (.Psi ζ κ γ) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, h] at hd'
  have hR0e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0 =
      .Psi (oadd (ofSummands pre) (base L)) κ γ := by
    rw [he, nat0_noseed (σ := L) rfl hl (by cases L <;> rfl) rfl]
    show Tm.Psi (oadd (ofSummands pre) (nsum .zero (nsum .zero (oadd (base L) .zero)))) κ γ = _
    rw [oadd_zero, zero_nsum _ hbF, zero_nsum _ hbF]
  rw [hR0e] at hR0
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with hf | hf | hf
    · left
      obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hζF).mp hf
      rw [hsum] at hs'
      rcases List.mem_append.mp hs' with hs' | hs'
      · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
          rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
        exact fr_oadd_of_left hpreF hbF (keep_of_lt hζF hsum hLF hbF hbL) hpre'
      · rw [List.mem_singleton] at hs'; subst hs'
        have hKL : Lt (.K m) s :=
          lt_of_lt_of_leY (WNF.K' hm) hπF hLF (lt_of_le_of_ltY (WNF.K' hm) hRF hπF
            (le_of_not_ltY hRF (WNF.K' hm) hRK) (lt_psi_targetY hRF))
            (le_of_not_ltY hLF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
        exact fr_oadd_of_right hpreF hbF (fr_reg_base hm hLF hr hKL hfs)
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  · rw [fr_succT] at hf; exact Or.inr (Or.inr hf)

def LostFrPsiRest23 : Prop :=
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
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ ¬ (RegNode (lastT (info q).sums) ∧
        (info (.Psi .zero π X)).seq = .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one)) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ ¬ (RegNode (lastT (info ζ).sums) ∧
        (info (.Psi .zero π X)).seq = .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero)) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ¬ (RegNode (lastT (info X).sums) ∧ (info (.Psi .zero π X)).seq =
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero)) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums)) →
    KeptOr m π X

theorem rest22_of_rest23 (h : LostFrPsiRest23) : LostFrPsiRest22 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases hcx : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j q, π = .Xi j q ∧
      RegNode (lastT (info q).sums) ∧ (info (.Psi .zero π X)).seq = .app π (.xi j) (preT (info q).sums)
        (lastT (info q).sums) (lastS (info q).sums) .zero .one
  · obtain ⟨hs, hv, j, q, rfl, hr, he⟩ := hcx
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    exact Or.inl (keptFr_xi_big_reg hm hRF hd hRK hR0 hr he)
  by_cases hcp : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ ζ κ γ, π = .Psi ζ κ γ ∧
      RegNode (lastT (info ζ).sums) ∧ (info (.Psi .zero π X)).seq = .app π (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero
  · obtain ⟨hs, hv, ζ, κ, γ, rfl, hr, he⟩ := hcp
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    exact Or.inl (keptFr_psi_big_reg hm hRF hd hRK hR0 hr he)
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 ?_ ?_ h9
  · intro hs hv j q e hq1 hqs
    rcases h7 hs hv j q e hq1 hqs with hb | hp
    · exact Or.inl ⟨hb, fun ⟨hr, he⟩ => hcx ⟨hs, hv, j, q, e, hr, he⟩⟩
    · exact Or.inr hp
  · intro hs hv ζ κ γ e hz1 hzs
    rcases h8 hs hv ζ κ γ e hz1 hzs with hb | hp
    · exact Or.inl ⟨hb, fun ⟨hr, he⟩ => hcp ⟨hs, hv, ζ, κ, γ, e, hr, he⟩⟩
    · exact Or.inr hp

theorem ladderLB_of_leaves134 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest23) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves133 hI hD hS hSA hSD hSI hFL (rest22_of_rest23 hLP) hFM

end RTKA.Fund
