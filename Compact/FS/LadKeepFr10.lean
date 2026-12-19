import Compact.FS.LadKeepFr9

/-! 素の近似の 0 番目は、目標の前線のうち最後の加数の外にある点より大きい（`Ξ_j(q)`・`Ψ^ζ_κ(γ)` の段）。 -/

namespace RTKA.Fund

open Tm W

/-- `Ξ` の段：目標の前線の点が `q` の最後の加数の前線になければ、素の近似の 0 番目より小さい -/
theorem xi_s0_gt {j : Nat} {q X p : Tm} (ht : WNF (.Psi .zero (.Xi j q) X)) (hq1 : q ≠ .one)
    (hqs : ¬ isSucc q = true) (hdω : dom (lastT (info q).sums) = .omega)
    (hp : p ∈ fr (.Xi j q) (.Xi j q)) (hpR : p ∉ fr (.K j) (lastT (info q).sums)) :
    Lt p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
      .zero .one).first := by
  have hρ := ht.psi.piF
  have hqF : WNF q := hρ.xi.2.1
  have hq0 : q ≠ .zero := hρ.xi.2.2.1
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi j q) X) → u ≠ .Psi .zero (.Xi j q) X → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨hS, hqsub, hqσ⟩ := xi_parts ht hIH (Chain.refl _)
  obtain ⟨pre, R, hsum, -, hpre, hR, hs0, o⟩ := s0x_out ht (Chain.refl _) hS hqsub hqσ hq0 hqs
  obtain ⟨P', x, -, hy, hyF, -⟩ := o.form _ o.mem
  have e0 : s0X (.Xi j q) j q = SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .one := rfl
  rw [← e0]
  rw [hR] at hdω hpR
  have hRm : R ∈ summands q := by rw [hsum]; simp
  obtain ⟨hRF, -⟩ := summands_WNF _ hqF R hRm
  have hLI := (seqI_dom_nat hRF hdω).1.good
  have hrd : (info R).seq.dom = .omega := hdω
  have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by rw [hrd] at e; cases e
  have hdA : (s0X (.Xi j q) j q).dom = .omega := by rw [hs0]; simp [SeqD.dom, hrd]
  have hfirst : (s0X (.Xi j q) j q).first = .Xi j (oadd (ofSummands pre) (succT ((info R).seq.nat 0))) := by
    rw [first_of_nat hdA, hs0, app_nat_of_not_big hnb]
    show Tm.Xi j (oadd (ofSummands pre) (nsum .one (nsum .zero ((info R).seq.nat 0)))) = _
    rw [zero_nsum _ (hLI 0).1, nsum_one_left (hLI 0).1]
  have hfF : WNF (s0X (.Xi j q) j q).first := hyF
  rw [hfirst] at hfF ⊢
  have hXN : NFL (pre ++ [R]) := by rw [← hsum]; exact nfl_summands hqF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hpreS : summands (ofSummands pre) = pre :=
    summands_ofSummands pre fun x hx => (hXN.1 x (List.mem_append_left _ hx)).2
  have hkeep0 := keep_of_last hqF hsum hRF (hLI 0).1 (hLI 0).2.1
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) →
      summands (succT ((info R).seq.nat 0)) = hd :: r → leB hd s = true := by
    intro s hd r hs' hsm
    rw [summands_succT] at hsm
    cases hL0s : summands ((info R).seq.nat 0) with
    | nil =>
      rw [hL0s] at hsm
      simp only [List.nil_append, List.cons.injEq] at hsm
      rw [← hsm.1]
      rw [hpreS] at hs'
      have := hXN.1 s (List.mem_append_left _ hs')
      exact leB_one_of_prin this.1 this.2
    | cons h0 t0 =>
      rw [hL0s, List.cons_append] at hsm
      rw [← (List.cons.inj hsm).1]
      exact hkeep0 s h0 t0 hs' hL0s
  have hpq := fr_cover_xi hρ hp
  obtain ⟨s, hs', hps⟩ := (mem_fr_iff hqF).mp hpq
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre : p ∈ fr (.K j) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    exact FWOrder.k2x hfF p (fr_oadd_of_left hpreF (succT_WNF (hLI 0).1) hkeep hpre)
  · rw [List.mem_singleton] at hs'; subst hs'; exact absurd hps hpR

/-- Ψ の段：目標の前線の点が `ζ` の最後の加数の前線（`κ` について）になければ、素の近似の 0 番目より小さい -/
theorem psi_s0_gt {ζ κ γ X p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hz1 : ζ ≠ .one)
    (hzs : ¬ isSucc ζ = true) (hdω : dom (lastT (info ζ).sums) = .omega)
    (hp : p ∈ fr (.Psi ζ κ γ) (.Psi ζ κ γ)) (hpR : p ∉ fr κ (lastT (info ζ).sums)) :
    Lt p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
      .zero .zero).first := by
  have hρ := ht.psi.piF
  have hζF : WNF ζ := hρ.psi.xiF
  have hζ0 : ζ ≠ .zero := by
    rcases ht.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) X) → u ≠ .Psi .zero (.Psi ζ κ γ) X → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have C := mctx_chain ht (Chain.refl (.Psi ζ κ γ))
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH (Chain.refl (.Psi ζ κ γ))
  obtain ⟨pre, R, hsum, -, hpre, hR, hs0, o⟩ := s0_out C hSμ hμs hζ0 hzs
  obtain ⟨P', x, -, hy, hyF, -⟩ := o.form _ o.mem
  have e0 : s0Of (.Psi ζ κ γ) κ γ ζ = SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero := by
    unfold s0Of; rw [mkApp_idx_zero]; rfl
  rw [← e0]
  rw [hR] at hdω hpR
  have hRm : R ∈ summands ζ := by rw [hsum]; simp
  obtain ⟨hRF, -⟩ := summands_WNF _ hζF R hRm
  have hLI := (seqI_dom_nat hRF hdω).1.good
  have hrd : (info R).seq.dom = .omega := hdω
  have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by rw [hrd] at e; cases e
  have hdA : (s0Of (.Psi ζ κ γ) κ γ ζ).dom = .omega := by rw [hs0]; simp [SeqD.dom, hrd]
  have hfirst : (s0Of (.Psi ζ κ γ) κ γ ζ).first = .Psi (oadd (ofSummands pre) ((info R).seq.nat 0)) κ γ := by
    rw [first_of_nat hdA, hs0, app_nat_of_not_big hnb]
    show Tm.Psi (oadd (ofSummands pre) (nsum .zero (nsum .zero ((info R).seq.nat 0)))) κ γ = _
    rw [zero_nsum _ (hLI 0).1, zero_nsum _ (hLI 0).1]
  have hfF : WNF (s0Of (.Psi ζ κ γ) κ γ ζ).first := hyF
  rw [hfirst] at hfF ⊢
  have hXN : NFL (pre ++ [R]) := by rw [← hsum]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hkeep := keep_of_last hζF hsum hRF (hLI 0).1 (hLI 0).2.1
  rcases fr_cover hρ hp with h | h | h
  · obtain ⟨s, hs', hps⟩ := (mem_fr_iff hζF).mp h
    rw [hsum] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hpre : p ∈ fr κ (ofSummands pre) := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
      exact FWOrder.k2s hfF p (fr_oadd_of_left hpreF (hLI 0).1 hkeep hpre)
    · rw [List.mem_singleton] at hs'; subst hs'; exact absurd hps hpR
  · exact FWOrder.k2t hfF p h
  · exact FWOrder.k2 hfF p h

/-- 葉：`LostFrPsiRest19` で、種が素の近似の 0 番目以上なら種は最後の加数の前線にある -/
def LostFrPsiRest20 : Prop :=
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
    KeptOr m π X

theorem rest19_of_rest20 (h : LostFrPsiRest20) : LostFrPsiRest19 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 ?_ ?_
  · intro hs hv j q e hq1 hqs
    rcases h7 hs hv j q e hq1 hqs with hb | ⟨p, hP, hl⟩
    · exact Or.inl hb
    by_cases hb : ∃ σ, dom (lastT (info q).sums) = .big σ
    · exact Or.inl hb
    subst e
    have hπF := hRF.psi.piF
    have hdω := dom_last_omega hπF.xi.2.1 hπF.xi.2.2.1 hqs hb
    refine Or.inr ⟨p, hP, hl, hdω, Classical.byContradiction fun hpR => hl ?_⟩
    exact ltB_iff.mpr (xi_s0_gt hRF hq1 hqs hdω (maxL_frt hRF hP).2.1 hpR)
  · intro hs hv ζ κ γ e hz1 hzs
    rcases h8 hs hv ζ κ γ e hz1 hzs with hb | ⟨p, hP, hl⟩
    · exact Or.inl hb
    by_cases hb : ∃ σ, dom (lastT (info ζ).sums) = .big σ
    · exact Or.inl hb
    subst e
    have hπF := hRF.psi.piF
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hdω := dom_last_omega hπF.psi.xiF hζ0 hzs hb
    refine Or.inr ⟨p, hP, hl, hdω, Classical.byContradiction fun hpR => hl ?_⟩
    exact ltB_iff.mpr (psi_s0_gt hRF hz1 hzs hdω (maxL_frt hRF hP).2.1 hpR)

theorem ladderLB_of_leaves131 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest20) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves130 hI hD hS hSA hSD hSI hFL (rest19_of_rest20 hLP) hFM

end RTKA.Fund
