import Compact.FS.LadFloorRest24

/-! 場合 B の種の葉を、反例のある `LostSpine` に代えて、背骨の結論の前線の性質そのもの `LostFr` にする。

`LostSpine` は偽：`π = Ξ_2(s)`、`s = Ψ_0(Ω_2, 1)` で `R = Ψ_0(π, s + 1)`、`p = s`（`m = 1`）は
`R[0] = Ξ_2(Ψ_0(Ω_2, 0) + Ψ_0(Ω_2, 0) + 1)` の前線から落ちるが背骨ではない（`p` は目標 `π` の中にある）。
それでも前線の二つの性質（`R[k]` の前線は `R` と `R[0]` の共通の点か `p[k]` の前線の点、`p[0]` の前線は `R[0]` の前線）
は成り立ち、場合 B に要るのはこちらだけ。小さい `Ω` や `Ξ_2` を含む約 3000 個の項の検査で例外はない。 -/

namespace RTKA.Fund

open Tm W

/-- 葉：前線から落ちる種について、列の前線の性質 -/
def LostFr : Prop :=
  ∀ (m : Nat) (R p : Tm), 1 ≤ m → WNF R → isPrincipal R = true → dom R = .omega →
    p ∈ fr (.K m) R → p ≠ R → p ∉ fr (.K m) ((info R).seq.nat 0) → ¬ Lt ((info R).seq.nat 0) (.K m) →
    dom p = .omega ∧ (∀ k, isPrincipal ((info R).seq.nat k) = true) ∧
    (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) →
      (f ∈ fr (.K m) R ∧ f ∈ fr (.K m) ((info R).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
    (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info R).seq.nat 0))

theorem floorBSeedN_of_lostFr (hL : LostFr) : FloorBSeedN := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K _hdir hshape
  have hξ := ht.psi.piF
  have hm := hξ.xi.1
  have hqF := hξ.xi.2.1
  have hKF := WNF.K' hm
  obtain ⟨-, hfF1⟩ := s0_first_xi hξ hs
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRN := summands_WNF _ hqF R hRm
  have hRF := hRN.1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt p (.K m) := (fr_spec hpu).2
  have hR0' : fund R .zero = (info R).seq.nat 0 := fund_omega hRd 0
  have hRI := (seqI_dom_nat hRF hRd).1.good
  obtain ⟨hpd, hprin, hfk, hf0⟩ := hL m R p hm hRF hRN.2 hRd hpu (Ne.symm (Ne.symm hpR))
    (by rw [← hR0']; exact hp0) (by rw [← hR0']; exact hR0K)
  have hpI := (seqI_dom_nat hpF hpd).1.good
  have hRK : ¬ Lt R (.K m) := fun hRK => hR0K (by
    rw [hR0']; exact lt_transY (hRI 0).1 hRF hKF (hRI 0).2.1 hRK)
  have hR0 : fund R .zero = (info R).seq.nat 0 := hR0'
  have hfrWNF : ∀ x, x ∈ frB (.Xi m q) (.Xi m q) → WNF x := fun x hx => by
    rw [frB_eq_fr] at hx
    exact hξ.of_mem_subs (fr_spec hx).1
  have hfrR : ∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p := by
    intro k f hf
    rcases hfk k f hf with ⟨h1, h2⟩ | h3
    · have hfq : f ∈ fr (.K m) q := (mem_fr_iff hqF).mpr ⟨_, hRm, h1⟩
      rcases le_maxL hfrWNF hp (by rw [frB_eq_fr]; exact fr_xi_self hξ hfq) with e | h
      · subst e; rw [hR0] at hp0; exact absurd h2 hp0
      · exact h
    · have hpkF := (hpI k).1
      have hfF := hpkF.of_mem_subs (fr_spec h3).1
      exact lt_of_le_of_ltY hfF hpkF hpF (fr_K_le hm _ hpkF f h3) (hpI k).2.1
  have h0 : Lt ((info p).seq.nat 0) (.Xi m (succT (fund q .zero))) := by
    have hp0F := (hpI 0).1
    have hp0K : Lt ((info p).seq.nat 0) (.K m) := lt_transY hp0F hpF hKF (hpI 0).2.1 hpK
    refine Classical.byContradiction fun hn => ?_
    have hle := le_of_not_ltY hp0F hfF1 hn
    obtain ⟨f, hf, hff⟩ := front_ge_xi hfF1 hp0F hle hp0K
    have hf0' : f ∈ fr (.K m) (fund R .zero) := by rw [hR0]; exact hf0 f hf
    have hfF : WNF f := hp0F.of_mem_subs (fr_spec hf).1
    exact not_lt_of_leY hfF1 hfF hff (floor_R0_fr_lt ht hs hsum hf0')
  exact floorBSeed_core m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hshape
    hprin hRK hfrR h0 hpd

theorem ladderLB_of_leaves109 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLF : LostFr) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves104 hI hD hS hSA hSD hSI hFL (floorBSeedN_of_lostFr hLF) hFM

end RTKA.Fund
