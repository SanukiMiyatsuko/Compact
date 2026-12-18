import Compact.FS.LadXiSeedP

/-! `FloorXiLimRest13` の場合 B（種 `p` が最後の加数 `R` の前線の奥）は空ではない（例：
`q = Ψ^0_{K⁺}(K + K + p)`、`p = Ψ^0_{Ξ_1(K⁺)}(K⁺ + ω)`）。列は `t[n] = Ξ_m(pre ⊕ R[n] ⊕ p)` なので、
種つきの Ξ の列の一般形 `lbi_xi_seed_nat_genP` に帰着し、種 `p` についての性質を葉 `FloorBSeed` に残す。 -/

namespace RTKA.Fund

open Tm W

/-- 場合 B の種 `p` について示すべき性質 -/
def FloorBSeed : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre, R, (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p ≠ R → dom R = .omega → p ∈ fr (.K m) R → Lt p (fund R .zero) → ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) →
      p ∉ fr (.K m) (fund R .zero) → ¬ Lt (fund R .zero) (.K m) →
      ((∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ Lt (s0X (.Xi m q) m q).first κ) ∨ ∃ V, p = .Xi m V) →
      (∀ x, WNF x → Le p x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le p f) ∧
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) ∧
      (∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
        (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
      (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n))

/-- 場合 A だけを残した葉 -/
def FloorXiLimRest14 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p = R → summands q = pre₂ ++ [R₂, p] →
      (dom R₂ = .omega ∨ R₂ = .K m ∨ R₂ = succK m ∨ PSpine (.K m) R₂) →
      ¬ (∃ V, p = .Xi m V ∧ (dom R₂ = .omega ∨ R₂ = .K m ∨ (PSpine (.K m) R₂ ∧ Tm.Xi m V ∉ subs R₂))) →
      (p ∈ subs R₂ → ∃ g, g ∈ fr (.K m) R₂ ∧ p ∈ subs g ∧ g ≠ p ∧ Lt g (s0X (.Xi m q) m q).first) →
      LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest13_of (hA : FloorXiLimRest14) (hB : FloorBSeed) : FloorXiLimRest13 := by
  intro m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he hc
  rcases hc with ⟨h1, h2, h3, h4, h5⟩ | ⟨hpR, h1, h2, h3, hdR, hpu, h5, hR, h6, h7, h8⟩
  · exact hA m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he h1 h2 h3 h4 h5
  subst h1 h2 h3
  obtain ⟨hfge, hfrR, hprot, hSR0⟩ := hB m q pre₂ R₂ ht hs hsum hIH hd p hp hlt hsp he hpR hdR hpu h5 hR h6 h7 h8
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hKF := WNF.K' hm
  have hqF := hρ.xi.2.1
  obtain ⟨hfe, hsF1⟩ := s0_first_xi hρ hs
  have hRm : R₂ ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R₂ := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRp : isPrincipal R₂ = true := (summands_WNF _ hqF R₂ hRm).2
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt p (.K m) := (fr_spec hpu).2
  have hpn := fr_node hpu
  have hpP : isPrincipal p = true := by
    rcases hpn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hN : NFL (pre₂ ++ [R₂]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRle : ∀ s, s ∈ pre₂ → Le R₂ s := fun s hs' =>
    le_of_ne_gtY hRF (hpreN.1 s hs').1 (le_of_nfl_append (rest := []) hN s hs')
  have hR0F : WNF (fund R₂ .zero) := fund_wnf hRF WNF.zero
  have hR0 : Lt (fund R₂ .zero) R₂ := fund_zero_lt hRF (by
    intro e
    rw [e] at hRp
    simp [isPrincipal] at hRp)
  have hKR : Lt (.K m) R₂ := lt_of_le_of_ltY hKF hR0F hRF (le_of_not_ltY hR0F hKF h7) hR0
  have hRS : Lt R₂ (succK m) := by
    have hqS : Le q (succK m) := le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1
    rcases le_transY hRF hqF (WNF.succK hm) (summand_le hqF hRm) hqS with e | h
    · rw [e] at hdR
      exact absurd hdR (by simp [dom, info, SeqD.dom, succK, isSucc, summands])
    · exact h
  have hRs : R₂ ∈ subs (.Psi .zero (.Xi m q) (sc q)) := subs_psi_p (subs_xi (mem_subs_of_mem_summands hRm))
  have hRne : R₂ ≠ .Psi .zero (.Xi m q) (sc q) := ne_of_size_lt (by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
    simp only [Tm.size]
    omega)
  have hLR := (hIH R₂ hRs hRne).nat hdR
  have hfrpre : ∀ f, f ∈ fr (.K m) (ofSummands pre₂) → Lt f p := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    have h1 := floor_pre_fr_lt ht hs hsum hs' hfs
    rw [hfe] at hlt
    exact lt_transY (hpreF.of_mem_subs (fr_spec hf).1) hsF1 hpF h1 hlt
  -- 列の形
  obtain ⟨L₀, rest₀, -, -, hpR₂, -, -⟩ := splitGtD_spec hsp
  have hv : vTail (.Xi m q) m q p = .app (.Xi m q) (.xi m) pre₂ R₂ (info R₂).seq p .zero := by
    unfold vTail
    rw [hsp]
    dsimp only
    rw [mkApp_xi (Or.inr hpR₂)]
  have hnb : ∀ σ, (info R₂).seq.dom ≠ .big σ := fun σ e => by
    rw [show (info R₂).seq.dom = dom R₂ from rfl, hdR] at e
    cases e
  have hseq : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (xA .zero pre₂ p ((info R₂).seq.nat k)) := fun k => by
    rw [he, hv, app_nat_of_not_big hnb k]
    rfl
  -- `pre₂ ⊕ R[k] ⊕ p < K_m⁺`
  have hI := seqI_dom_nat hRF hdR
  have hSp : isPrincipal (succK m) = true := rfl
  have hpreS : Lt (ofSummands pre₂) (succK m) := by
    have hqe : q = oadd (ofSummands pre₂) R₂ := eq_oadd_last hqF hsum
    have h1 := oadd_lt_oadd hpreF WNF.zero hRF (zero_lt (by intro e; rw [e] at hRp; simp [isPrincipal] at hRp))
    rw [oadd_zero, ← hqe] at h1
    exact lt_of_lt_of_leY hpreF hqF (WNF.succK hm) h1 (le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1)
  have hBS : ∀ k, Lt (oadd (oadd (ofSummands pre₂) ((info R₂).seq.nat k)) p) (succK m) := fun k => by
    have hxF := (hI.1.good k).1
    have hxS : Lt ((info R₂).seq.nat k) (succK m) :=
      lt_transY hxF hRF (WNF.succK hm) (hI.1.good k).2.1 hRS
    refine oadd_lt_prin (wnf_oadd hpreF hxF) hpF hSp (oadd_lt_prin hpreF hxF hSp hpreS hxS) ?_
    exact lt_transY hpF hRF (WNF.succK hm) (lt_transY hpF hKF hRF hpK hKR) hRS
  exact ladL_of_nat fun hd' n => lbi_xi_seed_nat_genP ht hd' hpF hpP hpn hpK hm hfge hpreN hRF hRp hRle hKR hRS
    hdR hLR hfrpre hfrR hBS hprot hseq hSR0 n

/-- 全体の帰着（場合 B を種の性質に帰着した後の 9 個の葉） -/
theorem ladderLB_of_leaves97 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFB : FloorBSeed) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves96 hI hD hS hSA hSD hSI (floorXiLimRest13_of hFL hFB) hFM

end RTKA.Fund
