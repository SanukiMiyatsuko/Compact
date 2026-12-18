import Compact.FS.LadFloorRest21

/-! 場合 B の種の葉を、`R` の列についての性質だけの葉 `FloorBSeedN3` に縮める。

`R[k]` が主要項、`R ≥ K_m`、`R[k]` の前線が種 `p` 未満、`p[0] < first`、`p` が `ω` 型、の五つが分かれば、
証明済みの `FloorBSeedD2` から残りの性質（前線の性質・保護・種への戻り）が出る（`floorBSeed_core`）。
背骨の場合はこの五つが成り立つ（`LadFloorRest21`）ので、葉は背骨でない場合のこの五つだけになる。 -/

namespace RTKA.Fund

open Tm W

/-- 五つの性質から場合 B の種の結論を出す -/
theorem floorBSeed_core :
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre, R, (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p ≠ R → dom R = .omega → p ∈ fr (.K m) R → Lt p (fund R .zero) → ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) →
      p ∉ fr (.K m) (fund R .zero) → ¬ Lt (fund R .zero) (.K m) →
      ((∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ Lt (s0X (.Xi m q) m q).first κ) ∨ ∃ V, p = .Xi m V) →
      (∀ k, isPrincipal ((info R).seq.nat k) = true) → ¬ Lt R (.K m) →
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) →
      Lt ((info p).seq.nat 0) (.Xi m (succT (fund q .zero))) → dom p = .omega →
      (∀ x, WNF x → Le p x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le p f) ∧
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) ∧
      (∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
        (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
      (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)) := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hshape hprin hRK hfrR h0 hpd
  have hξ := ht.psi.piF
  have hqF := hξ.xi.2.1
  obtain ⟨hfe, hfF1⟩ := s0_first_xi hξ hs
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have hpI := (seqI_dom_nat hpF hpd).1.good
  have hp0f : Lt ((info p).seq.nat 0) (s0X (.Xi m q) m q).first := by rw [hfe]; exact h0
  -- 種の目標は `Ω` でない
  have hshape' : (∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ IsOF κ ∧ Lt (s0X (.Xi m q) m q).first κ) ∨
      ∃ V, p = .Xi m V := by
    rcases hshape with ⟨σ, κ, b, hpe, hl, hfκ⟩ | h
    · have hPF : WNF (.Psi σ κ b) := hpe ▸ hpF
      rcases hPF.psi.tgt.cases hPF.psi.piF with ⟨c, hc⟩ | hκ
      · exfalso
        subst hc hpe
        rw [hfe] at hfκ
        obtain ⟨hcF, -, -, -, -, hσ⟩ := hPF.psiOm
        subst hσ
        have hfc : Lt (.Xi m (succT (fund q .zero))) c := (lt_OF_omG (xiOF _ _) hfF1 hcF).mp hfκ
        have hcp : Lt c (.Psi .zero (.Om c) b) := FWOrder.cx hPF
        have hc0 := (seqI_dom_nat hPF hpd).2 0 c (mem_subs_psi_c _ _ _)
          (ne_of_size_lt (by simp only [Tm.size]; omega)) hcp
        have hp0F := (hpI 0).1
        exact not_lt_of_leY hfF1 hp0F (Or.inr (lt_transY hfF1 hcF hp0F hfc hc0)) h0
      · exact Or.inl ⟨σ, κ, b, hpe, hl, hκ, hfκ⟩
    · exact Or.inr h
  have hfge : ∀ x, WNF x → Le p x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le p f := by
    intro x hx h1 h2
    rcases hshape' with ⟨σ, κ, b, hpe, hl, hκ, -⟩ | ⟨V, hpe⟩
    · subst hpe; exact front_ge_psi hpF hκ hl hx h1 h2
    · subst hpe; exact front_ge_xi hpF hx h1 h2
  -- 一般の形
  have hG : FloorBGen m q R p := by
    refine ⟨hprin, (fr_spec hpu).1, hpd, h0, ?_⟩
    rcases hshape with ⟨σ, κ, b, hpe, -⟩ | ⟨V, hpe⟩ <;> subst hpe <;> rfl
  obtain ⟨hM, hSR0⟩ := floorBSeedD2_proved m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm
    hp0 hR0K hG hRK hshape' hfrR hp0f
  refine ⟨hfge, hfrR, ?_, hSR0⟩
  rcases hshape' with ⟨σ, κ, b, hpe, hl, hκ, hfκ⟩ | ⟨V, hpe⟩
  · by_cases hκx : ∃ n a, κ = .Xi n a
    · obtain ⟨n, W, hκe⟩ := hκx
      subst hκe
      have hn : n = m := hl
      subst hn hpe
      have hκF := hpF.psi.piF
      have hY := floorB_lt_U ht hsum hG hRd hpR0 hκF.xi.2.1
        (subs_psi_p (subs_xi (self_mem_subs W)))
        (floorB_q0_lt_U ht hs hsum hG hRd hRK hpu hκF (subs_psi_p (subs_xi (self_mem_subs W))) hfκ
          fun w hw => FWOrder.k2t hpF w (fr_xi_self hκF hw))
      exact floorB_prot_psi hpF hY
    · exact hM ⟨σ, κ, b, hpe, fun n a e => hκx ⟨n, a, e⟩⟩
  · subst hpe
    have hY := floorB_lt_U ht hsum hG hRd hpR0 hpF.xi.2.1 (subs_xi (self_mem_subs V))
      (floorB_q0_lt_U ht hs hsum hG hRd hRK hpu hpF (subs_xi (self_mem_subs V)) hfp
        fun w hw => FWOrder.k2x hpF w hw)
    exact floorB_prot_xi hpF hY

/-- 背骨でない場合の葉：五つの性質 -/
def FloorBSeedN3 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre, R, (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p ≠ R → dom R = .omega → p ∈ fr (.K m) R → Lt p (fund R .zero) → ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) →
      p ∉ fr (.K m) (fund R .zero) → ¬ Lt (fund R .zero) (.K m) →
      ((∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ Lt (s0X (.Xi m q) m q).first κ) ∨ ∃ V, p = .Xi m V) →
      ¬ BSpine m p R →
      (∀ k, isPrincipal ((info R).seq.nat k) = true) ∧ ¬ Lt R (.K m) ∧
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) ∧
      Lt ((info p).seq.nat 0) (.Xi m (succT (fund q .zero))) ∧ dom p = .omega

theorem floorBSeedN2_of (hN : FloorBSeedN3) : FloorBSeedN2 := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hB hshape
  obtain ⟨hprin, hRK, hfrR, h0, hpd⟩ := hN m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hshape hB
  exact floorBSeed_core m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hshape hprin hRK hfrR h0 hpd

theorem ladderLB_of_leaves106 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBN : FloorBSeedN3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves105 hI hD hS hSA hSD hSI hFL (floorBSeedN2_of hFBN) hFM

end RTKA.Fund
