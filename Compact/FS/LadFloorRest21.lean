import Compact.FS.LadFloorRest20

/-! `FloorBSeedN`（場合 B の非直接型）のうち、最後の加数 `R` が種 `p` への「背骨」になっている場合を閉じる。

背骨 `BSpine m p R`：`R = p`、または `R = Ψ_0(π, H ⊕ L)` で `R` の列が `L` の列をそのまま差し込み
（`R[k] = Ψ_0(π, H ⊕ L[k])`）、`L` がまた背骨。直接型 `FloorBDirect` は一段の背骨。
このとき `R[k]` の前線は `R` と `R[0]` の共通の前線か `p[k]` の前線で、`p[0]` の前線は `R[0]` の前線。
これで前線の性質と `p[0] < first` が出て、証明済みの `FloorBSeedD2` に帰着する。 -/

namespace RTKA.Fund

open Tm W

/-- 種 `p` への背骨 -/
inductive BSpine (m : Nat) (p : Tm) : Tm → Prop
  | base : BSpine m p p
  | step {π X L : Tm} {H : List Tm} : summands X = H ++ [L] →
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) H L (info L).seq .zero .zero →
      dom L = .omega → ¬ Lt (.Psi .zero π X) (.K m) → BSpine m p L → BSpine m p (.Psi .zero π X)

theorem floorBSeedD2_proved : FloorBSeedD2 :=
  floorBSeedD2_of (floorBSeedD3_of (floorBSeedD4_of (floorBSeedD5_of floorBSeedD6)))

theorem bspine_dom {m : Nat} {p R : Tm} (h : BSpine m p R) (hd : dom R = .omega) : dom p = .omega := by
  induction h with
  | base => exact hd
  | step _ _ hL _ _ ih => exact ih hL

/-- 背骨の前線：`R[k]` の前線は `R` と `R[0]` の共通の前線か `p[k]` の前線、`p[0]` の前線は `R[0]` の前線 -/
theorem bspine_fr {m : Nat} (hm : 1 ≤ m) {p R : Tm} (h : BSpine m p R) (hRF : WNF R) (hRd : dom R = .omega) :
    (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) →
      (f ∈ fr (.K m) R ∧ f ∈ fr (.K m) ((info R).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
    (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info R).seq.nat 0)) := by
  induction h with
  | base => exact ⟨fun _ _ hf => Or.inr hf, fun _ hf => hf⟩
  | @step π X L H hX hseq hLd hRK _ ih =>
    have hXF := hRF.psi.aF
    have hXN : NFL (H ++ [L]) := by rw [← hX]; exact nfl_summands hXF
    have hLm : L ∈ summands X := by rw [hX]; simp
    have hLF := (summands_WNF _ hXF L hLm).1
    have hHN : NFL H := nfl_append_left hXN
    have hHF : WNF (ofSummands H) := wnf_ofSummands hHN
    have hLI := (seqI_dom_nat hLF hLd).1.good
    have hRI := (seqI_dom_nat hRF hRd).1.good
    obtain ⟨ihk, ih0⟩ := ih hLF hLd
    have hnb : ∀ σ, (info L).seq.dom ≠ .big σ := fun σ e => by
      have : dom L = .big σ := e
      rw [hLd] at this; cases this
    have hk : ∀ k, (info (.Psi .zero π X)).seq.nat k =
        .Psi .zero π (combine (.psi0 π) H .zero .zero ((info L).seq.nat k)) := fun k => by
      rw [hseq, app_nat_of_not_big hnb]; rfl
    have hnot : ∀ k, ¬ Lt (.Psi .zero π (combine (.psi0 π) H .zero .zero ((info L).seq.nat k))) (.K m) := by
      intro k hlt
      have hW := hk k ▸ (hRI k).1
      exact hRK ((lt_K_iffY hRF hm).mpr ((lt_K_iffY hW hm).mp hlt))
    have hto0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
      fun f hf => by
        rw [hk 0, mem_fr_psi0_K (hnot 0)]
        exact Or.inr (fr_combine_psi0_of_x hHF WNF.zero WNF.zero (hLI 0).1 hf)
    refine ⟨fun k f hf => ?_, fun f hf => hto0 f (ih0 f hf)⟩
    rw [hk k, mem_fr_psi0_K (hnot k)] at hf
    rcases hf with hf | hf
    · refine Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inl hf), ?_⟩
      rw [hk 0, mem_fr_psi0_K (hnot 0)]; exact Or.inl hf
    · have hLkF := (hLI k).1
      rcases mem_fr_combine_psi0 hHF WNF.zero WNF.zero hLkF hf with h | h | h | h
      · have hX1 : f ∈ fr (.K m) X := by
          rw [fr_ofSummands, List.mem_flatMap] at h
          obtain ⟨s, hs, hfs⟩ := h
          exact (mem_fr_iff hXF).mpr ⟨s, by rw [hX]; simp [hs], hfs⟩
        have hL0F := (hLI 0).1
        have hHs : summands (ofSummands H) = H :=
          summands_ofSummands H fun s hs => (summands_WNF _ hXF s (by rw [hX]; simp [hs])).2
        have hkeep : ∀ s hd r, s ∈ summands (ofSummands H) →
            summands (nsum (oadd .zero ((info L).seq.nat 0)) .zero) = hd :: r → leB hd s = true := by
          intro s hd r hs hsr
          rw [hHs] at hs
          rw [zero_oadd hL0F, nsum_zero _ hL0F] at hsr
          have hsX : s ∈ summands X := by rw [hX]; simp [hs]
          have hsF := (summands_WNF _ hXF s hsX).1
          have hdm : hd ∈ summands ((info L).seq.nat 0) := by rw [hsr]; simp
          have hdF := (summands_WNF _ hL0F hd hdm).1
          have hps : Le L s := le_of_ne_gtY hLF hsF (le_of_nfl_append (rest := []) hXN s hs)
          have hdp : Lt hd L := lt_of_le_of_ltY hdF hL0F hLF (summand_le hL0F hdm) (hLI 0).2.1
          exact le_leB (Or.inr (lt_of_lt_of_leY hdF hLF hsF hdp hps))
        have h0 : f ∈ fr (.K m) (combine (.psi0 π) H .zero .zero ((info L).seq.nat 0)) :=
          fr_oadd_of_left hHF (wnf_nsum (wnf_oadd WNF.zero hL0F) WNF.zero) hkeep h
        refine Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inr hX1), ?_⟩
        rw [hk 0, mem_fr_psi0_K (hnot 0)]; exact Or.inr h0
      · simp [fr] at h
      · rcases ihk k f h with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inr ((mem_fr_iff hXF).mpr ⟨L, hLm, h1⟩)), hto0 f h2⟩
        · exact Or.inr h3
      · simp [fr] at h

/-- 背骨でない場合だけを残した葉 -/
def FloorBSeedN2 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre, R, (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p ≠ R → dom R = .omega → p ∈ fr (.K m) R → Lt p (fund R .zero) → ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) →
      p ∉ fr (.K m) (fund R .zero) → ¬ Lt (fund R .zero) (.K m) →
      ¬ BSpine m p R →
      ((∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ Lt (s0X (.Xi m q) m q).first κ) ∨ ∃ V, p = .Xi m V) →
      (∀ x, WNF x → Le p x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le p f) ∧
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) ∧
      (∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
        (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
      (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n))

theorem floorBSeedN_of (hN : FloorBSeedN2) : FloorBSeedN := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hshape
  by_cases hB' : ¬ BSpine m p R
  · exact hN m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hB' hshape
  have hB : BSpine m p R := Classical.byContradiction hB'
  have hξ := ht.psi.piF
  have hm := hξ.xi.1
  have hqF := hξ.xi.2.1
  have hKF := WNF.K' hm
  obtain ⟨hfe, hfF1⟩ := s0_first_xi hξ hs
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt p (.K m) := (fr_spec hpu).2
  have hpd : dom p = .omega := bspine_dom hB hRd
  have hpI := (seqI_dom_nat hpF hpd).1.good
  obtain ⟨π, X, hRe, hRK⟩ : ∃ π X, R = .Psi .zero π X ∧ ¬ Lt R (.K m) := by
    cases hB with
    | base => exact absurd rfl hpR
    | step _ _ _ hRK _ => exact ⟨_, _, rfl, hRK⟩
  obtain ⟨hfk, hf0⟩ := bspine_fr hm hB hRF hRd
  have hR0 : fund R .zero = (info R).seq.nat 0 := fund_omega hRd 0
  -- 前線の性質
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
  -- `p[0] < first`
  have h0 : Lt ((info p).seq.nat 0) (.Xi m (succT (fund q .zero))) := by
    have hp0F := (hpI 0).1
    have hp0K : Lt ((info p).seq.nat 0) (.K m) := lt_transY hp0F hpF hKF (hpI 0).2.1 hpK
    refine Classical.byContradiction fun hn => ?_
    have hle := le_of_not_ltY hp0F hfF1 hn
    obtain ⟨f, hf, hff⟩ := front_ge_xi hfF1 hp0F hle hp0K
    have hf0' : f ∈ fr (.K m) (fund R .zero) := by rw [hR0]; exact hf0 f hf
    have hfF : WNF f := hp0F.of_mem_subs (fr_spec hf).1
    exact not_lt_of_leY hfF1 hfF hff (floor_R0_fr_lt ht hs hsum hf0')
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
    have hnb : ∀ k, isPrincipal ((info R).seq.nat k) = true := by
      cases hB with
      | base => exact absurd rfl hpR
      | step _ hseq hLd _ _ =>
        intro k
        have hnb : ∀ σ, (info _).seq.dom ≠ .big σ := fun σ e => by
          have : dom _ = .big σ := e
          rw [hLd] at this; cases this
        rw [hseq, app_nat_of_not_big hnb]; rfl
    refine ⟨hnb, (fr_spec hpu).1, hpd, h0, ?_⟩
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

theorem ladderLB_of_leaves105 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBN : FloorBSeedN2) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves104 hI hD hS hSA hSD hSI hFL (floorBSeedN_of hFBN) hFM

end RTKA.Fund
