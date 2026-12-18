import Compact.FS.LadFloorRest22

/-! 場合 B の種の葉を、文脈（`Ξ_m(q)` の前線の最大など）によらない列の性質 `LostSpine` に言い換える。

`R` の前線の元 `p` が `R[0]` の前線から「落ちる」（`p < R[0]`、`p ∉ fr(R[0])`、`R[0] ≥ K_m`）なら、
`R` は `p` への `Ω` の段も許す背骨 `GSpine`（`Ψ_0(π, H ⊕ L)` で `R[k] = Ψ_0(π, H ⊕ L[k])`、
または `Ω_c`（`c = H ⊕ L`、`K_m` 未満でもよい）で `R[k] = Ω_{H ⊕ L[k] + 1}`、`L` がまた背骨）である、というのが葉。
約 88 万個の項の検査で例外はない。背骨なら列の五つの性質が出て、`floorBSeed_core` で場合 B が閉じる。 -/

namespace RTKA.Fund

open Tm W

/-- `Ω` の段も許す、種 `p` への背骨 -/
inductive GSpine (m : Nat) (p : Tm) : Tm → Prop
  | base : GSpine m p p
  | psi {π X L : Tm} {H : List Tm} : summands X = H ++ [L] →
      (∀ k, (info (.Psi .zero π X)).seq.nat k = .Psi .zero π (combine (.psi0 π) H .zero .zero ((info L).seq.nat k))) →
      dom L = .omega → ¬ Lt (.Psi .zero π X) (.K m) → GSpine m p L → GSpine m p (.Psi .zero π X)
  | om {c L : Tm} {H : List Tm} : summands c = H ++ [L] →
      (∀ k, (info (.Om c)).seq.nat k = .Om (sc (oadd (ofSummands H) ((info L).seq.nat k)))) →
      dom L = .omega → GSpine m p L → GSpine m p (.Om c)

/-- 葉：前線から落ちる種への背骨。注意：この葉は偽（反例は `LadFloorRest25` の冒頭）。この経路は使わず、`LostFr` を使う -/
def LostSpine : Prop :=
  ∀ (m : Nat) (R p : Tm), 1 ≤ m → WNF R → isPrincipal R = true → dom R = .omega →
    p ∈ fr (.K m) R → p ≠ R → Lt p (fund R .zero) → p ∉ fr (.K m) (fund R .zero) →
    ¬ Lt (fund R .zero) (.K m) → GSpine m p R

theorem gspine_dom {m : Nat} {p R : Tm} (h : GSpine m p R) (hd : dom R = .omega) : dom p = .omega := by
  induction h with
  | base => exact hd
  | psi _ _ hL _ _ ih => exact ih hL
  | om _ _ hL _ ih => exact ih hL

/-- 先頭の加数の列 `H` が `L[0]` の先頭以上なら残る -/
theorem keep_of_last {X L : Tm} {H : List Tm} (hXF : WNF X) (hX : summands X = H ++ [L]) (hLF : WNF L)
    (hL0F : WNF ((info L).seq.nat 0)) (hL0 : Lt ((info L).seq.nat 0) L) :
    ∀ s hd r, s ∈ summands (ofSummands H) → summands ((info L).seq.nat 0) = hd :: r → leB hd s = true := by
  have hXN : NFL (H ++ [L]) := by rw [← hX]; exact nfl_summands hXF
  have hHs : summands (ofSummands H) = H :=
    summands_ofSummands H fun s hs => (summands_WNF _ hXF s (by rw [hX]; simp [hs])).2
  intro s hd r hs hsr
  rw [hHs] at hs
  have hsX : s ∈ summands X := by rw [hX]; simp [hs]
  have hsF := (summands_WNF _ hXF s hsX).1
  have hdm : hd ∈ summands ((info L).seq.nat 0) := by rw [hsr]; simp
  have hdF := (summands_WNF _ hL0F hd hdm).1
  have hps : Le L s := le_of_ne_gtY hLF hsF (le_of_nfl_append (rest := []) hXN s hs)
  have hdp : Lt hd L := lt_of_le_of_ltY hdF hL0F hLF (summand_le hL0F hdm) hL0
  exact le_leB (Or.inr (lt_of_lt_of_leY hdF hLF hsF hdp hps))

/-- 背骨の前線 -/
theorem gspine_fr {m : Nat} (hm : 1 ≤ m) {p R : Tm} (h : GSpine m p R) (hRF : WNF R) (hRd : dom R = .omega) :
    (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) →
      (f ∈ fr (.K m) R ∧ f ∈ fr (.K m) ((info R).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
    (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info R).seq.nat 0)) := by
  induction h with
  | base => exact ⟨fun _ _ hf => Or.inr hf, fun _ hf => hf⟩
  | @psi π X L H hX hk hLd hRK _ ih =>
    have hXF := hRF.psi.aF
    have hXN : NFL (H ++ [L]) := by rw [← hX]; exact nfl_summands hXF
    have hLm : L ∈ summands X := by rw [hX]; simp
    have hLF := (summands_WNF _ hXF L hLm).1
    have hHF : WNF (ofSummands H) := wnf_ofSummands (nfl_append_left hXN)
    have hLI := (seqI_dom_nat hLF hLd).1.good
    have hRI := (seqI_dom_nat hRF hRd).1.good
    obtain ⟨ihk, ih0⟩ := ih hLF hLd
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
        have hkeep0 := keep_of_last hXF hX hLF hL0F (hLI 0).2.1
        have hkeep : ∀ s hd r, s ∈ summands (ofSummands H) →
            summands (nsum (oadd .zero ((info L).seq.nat 0)) .zero) = hd :: r → leB hd s = true := by
          intro s hd r hs hsr
          rw [zero_oadd hL0F, nsum_zero _ hL0F] at hsr
          exact hkeep0 s hd r hs hsr
        have h0 : f ∈ fr (.K m) (combine (.psi0 π) H .zero .zero ((info L).seq.nat 0)) :=
          fr_oadd_of_left hHF (wnf_nsum (wnf_oadd WNF.zero hL0F) WNF.zero) hkeep h
        refine Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inr hX1), ?_⟩
        rw [hk 0, mem_fr_psi0_K (hnot 0)]; exact Or.inr h0
      · simp [fr] at h
      · rcases ihk k f h with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inr ((mem_fr_iff hXF).mpr ⟨L, hLm, h1⟩)), hto0 f h2⟩
        · exact Or.inr h3
      · simp [fr] at h
  | @om c L H hc hk hLd _ ih =>
    have hcF := hRF.om.1
    have hcN : NFL (H ++ [L]) := by rw [← hc]; exact nfl_summands hcF
    have hLm : L ∈ summands c := by rw [hc]; simp
    have hLF := (summands_WNF _ hcF L hLm).1
    have hHF : WNF (ofSummands H) := wnf_ofSummands (nfl_append_left hcN)
    have hLI := (seqI_dom_nat hLF hLd).1.good
    obtain ⟨ihk, ih0⟩ := ih hLF hLd
    have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Om c)).seq.nat k) ↔
        f ∈ fr (.K m) (oadd (ofSummands H) ((info L).seq.nat k)) := fun k f => by
      rw [hk k]; show f ∈ fr (.K m) (sc _) ↔ _; rw [sc, fr_succT]
    have hto0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Om c)).seq.nat 0) :=
      fun f hf => (hfrk 0 f).mpr (fr_oadd_of_right hHF (hLI 0).1 hf)
    have hRc : ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) (.Om c) := fun f hf => hf
    refine ⟨fun k f hf => ?_, fun f hf => hto0 f (ih0 f hf)⟩
    rw [hfrk k] at hf
    rcases mem_fr_oadd hHF (hLI k).1 hf with h | h
    · have hc1 : f ∈ fr (.K m) c := by
        rw [fr_ofSummands, List.mem_flatMap] at h
        obtain ⟨s, hs, hfs⟩ := h
        exact (mem_fr_iff hcF).mpr ⟨s, by rw [hc]; simp [hs], hfs⟩
      refine Or.inl ⟨hRc f hc1, (hfrk 0 f).mpr ?_⟩
      exact fr_oadd_of_left hHF (hLI 0).1 (keep_of_last hcF hc hLF (hLI 0).1 (hLI 0).2.1) h
    · rcases ihk k f h with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨hRc f ((mem_fr_iff hcF).mpr ⟨L, hLm, h1⟩), hto0 f h2⟩
      · exact Or.inr h3

theorem floorBSeedN_of_lost (hL : LostSpine) : FloorBSeedN := by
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
  have hB := hL m R p hm hRF hRN.2 hRd hpu (Ne.symm (Ne.symm hpR)) hpR0 hp0 hR0K
  have hpd : dom p = .omega := gspine_dom hB hRd
  have hpI := (seqI_dom_nat hpF hpd).1.good
  have hRI := (seqI_dom_nat hRF hRd).1.good
  have hR0' : fund R .zero = (info R).seq.nat 0 := fund_omega hRd 0
  obtain ⟨hprin, hRK⟩ : (∀ k, isPrincipal ((info R).seq.nat k) = true) ∧ ¬ Lt R (.K m) := by
    cases hB with
    | base => exact absurd rfl hpR
    | psi _ hk _ hRK _ => exact ⟨fun k => by rw [hk k]; rfl, hRK⟩
    | om _ hk _ _ => exact ⟨fun k => by rw [hk k]; rfl, fun hRK => hR0K (by
        rw [hR0']; exact lt_transY (hRI 0).1 hRF hKF (hRI 0).2.1 hRK)⟩
  obtain ⟨hfk, hf0⟩ := gspine_fr hm hB hRF hRd
  have hR0 : fund R .zero = (info R).seq.nat 0 := fund_omega hRd 0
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

theorem ladderLB_of_leaves107 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : LostSpine) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves104 hI hD hS hSA hSD hSI hFL (floorBSeedN_of_lost hLS) hFM

end RTKA.Fund
