import Compact.FS.LadKeepFr73

/-!
# 前線の保存（74）：天井と目標が違う Ψ^0 の生成の大きい共終数の列の 0 番目、床で γ の大きい加数への挿入では前線が保たれる
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem nat0_psi0_seedBigT {τ κ P c σ : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hKn : ∀ n, σ ≠ .K n) (hlt : ltB σ τ = false) :
    ∃ k', (k' = c ∨ k' = adjCut (.psi0 κ) pre P (r.big .zero) c) ∧
      (SeqD.app τ (.psi0 κ) pre R r P c).nat 0 = .Psi .zero κ (combine (.psi0 κ) pre k' P (r.big .zero)) := by
  cases hcut : startCut τ σ (.psi0 κ) pre R r c P with
  | true => exact ⟨_, Or.inr rfl, by rw [app_nat_cut hd hlt hcut]; rfl⟩
  | false =>
    refine ⟨c, Or.inl rfl, ?_⟩
    have hck : canonK σ (.psi0 κ) pre R = false := by cases σ <;> simp_all [canonK]
    have hsd : seedN τ σ (.psi0 κ) pre R r c P = P := by
      unfold seedN
      rw [hcut]
      rfl
    have hg0 : gam τ σ (.psi0 κ) pre R r c P 0 = .zero := by
      by_cases ho : outsideMode τ σ (.psi0 κ) pre R = true
      · have h := hcut
        unfold startCut at h
        rw [hck, ho] at h
        simpa using h
      · simp only [gam, hck, ho]
        cases σ <;> simp_all [seedOut]
    rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
    show Tm.Psi .zero κ (argOf τ σ (.psi0 κ) pre R r c P .zero) = _
    unfold argOf
    by_cases ho : outsideMode τ σ (.psi0 κ) pre R = true
    · simp [hck, ho]
    · simp [hck, ho, seedOut]

end RTKA.Fund

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 `Ψ^ζ_κ(γ)` の床で、種を `γ` の共終数の大きい加数に挿入した列（目標 `κ`）では前線が保たれる -/
theorem keptFr_ins_big {m : Nat} {ζ κ γ p R' c σ : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) (.K m))
    (hsumR : summands γ = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p)
    (hζp : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) p)
    (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big σ) (hKn : ∀ n, σ ≠ .K n) (hB : BigKeepAt R') (hcF : WNF c) (hcR : Lt c R')
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.psi0 κ) pre' R' (info R').seq p c) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
  have hπF := hRF.psi.piF
  have hXF : WNF γ := hπF.psi.aF
  have hκF : WNF κ := hπF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hRm : R' ∈ summands γ := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big σ := hdR
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
  have hl : ltB σ (.Psi ζ κ γ) = false := by
    cases h : ltB σ (.Psi ζ κ γ) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by subst e; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  obtain ⟨k', hk, hnat⟩ := nat0_psi0_seedBigT (τ := .Psi ζ κ γ) (κ := κ) (P := p) (c := c) (pre := pre') (R := R') hdr hKn hl
  obtain ⟨hkF, hkxL⟩ := adj_lt_prinP hκF hcF hbF hR'F hR'p hcR hbL hk
  have hkxF := wnf_oadd hkF hbF
  have hyF := wnf_nsum hkxF hpF
  have hyR : Lt (nsum (oadd k' ((info R').seq.big .zero)) p) R' := nsum_lt_prin hkxF hpF hR'p hkxL hpR
  have hR0e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0 =
      .Psi .zero κ (oadd (ofSummands pre') (nsum (oadd k' ((info R').seq.big .zero)) p)) := by
    rw [he, hnat]; rfl
  have hR0' := hR0
  rw [hR0e] at hR0'
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') →
      summands (nsum (oadd k' ((info R').seq.big .zero)) p) = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hyF hyR s hd r hs' e
  have hp0 : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) := by
    intro f hf
    rw [hR0e]
    exact (mem_fr_psi0_K hR0').mpr (Or.inr (fr_oadd_of_right hpreF hyF (fr_nsum_of_right hkxF hpF hf)))
  have hγ0 : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
    rw [hsumR] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
      rw [hR0e]
      exact (mem_fr_psi0_K hR0').mpr (Or.inr (fr_oadd_of_left hpreF hyF hkeep hpre'))
    rcases List.mem_cons.mp hs' with hs' | hs'
    · subst hs'
      rw [hR0e]
      exact (mem_fr_psi0_K hR0').mpr (Or.inr (fr_oadd_of_right hpreF hyF (fr_nsum_of_left hkxF hpF
        (fr_oadd_of_right hkF hbF (hB m σ hm hR'F hdR hKσ f hfs)))))
    · exact hp0 f (hrestf s hs' f hfs)
  intro f hf
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with h | h | h
    · exact hp0 f (hζp f h)
    · rw [hR0e]; exact (mem_fr_psi0_K hR0').mpr (Or.inl h)
    · exact hγ0 f h
  · rw [fr_succT] at hf; exact hγ0 f hf

end RTKA.Fund
