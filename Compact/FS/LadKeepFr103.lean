import Compact.FS.LadKeepFr102

/-!
# 前線の保存（103）：床の目標 `Ψ^ζ_κ(γ)` の最初の近似 `Ψ^A_κ(γ)` が種 `p` 以下なら、`p` の真部分項で
床の目標未満のものは最初の近似未満（比較の展開による帰納）
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 種の真部分項で床の目標未満のものは、最初の近似未満 -/
theorem sub_lt_firstP {ζ κ γ A p : Tm} (hπ : WNF (.Psi ζ κ γ)) (hy : WNF (.Psi A κ γ)) (hpF : WNF p)
    (hyπ : Lt (.Psi A κ γ) (.Psi ζ κ γ)) (hκ : ∀ c, κ ≠ .Om c) (hsz : p.size < (Tm.Psi ζ κ γ).size)
    (hpy : ¬ Lt p (.Psi A κ γ))
    (hmin : ∀ u, u ∈ subs p → u ≠ p → Lt u p → Lt u (.Psi A κ γ))
    (hA : ∀ u, u ∈ subs p → u ≠ p → Lt u ζ → Lt u A)
    (hζw : ∀ g d, WNF d → Lt p d → inC ζ g d = true) :
    ∀ n w, w.size ≤ n → w ∈ subs p → w ≠ p → WNF w → Lt w (.Psi ζ κ γ) → Lt w (.Psi A κ γ) := by
  have hP := hπ.psi
  have hγF := hP.aF
  have hκF := hP.piF
  have hOFy : IsOF (.Psi A κ γ) := Or.inr ⟨A, κ, γ, rfl, hy, hκ⟩
  have hOFπ : IsOF (.Psi ζ κ γ) := Or.inr ⟨ζ, κ, γ, rfl, hπ, hκ⟩
  intro n
  induction n with
  | zero => intro w hw; have := Tm.size_pos w; omega
  | succ n ih =>
    intro w hsw hwp hne hwF hwπ
    have hwsz : w.size < p.size :=
      Nat.lt_of_le_of_ne (size_le_of_mem_subs hwp) (fun e => hne (eq_of_mem_subs_size hwp (by omega)))
    have M : ∀ v, v ∈ subs w → v.size < w.size → WNF v → inC v γ (.Psi ζ κ γ) = true →
        inC v γ (.Psi A κ γ) = true := by
      intro v hv hvs hvF h0
      refine inC_of_fr_lt hvF hπ hy hγF hγF h0 (Or.inr hyπ) (Or.inl rfl) fun u hu => ?_
      obtain ⟨hus, huπ⟩ := fr_spec hu
      have hu' := size_le_of_mem_subs hus
      exact ih u (by omega) (subs_trans hwp (subs_trans hv hus)) (ne_of_mem_subs_lt (by omega))
        (hvF.of_mem_subs hus) huπ
    by_cases hwlt : Lt w p
    · exact hmin w hwp hne hwlt
    have hpw : Lt p w := by
      rcases triY hpF hwF with h | h | h
      · exact h
      · exact absurd h.symm hne
      · exact absurd h hwlt
    have hlw : lev w ≤ lev (.Psi ζ κ γ) := lev_le_of_lt_gen hwπ
    cases w with
    | zero => exact zero_lt (by intro e; cases e)
    | one => exact bot_ltY rfl (by have := lev_pos_psi hy; simpa [lev] using this) rfl rfl hy
    | K m => exact bot_ltY rfl hlw rfl rfl hy
    | plus a b =>
      obtain ⟨haF, -, -, -⟩ := hwF.plus
      have haπ : Lt a (.Psi ζ κ γ) := (lt_plus_prin_iffY hwF rfl).mp hwπ
      have has : a.size < (Tm.plus a b).size := by simp only [Tm.size]; omega
      exact (lt_plus_prin_iffY hwF rfl).mpr
        (ih a (by omega) (subs_trans hwp (subs_plus_l (self_mem_subs a))) (ne_of_mem_subs_lt (by omega)) haF haπ)
    | Om c =>
      have hcF := hwF.om.1
      have hcπ : Lt c (.Psi ζ κ γ) := (lt_om_OFG hOFπ).mp hwπ
      have hcs : c.size < (Tm.Om c).size := by simp only [Tm.size]; omega
      exact (lt_om_OFG hOFy).mpr
        (ih c (by omega) (subs_trans hwp (mem_subs_om c)) (ne_of_mem_subs_lt (by omega)) hcF hcπ)
    | Xi j q =>
      have hqF : WNF q := hwF.xi.2.1
      by_cases hjl : j < lev κ
      · exact lt_of_lev_lt' (by simpa [lev] using hjl)
      have hl : lev κ = j := by simp only [lev] at hlw; omega
      have hqs : q.size < (Tm.Xi j q).size := by simp only [Tm.size]; omega
      rw [lt_xi_psiY hl] at hwπ ⊢
      rw [lt_psi_xiY hl] at hwπ ⊢
      rintro (h | ⟨hq, hC⟩)
      · exact hwπ (Or.inl h)
      · have h0 : inC q γ (.Psi ζ κ γ) = true := by
          cases e : inC q γ (.Psi ζ κ γ)
          · exact absurd (Or.inr ⟨hq, e⟩) hwπ
          · rfl
        rw [M q (mem_subs_xi j q) hqs hqF h0] at hC
        cases hC
    | Psi t σ b =>
      have hW := hwF.psi
      have hσF := hW.piF
      by_cases hjl : lev σ < lev κ
      · exact lt_of_lev_lt' (by simpa [lev] using hjl)
      have hl : lev σ = lev κ := by simp only [lev] at hlw; omega
      have hne1 : Tm.Psi t σ b ≠ .Psi ζ κ γ := hwπ.ne
      have hne2 : Tm.Psi t σ b ≠ .Psi A κ γ := fun e => hpy (e ▸ hpw)
      have hts : t.size < (Tm.Psi t σ b).size := by simp only [Tm.size]; omega
      have hσs : σ.size < (Tm.Psi t σ b).size := by simp only [Tm.size]; omega
      have hbs : b.size < (Tm.Psi t σ b).size := by simp only [Tm.size]; omega
      have htm : t ∈ subs (.Psi t σ b) := subs_psi_s (self_mem_subs t)
      have hσm : σ ∈ subs (.Psi t σ b) := subs_psi_p (self_mem_subs σ)
      have hbm : b ∈ subs (.Psi t σ b) := subs_psi_a (self_mem_subs b)
      rw [lt_psi_psiY hl hne1] at hwπ
      rcases hwπ with hA' | ⟨hπσ, hwκ, hc⟩
      · have hσπ : Lt σ (.Psi ζ κ γ) := by
          rcases le_of_not_ltY hπ hσF hA' with e | h
          · exfalso
            have := size_le_of_mem_subs (subs_trans hwp hσm)
            rw [e] at this
            omega
          · exact h
        have hσy := ih σ (by omega) (subs_trans hwp hσm) (ne_of_mem_subs_lt (by omega)) hσF hσπ
        exact lt_transY hwF hσF hy (lt_psi_targetY hwF) hσy
      · rw [lt_psi_psiY hl hne2]
        right
        refine ⟨lt_transY hy hπ hσF hyπ hπσ, hwκ, ?_⟩
        rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, M b hbm hbs hW.aF h2, M t htm hts hW.xiF h3, M σ hσm hσs hσF h4⟩
        · refine Or.inr (Or.inl ⟨h1, fun ⟨k1, _, k3⟩ => h2 ⟨k1, hζw b _ hwF hpw, k3⟩⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, hA t (subs_trans hwp htm) (ne_of_mem_subs_lt (by omega)) h3,
            M t htm hts hW.xiF h4⟩))
        · rw [hζw t _ hwF hpw] at h2
          cases h2

/-- 第 4 形の残り `SuccResid7z`（種の目標 `ρ` が床の目標より小さい）は起きない：`ρ` は種の真部分項で床の目標未満なので
最初の近似未満になり、種が最初の近似未満になって `InsProv` に反する -/
theorem succResid38Or_holds : SuccResid38Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  obtain ⟨ζ, κ, γ, p, rfl, hIP, hP, -, -, -, s, ρ, a, hpe, -, -, hρπ⟩ := hr
  exfalso
  have hXe := floor_eq_succ_psi hRF hs hv
  subst hXe
  obtain ⟨hz1, hzs, hl, hsn⟩ := hIP
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have hp := (maxL_frt hRF hP).2.1
  have hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by
    unfold s0Of; rw [mkApp_idx_zero]; exact hl
  have hpL : p ∈ fr κ (lastT (info ζ).sums) := by
    apply Classical.byContradiction; intro hpL
    exact hge (ltB_iff.mpr (psi_pre_lt_first hRF hζ0 hzs hp hpL))
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
  have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
  have hpe' : lastT (info ζ).sums = p := hall _ hζL
  have hpκ : Lt p κ := (fr_spec hpL).2
  have hmin := psi_seed_minOver hRF hζ0 hzs hpe' hpκ
  have hc0 : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain (X := sc γ) hRF hc0
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) (sc γ)) → u ≠ .Psi .zero (.Psi ζ κ γ) (sc γ) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (hRF.of_mem_subs hu)
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc0
  obtain ⟨pre, R, hsum, -, -, hRe, -, o0⟩ := s0_out C hSμ hμs hζ0 hzs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, -, -, -, -, hsubx⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by
    rcases hP₀ with h | h <;> exact h
  subst e0
  have hyπ := o0.ltπ
  rw [hz₀] at hfF hyπ hmin hge
  have hRp : R = p := hRe.symm.trans hpe'
  subst hRp
  have hRm : R ∈ summands ζ := by rw [hsum]; simp
  obtain ⟨hRF', -⟩ := summands_WNF _ hζF R hRm
  have hpre0 : pre = [] := by
    rcases pre with _ | ⟨u, rest⟩
    · rfl
    exfalso
    have hu : u ∈ summands ζ := by rw [hsum]; simp
    have hup : u = R := hall u hu
    have hfrR : R ∈ fr κ R := by
      rw [hpe]; simp only [fr]; rw [if_pos (hpe ▸ hpκ)]; simp
    have hpre' : R ∈ fr κ (ofSummands (u :: rest)) := by
      rw [fr_ofSummands, List.mem_flatMap]
      exact ⟨u, List.mem_cons_self, hup ▸ hfrR⟩
    have hXN : NFL ((u :: rest) ++ [R]) := by rw [← hsum]; exact nfl_summands hζF
    have hpreF : WNF (ofSummands (u :: rest)) := wnf_ofSummands (nfl_append_left hXN)
    have hyF : WNF (nsum x₀ .zero) := wnf_nsum hx₀F WNF.zero
    have hkeep := keep_of_lt hζF hsum hRF' hyF hyR
    exact hge (ltB_iff.mpr (FWOrder.k2s hfF R (fr_oadd_of_left hpreF hyF hkeep hpre')))
  subst hpre0
  have hζe : ζ = R := by
    have := eq_oadd_of_sum hζF hsum
    rw [this]; exact zero_oadd hRF'
  have hAe : approx [] .zero x₀ = x₀ := by
    show oadd .zero (nsum x₀ .zero) = x₀
    rw [nsum_zero x₀ hx₀F, zero_oadd hx₀F]
  have hκ : ∀ c, κ ≠ .Om c := by
    intro c e
    have hm := hPρ.mlt
    rw [e] at hm
    exact hζ0 (lt_oneY hζF hm)
  have hsz : R.size < (Tm.Psi ζ κ γ).size := by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
    simp only [Tm.size]; omega
  have hpy : ¬ Lt R (.Psi (approx [] .zero x₀) κ γ) := fun h => hge (ltB_iff.mpr h)
  have hA : ∀ u, u ∈ subs R → u ≠ R → Lt u ζ → Lt u (approx [] .zero x₀) := by
    intro u hu hne hlt
    rw [hAe]; rw [hζe] at hlt
    exact hsubx u hu hne hlt
  have hζw : ∀ g d, WNF d → Lt R d → inC ζ g d = true := by
    intro g d hd h
    rw [hζe]; exact WFY.inC_of_ltY g hRF' hd h
  have hρF : WNF ρ := by rw [hpe] at hRF'; exact hRF'.psi.piF
  have hρs : ρ ∈ subs R := by rw [hpe]; exact subs_psi_p (self_mem_subs ρ)
  have hρne : ρ ≠ R := ne_of_mem_subs_lt (by rw [hpe]; simp only [Tm.size]; omega)
  have hρy := sub_lt_firstP hρ hfF hRF' hyπ hκ hsz hpy hmin hA hζw _ ρ (Nat.le_refl _) hρs hρne hρF hρπ
  have hpρ : Lt R ρ := by
    have h := hRF'
    rw [hpe] at h ⊢
    exact lt_psi_targetY h
  exact hpy (lt_transY hRF' hρF hfF hpρ hρy)

/-- `LadderLB` への帰着（葉 219）：後者の引数の第 4 形の残りは片づいた -/
theorem ladderLB_of_leaves219 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves218 hI hD hS hSA hSD hSI hFL succResid38Or_holds hLR hB hBK hFM

end RTKA.Fund
