import Compact.FS.LadKeepFr13

/-! 最後の加数が対角化型（共終数が正則項）の素の対角化：最後の加数の前線がその 0 番目の項に残れば（`BigKeepAt`）、
前線は保たれる。`BigKeepAt` は正則な節点と、素の対角化の崩壊（最後の加数への帰納）で成り立つ。 -/

namespace RTKA.Fund

open Tm W

/-- 共終数 `σ > K_m` の項の前線は、0 番目の項に残る -/
def BigKeepAt (L : Tm) : Prop :=
  ∀ (m : Nat) (σ : Tm), 1 ≤ m → WNF L → dom L = .big σ → Lt (.K m) σ →
    ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ((info L).seq.big .zero)

theorem bigKeep_reg {L : Tm} (hr : RegNode L) : BigKeepAt L := by
  intro m σ hm hLF hd hKσ f hf
  have hdL : dom L = .big L := by show (info L).seq.dom = _; rw [regNode_seq hr]; rfl
  rw [hdL] at hd
  cases hd
  rw [regNode_seq hr]
  exact fr_reg_base hm hLF hr hKσ hf

theorem isSucc_prin {L : Tm} (hp : isPrincipal L = true) (hL1 : L ≠ .one) : isSucc L = false := by
  cases h : isSucc L with
  | false => rfl
  | true =>
    have := one_mem_of_isSucc h
    rw [summands_principal hp, List.mem_singleton] at this
    exact absurd this.symm hL1

theorem succT_lt_prin {L b : Tm} (hp : isPrincipal L = true) (hL1 : L ≠ .one) (hLF : WNF L) (hbF : WNF b)
    (hbL : Lt b L) : Lt (succT b) L := by
  rcases succT_le_of_lt hbF hLF hbL with e | h
  · have := isSucc_succT b
    rw [e, isSucc_prin hp hL1] at this
    cases this
  · exact h

/-- 素の対角化の崩壊：最後の加数で成り立てば、崩壊でも成り立つ -/
theorem bigKeep_psi0_plain {π X : Tm} (hIH : BigKeepAt (lastT (info X).sums))
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero) :
    BigKeepAt (.Psi .zero π X) := by
  intro m σ hm hLF hd hKσ f hf
  have hXF := hLF.psi.aF
  have hπF := hLF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  have hrd : (lastS (info X).sums).dom = .big σ ∧ ltB σ π = true := by
    rw [he] at hd'
    revert hd'
    simp only [SeqD.dom]
    cases (lastS (info X).sums).dom with
    | big σ' =>
      cases h : ltB σ' π with
      | true => intro e; dsimp only at e; rw [h] at e; simp only [↓reduceIte] at e; cases e; exact ⟨rfl, h⟩
      | false => intro e; dsimp only at e; rw [h] at e; simp at e
    | _ => intro e; cases e
  have hX : X ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info X).sums := ⟨_, rfl⟩
  have hrs : lastS (info X).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hX
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH
  rw [hrs] at hrd
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hL'F, -⟩ := summands_WNF _ hXF L hLm
  have hdL : dom L = .big σ := hrd.1
  have hσπ : Lt σ π := ltB_iff.mp hrd.2
  have hσF := dom_big_wnf hL'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hKπ : Lt (.K m) π := lt_of_lt_of_leY hKF hσF hπF hKσ (Or.inr hσπ)
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hBe : (info (.Psi .zero π X)).seq.big .zero = .Psi .zero π (oadd (ofSummands pre) ((info L).seq.big .zero)) := by
    rw [he]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero ((info L).seq.big .zero)) .zero)) = _
    rw [zero_oadd hbF, nsum_zero _ hbF]
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Psi .zero π (oadd (ofSummands pre) ((info L).seq.big .zero))) (.K m) :=
    not_lt_of_leY hKF hBF (Or.inr (K_lt_psi hBF hKπ))
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  refine (mem_fr_psi0_K hBK).mpr ?_
  rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
  · exact Or.inl hf
  right
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hbF (keep_of_lt hXF hsum hL'F hbF hbL) hpre'
  · rw [List.mem_singleton] at hs'; subst hs'
    exact fr_oadd_of_right hpreF hbF (hIH m σ hm hL'F hdL hKσ f hfs)

/-- 葉：正則な節点でも素の対角化の崩壊でもない、共終数が正則項の項（小さい項では成り立つと仮定） -/
def BigKeepRest : Prop :=
  ∀ L : Tm, (∀ L' : Tm, L'.size < L.size → BigKeepAt L') → ¬ RegNode L →
    (¬ ∃ π X, L = .Psi .zero π X ∧ (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero) →
    BigKeepAt L

theorem bigKeep_all (h : BigKeepRest) : ∀ L, BigKeepAt L := by
  have key : ∀ n L, L.size ≤ n → BigKeepAt L := by
    intro n
    induction n with
    | zero => intro L hL; cases L <;> simp [Tm.size] at hL
    | succ n ih =>
      intro L hL
      have hIH : ∀ L' : Tm, L'.size < L.size → BigKeepAt L' := fun L' h' => ih L' (by omega)
      by_cases hr : RegNode L
      · exact bigKeep_reg hr
      by_cases hp : ∃ π X, L = .Psi .zero π X ∧ (info (.Psi .zero π X)).seq =
          .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero
      · obtain ⟨π, X, rfl, he⟩ := hp
        refine bigKeep_psi0_plain ?_ he
        by_cases hX : X = .zero
        · subst hX
          intro m σ _ _ hd
          simp [info, lastT, dom, SeqD.dom] at hd
        refine hIH _ ?_
        have hm : lastT (info X).sums ∈ summands X := by rw [summands_pre_last hX]; simp
        have := size_le_of_mem_subs (mem_subs_of_mem_summands hm)
        simp only [Tm.size]; omega
      · exact h L hIH hr hp
  exact fun L => key _ L (Nat.le_refl _)

/-- 極限の引数で最後の加数が対角化型の素の対角化（種・調整 0）では、前線は保たれる -/
theorem keptFr_big_gen {m : Nat} {π X σ : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X)) (hX : X ≠ .zero)
    (hd : dom (.Psi .zero π X) = .omega) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hdL : dom (lastT (info X).sums) = .big σ) (hB : BigKeepAt (lastT (info X).sums))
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
  rw [← hL] at hB hdL
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hLF, -⟩ := summands_WNF _ hXF L hLm
  have hσF := dom_big_wnf hLF hdL
  have hdr : (info L).seq.dom = .big σ := hdL
  have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
  have hl : ltB σ π = false := by
    cases h : ltB σ π with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hd0 : (SeqD.app π (.psi0 π) pre L (info L).seq .zero .zero).dom = .omega := by rw [← he]; exact hd'
  obtain ⟨k', x, hfirst, hk', hx⟩ := first_app_psi0 π π pre L (info L).seq .zero .zero
  have hxe : x = (info L).seq.big .zero := by
    rcases hx with ⟨hnb, -⟩ | ⟨σ', -, hx⟩
    · exact absurd hdr (hnb σ)
    · rcases hx with rfl | rfl
      · rfl
      · rw [gam0_zero]
  subst hxe
  have hkx : oadd k' ((info L).seq.big .zero) = (info L).seq.big .zero := by
    rcases hk' with rfl | ⟨rfl, -, -⟩
    · exact zero_oadd hbF
    · unfold adjCut
      have haF := wnf_adj0 (pre := pre) (P := .zero) (x := (info L).seq.big .zero) (genPsi0 π) hπF
      by_cases hle : leB (oadd (adj0 (.psi0 π) pre .zero ((info L).seq.big .zero)) ((info L).seq.big .zero))
          (oadd .zero ((info L).seq.big .zero)) = true
      · rw [ite_eq_left hle]
        rw [zero_oadd hbF] at hle
        exact le_antisymmY (wnf_oadd haF hbF) hbF (le_of_ne_gtY (wnf_oadd haF hbF) hbF (leB_iff.mp hle))
          (le_oadd_right haF hbF)
      · rw [ite_eq_right hle]; exact zero_oadd hbF
  have hR0e : (info (.Psi .zero π X)).seq.nat 0 =
      .Psi .zero π (oadd (ofSummands pre) ((info L).seq.big .zero)) := by
    rw [he, ← first_of_nat hd0, hfirst]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd k' ((info L).seq.big .zero)) .zero)) = _
    rw [hkx, nsum_zero _ hbF]
  rw [hR0e] at hR0
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi0_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact Or.inl hf
  right
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hbF (keep_of_lt hXF hsum hLF hbF hbL) hpre'
  · rw [List.mem_singleton] at hs'; subst hs'
    exact fr_oadd_of_right hpreF hbF (hB m σ hm hLF hdL hKσ f hfs)

/-- 目標 `Ξ_j(q)`（`q` 極限）で最後の加数が対角化型の素の対角化では、前線は保たれる -/
theorem keptFr_xi_big_gen {m j : Nat} {q σ : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero (.Xi j q) (succT q)))
    (hd : dom (.Psi .zero (.Xi j q) (succT q)) = .omega) (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0) (.K m))
    (hdL : dom (lastT (info q).sums) = .big σ) (hB : BigKeepAt (lastT (info q).sums))
    (he : (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) (preT (info q).sums)
      (lastT (info q).sums) (lastS (info q).sums) .zero .one) :
    KeptFr m (.Psi .zero (.Xi j q) (succT q)) := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hq0 : q ≠ .zero := hπF.xi.2.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info q).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info q).sums := ⟨_, rfl⟩
  have hrs : lastS (info q).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums q)
  have hsum : summands q = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hq0
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hB hdL
  have hLm : L ∈ summands q := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hqF L hLm
  have hσF := dom_big_wnf hLF hdL
  have hdr : (info L).seq.dom = .big σ := hdL
  have hL1 : L ≠ .one := fun e => by rw [e] at hdL; cases hdL
  have hd' : (info (.Psi .zero (.Xi j q) (succT q))).seq.dom = .omega := hd
  have hl : ltB σ (.Xi j q) = false := by
    cases h : ltB σ (.Xi j q) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hsF := succT_WNF hbF
  have hR0e : (info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0 =
      .Xi j (oadd (ofSummands pre) (succT ((info L).seq.big .zero))) := by
    rw [he, nat0_noseed hdr hl (by cases σ <;> rfl) rfl]
    show Tm.Xi j (oadd (ofSummands pre) (nsum .one (nsum .zero ((info L).seq.big .zero)))) = _
    rw [zero_nsum _ hbF, nsum_one_left hbF]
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
    exact fr_oadd_of_left hpreF hsF (keep_of_lt hqF hsum hLF hsF (succT_lt_prin hLp hL1 hLF hbF hbL)) hpre'
  · rw [List.mem_singleton] at hs'; subst hs'
    refine fr_oadd_of_right hpreF hsF ?_
    rw [fr_succT]
    exact hB m σ hm hLF hdL hKσ f hfs

/-- 目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）で最後の加数が対角化型の素の対角化では、前線は保たれる -/
theorem keptFr_psi_big_gen {m : Nat} {ζ κ γ σ : Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) (.K m))
    (hdL : dom (lastT (info ζ).sums) = .big σ) (hB : BigKeepAt (lastT (info ζ).sums))
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
      (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
  have hπF := hRF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  have hζ0 : ζ ≠ .zero := by
    intro e
    have : (lastT (info ζ).sums) = .zero := by rw [e]; rfl
    rw [this] at hdL
    cases hdL
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info ζ).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info ζ).sums := ⟨_, rfl⟩
  have hrs : lastS (info ζ).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums ζ)
  have hsum : summands ζ = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hζ0
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hB hdL
  have hLm : L ∈ summands ζ := by rw [hsum]; simp
  obtain ⟨hLF, -⟩ := summands_WNF _ hζF L hLm
  have hσF := dom_big_wnf hLF hdL
  have hdr : (info L).seq.dom = .big σ := hdL
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
  have hl : ltB σ (.Psi ζ κ γ) = false := by
    cases h : ltB σ (.Psi ζ κ γ) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hR0e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0 =
      .Psi (oadd (ofSummands pre) ((info L).seq.big .zero)) κ γ := by
    rw [he, nat0_noseed hdr hl (by cases σ <;> rfl) rfl]
    show Tm.Psi (oadd (ofSummands pre) (nsum .zero (nsum .zero ((info L).seq.big .zero)))) κ γ = _
    rw [zero_nsum _ hbF, zero_nsum _ hbF]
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
        exact fr_oadd_of_right hpreF hbF (hB m σ hm hLF hdL hKσ f hfs)
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  · rw [fr_succT] at hf; exact Or.inr (Or.inr hf)

def LostFrPsiRest24 : Prop :=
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
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums)) →
    KeptOr m π X

theorem rest23_of_rest24 (hB : BigKeepRest) (h : LostFrPsiRest24) : LostFrPsiRest23 := by
  have hBK := bigKeep_all hB
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases hca : ¬ isSucc X = true ∧ (∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      (info (.Psi .zero π X)).seq =
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero
  · obtain ⟨-, ⟨σ, hdL⟩, he⟩ := hca
    exact Or.inl (keptFr_big_gen hm hRF hX hd hRK hR0 hdL (hBK _) he)
  by_cases hcx : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j q, π = .Xi j q ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧ (info (.Psi .zero π X)).seq = .app π (.xi j) (preT (info q).sums)
        (lastT (info q).sums) (lastS (info q).sums) .zero .one
  · obtain ⟨hs, hv, j, q, rfl, ⟨σ, hdL⟩, he⟩ := hcx
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    exact Or.inl (keptFr_xi_big_gen hm hRF hd hRK hR0 hdL (hBK _) he)
  by_cases hcp : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ ζ κ γ, π = .Psi ζ κ γ ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ (info (.Psi .zero π X)).seq = .app π (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero
  · obtain ⟨hs, hv, ζ, κ, γ, rfl, ⟨σ, hdL⟩, he⟩ := hcp
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    exact Or.inl (keptFr_psi_big_gen hm hRF hd hRK hR0 hdL (hBK _) he)
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 ?_ ?_ ?_
  · intro hs hv j q e hq1 hqs
    rcases h7 hs hv j q e hq1 hqs with ⟨hb, -⟩ | hp
    · exact Or.inl ⟨hb, fun he => hcx ⟨hs, hv, j, q, e, hb, he⟩⟩
    · exact Or.inr hp
  · intro hs hv ζ κ γ e hz1 hzs
    rcases h8 hs hv ζ κ γ e hz1 hzs with ⟨hb, -⟩ | hp
    · exact Or.inl ⟨hb, fun he => hcp ⟨hs, hv, ζ, κ, γ, e, hb, he⟩⟩
    · exact Or.inr hp
  · intro hs
    rcases h9 hs with ⟨hb, -⟩ | hp
    · exact Or.inl ⟨hb, fun he => hca ⟨hs, hb, he⟩⟩
    · exact Or.inr hp

theorem ladderLB_of_leaves135 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest24) (hB : BigKeepRest) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves134 hI hD hS hSA hSD hSI hFL (rest23_of_rest24 hB hLP) hFM

end RTKA.Fund
