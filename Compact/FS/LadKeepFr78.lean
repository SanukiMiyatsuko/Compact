import Compact.FS.LadKeepFr77

/-!
# 前線の保存（78）：床で γ の共終数 K_n の加数への種の挿入では前線が保たれる
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- `K_n` の対角化（ψ 型、天井 `τ`・目標 `κ`）の 0 番目 -/
theorem nat0_psi0_seedKT {τ κ P c : Tm} {n : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big (.K n))
    (hlt : ltB (.K n) τ = false) :
    ∃ k', (k' = c ∨ k' = adjCut (.psi0 κ) pre P (r.big .zero) c) ∧
      (SeqD.app τ (.psi0 κ) pre R r P c).nat 0 = .Psi .zero κ (combine (.psi0 κ) pre k' P (r.big .zero)) := by
  cases hcut : startCut τ (.K n) (.psi0 κ) pre R r c P with
  | true => exact ⟨_, Or.inr rfl, by rw [app_nat_cut hd hlt hcut]; rfl⟩
  | false =>
    refine ⟨c, Or.inl rfl, ?_⟩
    have hco : (canonK (.K n) (.psi0 κ) pre R || outsideMode τ (.K n) (.psi0 κ) pre R) = true := by
      simp only [canonK, outsideMode]
      cases kOld n pre R <;> rfl
    have hg0 : gam τ (.K n) (.psi0 κ) pre R r c P 0 = .zero := by
      have h := hcut
      unfold startCut at h
      rw [hco, Bool.true_and] at h
      simpa using h
    have hsd : seedN τ (.K n) (.psi0 κ) pre R r c P = P := by
      unfold seedN
      rw [hcut]
      rfl
    rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
    show Tm.Psi .zero κ (argOf τ (.K n) (.psi0 κ) pre R r c P .zero) = _
    unfold argOf
    by_cases hc : canonK (.K n) (.psi0 κ) pre R = true
    · rw [if_pos hc]
    · rw [if_neg hc]
      have ho : outsideMode τ (.K n) (.psi0 κ) pre R = true := by
        rw [Bool.eq_false_iff.mpr hc, Bool.false_or] at hco
        exact hco
      rw [if_pos ho]

/-- 目標 `Ψ^ζ_κ(γ)` の床で、種を `γ` の共終数 `K_n` の加数に挿入した列（目標 `κ`）では前線が保たれる -/
theorem keptFr_ins_bigK {m n : Nat} {ζ κ γ p R' c : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) (.K m))
    (hsumR : summands γ = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p)
    (hζp : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) p)
    (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big (.K n)) (hB : BigKeepKAt R') (hcF : WNF c) (hcR : Lt c R')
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
  have hdr : (info R').seq.dom = .big (.K n) := hdR
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
  have hl : ltB (.K n) (.Psi ζ κ γ) = false := by
    cases h : ltB (.K n) (.Psi ζ κ γ) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) (.K n) :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : Tm.K n ≠ .zero := fun e => by cases e
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  obtain ⟨k', hk, hnat⟩ := nat0_psi0_seedKT (τ := .Psi ζ κ γ) (κ := κ) (P := p) (c := c) (pre := pre') (R := R') hdr hl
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
        (fr_oadd_of_right hkF hbF (hB m n .zero hm hR'F hdR hKσ WNF.zero (zero_lt hσ0) f (Or.inl hfs))))))
    · exact hp0 f (hrestf s hs' f hfs)
  intro f hf
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with h | h | h
    · exact hp0 f (hζp f h)
    · rw [hR0e]; exact (mem_fr_psi0_K hR0').mpr (Or.inl h)
    · exact hγ0 f h
  · rw [fr_succT] at hf; exact hγ0 f hf

/-- `γ` の加数（共終数 `K_n`）への挿入の枝に入らないという仮定 -/
def InsBigKNot (π X : Tm) : Prop :=
  ∀ ζ κ γ p, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true → maxL (frB π π) = some p →
    ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true →
    splitGtD p (info ζ).sums = none → p ∈ fr κ (lastT (info ζ).sums) →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) →
    ∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
    ∀ n, dom R = .big (.K n) → ∀ c, WNF c → Lt c R →
    mkApp π (.psi0 κ) pre R r p .zero = some (.app π (.psi0 κ) pre R r p c) → False

/-- 葉：`SuccResid13Or` に、共終数 `K_n` の挿入の枝に入らないという仮定を足したもの -/
def SuccResid14Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → InsBigKNot π X → SuccResid7c m π X →
    KeptOr m π X

theorem succResid13Or_of (hBA : ∀ L, BigKeepKAt L) (h : SuccResid14Or) : SuccResid13Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib0 hr
  by_cases hib : InsBigKNot π X
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib0 hib hr
  left
  simp only [InsBigKNot, Classical.not_forall, Classical.not_imp] at hib
  obtain ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, he, pre, R, r, hsg, hlt, n, hRd, c, hcF, hcR, hm', -⟩ := hib
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have ht := wnf_base_psi hρ hζ0
  have hne : (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p :=
    floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hzs p (maxL_frt ht hP).2.1
  have hge' : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true := by
    rw [mkApp_idx_zero]; exact hl
  have hc : (!ltB p (lastT (info γ).sums) && idxOK κ p) = false := by rw [hlt]; rfl
  have hfam := famSeq_psi_ins hz1 hzs hge' hne hsn hsg hc hm'
  have hX := floor_eq_succ_psi hRF hs hv
  subst hX
  have hγF : WNF γ := hPρ.aF
  have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
  have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
  obtain ⟨hsγ, hr⟩ := split_last_of_lt hγF hγ0 hpF hsg (ltB_iff.mp hlt)
  subst hr
  obtain ⟨-, -, -, -, hpR, -, -⟩ := splitGtD_spec hsg
  exact keptFr_ins_bigK (rest := []) hm hRF hd hRK hR0 hsγ (fun s hs => by cases hs)
    (fun f hf => (fr_iff_of_all_eq hζF hζ0 hall f).mp hf) hpF (ltB_iff.mp hpR) hRd (hBA R) hcF hcR
    (he.trans hfam)

theorem ladderLB_of_leaves194 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid14Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves193 hI hD hS hSA hSD hSI hFL (succResid13Or_of (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
