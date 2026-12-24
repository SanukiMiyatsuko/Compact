import Compact.FS.LadKeepFr98

/-!
# 前線の保存（99）：第 1・2 形で列の 0 番目が種と一致するなら、前線は種に入る
最後の加数 `L` の共終数 `σ` は目標以上（そうでないと床の列の共終数が大きい）で、
0 番目は `g(pre ⊕ (c # L[0]))`。`L` の前線は `L[0]` に入る（`BigKeepAt`・`BigKeepKAt`）ので、
床の前線は全て種の前線に入り、第 1・2 形の仮定に反する。残りは第 4 形だけ
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem app_dom_om_of {τ R P c σ : Tm} {g : Gen} {pre : List Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hlt : ltB σ τ = false) : (SeqD.app τ g pre R r P c).dom = .omega := by
  simp [SeqD.dom, hd, hlt]

theorem app_first_of_om {s : SeqD} (h : s.dom = .omega) : s.first = s.nat 0 := by
  unfold SeqD.first; rw [h]

/-- 添字・Ξ の生成で種 0、共終数が目標以上の大きい加数：0 番目は `g(pre ⊕ (c # (0 # r[0])))` -/
theorem nat0_noseed_idx {τ κ Y c σ : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hστ : σ ≠ τ) (hlt : ltB σ τ = false) :
    (SeqD.app τ (.idx κ Y) pre R r .zero c).nat 0 =
      .Psi (oadd (ofSummands pre) (nsum c (nsum .zero (r.big .zero)))) κ Y := by
  by_cases hK : ∃ n, σ = .K n
  · obtain ⟨n, rfl⟩ := hK
    exact nat0_idx_bigK hd hlt
  · exact nat0_idx_bigO hd (fun n e => hK ⟨n, e⟩) hστ hlt

theorem nat0_noseed_xi {τ c σ : Tm} {j : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hστ : σ ≠ τ) (hlt : ltB σ τ = false) :
    (SeqD.app τ (.xi j) pre R r .zero c).nat 0 =
      .Xi j (oadd (ofSummands pre) (nsum c (nsum .zero (r.big .zero)))) := by
  by_cases hK : ∃ n, σ = .K n
  · obtain ⟨n, rfl⟩ := hK
    exact nat0_xi_bigK hd hlt
  · exact nat0_xi_bigO hd (fun n e => hK ⟨n, e⟩) hστ hlt

/-- 共終数が大きい `σ`（`K_m < σ`）の項 `L` の前線は `L[0]` に入る -/
theorem fr_big0 {m : Nat} {L σ : Tm} (hm : 1 ≤ m) (hBA : ∀ L, BigKeepAt L) (hBK : ∀ L, BigKeepKAt L)
    (hLF : WNF L) (hdL : dom L = .big σ) (hKσ : Lt (.K m) σ) :
    ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ((info L).seq.big .zero) := by
  intro f hf
  by_cases hK : ∃ n, σ = .K n
  · obtain ⟨n, rfl⟩ := hK
    exact hBK L m n .zero hm hLF hdL hKσ WNF.zero (zero_lt (by intro e; cases e)) f (Or.inl hf)
  · exact hBA L m σ hm hLF hdL hKσ f hf

/-- `SuccResid7v` の第 4 形（insertAtM）だけ -/
def SuccResid7w (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid34Or` で、残りの形を第 4 形（`SuccResid7w`）に狭めたもの -/
def SuccResid35Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7w m π X → KeptOr m π X

theorem succResid34Or_of (hBA : ∀ L, BigKeepAt L) (hBK : ∀ L, BigKeepKAt L) (h : SuccResid35Or) : SuccResid34Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  have hKF : WNF (.K m) := WNF.K' hm
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, ⟨σ, hbg⟩, hpL, hlev, he, hcar, hnc, hc, hcs, hsn⟩ |
    ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, ⟨σ, hbg⟩, hsn, hpL, hlev, hsg, he, hcar, hnc, hc1, hc2, hcs⟩ | h4
  · -- 第 1 形
    exfalso
    have hfe : (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
        .zero .one).first = p := by
      apply Classical.byContradiction; intro hfe
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hsn
      exact hcs ⟨hfe, t, ht⟩
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hπF := hRF.psi.piF
    have hqF : WNF q := hπF.xi.2.1
    have hq0 : q ≠ .zero := hπF.xi.2.2.1
    have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
      apply Classical.byContradiction; intro hc'
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hmj : m < j := by simp only [lev] at hlR; exact hlR
    have hsum := summands_pre_last hq0
    have hLm : lastT (info q).sums ∈ summands q := by rw [hsum]; simp
    obtain ⟨hLF, hLp⟩ := summands_WNF _ hqF _ hLm
    have hlast : lastS (info q).sums = (info (lastT (info q).sums)).seq := lastS_coh (coh_sums q)
    have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
    have hpF : WNF p := WNF.of_mem_subs hqF (fr_spec hpq).1
    -- 床の列
    have e : (info (.Psi .zero (.Xi j q) (succT q))).seq =
        .app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (.shift (lastS (info q).sums)) .zero .one := by
      rw [he, info_fam_xi]
      unfold famSeq
      unfold mahloVK
      rw [if_neg hq1, if_neg hqs]
      dsimp only
      rw [if_neg hl, if_pos hfe]
    have hdr : (lastS (info q).sums).dom = .big σ := by rw [hlast]; exact hbg
    have hd' : (info (.Psi .zero (.Xi j q) (succT q))).seq.dom = .omega := hd
    have hlσ : ltB σ (.Xi j q) = false := by
      cases h' : ltB σ (.Xi j q) with
      | false => rfl
      | true => rw [e] at hd'; simp [SeqD.dom, hdr, h'] at hd'
    have hsz : (lastT (info q).sums).size < (Tm.Xi j q).size := by
      have := size_le_of_mem_subs (mem_subs_of_mem_summands hLm)
      simp only [Tm.size]; omega
    have hpπ : Lt p (.Xi j q) := by
      have := maxL_mem hP; rw [frB_eq_fr] at this; exact (fr_spec this).2
    obtain ⟨hne, -⟩ := big_split_ok hπF hLF hbg hsz hlσ hpF hpπ
    have hσF := dom_big_wnf hLF hbg
    have hKσ : Lt (.K m) σ :=
      lt_of_lt_of_leY hKF hπF hσF
        (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
        (le_of_not_ltY hσF hπF fun h' => by rw [ltB_iff.mpr h'] at hlσ; cases hlσ)
    have hσ0 : σ ≠ .zero := fun e' => by subst e'; exact not_lt_zero _ hKσ
    obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hbg).1.good.1 .zero WNF.zero (zero_lt hσ0)
    -- 0 番目
    have hfirst := app_first_of_om (app_dom_om_of (τ := .Xi j q) (g := .xi j) (pre := preT (info q).sums)
      (R := lastT (info q).sums) (P := .zero) (c := .one) hdr hlσ)
    rw [hfirst, nat0_noseed_xi hdr hne hlσ, hlast, zero_nsum _ hbF] at hfe
    have hL1 : lastT (info q).sums ≠ .one := by
      intro e'; rw [e'] at hbg
      have h1 : dom Tm.one = .one := rfl
      rw [h1] at hbg; cases hbg
    have h1L : Lt .one (lastT (info q).sums) := one_lt_of_prin hLF hLp hL1
    have hyF : WNF (nsum .one ((info (lastT (info q).sums)).seq.big .zero)) := wnf_nsum WNF.one hbF
    have hyL : Lt (nsum .one ((info (lastT (info q).sums)).seq.big .zero)) (lastT (info q).sums) :=
      nsum_lt_prin WNF.one hbF hLp h1L hbL
    have hpreF : WNF (ofSummands (preT (info q).sums)) :=
      wnf_ofSummands (nfl_append_left (hsum ▸ nfl_summands hqF))
    have hkeep := keep_of_lt hqF hsum hLF hyF hyL
    have hpK : ¬ Lt p (.K m) := fun h' => by
      have := (lt_K_iffY hpF hm).mp h'
      omega
    rw [← hfe] at hpK
    apply hnc
    intro f hf
    have hπK : ¬ Lt (.Xi j q) (.K m) := fun h' => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h')
    have hfq := fr_R_xi hRK hπK hf
    rw [← hfe, mem_fr_xi_K hpK]
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hqF).mp hfq
    rw [hsum] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hpre' : f ∈ fr (.K m) (ofSummands (preT (info q).sums)) := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
      exact fr_oadd_of_left hpreF hyF hkeep hpre'
    · rw [List.mem_singleton] at hs'
      subst hs'
      exact fr_oadd_of_right hpreF hyF (fr_nsum_of_right WNF.one hbF (fr_big0 hm hBA hBK hLF hbg hKσ f hfs))
  · -- 第 2 形
    exfalso
    have hpζ' : p ∈ fr κ (lastT (info ζ).sums) := hpL
    have hspl : ∃ t, splitGtD p (info ζ).sums = some t := by
      cases h' : splitGtD p (info ζ).sums with
      | none => exact absurd ⟨h', hpL⟩ hsn
      | some t => exact ⟨t, rfl⟩
    have hfe : (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
        .zero .zero).first = p := by
      apply Classical.byContradiction; intro hfe
      exact hcs ⟨hfe, hspl⟩
    have hXe := floor_eq_succ_psi hRF hs hv
    subst hXe
    have hπF := hRF.psi.piF
    have hζF : WNF ζ := hπF.psi.xiF
    have hκF : WNF κ := hπF.psi.piF
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
      apply Classical.byContradiction; intro hc'
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hmκ : m < lev κ := by simp only [lev] at hlR; exact hlR
    have hsum := summands_pre_last hζ0
    have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [hsum]; simp
    obtain ⟨hLF, hLp⟩ := summands_WNF _ hζF _ hLm
    have hlast : lastS (info ζ).sums = (info (lastT (info ζ).sums)).seq := lastS_coh (coh_sums ζ)
    have hpζ : p ∈ fr κ ζ := (mem_fr_iff hζF).mpr ⟨_, hLm, hpL⟩
    have hpF : WNF p := WNF.of_mem_subs hζF (fr_spec hpζ).1
    have e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq =
        .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (.shift (lastS (info ζ).sums))
          .zero .zero := by
      rw [he, info_fam_psi]
      unfold famSeq
      unfold mahloSeq
      rw [if_neg hz1, if_neg hzs]
      dsimp only
      rw [mkApp_idx_zero]
      simp only [Option.getD_some]
      rw [if_neg hl, if_pos hfe, mkApp_idx_zero]
      rfl
    have hdr : (lastS (info ζ).sums).dom = .big σ := by rw [hlast]; exact hbg
    have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
    have hlσ : ltB σ (.Psi ζ κ γ) = false := by
      cases h' : ltB σ (.Psi ζ κ γ) with
      | false => rfl
      | true => rw [e] at hd'; simp [SeqD.dom, hdr, h'] at hd'
    have hsz : (lastT (info ζ).sums).size < (Tm.Psi ζ κ γ).size := by
      have := size_le_of_mem_subs (mem_subs_of_mem_summands hLm)
      simp only [Tm.size]; omega
    have hpπ : Lt p (.Psi ζ κ γ) := by
      have := maxL_mem hP; rw [frB_eq_fr] at this; exact (fr_spec this).2
    obtain ⟨hne, -⟩ := big_split_ok hπF hLF hbg hsz hlσ hpF hpπ
    have hσF := dom_big_wnf hLF hbg
    have hKσ : Lt (.K m) σ :=
      lt_of_lt_of_leY hKF hπF hσF
        (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
        (le_of_not_ltY hσF hπF fun h' => by rw [ltB_iff.mpr h'] at hlσ; cases hlσ)
    have hσ0 : σ ≠ .zero := fun e' => by subst e'; exact not_lt_zero _ hKσ
    obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hbg).1.good.1 .zero WNF.zero (zero_lt hσ0)
    have hfirst := app_first_of_om (app_dom_om_of (τ := .Psi ζ κ γ) (g := .idx κ γ) (pre := preT (info ζ).sums)
      (R := lastT (info ζ).sums) (P := .zero) (c := .zero) hdr hlσ)
    rw [hfirst, nat0_noseed_idx hdr hne hlσ, hlast, zero_nsum _ hbF, zero_nsum _ hbF] at hfe
    have hpreF : WNF (ofSummands (preT (info ζ).sums)) :=
      wnf_ofSummands (nfl_append_left (hsum ▸ nfl_summands hζF))
    have hkeep := keep_of_lt hζF hsum hLF hbF hbL
    have hpK : ¬ Lt p (.K m) := fun h' => by
      have := (lt_K_iffY hpF hm).mp h'
      omega
    rw [← hfe] at hpK
    have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h' => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h')
    apply hnc
    intro f hf
    rw [← hfe, mem_fr_psi_K hpK]
    have hζc : f ∈ fr (.K m) ζ → f ∈ fr (.K m) (oadd (ofSummands (preT (info ζ).sums))
        ((info (lastT (info ζ).sums)).seq.big .zero)) := by
      intro hfz
      obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hζF).mp hfz
      rw [hsum] at hs'
      rcases List.mem_append.mp hs' with hs' | hs'
      · have hpre' : f ∈ fr (.K m) (ofSummands (preT (info ζ).sums)) := by
          rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
        exact fr_oadd_of_left hpreF hbF hkeep hpre'
      · rw [List.mem_singleton] at hs'
        subst hs'
        exact fr_oadd_of_right hpreF hbF (fr_big0 hm hBA hBK hLF hbg hKσ f hfs)
    rcases (mem_fr_psi0_K hRK).mp hf with h' | h'
    · rcases (mem_fr_psi_K hπK).mp h' with h' | h' | h'
      · exact Or.inl (hζc h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · rw [fr_succT] at h'; exact Or.inr (Or.inr h')
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik h4

theorem ladderLB_of_leaves215 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid35Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves214 hI hD hS hSA hSD hSI hFL
    (succResid34Or_of (bigKeep_of_23 hB) (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
