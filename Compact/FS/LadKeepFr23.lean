import Compact.FS.LadKeepFr22

/-! 目標 Ξ・Ψ の極限の段の種の挿入で、分割の加数 `R'` が対角化型（共終数 `σ`）で外の型（`σ` が目標でも `K` でもない）なら、
0 番目は `pre' ⊕ (p # R'[0])` で、前線は保たれる（`BigKeepAt`）。 -/

namespace RTKA.Fund

open Tm W

/-- 外の型・種を外に足さない生成の対角化の 0 番目 -/
theorem nat0_out_noseed {τ σ P : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hlt : ltB σ τ = false) (hc : canonK σ g pre R = false) (hs : seedOut g = false)
    (ho : outsideMode τ σ g pre R = true) :
    (SeqD.app τ g pre R r P .zero).nat 0 = g.ap (combine g pre .zero P (r.big .zero)) := by
  have hK : ∀ m, σ ≠ .K m := by
    intro m e; subst e
    cases g with
    | psi0 _ => simp [seedOut] at hs
    | mahlo _ _ => simp [seedOut] at hs
    | xi _ => simp [outsideMode] at ho
    | idx _ _ => simp [outsideMode] at ho
  have hg : gam τ σ g pre R r .zero P 0 = .zero := by
    cases σ with
    | K m => exact absurd rfl (hK m)
    | _ => unfold gam; simp [hc, ho, hs]
  have hcut : startCut τ σ g pre R r .zero P = false := by
    unfold startCut; rw [hg]; simp
  rw [app_nat_big hd hlt 0 (Or.inl hcut), hg]
  unfold argOf
  rw [hc, ho]
  rfl

/-- 目標 `Ξ_j(q)`：分割の加数 `R'` が外の型の対角化なら前線は保たれる -/
theorem keptFr_xi_seed_out {m j : Nat} {q p R' σ : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Xi j q) (succT q))) (hd : dom (.Psi .zero (.Xi j q) (succT q)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0) (.K m))
    (hsumR : summands q = pre' ++ R' :: rest) (hrestp : ∀ x, x ∈ rest → x = p) (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big σ) (hB : BigKeepAt R') (ho : outsideMode (.Xi j q) σ (.xi j) pre' R' = true)
    (he : (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) pre' R' (info R').seq p .zero) :
    KeptFr m (.Psi .zero (.Xi j q) (succT q)) := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  have hRm : R' ∈ summands q := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hqF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big σ := hdR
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
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hyF := wnf_nsum hpF hbF
  have hyR : Lt (nsum p ((info R').seq.big .zero)) R' := nsum_lt_prin hpF hbF hR'p hpR hbL
  have hR0e : (info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0 =
      .Xi j (oadd (ofSummands pre') (nsum p ((info R').seq.big .zero))) := by
    rw [he, nat0_out_noseed hdr hl (by cases σ <;> rfl) rfl ho]
    show Tm.Xi j (oadd (ofSummands pre') (nsum .zero (nsum p ((info R').seq.big .zero)))) = _
    rw [zero_nsum _ hyF]
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hqF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') → summands (nsum p ((info R').seq.big .zero)) = hd :: r →
      leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hyF hyR s hd r hs' e
  intro f hf
  have hfq := fr_R_xi hRK hπK hf
  rw [hR0e]
  refine (mem_fr_xi_K hR0).mpr ?_
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hqF).mp hfq
  rw [hsumR] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hyF hkeep hpre'
  rcases List.mem_cons.mp hs' with hs' | hs'
  · subst hs'
    exact fr_oadd_of_right hpreF hyF (fr_nsum_of_right hpF hbF (hB m σ hm hR'F hdR hKσ f hfs))
  · rw [hrestp s hs'] at hfs
    exact fr_oadd_of_right hpreF hyF (fr_nsum_of_left hpF hbF hfs)

/-- 目標 `Ψ^ζ_κ(γ)`：分割の加数 `R'` が外の型の対角化なら前線は保たれる -/
theorem keptFr_psi_seed_out {m : Nat} {ζ κ γ p R' σ : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) (.K m))
    (hsumR : summands ζ = pre' ++ R' :: rest) (hrestp : ∀ x, x ∈ rest → x = p) (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big σ) (hB : BigKeepAt R') (ho : outsideMode (.Psi ζ κ γ) σ (.idx κ γ) pre' R' = true)
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre' R' (info R').seq p .zero) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
  have hπF := hRF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  have hRm : R' ∈ summands ζ := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hζF R' hRm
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
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hyF := wnf_nsum hpF hbF
  have hyR : Lt (nsum p ((info R').seq.big .zero)) R' := nsum_lt_prin hpF hbF hR'p hpR hbL
  have hR0e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0 =
      .Psi (oadd (ofSummands pre') (nsum p ((info R').seq.big .zero))) κ γ := by
    rw [he, nat0_out_noseed hdr hl (by cases σ <;> rfl) rfl ho]
    show Tm.Psi (oadd (ofSummands pre') (nsum .zero (nsum p ((info R').seq.big .zero)))) κ γ = _
    rw [zero_nsum _ hyF]
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') → summands (nsum p ((info R').seq.big .zero)) = hd :: r →
      leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hyF hyR s hd r hs' e
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with hf | hf | hf
    · left
      obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hζF).mp hf
      rw [hsumR] at hs'
      rcases List.mem_append.mp hs' with hs' | hs'
      · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
          rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
        exact fr_oadd_of_left hpreF hyF hkeep hpre'
      rcases List.mem_cons.mp hs' with hs' | hs'
      · subst hs'
        exact fr_oadd_of_right hpreF hyF (fr_nsum_of_right hpF hbF (hB m σ hm hR'F hdR hKσ f hfs))
      · rw [hrestp s hs'] at hfs
        exact fr_oadd_of_right hpreF hyF (fr_nsum_of_left hpF hbF hfs)
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  · rw [fr_succT] at hf; exact Or.inr (Or.inr hf)

/-- 葉：`LostFrPsiRest31` で、目標 Ξ・Ψ の極限の段の種の挿入の分割の加数が外の型の対角化の場合を除く -/
def LostFrPsiRest32 : Prop :=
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
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        ((SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∨
          ∃ pre' R' r', splitGtD p (info q).sums = some (pre', R', r') ∧ dom R' ≠ .omega ∧
            ∀ σ, dom R' = .big σ → outsideMode π σ (.xi j) pre' R' = false)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          ∀ pre' R' r', splitGtD p (info ζ).sums = some (pre', R', r') →
            dom R' ≠ .omega ∧ ∀ σ, dom R' = .big σ → outsideMode π σ (.idx κ γ) pre' R' = false)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        ((p = lastT (info X).sums ∧ ∀ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') →
          idxOK π p = true ∨ dom R' ≠ .omega ∨ mkApp π (.psi0 π) pre' R' r' p .zero = none) ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    KeptOr m π X

/-- 目標のない生成の `mkApp` は、種が `R` 未満なら成功する -/
theorem mkApp_notgt_some {ceil P c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} (hg : g.tgt? = none)
    (hP : ltB P R = true) : mkApp ceil g pre R r P c = some (.app ceil g pre R r P c) := by
  unfold mkApp
  rw [if_neg (by simp [hP]), hg]

theorem rest31_of_rest32 (hB3 : BigKeepRest3) (h : LostFrPsiRest32) : LostFrPsiRest31 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  by_cases hco : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j q p pre' R' r' σ, π = .Xi j q ∧ q ≠ .one ∧
      ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      ¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧ splitGtD p (info q).sums = some (pre', R', r') ∧ dom R' = .big σ ∧
      outsideMode π σ (.xi j) pre' R' = true
  · obtain ⟨hs, hv, j, q, p, pre', R', r', σ, rfl, hq1, hqs, hP, hl, hfe, hpL, hsplit, hRd, ho⟩ := hco
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hqF : WNF q := hπF.xi.2.1
    have hq0 : q ≠ .zero := hπF.xi.2.2.1
    have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hmj : m < j := by simp only [lev] at hlR; exact hlR
    have hKjF : WNF (.K j) := WNF.K' (by omega)
    have hLm : lastT (info q).sums ∈ summands q := by rw [summands_pre_last hq0]; simp
    have hLF := (summands_WNF _ hqF _ hLm).1
    have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
    have hpF : WNF p := WNF.of_mem_subs hqF (fr_spec hpq).1
    obtain ⟨restL, hsumR, hrestp, hpR', hr'⟩ := split_rest_p hqF hq0 hpF (le_last_of_fr hKjF hLF hpF hpL) hsplit
    have e : (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) pre' R' (info R').seq p .zero := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_xi]
      unfold famSeq
      unfold mahloVK
      rw [if_neg hq1, if_neg hqs, hP]
      dsimp only
      rw [if_neg hl, if_neg hfe, hsplit]
      dsimp only
      rw [mkApp_notgt_some rfl (ltB_iff.mpr hpR'), hr']
    exact Or.inl (keptFr_xi_seed_out hm hRF hd hRK hR0 hsumR hrestp hpF hpR' hRd (bigKeep_all
      (bigKeepRest_of_2 (bigKeepRest2_of_3 hB3)) R') ho e)
  by_cases hcp : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ ζ κ γ p pre' R' r' σ, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧
      ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      ¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧ splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .big σ ∧
      outsideMode π σ (.idx κ γ) pre' R' = true
  · obtain ⟨hs, hv, ζ, κ, γ, p, pre', R', r', σ, rfl, hz1, hzs, hP, hl, hfe, hpL, hsplit, hRd, ho⟩ := hcp
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hζF : WNF ζ := hπF.psi.xiF
    have hκF : WNF κ := hπF.psi.piF
    have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
      · cases e
      · cases e
      · cases e; exact h'
    have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
    have hLF := (summands_WNF _ hζF _ hLm).1
    have hpζ : p ∈ fr κ ζ := (mem_fr_iff hζF).mpr ⟨_, hLm, hpL⟩
    have hpF : WNF p := WNF.of_mem_subs hζF (fr_spec hpζ).1
    obtain ⟨restL, hsumR, hrestp, hpR', hr'⟩ := split_rest_p hζF hζ0 hpF (le_last_of_fr hκF hLF hpF hpL) hsplit
    have e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq =
        .app (.Psi ζ κ γ) (.idx κ γ) pre' R' (info R').seq p .zero := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_psi]
      unfold famSeq
      unfold mahloSeq
      rw [if_neg hz1, if_neg hzs]
      dsimp only
      rw [mkApp_idx_zero]
      simp only [Option.getD_some]
      rw [hP]
      dsimp only
      rw [if_neg hl, if_neg hfe, hsplit]
      dsimp only
      rw [mkApp_notgt_some rfl (ltB_iff.mpr hpR'), hr']
    exact Or.inl (keptFr_psi_seed_out hm hRF hd hRK hR0 hsumR hrestp hpF hpR' hRd (bigKeep_all
      (bigKeepRest_of_2 (bigKeepRest2_of_3 hB3)) R') ho e)
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 ?_ ?_ h9 h10
  · intro hs hv j q e hq1 hqs
    rcases h7 hs hv j q e hq1 hqs with hb | ⟨p, hP, hl, hdω, hpL, hor⟩
    · exact Or.inl hb
    refine Or.inr ⟨p, hP, hl, hdω, hpL, ?_⟩
    rcases hor with hfe | ⟨pre', R', r', hsplit, hRd⟩
    · exact Or.inl hfe
    by_cases hfe : (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p
    · exact Or.inl hfe
    refine Or.inr ⟨pre', R', r', hsplit, hRd, fun σ hσ => ?_⟩
    cases ho : outsideMode π σ (.xi j) pre' R' with
    | false => rfl
    | true => exact absurd ⟨hs, hv, j, q, p, pre', R', r', σ, e, hq1, hqs, hP, hl, hfe, hpL, hsplit, hσ, ho⟩ hco
  · intro hs hv ζ κ γ e hz1 hzs
    rcases h8 hs hv ζ κ γ e hz1 hzs with hb | ⟨p, hP, hl, hdω, hpL, hor⟩
    · exact Or.inl hb
    refine Or.inr ⟨p, hP, hl, hdω, hpL, ?_⟩
    rcases hor with hfe | hor
    · exact Or.inl hfe
    by_cases hfe : (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p
    · exact Or.inl hfe
    refine Or.inr fun pre' R' r' hsplit => ⟨?_, fun σ hσ => ?_⟩
    · rcases hor pre' R' r' hsplit with h' | h'
      · exact h'
      · have hlt : ltB p R' = true := by
          obtain ⟨-, -, -, -, hR, -, -⟩ := splitGtD_spec hsplit
          exact hR
        rw [mkApp_notgt_some rfl hlt] at h'; cases h'
    · cases ho : outsideMode π σ (.idx κ γ) pre' R' with
      | false => rfl
      | true => exact absurd ⟨hs, hv, ζ, κ, γ, p, pre', R', r', σ, e, hz1, hzs, hP, hl, hfe, hpL, hsplit, hσ, ho⟩ hcp

theorem ladderLB_of_leaves144 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest32) (hB : BigKeepRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves143 hI hD hS hSA hSD hSI hFL (rest31_of_rest32 hB hLP) hB hFM

end RTKA.Fund
