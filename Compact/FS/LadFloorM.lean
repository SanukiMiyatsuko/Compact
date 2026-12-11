import Compact.FS.LadDeadZ

/-! Mahlo 型の目標の床：天井つきの `K_m` の塔。

目標 `T = Ψ^ζ_κ(γ)`（`κ` は `Ξ_m` について閉じる（`XiCl m κ`）、`ζ = pre ⊕ K_m` か `pre ⊕ K_m ⊕ 1`
（`pre` は `K_m` の並び）、`T` 自身の前線がない）の底 `Ψ^0_T(γ + 1)` の列は、天井 `T` の添字の塔
`app T (idx κ γ) pre K_m K_m.seq P 0`（種 `P` は `0` か `Ψ^{ζ-1}_κ(γ)`）。

* `LadIdxG` の `sKGm`（天井 = 目標）の証明を天井 `ρ` で書き直す（`sKGmc_formG`・`lbi_sKGmcG`）。塔の計算は天井に
  よらない（`outsideMode` は `K_m` と添字の生成では常に偽）。
* 種の段の正則項の下界：底が種以下なら正則項は種の部分項（`above_coll`）。`T` に前線がないので `T` の成分の
  Ξ・Mahlo 型の部分項は全て `T` 以上（`not_lt_of_fr_nil`）で、区間の元（`T` 未満）にはなれない。 -/

namespace RTKA.Fund

open Tm W

/-! ### 天井つきの `K_m` の塔 -/

/-- 天井 `ρ` の、Mahlo 添字の上限が `pre ⊕ K_m`（の後者）の添字の塔の列（種 `P`） -/
def sKGmc (ρ : Tm) (m : Nat) (π Y : Tm) (pre : List Tm) (P : Tm) : SeqD :=
  .app ρ (.idx π Y) pre (.K m) (info (.K m)).seq P .zero

/-- その添字の塔 -/
abbrev gKGmc (ρ : Tm) (m : Nat) (π Y : Tm) (pre : List Tm) (P : Tm) : Nat → Tm :=
  gam ρ (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P

theorem gKGmc_argOf {ρ : Tm} {m : Nat} {π Y P γ : Tm} {pre : List Tm} (hγ : WNF γ) :
    argOf ρ (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P γ =
      oadd (ofSummands pre) (oadd (base (.K m)) γ) := by
  have hx := wnf_oadd (wnf_base_K m) hγ
  show oadd (ofSummands pre) (nsum .zero (nsum .zero (oadd (base (.K m)) γ))) = _
  rw [zero_nsum _ hx, zero_nsum _ hx]

theorem gKGmc_succ {ρ : Tm} {m : Nat} {π Y P : Tm} {pre : List Tm} (k : Nat)
    (hγ : WNF (gKGmc ρ m π Y pre P k)) :
    gKGmc ρ m π Y pre P (k + 1) =
      if (ltB (col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) k)
            (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) π Y) &&
          ltB (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) π Y) (.K m)) = true
      then .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) π Y
      else col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) k := by
  have e : gKGmc ρ m π Y pre P (k + 1) =
      (let A := argOf ρ (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P (gKGmc ρ m π Y pre P k)
       if (ltB (col (.K m) A k) (Gen.ap (.idx π Y) A) && ltB (Gen.ap (.idx π Y) A) (.K m)) = true
       then Gen.ap (.idx π Y) A else col (.K m) A k) := rfl
  rw [e]
  simp only [gKGmc_argOf hγ, Gen.ap]

theorem sKGmc_nat {ρ : Tm} {m : Nat} {π Y P : Tm} {pre : List Tm} (hlt : ltB (.K m) ρ = false) (n : Nat)
    (hγ : WNF (gKGmc ρ m π Y pre P n)) :
    (sKGmc ρ m π Y pre P).nat n =
      .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P n))) π Y := by
  have hd : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hsc : startCut ρ (.K m) (.idx π Y) pre (.K m) (info (.K m)).seq .zero P = false := startCut_noseed rfl
  simp only [sKGmc, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
  rw [gKGmc_argOf hγ]

/-- 天井つきの接頭辞つきの `K_m` の塔の閉じた形 -/
theorem sKGmc_formG {m : Nat} {ρ π Y P : Tm} {pre : List Tm} (hXc : XiCl m π) (hlt : ltB (.K m) ρ = false)
    (hN : NFL (pre ++ [.K m])) (hpreK : ∀ s, s ∈ pre → s = .K m) (hPF : WNF P)
    (hPπ : Lt P π) (hW : ∀ n, WNF ((sKGmc ρ m π Y pre P).nat n)) :
    ∀ n, WNF (gKGmc ρ m π Y pre P n) ∧ Lt (gKGmc ρ m π Y pre P n) π ∧
      gKGmc ρ m π Y pre P (n + 1) = (sKGmc ρ m π Y pre P).nat n := by
  have hπF := hXc.hπF
  have hπK := hXc.hπK
  have hm := hXc.hm
  have hK : WNF (.K m) := WNF.K' hm
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hbF : WNF (base (.K m)) := wnf_base_K m
  -- 塔の 1 段
  have hstep : ∀ k, WNF (gKGmc ρ m π Y pre P k) → Lt (gKGmc ρ m π Y pre P k) π →
      WNF (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) π Y) →
      gKGmc ρ m π Y pre P (k + 1) =
        .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) π Y := by
    intro k hγF hγπ h1
    rw [gKGmc_succ k hγF]
    have hγK : Lt (gKGmc ρ m π Y pre P k) (.K m) := lt_transY hγF hπF hK hγπ hπK
    have hxF := wnf_oadd hbF hγF
    have hxK : Lt (oadd (base (.K m)) (gKGmc ρ m π Y pre P k)) (.K m) :=
      oadd_lt_prin hbF hγF rfl (base_K_lt m) hγK
    have hAF := wnf_oadd hpreF hxF
    have hKB := (kbm_oadd_pre hm hpreK hpreN hxF hxK).1
    have hqK : Lt (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) π Y)
        (.K m) := lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    by_cases hA0 : oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k)) = .zero
    · have hc : col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) k =
          .Xi m .one := by
        show (if oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k)) = .zero then Tm.Xi m .one
          else if leB (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) (succK m) = true
            then .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k)))
          else virtK m k) = _
        rw [ite_eq_left hA0]
      have hq1 := xm_lt_psi_qG hXc h1 (wnf_xi_one hm) (hXc.hcl _ (wnf_xi_one hm) (Or.inl rfl)) (inC_one _ _)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
    · have hc : col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) k =
          .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) := by
        show (if oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k)) = .zero then Tm.Xi m .one
          else if leB (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k))) (succK m) = true
            then .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P k)))
          else virtK m k) = _
        rw [ite_eq_right hA0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr (hKB.lt_succK hm hAF))))]
      have hq1 := xm_lt_psi_idxG hXc h1 (hKB.wnf_xi hm hAF hA0)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gKGmc ρ m π Y pre P 0) := hPF
    refine ⟨h0F, hPπ, ?_⟩
    have h0 := hW 0
    rw [sKGmc_nat hlt 0 h0F] at h0 ⊢
    exact hstep 0 h0F hPπ h0
  | succ n ih =>
    obtain ⟨hnF, -, he⟩ := ih
    have hγF : WNF (gKGmc ρ m π Y pre P (n + 1)) := he ▸ hW n
    have hγπ : Lt (gKGmc ρ m π Y pre P (n + 1)) π := by
      rw [he, sKGmc_nat hlt n hnF]
      exact lt_psi_targetY ((sKGmc_nat hlt n hnF) ▸ hW n)
    refine ⟨hγF, hγπ, ?_⟩
    have h1 := hW (n + 1)
    rw [sKGmc_nat hlt (n + 1) hγF] at h1 ⊢
    exact hstep (n + 1) hγF hγπ h1

/-- 天井つきの接頭辞つきの `K_m` の塔の梯子：最初の段の添字の区間の下界 `LBI K_m[P] t[0]` から、全ての段 -/
theorem lbi_sKGmcG {m : Nat} {t ρ π Y P : Tm} {pre : List Tm} (hXc : XiCl m π) (hlt : ltB (.K m) ρ = false)
    (ht : WNF t) (hN : NFL (pre ++ [.K m])) (hpreK : ∀ s, s ∈ pre → s = .K m) (hPF : WNF P)
    (hPπ : Lt P π) (he : (info t).seq = sKGmc ρ m π Y pre P) (hd : dom t = .omega)
    (hL0 : LBI (oadd (base (.K m)) P) ((sKGmc ρ m π Y pre P).nat 0)) :
    ∀ n, LBI ((sKGmc ρ m π Y pre P).nat n) ((sKGmc ρ m π Y pre P).nat (n + 1)) := by
  have hπF := hXc.hπF
  have hπK := hXc.hπK
  have hm := hXc.hm
  have hK : WNF (.K m) := WNF.K' hm
  have hbF : WNF (base (.K m)) := wnf_base_K m
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sKGmc ρ m π Y pre P).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sKGmc_formG hXc hlt hN hpreK hPF hPπ hW
  have hnat : ∀ n, (sKGmc ρ m π Y pre P).nat n =
      .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGmc ρ m π Y pre P n))) π Y :=
    fun n => sKGmc_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sKGmc ρ m π Y pre P).nat n) ((sKGmc ρ m π Y pre P).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  -- 1 段目以降の添字は `pre ⊕ γ_{n+1}`（`K_m` の底は吸収される）
  have hab : ∀ n, oadd (base (.K m)) (gKGmc ρ m π Y pre P (n + 1)) = gKGmc ρ m π Y pre P (n + 1) := by
    intro n
    have hyF : WNF (gKGmc ρ m π Y pre P (n + 1)) := (hF (n + 1)).1
    have hyp : isPrincipal (gKGmc ρ m π Y pre P (n + 1)) = true := by
      rw [(hF n).2.2, hnat n]
      rfl
    by_cases hm1 : m ≤ 1
    · have e : base (.K m) = .zero := by simp [base, hm1]
      rw [e]
      exact zero_oadd hyF
    · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
      have hKF' : WNF (.K (m - 1)) := WNF.K' (by omega)
      have hlt' : Lt (.K (m - 1)) (gKGmc ρ m π Y pre P (n + 1)) := by
        have h1 := (hF n).2.2
        rw [hnat n] at h1
        rw [h1] at hyF ⊢
        exact bot_ltY rfl (by simp [lev, hXc.hlev]; omega) rfl rfl hyF
      rw [e]
      exact oadd_absorb rfl hKF' hyF hyp hlt'
  have step : ∀ n, LBI (oadd (base (.K m)) (gKGmc ρ m π Y pre P n)) ((sKGmc ρ m π Y pre P).nat n) →
      LBI ((sKGmc ρ m π Y pre P).nat n) ((sKGmc ρ m π Y pre P).nat (n + 1)) := by
    intro n hL
    obtain ⟨hγF, hγπ, hγe⟩ := hF n
    obtain ⟨hγ'F, hγ'π, -⟩ := hF (n + 1)
    have hγK : Lt (gKGmc ρ m π Y pre P n) (.K m) := lt_transY hγF hπF hK hγπ hπK
    have hxF := wnf_oadd hbF hγF
    have hxK : Lt (oadd (base (.K m)) (gKGmc ρ m π Y pre P n)) (.K m) :=
      oadd_lt_prin hbF hγF rfl (base_K_lt m) hγK
    have hyF := hW n
    have hy'F := hW (n + 1)
    have hR := hRn n
    rw [hnat n] at hyF hR ⊢
    rw [hnat (n + 1), hab n] at hy'F hR ⊢
    rw [← hγe] at hL
    obtain ⟨hKB, -⟩ := kbm_oadd_pre hm hpreK hpreN hxF hxK
    have hγ'K : Lt (gKGmc ρ m π Y pre P (n + 1)) (.K m) := lt_transY hγ'F hπF hK hγ'π hπK
    obtain ⟨-, hs'⟩ := kbm_oadd_pre hm hpreK hpreN hγ'F hγ'K
    have hz'0 : oadd (ofSummands pre) (gKGmc ρ m π Y pre P (n + 1)) ≠ .zero := by
      have hγ'0 : gKGmc ρ m π Y pre P (n + 1) ≠ .zero := by
        rw [hγe, hnat n]
        intro e'
        cases e'
      intro e
      have h0 : summands (oadd (ofSummands pre) (gKGmc ρ m π Y pre P (n + 1))) = [] := by
        rw [e]
        rfl
      rw [hs'] at h0
      exact hγ'0 (eq_zero_of_summands_nil (List.append_eq_nil_iff.mp h0).2)
    have hL' : LBI (oadd (base (.K m)) (gKGmc ρ m π Y pre P n)) (gKGmc ρ m π Y pre P (n + 1)) := hL
    refine lbi_idx_core hyF hy'F hXc.hπO hz'0 hR ?_
      (idxC4_of_KBm hm hyF hXc.hlev hKB)
      (idx_top_preM hm hN hpreK hyF hxF hxK hγ'F hγ'π hπK hL')
    intro d hdF hyd
    have hdP : ∀ u, u ∈ summands (gKGmc ρ m π Y pre P (n + 1)) → inC u Y d = true := by
      intro u hu
      rw [hγe, hnat n, summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact WFY.inC_of_ltY _ hyF hdF hyd
    refine (inC_iff_summands (wnf_oadd hpreF hγ'F)).mpr fun u hu => ?_
    rw [hs'] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · exact hdP u hu
  intro n
  induction n with
  | zero => exact step 0 hL0
  | succ k ih =>
    refine step (k + 1) ?_
    rw [hab k, (hF k).2.2]
    exact ih

/-! ### 前線のない目標と種の段 -/

/-- `x` の `R` についての前線がなければ、`x` の Ξ・Mahlo 型の部分項は全て `R` 以上 -/
theorem not_lt_of_fr_nil {R : Tm} : ∀ x : Tm, fr R x = [] → ∀ u, u ∈ subs x → IsXM u → ¬ Lt u R
  | .zero, _, u, hu, hX => by
    simp only [subs, List.mem_singleton] at hu
    subst hu
    rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | .one, _, u, hu, hX => by
    simp only [subs, List.mem_singleton] at hu
    subst hu
    rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | .K n, _, u, hu, hX => by
    simp only [subs, List.mem_singleton] at hu
    subst hu
    rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | .plus a b, h, u, hu, hX => by
    have h' : fr R a ++ fr R b = [] := h
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp h'
    simp only [subs, List.mem_cons, List.mem_append] at hu
    rcases hu with e | hu | hu
    · subst e
      rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a', e, -⟩ <;> cases e
    · exact not_lt_of_fr_nil a ha u hu hX
    · exact not_lt_of_fr_nil b hb u hu hX
  | .Om a, h, u, hu, hX => by
    have h' : fr R a = [] := h
    simp only [subs, List.mem_cons] at hu
    rcases hu with e | hu
    · subst e
      rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a', e, -⟩ <;> cases e
    · exact not_lt_of_fr_nil a h' u hu hX
  | .Xi n a, h, u, hu, hX => by
    have h0 : (if Lt (Tm.Xi n a) R then [Tm.Xi n a] else fr R a) = [] := h
    by_cases hlt : Lt (.Xi n a) R
    · rw [ite_eq_left hlt] at h0
      cases h0
    · rw [ite_eq_right hlt] at h0
      simp only [subs, List.mem_cons] at hu
      rcases hu with e | hu
      · subst e
        exact hlt
      · exact not_lt_of_fr_nil a h0 u hu hX
  | .Psi s p a, h, u, hu, hX => by
    have h0 : (if Lt (Tm.Psi s p a) R then [Tm.Psi s p a] else fr R s ++ fr R p ++ fr R a) = [] := h
    by_cases hlt : Lt (.Psi s p a) R
    · rw [ite_eq_left hlt] at h0
      cases h0
    · rw [ite_eq_right hlt] at h0
      obtain ⟨hsp, ha⟩ := List.append_eq_nil_iff.mp h0
      obtain ⟨hs, hp⟩ := List.append_eq_nil_iff.mp hsp
      simp only [subs, List.mem_cons, List.mem_append] at hu
      rcases hu with e | (hu | hu) | hu
      · subst e
        exact hlt
      · exact not_lt_of_fr_nil s hs u hu hX
      · exact not_lt_of_fr_nil p hp u hu hX
      · exact not_lt_of_fr_nil a ha u hu hX

/-- 種の段（天井つき）：`ζ = pre ⊕ K_m ⊕ 1`（`pre` は `K_m` の並び）、`P = Ψ^{ζ-1}_κ(γ)`、`T = Ψ^ζ_κ(γ)` に
    前線がないとき `LBI(P, Ψ^{pre ⊕ P}_κ(γ))` -/
theorem lbi_seed_floorKm {m : Nat} {ζ κ γ : Tm} {pre : List Tm} (hXc : XiCl m κ)
    (hT : WNF (.Psi ζ κ γ)) (hfr : fr (.Psi ζ κ γ) (.Psi ζ κ γ) = [])
    (hsq : summands ζ = pre ++ [.K m, .one]) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hPF : WNF (.Psi (pred ζ) κ γ))
    (hy'F : WNF (.Psi (oadd (ofSummands pre) (.Psi (pred ζ) κ γ)) κ γ))
    (hy'T : Lt (.Psi (oadd (ofSummands pre) (.Psi (pred ζ) κ γ)) κ γ) (.Psi ζ κ γ)) :
    LBI (.Psi (pred ζ) κ γ) (.Psi (oadd (ofSummands pre) (.Psi (pred ζ) κ γ)) κ γ) := by
  have hκF := hXc.hπF
  have hm := hXc.hm
  have hζF := hT.psi.xiF
  have hK : WNF (.K m) := WNF.K' hm
  have hPπ := lt_psi_targetY hPF
  have hPK : Lt (.Psi (pred ζ) κ γ) (.K m) := lt_transY hPF hκF hK hPπ hXc.hπK
  have hNq : NFL (pre ++ [.K m, .one]) := hsq ▸ nfl_summands hζF
  have hN : NFL (pre ++ [.K m]) := by
    have : NFL ((pre ++ [.K m]) ++ [.one]) := by simpa using hNq
    exact nfl_append_left this
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hpqF := wnf_pred hζF
  have hsp : summands (pred ζ) = pre ++ [.K m] := by
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hζF) x (List.dropLast_subset _ hx), hsq]
    simp
  have hpqe : pred ζ = oadd (ofSummands pre) (.K m) := eq_oadd_of_summands hpqF hsp
  have hKB : KBm m (pred ζ) := fun u hu => by
    rw [hsp] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (hpreK u hu)
    · exact Or.inl (List.mem_singleton.mp hu)
  have hz'sum := (kbm_oadd_pre hm hpreK hpreN hPF hPK).2
  -- 成分の前線がない
  have hfr3 : fr (.Psi ζ κ γ) ζ ++ fr (.Psi ζ κ γ) κ ++ fr (.Psi ζ κ γ) γ = [] := by
    have h0 : (if Lt (Tm.Psi ζ κ γ) (.Psi ζ κ γ) then [Tm.Psi ζ κ γ]
        else fr (.Psi ζ κ γ) ζ ++ fr (.Psi ζ κ γ) κ ++ fr (.Psi ζ κ γ) γ) = [] := hfr
    rwa [ite_eq_right (Lt.irrefl _)] at h0
  obtain ⟨hfr12, hfrγ⟩ := List.append_eq_nil_iff.mp hfr3
  obtain ⟨-, hfrκ⟩ := List.append_eq_nil_iff.mp hfr12
  refine lbi_idx_core hPF hy'F hXc.hπO ?_ ?_ ?_ (idxC4_of_KBm hm hPF hXc.hlev hKB) ?_
  · intro e
    have h0 : summands (oadd (ofSummands pre) (.Psi (pred ζ) κ γ)) = [] := by
      rw [e]
      rfl
    rw [hz'sum, summands_principal rfl] at h0
    simp at h0
  · -- 正則項の下界：底が種以下なら `w` は種の部分項で、`T` の成分の部分項なので `T` 以上
    intro w hw hreg h1 h2
    obtain ⟨r, hbe, hbF⟩ : ∃ r, base w = .Psi .zero w (sc r) ∧ WNF (.Psi .zero w (sc r)) := by
      rcases hreg with ⟨m', q, rfl⟩ | ⟨s, ρ, a, rfl, hs'⟩
      · exact ⟨q, rfl, wnf_base_xi hw⟩
      · exact ⟨a, rfl, wnf_base_psi hw hs'⟩
    rw [hbe]
    refine Classical.byContradiction fun hn => ?_
    have hle : Le (.Psi .zero w (sc r)) (.Psi (pred ζ) κ γ) := le_of_not_ltY hPF hbF hn
    obtain ⟨s, a, hm', -⟩ := above_coll hbF _ (Nat.le_refl _) hPF h1 hle
    have hwP : w ∈ subs (.Psi (pred ζ) κ γ) := subs_trans hm' (subs_psi_p (self_mem_subs w))
    have hwT : Lt w (.Psi ζ κ γ) := lt_of_le_of_ltY hw hy'F hT h2 hy'T
    simp only [subs, List.mem_cons, List.mem_append] at hwP
    rcases hwP with e | (h | h) | h
    · rw [e] at h1
      exact Lt.irrefl _ h1
    · -- `pred ζ` の部分項は `K_m` と `1` だけ
      have hu' : w ∈ subs (ofSummands (summands (pred ζ))) := by
        rw [ofSummands_summands _ hpqF]
        exact h
      rw [hsp] at hu'
      obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands _ hu' hreg
      have hxK : x = .K m := by
        rcases List.mem_append.mp hx with hx | hx
        · exact hpreK x hx
        · exact List.mem_singleton.mp hx
      rw [hxK] at hux
      simp only [subs, List.mem_singleton] at hux
      subst hux
      rcases hreg with ⟨m', q', e⟩ | ⟨s', ρ, a', e, -⟩ <;> cases e
    · exact not_lt_of_fr_nil κ hfrκ w h hreg hwT
    · exact not_lt_of_fr_nil γ hfrγ w h hreg hwT
  · intro d hdF hyd
    refine (inC_iff_summands (wnf_oadd hpreF hPF)).mpr fun u hu => ?_
    rw [hz'sum] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · rw [summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact WFY.inC_of_ltY _ hPF hdF hyd
  · intro ζ₀ hk _ h1 h2
    exfalso
    have hζ₀F := hk.psi.xiF
    have hlt : Lt (oadd (ofSummands pre) (.Psi (pred ζ) κ γ)) (pred ζ) := by
      have h3 := oadd_lt_oadd hpreF hPF hK hPK
      rwa [← hpqe] at h3
    exact not_lt_of_leY hζ₀F (wnf_oadd hpreF hPF) h2 (lt_transY (wnf_oadd hpreF hPF) hpqF hζ₀F hlt h1)

/-! ### 底の列 -/

/-- 前線のない目標 `T = Ψ^ζ_κ(γ)`（`ζ = pre ⊕ K_m`）の底の列は天井 `T` の種なしの `K_m` の塔 -/
theorem info_base_sKGmc_lim {m : Nat} {ζ κ γ : Tm} {pre : List Tm} (hT : WNF (.Psi ζ κ γ))
    (hQ : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = none) (hsq : summands ζ = pre ++ [.K m]) :
    (info (.Psi .zero (.Psi ζ κ γ) (sc γ))).seq = sKGmc (.Psi ζ κ γ) m κ γ pre .zero := by
  have hζ0 : ζ ≠ .zero := fun e => by
    rw [e] at hsq
    simp [summands] at hsq
  have hζ1 : ζ ≠ .one := fun e => by
    rw [e] at hsq
    have h := congrArg List.getLast? hsq
    simp [summands] at h
  have hns : ¬ isSucc ζ = true := by
    unfold isSucc
    rw [hsq]
    simp
  have hpre : preT (info ζ).sums = pre := by
    rw [preT_info, hsq]
    simp
  have hR : lastT (info ζ).sums = .K m := by
    rw [lastT_info, hsq]
    simp
  have hr : lastS (info ζ).sums = (info (.K m)).seq := by
    rw [lastS_coh (coh_sums ζ), hR]
  rw [info_base_psiM hT hζ0, hQ]
  unfold mahloSeq
  rw [ite_eq_right hζ1, ite_eq_right hns]
  show (mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
    .zero .zero).getD .none = _
  rw [hpre, hR, hr, mkApp_idx_zero]
  rfl

/-- 前線のない目標 `T = Ψ^ζ_κ(γ)`（`ζ = pre ⊕ K_m ⊕ 1`、`T < K_m`）の底の列は、天井 `T` の種 `Ψ^{ζ-1}_κ(γ)` つきの
    `K_m` の塔 -/
theorem info_base_sKGmc_succ {m : Nat} {ζ κ γ : Tm} {pre : List Tm} (hT : WNF (.Psi ζ κ γ))
    (hTK : Lt (.Psi ζ κ γ) (.K m)) (hPK : Lt (.Psi (pred ζ) κ γ) (.K m))
    (hQ : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = none) (hsq : summands ζ = pre ++ [.K m, .one])
    (hpreK : ∀ s, s ∈ pre → s = .K m) :
    (info (.Psi .zero (.Psi ζ κ γ) (sc γ))).seq = sKGmc (.Psi ζ κ γ) m κ γ pre (.Psi (pred ζ) κ γ) := by
  have hζ0 : ζ ≠ .zero := fun e => by
    rw [e] at hsq
    simp [summands] at hsq
  have hζ1 : ζ ≠ .one := fun e => by
    rw [e] at hsq
    have h := congrArg List.length hsq
    simp [summands] at h <;> omega
  have hs : isSucc ζ = true := by
    unfold isSucc
    rw [hsq]
    simp
  have hleB : leB (.Psi ζ κ γ) (.K m) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hTK))
  have hall : ∀ x, x ∈ pre ++ [.K m] → x = .K m := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hpreK x hx
    · exact List.mem_singleton.mp hx
  have hdl : (info ζ).sums.dropLast = (pre ++ [Tm.K m]).map fun s => (s, (info s).seq) := by
    rw [sums_eq ζ, ← List.map_dropLast, hsq]
    simp
  have hsp : splitPosD (.Psi ζ κ γ) (info ζ).sums.dropLast = some (pre, .K m, (info (.K m)).seq) := by
    rw [hdl]
    unfold splitPosD
    rw [takeWhile_Km hleB _ hall]
    simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat, Option.some.injEq, Prod.mk.injEq, and_true]
    rw [List.map_map]
    exact List.map_id'' (fun _ => rfl) pre
  rw [info_base_psiM hT hζ0, hQ]
  unfold mahloSeq
  rw [ite_eq_right hζ1, ite_eq_left hs, hsp]
  dsimp only [maxO]
  rw [mkApp_idx (Or.inr (ltB_iff.mpr hPK))]
  rfl

/-! ### 葉の帰着 -/

/-- `FloorMahloRest` のうち、目標 `Ψ^ζ_κ(γ)`（`κ` は `Ξ_m` について閉じる、`ζ = pre ⊕ K_m` か `pre ⊕ K_m ⊕ 1`、
    `pre` は `K_m` の並び、目標自身の前線がない）の場合も除いたもの -/
def FloorMahloRest2 : Prop :=
  ∀ ζ κ γ X, WNF (.Psi .zero (.Psi ζ κ γ) X) → isSucc X = true → validR (.Psi ζ κ γ) (pred X) = false →
    ¬ (∃ (m : Nat) (pre : List Tm), XiCl m κ ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands ζ = pre ++ [.K m] ∨ summands ζ = pre ++ [.K m, .one]) ∧
      maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = none) →
    SubLad (.Psi .zero (.Psi ζ κ γ) X) → LadL (info (.Psi .zero (.Psi ζ κ γ) X)).seq

theorem floorMahloRest_of (h : FloorMahloRest2) : FloorMahloRest := by
  intro ζ κ γ X ht hs hval _ hIH
  by_cases hc : ∃ (m : Nat) (pre : List Tm), XiCl m κ ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands ζ = pre ++ [.K m] ∨ summands ζ = pre ++ [.K m, .one]) ∧
      maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = none
  · obtain ⟨m, pre, hXc, hpreK, hsq, hQ⟩ := hc
    have hTF := ht.psi.piF
    have hXF := ht.psi.aF
    have hγF := hTF.psi.aF
    have hr : argR? (.Psi ζ κ γ) = some γ := rfl
    have hpF := wnf_pred hXF
    -- `X = γ + 1`
    have hnc : ¬ Lt γ (pred X) := fun h' => by
      have e : validR (.Psi ζ κ γ) (pred X) = true := by
        unfold validR
        rw [hr]
        exact ltB_iff.mpr h'
      rw [hval] at e
      cases e
    have h3 : Le γ (pred X) := le_of_lt_succT hγF hpF (by rw [succT_pred hXF hs]; exact arg_lt_of_psi ht hr)
    have hre : γ = pred X := h3.resolve_right hnc
    have hXe : X = sc γ := by rw [hre]; exact (succT_pred hXF hs).symm
    subst hXe
    have hκF := hXc.hπF
    have hζF := hTF.psi.xiF
    have hm := hXc.hm
    have hK : WNF (.K m) := WNF.K' hm
    have hTK : Lt (.Psi ζ κ γ) (.K m) := lt_transY hTF hκF hK (lt_psi_targetY hTF) hXc.hπK
    have hlt : ltB (.K m) (.Psi ζ κ γ) = false :=
      Bool.eq_false_iff.mpr fun h' => Lt.asymmY hTF hK hTK (ltB_iff.mp h')
    have hfr : fr (.Psi ζ κ γ) (.Psi ζ κ γ) = [] := by
      have := maxL_none hQ
      rwa [frB_eq_fr] at this
    have htT : Lt (.Psi .zero (.Psi ζ κ γ) (sc γ)) (.Psi ζ κ γ) := lt_psi_targetY ht
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero (.Psi ζ κ γ) (sc γ)) = .omega := hd
    have hI := seqI_dom_nat ht hd'
    rcases hsq with hsq | hsq
    · -- `ζ = pre ⊕ K_m`：種なし
      have hN : NFL (pre ++ [.K m]) := hsq ▸ nfl_summands hζF
      have he := info_base_sKGmc_lim hTF hQ hsq
      rw [he]
      have h0 := hI.1.good 0
      rw [he] at h0
      have hL0 : LBI (oadd (base (.K m)) .zero) ((sKGmc (.Psi ζ κ γ) m κ γ pre .zero).nat 0) := by
        rw [oadd_zero]
        have h0K : Lt ((sKGmc (.Psi ζ κ γ) m κ γ pre .zero).nat 0) (.K m) :=
          lt_transY h0.1 ht hK h0.2.1 (lt_transY ht hTF hK htT hTK)
        exact lbi_baseK hm h0.1 h0K
      exact lbi_sKGmcG hXc hlt ht hN hpreK WNF.zero (zero_lt hXc.hπt.ne_zero) he hd' hL0 n
    · -- `ζ = pre ⊕ K_m ⊕ 1`：種 `P = Ψ^{ζ-1}_κ(γ)`
      have hNq : NFL (pre ++ [.K m, .one]) := hsq ▸ nfl_summands hζF
      have hN : NFL (pre ++ [.K m]) := by
        have : NFL ((pre ++ [.K m]) ++ [.one]) := by simpa using hNq
        exact nfl_append_left this
      have hζ1 : ζ ≠ .one := fun e => by
        rw [e] at hsq
        have h := congrArg List.length hsq
        simp [summands] at h <;> omega
      have hs' : isSucc ζ = true := by
        unfold isSucc
        rw [hsq]
        simp
      have C := mctx_chain (X := sc γ) ht (.refl _)
      have hPF : WNF (.Psi (pred ζ) κ γ) :=
        C.nfI (wnf_pred hζF) (pred_lt hζF hs') hζ1 (inC_pred_of hζF C.hμ1) (inC_pred_of hζF C.hμ2)
      have hPπ := lt_psi_targetY hPF
      have hPK : Lt (.Psi (pred ζ) κ γ) (.K m) := lt_transY hPF hκF hK hPπ hXc.hπK
      have he := info_base_sKGmc_succ hTF hTK hPK hQ hsq hpreK
      rw [he]
      have h0 := hI.1.good 0
      rw [he] at h0
      have hab0 : oadd (base (.K m)) (.Psi (pred ζ) κ γ) = .Psi (pred ζ) κ γ := by
        by_cases hm1 : m ≤ 1
        · have e : base (.K m) = .zero := by simp [base, hm1]
          rw [e]
          exact zero_oadd hPF
        · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
          rw [e]
          exact oadd_absorb rfl (WNF.K' (by omega)) hPF rfl
            (bot_ltY rfl (by simp [lev, hXc.hlev]; omega) rfl rfl hPF)
      have hn0 : (sKGmc (.Psi ζ κ γ) m κ γ pre (.Psi (pred ζ) κ γ)).nat 0 =
          .Psi (oadd (ofSummands pre) (.Psi (pred ζ) κ γ)) κ γ := by
        rw [sKGmc_nat hlt 0 hPF,
          show gKGmc (.Psi ζ κ γ) m κ γ pre (.Psi (pred ζ) κ γ) 0 = .Psi (pred ζ) κ γ from rfl, hab0]
      have hL0 : LBI (oadd (base (.K m)) (.Psi (pred ζ) κ γ))
          ((sKGmc (.Psi ζ κ γ) m κ γ pre (.Psi (pred ζ) κ γ)).nat 0) := by
        rw [hn0, hab0]
        rw [hn0] at h0
        exact lbi_seed_floorKm hXc hTF hfr hsq hpreK hPF h0.1
          (lt_transY h0.1 ht hTF h0.2.1 htT)
      exact lbi_sKGmcG hXc hlt ht hN hpreK hPF hPπ he hd' hL0 n
  · exact h ζ κ γ X ht hs hval hc hIH

/-- 全体の帰着（前線のない Mahlo 型の目標の天井つきの `K_m` の塔の床を証明した後の葉） -/
theorem ladderLB_of_leaves59 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest9) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves58 hI hD hS hSA hSD hSI hSM hFS hFL (floorMahloRest_of hFM)

end RTKA.Fund
