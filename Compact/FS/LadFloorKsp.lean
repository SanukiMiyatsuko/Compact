import Compact.FS.LadSeedK2

/-! 底の列の対角化（種なし、`q` 極限）で、最後の加数 `R ≠ K_m` が `K_m` を底にした背骨（`PSpine (.K m) R`）の場合。

`t = Ψ^0_{Ξ_m(q)}(q+1)`、`q = pre ⊕ R`、列は `t[n] = Ξ_m(pre ⊕ (R[γ_n] + 1))`、`γ_0 = 0`、`γ_{n+1} = t[n]`（生成関数 Ξ の
内側の型の塔）。

* `inner_towerK`：`K_m` を底にした背骨の、抽象的な Ξ の塔に沿った内側の梯子（`inner_tower` の K 版）。段の正則項の性質は
  `k = 0` では段の隙間 `BigGap`、`k ≥ 1` では `spine_gapK`（底の隙間は「`S` の元で塔の元以下のものは `γ_1` 未満」）。
* `lbi_floor_diagKsp`：Ξ の段の写し `lbi_floor_step` と内側の梯子の同時の帰納法。`S` は `t` の部分項（隙間は `SeqI`）。
* `FloorXiLimRest6`・`ladderLB_of_leaves43`。 -/

namespace RTKA.Fund

open Tm W

/-- `K_m` を底にした背骨の、抽象的な Ξ の塔に沿った内側の梯子 -/
theorem inner_towerK {m : Nat} {R : Tm} (hm : 1 ≤ m) (hsp : PSpine (.K m) R) (hRF : WNF R)
    (S : Tm → Prop) (hSF : ∀ v, S v → WNF v) (hSsub : ∀ v u, S v → u ∈ subs v → S u) (hRS : S R)
    (γ : Nat → Tm) (hγ0 : γ 0 = .zero) (hγF : ∀ k, WNF (γ k)) (hγK : ∀ k, Lt (γ k) (.K m))
    (hmono : ∀ k, Lt (γ k) (γ (k + 1))) (hT : ∀ k, ∃ B, γ (k + 1) = .Xi m B)
    (hgapS : ∀ k v, S v → Le v (γ (k + 1 + 1)) → Lt v (γ 1))
    (hfrR : ∀ f, f ∈ fr (.K m) R → Lt f (γ 1))
    (htw : ∀ n u, u ∈ subs (γ n) → IsXM u → S u ∨ Lt u (.K m)) :
    ∀ k, LBI ((info (.K m)).seq.big (γ k)) ((info (.K m)).seq.big (γ (k + 1))) →
      LBI ((info R).seq.big (γ k)) ((info R).seq.big (γ (k + 1))) := by
  have hKF : WNF (.K m) := WNF.K' hm
  have hγb : ∀ k, (info (.K m)).seq.big (γ (k + 1)) = γ (k + 1) := by
    intro k
    obtain ⟨B, e⟩ := hT k
    have h := hγF (k + 1)
    rw [info_K_big, e]
    rw [e] at h
    exact oadd_base_xi h
  have hγp : ∀ k, isPrincipal (γ (k + 1)) = true := fun k => by
    obtain ⟨B, e⟩ := hT k
    rw [e]
    rfl
  have hle1 : ∀ k, Le (γ 1) (γ (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 1 + 1)) ih (Or.inr (hmono (k + 1)))
  intro k hL
  cases k with
  | zero =>
    refine spine_lbiK (fun _ => True) (fun _ _ _ _ => trivial) hm (hγF 0) (hγF 1) (hmono 0) (hγK 1) (hγb 0)
      (hT 0) hL (by rw [hγ0, info_K_big, oadd_zero]; exact base_K_cases m) ?_ R hsp trivial hRF hfrR
    intro τ Y hsp' _ hRF'
    have hdom' := hsp'.domBigK
    obtain ⟨-, -, -, hyF, -, hRG'⟩ := psi_level_loK hRF' hdom' (hγF 0) (hγK 0)
    obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_loK hRF' hdom' (hγF 1) (hγK 1)
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (γ 0)) (tgtInv_big _ _)
      fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
      exact Lt.asymmY hyF hρF h1 (hRG' _ (hγF 0) (hγK 0) ρ hρ hρR.ne hρR)
    · rw [hγ0] at hρ
      rw [subs_zero_eq hρ] at hreg
      exact not_xm_zero hreg
  | succ k =>
    have hξF := hγF (k + 1)
    have hηF := hγF (k + 1 + 1)
    have hG0 : ∀ v, S v → Le (γ (k + 1)) v → Le v (γ (k + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := hSF v hv
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) hξF hvF (hle1 k) h1) (hgapS k v hv h2)
    have SG := spine_gapK S hSF hSsub hm hξF hηF (hmono (k + 1)) (hγK _) (hγb k) (hγb (k + 1)) (hγp k)
      (hγp (k + 1)) (by obtain ⟨B, e⟩ := hT k; rw [e]; intro h; cases h) hG0
    refine spine_lbiK S hSsub hm hξF hηF (hmono (k + 1)) (hγK _) (hγb (k + 1)) (hT (k + 1)) hL
      (by obtain ⟨B, e⟩ := hT k; exact xi_big_cases (hγb k) e) ?_ R hsp hRS hRF
      fun f hf => lt_of_lt_of_leY (hRF.of_mem_subs (fr_spec hf).1) (hγF 1) hηF (hfrR f hf) (hle1 (k + 1))
    intro τ Y hsp' hS' hRF'
    have hG := (SG _ hsp' hS' hRF').1
    have hdom' := hsp'.domBigK
    obtain ⟨-, -, hKy, hyF, -, -⟩ := psi_level_loK hRF' hdom' hξF (hγK _)
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF' hdom' hηF (hγK _)
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (γ (k + 1)))
      (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · exact hG ρ (hSsub _ _ hS' hρ) (Or.inr h1) h2
    · rcases htw (k + 1) ρ hρ hreg with h | h
      · exact hG ρ h (Or.inr h1) h2
      · exact Lt.asymmY hyF hρF h1 (lt_transY hρF hKF hyF h hKy)

/-- 底の列（`R ≠ K_m` が `K_m` を底にした背骨の対角化、種なし）の区間の下界 -/
theorem lbi_floor_diagKsp {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) (hqs : ¬ isSucc q = true) {pre : List Tm} {R : Tm}
    (hsum : summands q = pre ++ [R]) (_hdR : dom R = .big (.K m)) (hRK : R ≠ .K m) (hsp : PSpine (.K m) R)
    {r : SeqD} (hr : ∀ ξ, r.big ξ = (info R).seq.big ξ) (hrd : r.dom = .big (.K m))
    (hseq0 : (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R r .zero .one) :
    ∀ n, LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have htρ : Lt (.Psi .zero (.Xi m q) (sc q)) (.Xi m q) := lt_psi_targetY ht
  have htK := lt_transY ht hρ hKF htρ hρK
  have hlt : ltB (.K m) (.Xi m q) = false := by
    cases e : ltB (.K m) (.Xi m q) with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hρ hKF hρK)
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
  obtain ⟨hKR, -, hRU, -, hRx⟩ := kspine_facts hsp hRK hRF
  have hI := seqI_dom_nat ht hd
  -- 記号：塔 `γ` と引数の列 `x`
  have hnat : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (xA .one pre .zero (r.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero k))) := by
    intro k
    rw [hseq0, app_nat_big hrd hlt _ (Or.inl (startCut_noseed rfl)), argOf_xi_K]
    rfl
  have htF : ∀ k, WNF ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) := fun k => (hI.1.good k).1
  have htKk : ∀ k, Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) (.K m) := fun k =>
    lt_transY (htF k) ht hKF (hI.1.good k).2.1 htK
  have hγs : ∀ k, gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (k + 1) =
      (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k := by
    intro k
    have hyk := htF k
    rw [hnat k] at hyk
    rw [gam_xi_K k hyk.xi.2.2.1 (leB_iff.mpr hyk.xi.2.2.2.1), hnat k]
  have hγ0 : gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero 0 = .zero := by
    show (if canonK (.K m) (.xi m) pre R then _ else if outsideMode (.Xi m q) (.K m) (.xi m) pre R then _
      else _) = _
    simp only [canonK, outsideMode, Bool.false_eq_true, ↓reduceIte]
  have hγF : ∀ k, WNF (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero k) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact WNF.zero
    | succ k => rw [hγs k]; exact htF k
  have hγK : ∀ k, Lt (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero k) (.K m) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact zero_lt (by intro e; cases e)
    | succ k => rw [hγs k]; exact htKk k
  have hγT : ∀ k, ∃ B, gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (k + 1) = .Xi m B := fun k =>
    ⟨_, (hγs k).trans (hnat k)⟩
  have hmono : ∀ k, Lt (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero k)
      (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hγ0, hγs 0]
      exact zero_lt fun e => by
        have h := htF 0
        rw [e] at h
        have := hnat 0
        rw [e] at this
        cases this
    | succ k =>
      rw [hγs k, hγs (k + 1)]
      exact (hI.1.good k).2.2
  have hxF : ∀ k, WNF (r.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero k)) := fun k => by
    rw [hr]; exact (hRx _ (hγF k) (hγK k)).1
  have hxR : ∀ k, Lt (r.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero k)) R := fun k => by
    rw [hr]; exact (hRx _ (hγF k) (hγK k)).2.1
  -- 隙間：`t` の真の部分項で塔の元以下のものは `γ_1 = t[0]` 未満
  have hgapS : ∀ k v, v ∈ subs (.Psi .zero (.Xi m q) (sc q)) →
      Le v (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (k + 1 + 1)) →
      Lt v (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero 1) := by
    intro k v hv h2
    have hvF := ht.of_mem_subs hv
    rw [hγs (k + 1)] at h2
    rw [hγs 0]
    have hvt : Lt v (.Psi .zero (.Xi m q) (sc q)) :=
      lt_of_le_of_ltY hvF (htF (k + 1)) ht h2 (hI.1.good (k + 1)).2.1
    exact hI.2 0 v hv hvt.ne hvt
  -- `R` の前線は `t[0]` 未満
  have hfrR : ∀ f, f ∈ fr (.K m) R → Lt f (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero 1) := by
    intro f hf
    rw [hγs 0]
    exact floor_gap_fr ht hd 0 f ((mem_fr_iff hqF).mpr ⟨R, hRm, hf⟩)
  -- 塔の元の `Ξ`・Mahlo 型の部分項は `t` の部分項か `K_m` 未満
  have hRs : R ∈ subs (.Psi .zero (.Xi m q) (sc q)) :=
    subs_psi_p (subs_xi (mem_subs_of_mem_summands hRm))
  have hqs' : ∀ u, u ∈ subs q → u ∈ subs (.Psi .zero (.Xi m q) (sc q)) := fun u hu => subs_psi_p (subs_xi hu)
  have htw : ∀ n u, u ∈ subs (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero n) → IsXM u →
      u ∈ subs (.Psi .zero (.Xi m q) (sc q)) ∨ Lt u (.K m) := by
    intro n
    induction n with
    | zero =>
      intro u hu hX
      rw [hγ0] at hu
      rw [subs_zero_eq hu] at hX
      exact absurd hX not_xm_zero
    | succ n ih =>
      intro u hu hX
      have hK' := htKk n
      rw [hγs n, hnat n] at hu
      rw [hnat n] at hK'
      simp only [subs, List.mem_cons] at hu
      rcases hu with e | hu
      · rw [e]
        exact Or.inr hK'
      · rcases xm_subs_oadd hu hX with h | h
        · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands pre h hX
          exact Or.inl (hqs' u (subs_trans (mem_subs_of_mem_summands (by
            rw [hsum]; exact List.mem_append_left _ hx)) hux))
        · rcases xm_subs_nsum h hX with h | h
          · simp only [subs, List.mem_singleton] at h
            subst h
            exact absurd hX (by rintro (⟨n', q', e⟩ | ⟨s, ρ, a, e, -⟩) <;> cases e)
          · rcases xm_subs_nsum h hX with h | h
            · rw [subs_zero_eq h] at hX
              exact absurd hX not_xm_zero
            · rw [hr] at h
              rcases spine_xm_subsK R hsp _ u (hγF n) h hX with h | h
              · exact Or.inl (subs_trans hRs h)
              · exact ih u h hX
  have IT := inner_towerK hm hsp hRF (· ∈ subs (.Psi .zero (.Xi m q) (sc q))) (fun v hv => ht.of_mem_subs hv)
    (fun v u hv hu => subs_trans hv hu) hRs _ hγ0 hγF hγK hmono hγT hgapS hfrR htw
  -- 前線
  have hfrx : ∀ k, ∀ f, f ∈ fr (.K m) (r.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (k + 1))) →
      Le f (.Xi m (xA .one pre .zero (r.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero k)))) := by
    intro k f hf
    rw [hr] at hf
    rcases spine_fr_botK hKF (Or.inl rfl) (hγF (k + 1)) (hγK (k + 1)) R hsp hRF f hf with h | h
    · have := floor_gap_fr ht hd k f ((mem_fr_iff hqF).mpr ⟨R, hRm, h⟩)
      rw [hnat k] at this
      exact Or.inr this
    · rw [hγs k, hnat k] at h
      have hk := htKk k
      rw [hnat k] at hk
      exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hk h)
  have hxs : ∀ k, (info (.K m)).seq.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (k + 1)) =
      (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k := by
    intro k
    rw [hγs k, info_K_big]
    have hyk := htF k
    rw [hnat k] at hyk ⊢
    exact oadd_base_xi hyk
  have hx0 : (info (.K m)).seq.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero 0) = base (.K m) := by
    rw [hγ0, info_K_big]
    exact oadd_zero _
  intro n
  induction n with
  | zero =>
    have hL0 : LBI ((info (.K m)).seq.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero 0))
        ((info (.K m)).seq.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero 1)) := by
      rw [hx0, hxs 0]
      exact lbi_baseK hm (htF 0) (htKk 0)
    have hI0 := IT 0 hL0
    rw [← hr, ← hr] at hI0
    exact lbi_floor_step ht hd hqs hsum _ hxF hxR hnat 0 hI0 (hfrx 0)
  | succ n ih =>
    have hLn : LBI ((info (.K m)).seq.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (n + 1)))
        ((info (.K m)).seq.big (gam (.Xi m q) (.K m) (.xi m) pre R r .one .zero (n + 1 + 1))) := by
      rw [hxs n, hxs (n + 1)]
      exact ih
    have hIn := IT (n + 1) hLn
    rw [← hr, ← hr] at hIn
    exact lbi_floor_step ht hd hqs hsum _ hxF hxR hnat (n + 1) hIn (hfrx (n + 1))

/-! ### 葉の帰着 -/

/-- 底の場合（`q` 極限）の残り：`FloorXiLimRest5` の対角化の場合から、`R` の共終数が `K_m` で `K_m` を底にした背骨の
    場合を除いたもの -/
def FloorXiLimRest6 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) →
    ((∃ σ, dom R = .big σ ∧ ltB σ (.Xi m q) = false ∧ R ≠ .K m ∧ R ≠ succK m ∧
      ¬ (σ = .K m ∧ PSpine (.K m) R) ∧
      ((info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq .zero .one ∨
       (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (.shift (info R).seq) .zero .one)) ∨
     (∃ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p ∧ Lt (s0X (.Xi m q) m q).first p ∧
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) ∧
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p ∧
      ¬ (∃ V, p = .Xi m V ∧ summands q = pre₂ ++ [R₂, .Xi m V] ∧ (dom R₂ = .omega ∨ R₂ = .K m)))) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest5_of (h : FloorXiLimRest6) : FloorXiLimRest5 := by
  intro m q pre R ht hq hsum hIH hc
  rcases hc with ⟨σ, hdR, hl, hRK, hRS, he⟩ | hins
  · by_cases hk : σ = .K m ∧ PSpine (.K m) R
    · obtain ⟨rfl, hsp⟩ := hk
      have hrd : (info R).seq.dom = .big (.K m) := hdR
      refine ladL_of_nat fun hd n => ?_
      rcases he with he | he
      · exact lbi_floor_diagKsp ht hd hq hsum hdR hRK hsp (fun _ => rfl) hrd he n
      · exact lbi_floor_diagKsp (r := .shift (info R).seq) ht hd hq hsum hdR hRK hsp (fun _ => rfl) hrd he n
    · exact h m q pre R ht hq hsum hIH (Or.inl ⟨σ, hdR, hl, hRK, hRS, hk, he⟩)
  · exact h m q pre R ht hq hsum hIH (Or.inr hins)

/-- 全体の帰着（底の対角化で `R` が `K_m` を底にした背骨の場合を証明した後の葉） -/
theorem ladderLB_of_leaves43 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest20) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest6) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves42 hI hD hS hSA hSD hSI hSM hFS (floorXiLimRest5_of hFL) hFM

end RTKA.Fund
