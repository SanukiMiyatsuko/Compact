import Compact.FS.LadFloorKsp

/-! 底の列（`q` 後者、種 `P = Ξ_m(q-1)`）の対角化で、`q - 1` の `Ξ_m(q)` 以上の最後の加数 `R ≠ K_m` が `K_m` を底にした
背骨の場合。列は `t[n] = Ξ_m(pre ⊕ R[γ_n])`、`γ_0 = P`、`γ_{n+1} = t[n]`。

* `spine_fr_topK`：添字の前線は列の項の前線。
* `inner_towerK0`：塔の元が全て Ξ で、`S` の元で塔の元以下のものは `γ_0` 未満のときの内側の梯子。
* `lbi_floor_succKsp`：`S` は `q` の部分項。隙間は Ξ の塔の隙間 `xi_gap_gen`（`X = q`、`B = q - 1`）、最初の段の
  塔の梯子は `lbi_xi_succ`、Ξ の段は `lbi_xi_coll`。`FloorXiSuccApp5`・`ladderLB_of_leaves44`。 -/

namespace RTKA.Fund

open Tm W

/-- `K_m` 以下の `ρ` について、添字 `ζ` の前線は背骨の列の項 `R[ζ]` の前線 -/
theorem spine_fr_topK {m : Nat} {ρ ζ : Tm} (hρF : WNF ρ) (hρK : Le ρ (.K m)) (hζF : WNF ζ) (hζK : Lt ζ (.K m)) :
    ∀ R, PSpine (.K m) R → WNF R → ∀ f, f ∈ fr ρ ζ → f ∈ fr ρ ((info R).seq.big ζ) := by
  intro R hR
  induction hR with
  | base =>
    intro _ f hf
    rw [info_K_big]
    exact fr_oadd_of_right (wnf_base_K m) hζF hf
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF f hf
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hxF := (hR'U.good.1 ζ hζF hζK).1
    have hKF : WNF (.K m) := hR'U.hσF
    obtain ⟨-, -, hKy, hyF, -, -⟩ := psi_level_loK hRF hdom hζF hζK
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big ζ) ρ := Lt.asymmY hρF hyF (lt_of_le_of_ltY hρF hKF hyF hρK hKy)
    rw [hbig ζ (by assumption)] at hny ⊢
    simp only [fr, hny, ↓reduceIte, List.mem_append]
    exact Or.inr (fr_oadd_of_right hQF hxF (ih hR'F f hf))
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF f hf
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hxF := (hR'U.good.1 ζ hζF hζK).1
    have hKF : WNF (.K m) := hR'U.hσF
    obtain ⟨hcF, -, -⟩ := adjc_facts hRF.psi.piF hr hrT hca
    obtain ⟨-, -, hKy, hyF, -, -⟩ := psi_level_loK hRF hdom hζF hζK
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big ζ) ρ := Lt.asymmY hρF hyF (lt_of_le_of_ltY hρF hKF hyF hρK hKy)
    rw [hbig ζ] at hny ⊢
    simp only [fr, hny, ↓reduceIte, List.mem_append]
    exact Or.inr (fr_oadd_of_right hQF (wnf_oadd hcF hxF) (fr_oadd_of_right hcF hxF (ih hR'F f hf)))
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF f hf
    have hcF := hRF.om.1
    have hN : NFL (Qc ++ [c']) := hsum ▸ nfl_summands hcF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hc'm : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c' := hcF.of_mem_subs (mem_subs_of_mem_summands hc'm)
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F hc.domBigK
    have hxF := (hcU.good.1 ζ hζF hζK).1
    rw [hbig ζ]
    show f ∈ fr ρ (sc (oadd (ofSummands Qc) ((info c').seq.big ζ)))
    rw [show sc (oadd (ofSummands Qc) ((info c').seq.big ζ)) = succT (oadd (ofSummands Qc) ((info c').seq.big ζ))
      from rfl, fr_succT]
    exact fr_oadd_of_right hQF hxF (ih hc'F f hf)

/-- 塔の元が全て Ξ（`γ_0` も）の内側の梯子：`S` の元で塔の元以下のものは `γ_0` 未満、`R` の前線は `γ_0` 未満 -/
theorem inner_towerK0 {m : Nat} {R : Tm} (hm : 1 ≤ m) (hsp : PSpine (.K m) R) (hRF : WNF R)
    (S : Tm → Prop) (hSF : ∀ v, S v → WNF v) (hSsub : ∀ v u, S v → u ∈ subs v → S u) (hRS : S R)
    (γ : Nat → Tm) (hγF : ∀ k, WNF (γ k)) (hγK : ∀ k, Lt (γ k) (.K m))
    (hmono : ∀ k, Lt (γ k) (γ (k + 1))) (hT : ∀ k, ∃ B, γ k = .Xi m B)
    (hgapS : ∀ k v, S v → Le v (γ (k + 1)) → Lt v (γ 0))
    (hfrR : ∀ f, f ∈ fr (.K m) R → Lt f (γ 0))
    (htw : ∀ n u, u ∈ subs (γ n) → IsXM u → S u ∨ Lt u (.K m)) :
    ∀ k, LBI ((info (.K m)).seq.big (γ k)) ((info (.K m)).seq.big (γ (k + 1))) →
      LBI ((info R).seq.big (γ k)) ((info R).seq.big (γ (k + 1))) := by
  have hKF : WNF (.K m) := WNF.K' hm
  have hγb : ∀ k, (info (.K m)).seq.big (γ k) = γ k := by
    intro k
    obtain ⟨B, e⟩ := hT k
    have h := hγF k
    rw [info_K_big, e]
    rw [e] at h
    exact oadd_base_xi h
  have hγp : ∀ k, isPrincipal (γ k) = true := fun k => by
    obtain ⟨B, e⟩ := hT k
    rw [e]
    rfl
  have hle0 : ∀ k, Le (γ 0) (γ k) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 0) (hγF k) (hγF (k + 1)) ih (Or.inr (hmono k))
  intro k hL
  have hξF := hγF k
  have hηF := hγF (k + 1)
  have hG0 : ∀ v, S v → Le (γ k) v → Le v (γ (k + 1)) → False := by
    intro v hv h1 h2
    have hvF := hSF v hv
    exact not_lt_of_leY (hγF 0) hvF (le_transY (hγF 0) hξF hvF (hle0 k) h1) (hgapS k v hv h2)
  have SG := spine_gapK S hSF hSsub hm hξF hηF (hmono k) (hγK _) (hγb k) (hγb (k + 1)) (hγp k) (hγp (k + 1))
    (by obtain ⟨B, e⟩ := hT k; rw [e]; intro h; cases h) hG0
  refine spine_lbiK S hSsub hm hξF hηF (hmono k) (hγK _) (hγb (k + 1)) (hT (k + 1)) hL
    (by obtain ⟨B, e⟩ := hT k; exact xi_big_cases (hγb k) e) ?_ R hsp hRS hRF
    fun f hf => lt_of_lt_of_leY (hRF.of_mem_subs (fr_spec hf).1) (hγF 0) hηF (hfrR f hf) (hle0 (k + 1))
  intro τ Y hsp' hS' hRF'
  have hG := (SG _ hsp' hS' hRF').1
  have hdom' := hsp'.domBigK
  obtain ⟨-, -, hKy, hyF, -, -⟩ := psi_level_loK hRF' hdom' hξF (hγK _)
  obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF' hdom' hηF (hγK _)
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (γ k))
    (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | hρ
  · exact hG ρ (hSsub _ _ hS' hρ) (Or.inr h1) h2
  · rcases htw k ρ hρ hreg with h | h
    · exact hG ρ h (Or.inr h1) h2
    · exact Lt.asymmY hyF hρF h1 (lt_transY hρF hKF hyF h hKy)

/-- 底の列（`q` 後者、種 `P = Ξ_m(q-1)`）で `R ≠ K_m` が `K_m` を底にした背骨の場合の区間の下界 -/
theorem lbi_floor_succKsp {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) (h1 : q ≠ .one) (hq : isSucc q = true)
    {pre rest : List Tm} {R : Tm} (hsumq : summands q = pre ++ R :: rest) (hRK : R ≠ .K m)
    (hsp : PSpine (.K m) R)
    (hseq0 : (info (.Psi .zero (.Xi m q) (sc q))).seq =
      .app (.Xi m q) (.xi m) pre R (info R).seq (.Xi m (pred q)) .zero) :
    ∀ n, LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have htρ : Lt (.Psi .zero (.Xi m q) (sc q)) (.Xi m q) := lt_psi_targetY ht
  have hlt : ltB (.K m) (.Xi m q) = false := by
    cases e : ltB (.K m) (.Xi m q) with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hρ hKF hρK)
  have hN0 : NFL (pre ++ R :: rest) := hsumq ▸ nfl_summands hqF
  have hN : NFL (pre ++ [R]) := by
    have : NFL ((pre ++ [R]) ++ rest) := by simpa using hN0
    exact nfl_append_left this
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands q := by rw [hsumq]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
  obtain ⟨-, -, hRU, -, hRx⟩ := kspine_facts hsp hRK hRF
  have hrd : (info R).seq.dom = .big (.K m) := hsp.domBigK
  have hPF : WNF (.Xi m (pred q)) := wnf_xi_pred_of hρ hq h1
  have hPK : Lt (.Xi m (pred q)) (.K m) := (lt_K_iffY hPF hm).mpr (Nat.le_refl _)
  have hpqF := wnf_pred hqF
  have hpq : Lt (pred q) q := pred_lt hqF hq
  have hfrq : fr (.K m) q = fr (.K m) (pred q) := by
    have := fr_succT (.K m) (pred q)
    rwa [succT_pred hqF hq] at this
  have hI := seqI_dom_nat ht hd
  have htF : ∀ k, WNF ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) := fun k => (hI.1.good k).1
  have htK : ∀ k, Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) (.K m) := fun k =>
    lt_transY (htF k) ht hKF (hI.1.good k).2.1 (lt_transY ht hρ hKF htρ hρK)
  -- 塔
  obtain ⟨γ, hγ⟩ : ∃ γ : Nat → Tm, ∀ k, γ k = gam (.Xi m q) (.K m) (.xi m) pre R (info R).seq .zero
      (.Xi m (pred q)) k := ⟨_, fun _ => rfl⟩
  have hnat : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (xA .zero pre .zero ((info R).seq.big (γ k))) := by
    intro k
    rw [hseq0, app_nat_big hrd hlt _ (Or.inl (startCut_noseed rfl)), argOf_xi_KP, hγ]
    rfl
  have hγs : ∀ k, γ (k + 1) = (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k := by
    intro k
    have hyk := htF k
    rw [hnat k, hγ k] at hyk
    rw [hγ (k + 1), gam_xi_KP k hyk.xi.2.2.1 (leB_iff.mpr hyk.xi.2.2.2.1), hnat k, hγ k]
  have hγ0 : γ 0 = .Xi m (pred q) := by rw [hγ]; exact gam_xi_KP0
  have hγF : ∀ k, WNF (γ k) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact hPF
    | succ k => rw [hγs k]; exact htF k
  have hγK : ∀ k, Lt (γ k) (.K m) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact hPK
    | succ k => rw [hγs k]; exact htK k
  have hxF : ∀ k, WNF ((info R).seq.big (γ k)) := fun k => (hRx _ (hγF k) (hγK k)).1
  have hxR : ∀ k, Lt ((info R).seq.big (γ k)) R := fun k => (hRx _ (hγF k) (hγK k)).2.1
  have hA : ∀ k, xA .zero pre .zero ((info R).seq.big (γ k)) = oadd (ofSummands pre) ((info R).seq.big (γ k)) := by
    intro k
    unfold xA
    rw [zero_nsum _ (hxF k), zero_nsum _ (hxF k)]
  have hnat' : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (oadd (ofSummands pre) ((info R).seq.big (γ k))) := fun k => by rw [hnat k, hA k]
  have hT : ∀ k, ∃ B, γ k = .Xi m B := by
    intro k
    cases k with
    | zero => exact ⟨_, hγ0⟩
    | succ k => exact ⟨_, (hγs k).trans (hnat' k)⟩
  have hmono : ∀ k, Lt (γ k) (γ (k + 1)) := by
    intro k
    cases k with
    | zero =>
      have hy0 := htF 0
      rw [hnat' 0] at hy0
      rw [hγs 0, hnat' 0]
      have hPfr : γ 0 ∈ fr (.K m) (γ 0) := by
        rw [hγ0]
        exact mem_fr_self (Or.inl ⟨m, _, rfl⟩) hPK
      have h1' := spine_fr_topK hKF (Or.inl rfl) (hγF 0) (hγK 0) R hsp hRF _ hPfr
      exact FWOrder.k2x hy0 _ (fr_oadd_of_right hpreF (hxF 0) h1')
    | succ k =>
      rw [hγs k, hγs (k + 1)]
      exact (hI.1.good k).2.2
  -- `q` の部分項の隙間（Ξ の塔の隙間、`X = q`、`B = q - 1`）
  have hsize : ∀ v a, v ∈ subs q → isPrincipal v = true → v ≠ .K m → a ∈ subs v → a ≠ v →
      WNF a → Lt a q → Lt a (pred q) := by
    intro v a hv hvp _ ha hne haF haq
    have hle : Le a (pred q) := le_of_lt_succT haF hpqF (by rw [succT_pred hqF hq]; exact haq)
    rcases hle with e | hlt'
    · exfalso
      subst e
      obtain ⟨s, hs, hvs⟩ := mem_subs_summand hvp hv
      have hsq : summands q = summands (pred q) ++ [.one] := by
        rw [← summands_succT, succT_pred hqF hq]
      rw [hsq] at hs
      rcases List.mem_append.mp hs with hs | hs
      · have h2 := size_le_of_mem_summands (pred q) s hs
        have h3 := size_le_of_mem_subs hvs
        have h4 := size_lt_of_mem_subs_ne ha hne
        omega
      · rw [List.mem_singleton.mp hs] at hvs
        simp only [subs, List.mem_singleton] at hvs
        subst hvs
        simp only [subs, List.mem_singleton] at ha
        exact hne ha
    · exact hlt'
  have hgapq : ∀ v, v ∈ subs q → Lt v (.Xi m q) → Lt v (.Xi m (pred q)) :=
    xi_gap_gen hρ hPF hpq (fun f hf => by rw [hfrq] at hf; exact hf) hsize
  have hgapS : ∀ k v, v ∈ subs q → Le v (γ (k + 1)) → Lt v (γ 0) := by
    intro k v hv h2
    have hvF := hqF.of_mem_subs hv
    rw [hγ0]
    rw [hγs k] at h2
    exact hgapq v hv (lt_of_le_of_ltY hvF (htF k) hρ h2 (lt_transY (htF k) ht hρ (hI.1.good k).2.1 htρ))
  have hfrR : ∀ f, f ∈ fr (.K m) R → Lt f (γ 0) := by
    intro f hf
    rw [hγ0]
    have h' : f ∈ fr (.K m) q := (mem_fr_iff hqF).mpr ⟨R, hRm, hf⟩
    rw [hfrq] at h'
    exact FWOrder.k2x hPF f h'
  have hqsub : ∀ u, u ∈ subs (ofSummands pre) → IsXM u → u ∈ subs q := fun u h hX => by
    obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands pre h hX
    exact subs_trans (mem_subs_of_mem_summands (by rw [hsumq]; exact List.mem_append_left _ hx)) hux
  have htw : ∀ n u, u ∈ subs (γ n) → IsXM u → u ∈ subs q ∨ Lt u (.K m) := by
    intro n
    induction n with
    | zero =>
      intro u hu hX
      rw [hγ0] at hu
      simp only [subs, List.mem_cons] at hu
      rcases hu with e | hu
      · rw [e]
        exact Or.inr hPK
      · exact Or.inl (xm_subs_pred hu hX)
    | succ n ih =>
      intro u hu hX
      have hK' := htK n
      rw [hγs n, hnat' n] at hu
      rw [hnat' n] at hK'
      simp only [subs, List.mem_cons] at hu
      rcases hu with e | hu
      · rw [e]
        exact Or.inr hK'
      · rcases xm_subs_oadd hu hX with h | h
        · exact Or.inl (hqsub u h hX)
        · rcases spine_xm_subsK R hsp _ u (hγF n) h hX with h | h
          · exact Or.inl (subs_trans (mem_subs_of_mem_summands hRm) h)
          · exact ih u h hX
  have IT := inner_towerK0 hm hsp hRF (· ∈ subs q) (fun v hv => hqF.of_mem_subs hv)
    (fun v u hv hu => subs_trans hv hu) (mem_subs_of_mem_summands hRm) γ hγF hγK hmono hT hgapS hfrR htw
  have hγb : ∀ k, (info (.K m)).seq.big (γ k) = γ k := by
    intro k
    obtain ⟨B, e⟩ := hT k
    have h := hγF k
    rw [info_K_big, e]
    rw [e] at h
    exact oadd_base_xi h
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.big (γ k)) → Le u s :=
    fun k => ge_of_last hN hRF (hxF k) (hxR k)
  -- Ξ の段
  have hstep : ∀ n, LBI ((info (.K m)).seq.big (γ n)) ((info (.K m)).seq.big (γ (n + 1))) →
      LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
    intro n hLn
    have hIn := IT n hLn
    have hy := htF n
    have hy' := htF (n + 1)
    rw [hnat' n] at hy
    rw [hnat' (n + 1)] at hy'
    have hL := lbi_oadd_pre hpreN (hxF n) (hxF (n + 1))
      (Or.inr (hRU.good.2 _ _ (hγF n) (hγF (n + 1)) (hmono n) (hγK (n + 1)))) (hge (n + 1)) hIn
    have hR : RegLB ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
        ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) :=
      fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
    rw [hnat' n, hnat' (n + 1)] at hR
    rw [hnat' n, hnat' (n + 1)]
    refine lbi_xi_coll floorXi_holds hy hy' (fun f hf => ?_) hR hL
    rcases mem_fr_oadd hpreF (hxF (n + 1)) hf with h | h
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      have := floor_gap_fr ht hd n f
        ((mem_fr_iff hqF).mpr ⟨s, by rw [hsumq]; exact List.mem_append_left _ hs, hfs⟩)
      rw [hnat' n] at this
      exact Or.inr this
    · rcases spine_fr_botK hKF (Or.inl rfl) (hγF (n + 1)) (hγK (n + 1)) R hsp hRF f h with h | h
      · have := floor_gap_fr ht hd n f ((mem_fr_iff hqF).mpr ⟨R, hRm, h⟩)
        rw [hnat' n] at this
        exact Or.inr this
      · rw [hγs n, hnat' n] at h
        have hk := htK n
        rw [hnat' n] at hk
        exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hk h)
  intro n
  induction n with
  | zero =>
    refine hstep 0 ?_
    rw [hγb 0, hγb 1, hγ0, hγs 0]
    have hz : WNF (.Xi m (succT (pred q))) := by rw [succT_pred hqF hq]; exact hρ
    have hL1 := lbi_xi_succ hPF hz
    rw [succT_pred hqF hq] at hL1
    exact LBI.mono (htF 0) hρ hL1 (Or.inr (lt_transY (htF 0) ht hρ (hI.1.good 0).2.1 htρ))
  | succ n ih =>
    refine hstep (n + 1) ?_
    rw [hγb, hγb, hγs n, hγs (n + 1)]
    exact ih

/-! ### 葉の帰着 -/

/-- 底の場合（`q` 後者）の Ξ の生成の近似の残り：`FloorXiSuccApp4` から、`R` の共終数が `K_m` で `K_m` を底にした背骨の
    場合を除いたもの -/
def FloorXiSuccApp5 : Prop :=
  ∀ (m : Nat) q (pre : List Tm) R σ, WNF (.Psi .zero (.Xi m q) (sc q)) → q ≠ .one → isSucc q = true →
    splitPosD (.Xi m q) (info q).sums.dropLast = some (pre, R, (info R).seq) → R ≠ .K m →
    dom R = .big σ → ltB σ (.Xi m q) = false → ¬ (σ = .K m ∧ PSpine (.K m) R) →
    (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq (.Xi m (pred q)) .zero →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiSuccApp4_of (h : FloorXiSuccApp5) : FloorXiSuccApp4 := by
  intro m q pre R σ ht h1 hq hsp hRK hdR hl he hIH
  by_cases hk : σ = .K m ∧ PSpine (.K m) R
  · obtain ⟨rfl, hksp⟩ := hk
    obtain ⟨⟨rest, hsumq⟩, -, -⟩ := split_pos hq hsp
    refine ladL_of_nat fun hd n => ?_
    exact lbi_floor_succKsp ht hd h1 hq hsumq hRK hksp he n
  · exact h m q pre R σ ht h1 hq hsp hRK hdR hl hk he hIH

/-- 全体の帰着（後者の底の対角化で `R` が `K_m` を底にした背骨の場合を証明した後の葉） -/
theorem ladderLB_of_leaves44 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest20) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves43 hI hD hS hSA hSD hSI hSM (floorXiSuccApp4_of hFS) hFL hFM

end RTKA.Fund
