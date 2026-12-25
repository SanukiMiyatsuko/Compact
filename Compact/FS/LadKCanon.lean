import Compact.FS.LadSeedM

/-! K の正準な塔（`pre ⊕ R < K_m⁺`）の非正則な対角化：`t = Ψ^0_π(X)`、`X = pre ⊕ R`、`dom R = big K_m`（`π < K_m`）、
`R ≠ K_m`、調整なし、`R` の列は `K_m` を底にした背骨（`PSpine (.K m) R`：素の `Ψ^0` の段と `Ω` の段）。

塔は `γ_0 = 0`、`γ_{k+1} = Ξ_m(pre ⊕ R[γ_k])`（`kTow`）、列は `t[n] = Ψ^0_π(pre ⊕ R[γ_{n+i}])`。

* `K_m` を底にした背骨の段の事実（`psi_levelK`・`psi_level_loK`）と前線（`spine_fr_subK`・`spine_fr_botK`・
  `spine_frK`）、`Ξ`・Mahlo 型の部分項（`spine_xm_subsK`）、目標の不変量（`tgtOK_spineK`）、隙間（`spine_gapK`）、
  不動点（`spine_nofixK`）、梯子（`spine_lbiK`）。`K_1[0] = 0` は主要項でないので、`0` 番目の項では加数の分解を使わない。
* Ξ の塔の隙間の一般形 `xi_gap_gen`：`X` の `K_m` についての前線が `B` の前線で、`X` の節点の引数で `X` 未満のものが
  `B` 未満なら、`X` の部分項で `Ξ_m(X)` 未満のものは `Ξ_m(B)` 未満（閉包の条件は前線から出る）。
* 本体 `lbi_diag_K_nonreg`：塔の梯子 `LBI K_m[γ_k] K_m[γ_{k+1}]`（`k = 0` は `lbi_baseK`、次は内側の梯子と
  `lbi_xi_coll`）と内側の梯子 `LBI R[γ_k] R[γ_{k+1}]`（`spine_lbiK`）、`π` への移し `lbi_seq_coll`。 -/

namespace RTKA.Fund

open Tm W

/-! ### `K_m` を底にした背骨の段 -/

theorem PSpine.domBigK {m : Nat} {R : Tm} (h : PSpine (.K m) R) : dom R = .big (.K m) := by
  cases h with
  | base => rfl
  | psi _ _ hd _ _ => exact hd
  | om _ hd _ _ => exact hd
  | psiA _ _ hd _ _ _ _ _ => exact hd

theorem info_K_big (m : Nat) (ζ : Tm) : (info (.K m)).seq.big ζ = oadd (base (.K m)) ζ := rfl

/-- 底でない背骨の項は主要項で、列の項も主要項 -/
theorem PSpine.prinK {m : Nat} {R ζ : Tm} (h : PSpine (.K m) R) (hRK : R ≠ .K m)
    (hζ : WNF ζ := by assumption) :
    isPrincipal ((info R).seq.big ζ) = true := by
  cases h with
  | base => exact absurd rfl hRK
  | psi _ _ _ hb _ => rw [hb _ hζ]; rfl
  | om _ _ hb _ => rw [hb]; rfl
  | psiA _ _ _ _ _ _ hb _ => rw [hb]; rfl

/-- 背骨の列の項は `0` か `1` でない主要項（底の列の項がそうなら） -/
theorem PSpine.bigK_cases {m : Nat} {R ζ : Tm} (h : PSpine (.K m) R)
    (h0 : (info (.K m)).seq.big ζ = .zero ∨
      (isPrincipal ((info (.K m)).seq.big ζ) = true ∧ (info (.K m)).seq.big ζ ≠ .one))
    (hζ : WNF ζ := by assumption) :
    (info R).seq.big ζ = .zero ∨ (isPrincipal ((info R).seq.big ζ) = true ∧ (info R).seq.big ζ ≠ .one) := by
  cases h with
  | base => exact h0
  | psi _ _ _ hb _ => rw [hb _ hζ]; exact Or.inr ⟨rfl, fun e => by cases e⟩
  | om _ _ hb _ => rw [hb]; exact Or.inr ⟨rfl, fun e => by cases e⟩
  | psiA _ _ _ _ _ _ hb _ => rw [hb]; exact Or.inr ⟨rfl, fun e => by cases e⟩

/-- `K_m` の底は `0` か `1` でない主要項 -/
theorem base_K_cases (m : Nat) :
    base (.K m) = .zero ∨ (isPrincipal (base (.K m)) = true ∧ base (.K m) ≠ .one) := by
  show (if m ≤ 1 then Tm.zero else Tm.K (m - 1)) = .zero ∨
    (isPrincipal (if m ≤ 1 then Tm.zero else Tm.K (m - 1)) = true ∧ (if m ≤ 1 then Tm.zero else Tm.K (m - 1)) ≠ .one)
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, fun h => by cases h⟩

/-- `Ξ` の形の塔の元の `K_m` の列の項は `1` でない主要項 -/
theorem xi_big_cases {m : Nat} {ξ B : Tm} (hb : (info (.K m)).seq.big ξ = ξ) (he : ξ = .Xi m B) :
    (info (.K m)).seq.big ξ = .zero ∨
      (isPrincipal ((info (.K m)).seq.big ξ) = true ∧ (info (.K m)).seq.big ξ ≠ .one) :=
  Or.inr ⟨by rw [hb, he]; rfl, by rw [hb, he]; intro h; cases h⟩

theorem mem_summands_oadd {a b u : Tm} (ha : WNF a) (hb : WNF b) (hu : u ∈ summands (oadd a b)) :
    u ∈ summands a ∨ u ∈ summands b := by
  cases e : summands b with
  | nil =>
    rw [eq_zero_of_summands_nil e, oadd_zero] at hu
    exact Or.inl hu
  | cons h r =>
    rw [summands_oadd e (nfl_principal (nfl_summands ha)) (nfl_principal (nfl_summands hb))] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl ((List.takeWhile_sublist _).subset hu)
    · exact Or.inr (by rw [e] at hu; exact hu)

theorem ge_adj {Q : List Tm} {c x : Tm} (hcF : WNF c) (hxF : WNF x)
    (hcQ : ∀ s, s ∈ Q → ∀ u, u ∈ summands c → Le u s) (hxQ : ∀ s, s ∈ Q → ∀ u, u ∈ summands x → Le u s) :
    ∀ s, s ∈ Q → ∀ u, u ∈ summands (oadd c x) → Le u s := by
  intro s hs u hu
  rcases mem_summands_oadd hcF hxF hu with h | h
  · exact hcQ s hs u h
  · exact hxQ s hs u h

/-- 背骨の `Ψ^0` の段 `R ≠ K_m` について `K_m < R[ζ]`、`R[ζ] < R` -/
theorem psi_level_loK {m : Nat} {τ Y : Tm} (hRF : WNF (.Psi .zero τ Y))
    (hdom : dom (.Psi .zero τ Y) = .big (.K m)) {ζ : Tm} (hζF : WNF ζ) (hζK : Lt ζ (.K m)) :
    Lt (.K m) (.Psi .zero τ Y) ∧ Tm.K m ∈ subs (.Psi .zero τ Y) ∧
      Lt (.K m) ((info (.Psi .zero τ Y)).seq.big ζ) ∧ WNF ((info (.Psi .zero τ Y)).seq.big ζ) ∧
      Lt ((info (.Psi .zero τ Y)).seq.big ζ) (.Psi .zero τ Y) ∧
      BigGap (.Psi .zero τ Y) (.K m) (info (.Psi .zero τ Y)).seq := by
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdom
  have hRG : BigGap (.Psi .zero τ Y) (.K m) (info (.Psi .zero τ Y)).seq := by
    have h := seqI_all _ hRF
    unfold SeqI at h
    rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big (.K m) from hdom] at h
    exact h.2.1 rfl
  have hπR : Lt (.K m) (.Psi .zero τ Y) := by
    rcases hRU.hσle with e | h
    · cases e
    · exact h
  exact ⟨hπR, hRU.hσs, hRG ζ hζF hζK (.K m) hRU.hσs hπR.ne hπR, (hRU.good.1 ζ hζF hζK).1,
    (hRU.good.1 ζ hζF hζK).2, hRG⟩

/-- 背骨の項 `R ≠ K_m` の一般の事実：`K_m < R`、`R[ζ]` は標準形で `R` 未満、`K_m < R[ζ]`、`R` は主要項で隙間がある -/
theorem kspine_facts {m : Nat} {R : Tm} (hR : PSpine (.K m) R) (hRK : R ≠ .K m) (hRF : WNF R) :
    Lt (.K m) R ∧ isPrincipal R = true ∧ BigUB R (.K m) (info R).seq ∧ BigGap R (.K m) (info R).seq ∧
      ∀ ζ, WNF ζ → Lt ζ (.K m) → WNF ((info R).seq.big ζ) ∧ Lt ((info R).seq.big ζ) R ∧
        Lt (.K m) ((info R).seq.big ζ) ∧ isPrincipal ((info R).seq.big ζ) = true := by
  have hp : isPrincipal R = true := by
    cases hR with
    | base => exact absurd rfl hRK
    | psi _ _ _ _ _ => rfl
    | om _ _ _ _ => rfl
    | psiA _ _ _ _ _ _ _ _ => rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hR.domBigK
  have hRG : BigGap R (.K m) (info R).seq := by
    have h := seqI_all _ hRF
    unfold SeqI at h
    rw [show (info R).seq.dom = .big (.K m) from hR.domBigK] at h
    exact h.2.1 hp
  have hKR : Lt (.K m) R := by
    rcases hRU.hσle with e | h
    · exact absurd e.symm hRK
    · exact h
  refine ⟨hKR, hp, hRU, hRG, fun ζ hζF hζK => ⟨(hRU.good.1 ζ hζF hζK).1, (hRU.good.1 ζ hζF hζK).2,
    hRG ζ hζF hζK (.K m) hRU.hσs hKR.ne hKR, hR.prinK hRK⟩⟩

/-- 段の引数の分解：`Y = Q ⊕ R'` の `Q` の加数は `R'[ζ]` の加数以上 -/
theorem ge_of_last {Q : List Tm} {R' x : Tm} (hN : NFL (Q ++ [R'])) (hR'F : WNF R') (hxF : WNF x) (hxR : Lt x R') :
    ∀ s, s ∈ Q → ∀ u, u ∈ summands x → Le u s := by
  intro s hs u hu
  have hQN := nfl_append_left hN
  have hsF := (hQN.1 s hs).1
  have huF := ((nfl_summands hxF).1 u hu).1
  exact Or.inr (lt_of_lt_of_leY huF hR'F hsF (lt_of_le_of_ltY huF hxF hR'F (summand_le hxF hu) hxR)
    (le_of_ne_gtY hR'F hsF (le_of_nfl_append (rest := []) hN s hs)))

/-! ### 前線 -/

/-- `K_m` 以下の `ρ` について、背骨の項の前線は列の項 `R[ζ]` の前線 -/
theorem spine_fr_subK {m : Nat} {ρ ζ : Tm} (hρF : WNF ρ) (hρK : Le ρ (.K m)) (hζF : WNF ζ) (hζK : Lt ζ (.K m)) :
    ∀ R, PSpine (.K m) R → WNF R → ∀ f, f ∈ fr ρ R → f ∈ fr ρ ((info R).seq.big ζ) := by
  intro R hR
  induction hR with
  | base => intro _ f hf; simp [fr] at hf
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
    have hxR := (hR'U.good.1 ζ hζF hζK).2
    have hKF : WNF (.K m) := hR'U.hσF
    obtain ⟨hKR, -, hKy, hyF, -, -⟩ := psi_level_loK hRF hdom hζF hζK
    have hnR : ¬ Lt (.Psi .zero τ Y) ρ := Lt.asymmY hρF hRF (lt_of_le_of_ltY hρF hKF hRF hρK hKR)
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big ζ) ρ := Lt.asymmY hρF hyF (lt_of_le_of_ltY hρF hKF hyF hρK hKy)
    rw [hbig ζ (by assumption)] at hny ⊢
    simp only [fr, hnR, ↓reduceIte, List.mem_append] at hf
    simp only [fr, hny, ↓reduceIte, List.mem_append]
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (Or.inr hf)
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hYF).mp hf
      rw [hsum] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact Or.inr (fr_oadd_of_pre hQN hxF (ge_of_last hN hR'F hxF hxR)
          ((mem_fr_iff hQF).mpr ⟨s, by rw [summands_ofSummands _ (nfl_principal hQN)]; exact hs, hfs⟩))
      · rw [List.mem_singleton.mp hs] at hfs
        exact Or.inr (fr_oadd_of_right hQF hxF (ih hR'F f hfs))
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
    have hxR := (hR'U.good.1 ζ hζF hζK).2
    have hKF : WNF (.K m) := hR'U.hσF
    obtain ⟨hcF, -, hcQ⟩ := adjc_facts hRF.psi.piF hr hrT hca
    have hcxF := wnf_oadd hcF hxF
    obtain ⟨hKR, -, hKy, hyF, -, -⟩ := psi_level_loK hRF hdom hζF hζK
    have hnR : ¬ Lt (.Psi .zero τ Y) ρ := Lt.asymmY hρF hRF (lt_of_le_of_ltY hρF hKF hRF hρK hKR)
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big ζ) ρ := Lt.asymmY hρF hyF (lt_of_le_of_ltY hρF hKF hyF hρK hKy)
    rw [hbig ζ] at hny ⊢
    simp only [fr, hnR, ↓reduceIte, List.mem_append] at hf
    simp only [fr, hny, ↓reduceIte, List.mem_append]
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (Or.inr hf)
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hYF).mp hf
      rw [hsum] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact Or.inr (fr_oadd_of_pre hQN hcxF (ge_adj hcF hxF hcQ (ge_of_last hN hR'F hxF hxR))
          ((mem_fr_iff hQF).mpr ⟨s, by rw [summands_ofSummands _ (nfl_principal hQN)]; exact hs, hfs⟩))
      · rw [List.mem_singleton.mp hs] at hfs
        exact Or.inr (fr_oadd_of_right hQF hcxF (fr_oadd_of_right hcF hxF (ih hR'F f hfs)))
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
    have hxR := (hcU.good.1 ζ hζF hζK).2
    rw [hbig ζ]
    have hf' : f ∈ fr ρ c := by simpa [fr] using hf
    show f ∈ fr ρ (sc (oadd (ofSummands Qc) ((info c').seq.big ζ)))
    rw [show sc (oadd (ofSummands Qc) ((info c').seq.big ζ)) = succT (oadd (ofSummands Qc) ((info c').seq.big ζ))
      from rfl, fr_succT]
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hcF).mp hf'
    rw [hsum] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact fr_oadd_of_pre hQN hxF (ge_of_last hN hc'F hxF hxR)
        ((mem_fr_iff hQF).mpr ⟨s, by rw [summands_ofSummands _ (nfl_principal hQN)]; exact hs, hfs⟩)
    · rw [List.mem_singleton.mp hs] at hfs
      exact fr_oadd_of_right hQF hxF (ih hc'F f hfs)

theorem fr_base_K (ρ : Tm) (m : Nat) : fr ρ (base (.K m)) = [] := by
  show fr ρ (if m ≤ 1 then Tm.zero else Tm.K (m - 1)) = []
  split <;> rfl

theorem not_xm_subs_base_K {m : Nat} {u : Tm} (h : u ∈ subs (base (.K m))) : ¬ IsXM u := by
  have h' : u ∈ subs (if m ≤ 1 then Tm.zero else Tm.K (m - 1)) := h
  split at h'
  · rw [subs_zero_eq h']
    exact not_xm_zero
  · simp only [subs, List.mem_singleton] at h'
    subst h'
    rintro (⟨n, q, e⟩ | ⟨s, ρ, a, e, -⟩) <;> cases e

/-- `K_m` 以下の `ρ` について、列の項 `R[η]` の前線は `R` の前線か `η` の前線 -/
theorem spine_fr_botK {m : Nat} {ρ η : Tm} (hρF : WNF ρ) (hρK : Le ρ (.K m)) (hηF : WNF η) (hηK : Lt η (.K m)) :
    ∀ R, PSpine (.K m) R → WNF R → ∀ f, f ∈ fr ρ ((info R).seq.big η) → f ∈ fr ρ R ∨ f ∈ fr ρ η := by
  intro R hR
  induction hR with
  | base =>
    intro _ f hf
    rw [info_K_big] at hf
    rcases mem_fr_oadd (wnf_base_K m) hηF hf with h | h
    · rw [fr_base_K] at h
      cases h
    · exact Or.inr h
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF f hf
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hx'F := (hR'U.good.1 η hηF hηK).1
    have hKF : WNF (.K m) := hR'U.hσF
    obtain ⟨hKR, -, hKy, hyF, -, -⟩ := psi_level_loK hRF hdom hηF hηK
    have hnR : ¬ Lt (.Psi .zero τ Y) ρ := Lt.asymmY hρF hRF (lt_of_le_of_ltY hρF hKF hRF hρK hKR)
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big η) ρ := Lt.asymmY hρF hyF (lt_of_le_of_ltY hρF hKF hyF hρK hKy)
    rw [hbig η (by assumption)] at hny hf
    have hfR : ∀ g, g ∈ fr ρ Y → g ∈ fr ρ (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inr hg
    simp only [fr, hny, ↓reduceIte, List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (by simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    · rcases mem_fr_oadd hQF hx'F hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
      · rcases ih hR'F f hf with h | h
        · exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨R', hR'm, h⟩))
        · exact Or.inr h
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF f hf
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hx'F := (hR'U.good.1 η hηF hηK).1
    have hKF : WNF (.K m) := hR'U.hσF
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    obtain ⟨hKR, -, hKy, hyF, -, -⟩ := psi_level_loK hRF hdom hηF hηK
    have hnR : ¬ Lt (.Psi .zero τ Y) ρ := Lt.asymmY hρF hRF (lt_of_le_of_ltY hρF hKF hRF hρK hKR)
    have hny : ¬ Lt ((info (.Psi .zero τ Y)).seq.big η) ρ := Lt.asymmY hρF hyF (lt_of_le_of_ltY hρF hKF hyF hρK hKy)
    have hτρ : ¬ Lt τ ρ := Lt.asymmY hρF hτF (lt_of_le_of_ltY hρF hKF hτF hρK hπτ)
    rw [hbig η] at hny hf
    have hfR : ∀ g, g ∈ fr ρ Y → g ∈ fr ρ (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inr hg
    have hfRτ : ∀ g, g ∈ fr ρ τ → g ∈ fr ρ (.Psi .zero τ Y) := fun g hg => by
      simp only [fr, hnR, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hg)
    simp only [fr, hny, ↓reduceIte, List.mem_append] at hf
    rcases hf with (hf | hf) | hf
    · simp at hf
    · exact Or.inl (hfRτ f hf)
    · rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
      · rcases mem_fr_oadd hcF hx'F hf with hf | hf
        · exact Or.inl (hfRτ f (fr_argR_sub hr hτρ f (fr_adjc hrF hrT hca f hf)))
        · rcases ih hR'F f hf with h | h
          · exact Or.inl (hfR f ((mem_fr_iff hYF).mpr ⟨R', hR'm, h⟩))
          · exact Or.inr h
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF f hf
    have hcF := hRF.om.1
    have hN : NFL (Qc ++ [c']) := hsum ▸ nfl_summands hcF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hc'm : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c' := hcF.of_mem_subs (mem_subs_of_mem_summands hc'm)
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F hc.domBigK
    have hx'F := (hcU.good.1 η hηF hηK).1
    rw [hbig η] at hf
    have hf1 : f ∈ fr ρ (oadd (ofSummands Qc) ((info c').seq.big η)) := by
      have h : f ∈ fr ρ (succT (oadd (ofSummands Qc) ((info c').seq.big η))) := by simpa [fr, sc] using hf
      rwa [fr_succT] at h
    have hfc : ∀ g, g ∈ fr ρ c → g ∈ fr ρ (.Om c) := fun g hg => by simpa [fr] using hg
    rcases mem_fr_oadd hQF hx'F hf1 with hf | hf
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
      rw [summands_ofSummands Qc (nfl_principal hQN)] at hs
      exact Or.inl (hfc f ((mem_fr_iff hcF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
    · rcases ih hc'F f hf with h | h
      · exact Or.inl (hfc f ((mem_fr_iff hcF).mpr ⟨c', hc'm, h⟩))
      · exact Or.inr h

/-- 背骨の列の項の前線：上の段の目標 `τ'`（`K_m < τ'`、`K_m` についての前線は `η` 未満）について、`R` の `τ'` についての
    前線が `y` 未満で `η < y` なら、`R[η]` の `τ'` についての前線も `y` 未満（`η = Ξ_m(B)` は閉じた点） -/
theorem spine_frK {m : Nat} {η : Tm} (hm : 1 ≤ m) (hηF : WNF η) (hηK : Lt η (.K m))
    (hηb : (info (.K m)).seq.big η = η) (hηcl : Cl (.K m) η)
    (hηsh : (∃ n B, η = .Xi n B) ∨ ∃ s ρ a, η = .Psi s ρ a) :
    ∀ R, PSpine (.K m) R → WNF R → ∀ τ' y, WNF τ' → IsTgt τ' → Lt (.K m) τ' → WNF y → Lt η y →
      (∀ f, f ∈ fr (.K m) τ' → Lt f η) → (∀ f, f ∈ fr τ' R → Lt f y) →
      ∀ f, f ∈ fr τ' ((info R).seq.big η) → Lt f y := by
  intro R hR
  induction hR with
  | base =>
    intro _ τ' y hτ'F _ hπτ' _ hηy _ _ f hf
    rw [hηb] at hf
    have hητ' : Lt η τ' := lt_transY hηF (WNF.K' hm) hτ'F hηK hπτ'
    rcases hηsh with ⟨n, B, e⟩ | ⟨s, ρ, a, e⟩ <;>
    · rw [e] at hf hητ'
      simp only [fr, hητ', ↓reduceIte, List.mem_singleton] at hf
      rw [hf, ← e]
      exact hηy
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hx'F := (hR'U.good.1 η hηF hηK).1
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_loK hRF hdom hηF hηK
    rw [hbig η (by assumption)] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big η))) τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero τ Y) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big (.K m) from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηK hηcl hfrτ'
          rw [hbig η (by assumption)] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero τ Y ∈ fr τ' (.Psi .zero τ Y) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hfrY : ∀ f, f ∈ fr τ' Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrR f (by
          simp only [fr, hnR, ↓reduceIte, List.mem_append]
          exact Or.inl (Or.inr hf))
      · rcases mem_fr_oadd hQF hx'F hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · exact ih hR'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
            (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hx'F := (hR'U.good.1 η hηF hηK).1
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_loK hRF hdom hηF hηK
    rw [hbig η] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) (oadd ca ((info R').seq.big η)))) τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero τ Y) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big (.K m) from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηK hηcl hfrτ'
          rw [hbig η] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero τ Y ∈ fr τ' (.Psi .zero τ Y) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hfrY : ∀ f, f ∈ fr τ' Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      have hfrτ : ∀ f, f ∈ fr τ' τ → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inr hf'))
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrτ f hf
      · rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · rcases mem_fr_oadd hcF hx'F hf with hf | hf
          · have hτnτ' : ¬ Lt τ τ' := fun h => hlt (lt_transY hRηF hτF hτ'F (lt_psi_targetY hRηF) h)
            exact hfrτ f (fr_argR_sub hr hτnτ' f (fr_adjc hrF hrT hca f hf))
          · exact ih hR'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
              (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    have hcF := hRF.om.1
    have hN : NFL (Qc ++ [c']) := hsum ▸ nfl_summands hcF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hc'm : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c' := hcF.of_mem_subs (mem_subs_of_mem_summands hc'm)
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F hc.domBigK
    have hx'F := (hcU.good.1 η hηF hηK).1
    rw [hbig η] at hf
    have hf1 : f ∈ fr τ' (oadd (ofSummands Qc) ((info c').seq.big η)) := by
      have h : f ∈ fr τ' (succT (oadd (ofSummands Qc) ((info c').seq.big η))) := by simpa [fr, sc] using hf
      rwa [fr_succT] at h
    have hfrc : ∀ f, f ∈ fr τ' c → Lt f y := fun f hf' => hfrR f (by simpa [fr] using hf')
    rcases mem_fr_oadd hQF hx'F hf1 with hf | hf
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
      rw [summands_ofSummands Qc (nfl_principal hQN)] at hs
      exact hfrc f ((mem_fr_iff hcF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    · exact ih hc'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
        (fun f hf' => hfrc f ((mem_fr_iff hcF).mpr ⟨_, hc'm, hf'⟩)) f hf

/-! ### 部分項と目標 -/

/-- 背骨の列の項の `Ξ`・Mahlo 型の部分項は、背骨の項か添字の部分項 -/
theorem spine_xm_subsK {m : Nat} : ∀ R, PSpine (.K m) R → ∀ ζ u, WNF ζ → u ∈ subs ((info R).seq.big ζ) →
    IsXM u → u ∈ subs R ∨ u ∈ subs ζ := by
  intro R hR
  induction hR with
  | base =>
    intro ζ u hζW hu hX
    rw [info_K_big] at hu
    rcases xm_subs_oadd hu hX with h | h
    · exact absurd hX (not_xm_subs_base_K h)
    · exact Or.inr h
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro ζ u hζW hu hX
    rw [hbig ζ (by assumption)] at hu
    rcases mem_subs_psi_iff.mp hu with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact Or.inl (subs_psi_p h)
    · rcases xm_subs_oadd h hX with h | h
      · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands Q h hX
        have hxY : x ∈ summands Y := by rw [hsum]; exact List.mem_append_left _ hx
        exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hxY) hux))
      · rcases ih ζ u hζW h hX with h | h
        · have hR'Y : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
          exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hR'Y) h))
        · exact Or.inr h
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro ζ u hζW hu hX
    rw [hbig ζ] at hu
    rcases mem_subs_psi_iff.mp hu with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact Or.inl (subs_psi_p h)
    · rcases xm_subs_oadd h hX with h | h
      · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands Q h hX
        have hxY : x ∈ summands Y := by rw [hsum]; exact List.mem_append_left _ hx
        exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hxY) hux))
      · rcases xm_subs_oadd h hX with h | h
        · exact Or.inl (subs_psi_p (subs_trans (argR_mem_subs hr) (xm_subs_adjc hrT hca u h hX)))
        · rcases ih ζ u hζW h hX with h | h
          · have hR'Y : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
            exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hR'Y) h))
          · exact Or.inr h
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro ζ u hζW hu hX
    rw [hbig ζ] at hu
    rcases mem_subs_om_iff.mp hu with e | h
    · subst e
      exact absurd hX not_xm_om
    · rcases xm_subs_oadd (xm_subs_succT h hX) hX with h | h
      · obtain ⟨q, hq, huq⟩ := xm_subs_ofSummands Qc h hX
        have hqc : q ∈ summands c := by rw [hsum]; exact List.mem_append_left _ hq
        exact Or.inl (subs_om (subs_trans (mem_subs_of_mem_summands hqc) huq))
      · rcases ih ζ u hζW h hX with h | h
        · have hc'c : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
          exact Or.inl (subs_om (subs_trans (mem_subs_of_mem_summands hc'c) h))
        · exact Or.inr h

/-- 背骨の列の項の目標：背骨の項と添字の目標が `S` を満たせば、列の項の目標も `S` を満たす -/
theorem tgtOK_spineK {S : Tm → Prop} {m : Nat} (hKS : S (.K m)) :
    ∀ R, PSpine (.K m) R → TgtOK S R → ∀ ζ, WNF ζ → TgtOK S ζ → TgtOK S ((info R).seq.big ζ) := by
  intro R hR
  induction hR with
  | base =>
    intro _ ζ hζW hζ
    rw [info_K_big]
    exact tgtOK_oadd (tgtOK_base hKS (tgtOK_K S m)) hζ
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hT ζ hζW hζ
    rw [hbig ζ hζW]
    refine tgtOK_psi (hT .zero τ Y (self_mem_subs _)) (tgtOK_zero S) (hT.sub (subs_psi_p (self_mem_subs τ)))
      (tgtOK_oadd (tgtOK_ofSummands fun s hs => hT.sub (subs_psi_a (mem_subs_of_mem_summands
        (by rw [hsum]; exact List.mem_append_left _ hs)))) (ih ?_ ζ hζW hζ))
    exact hT.sub (subs_psi_a (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self)))
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hT ζ hζW hζ
    rw [hbig ζ]
    have hcT : TgtOK S ca := by
      have hsr : ∀ s, s ∈ T → TgtOK S s := fun s hs => hT.sub (subs_psi_p (subs_trans (argR_mem_subs hr)
        (mem_subs_of_mem_summands (by rw [hrT]; exact List.mem_append_right _ hs))))
      rcases hca with ⟨k, rfl⟩ | rfl
      · exact tgtOK_ofSummands fun s hs => hsr s (List.mem_of_mem_take hs)
      · exact tgtOK_succT (tgtOK_ofSummands hsr)
    refine tgtOK_psi (hT .zero τ Y (self_mem_subs _)) (tgtOK_zero S) (hT.sub (subs_psi_p (self_mem_subs τ)))
      (tgtOK_oadd (tgtOK_ofSummands fun s hs => hT.sub (subs_psi_a (mem_subs_of_mem_summands
        (by rw [hsum]; exact List.mem_append_left _ hs)))) (tgtOK_oadd hcT (ih ?_ ζ hζW hζ)))
    exact hT.sub (subs_psi_a (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self)))
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hT ζ hζW hζ
    rw [hbig ζ]
    refine tgtOK_om (tgtOK_succT (tgtOK_oadd (tgtOK_ofSummands fun s hs => hT.sub (subs_om
      (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_left _ hs)))) (ih ?_ ζ hζW hζ)))
    exact hT.sub (subs_om (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self)))

/-- 背骨の段の基本的な事実（`Y` は段の引数か `Ω` の添字、`R'` はその最後の加数） -/
theorem level_factsK {m : Nat} {Y R' : Tm} {Q : List Tm} (hYF : WNF Y)
    (hsum : summands Y = Q ++ [R']) (hR' : PSpine (.K m) R') :
    NFL (Q ++ [R']) ∧ WNF R' ∧ R' ∈ summands Y ∧
      ∀ ζ, WNF ζ → Lt ζ (.K m) → isPrincipal ((info R').seq.big ζ) = true →
        WNF ((info R').seq.big ζ) ∧ Lt ((info R').seq.big ζ) R' ∧
        summands (oadd (ofSummands Q) ((info R').seq.big ζ)) = Q ++ [(info R').seq.big ζ] ∧
        ∀ s, s ∈ Q → Le ((info R').seq.big ζ) s := by
  have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
  have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBigK)
  have hQN := nfl_append_left hN
  refine ⟨hN, hR'F, hR'm, fun ζ hζF hζπ hxp => ?_⟩
  have hxF := (hR'U.good.1 ζ hζF hζπ).1
  have hxR := (hR'U.good.1 ζ hζF hζπ).2
  refine ⟨hxF, hxR, ?_, fun s hs => ?_⟩
  · rw [summands_oadd_pre hQN hxF (head_le_pre (rest := []) hN hxF hxR), summands_principal hxp]
  · have hsF := (hQN.1 s hs).1
    exact le_of_ne_gtY hxF hsF (leB_iff.mp (head_le_pre (rest := []) hN hxF hxR s _ [] hs
      (summands_principal hxp)))

/-- 背骨の `Ψ^0` の段の基本的な事実 -/
theorem psi_levelK {m : Nat} {τ Y R' : Tm} {Q : List Tm} (hRF : WNF (.Psi .zero τ Y))
    (hsum : summands Y = Q ++ [R']) (hR' : PSpine (.K m) R') :
    NFL (Q ++ [R']) ∧ WNF R' ∧ R' ∈ subs (.Psi .zero τ Y) ∧ R' ∈ summands Y ∧
      ∀ ζ, WNF ζ → Lt ζ (.K m) → isPrincipal ((info R').seq.big ζ) = true →
        WNF ((info R').seq.big ζ) ∧ Lt ((info R').seq.big ζ) R' ∧
        summands (oadd (ofSummands Q) ((info R').seq.big ζ)) = Q ++ [(info R').seq.big ζ] ∧
        ∀ s, s ∈ Q → Le ((info R').seq.big ζ) s := by
  have hYF := hRF.psi.aF
  have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
  have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBigK)
  have hQN := nfl_append_left hN
  refine ⟨hN, hR'F, subs_psi_a (mem_subs_of_mem_summands hR'm), hR'm, fun ζ hζF hζπ hxp => ?_⟩
  have hxF := (hR'U.good.1 ζ hζF hζπ).1
  have hxR := (hR'U.good.1 ζ hζF hζπ).2
  refine ⟨hxF, hxR, ?_, fun s hs => ?_⟩
  · rw [summands_oadd_pre hQN hxF (head_le_pre (rest := []) hN hxF hxR), summands_principal hxp]
  · have hsF := (hQN.1 s hs).1
    exact le_of_ne_gtY hxF hsF (leB_iff.mp (head_le_pre (rest := []) hN hxF hxR s _ [] hs
      (summands_principal hxp)))

theorem spine_gapK {m : Nat} {ξ η : Tm} (S : Tm → Prop) (hSF : ∀ v, S v → WNF v)
    (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hm : 1 ≤ m) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η) (hηπ : Lt η (.K m))
    (hξb : (info (.K m)).seq.big ξ = ξ) (hηb : (info (.K m)).seq.big η = η)
    (hξp : isPrincipal ξ = true) (hηp : isPrincipal η = true)
    (hξ1 : ξ ≠ .one)
    (hG0 : ∀ v, S v → Le ξ v → Le v η → False) :
    ∀ R, PSpine (.K m) R → S R → WNF R →
      (∀ v, S v → Le ((info R).seq.big ξ) v → Le v ((info R).seq.big η) → False) ∧
      (∀ g d, S g → S d → WNF g → WNF d → Lt η d → inC ((info R).seq.big ξ) g d = true →
        inC ((info R).seq.big η) g d = true) := by
  have hπF : WNF (.K m) := WNF.K' hm
  have hξπ : Lt ξ (.K m) := lt_transY hξF hηF hπF hξη hηπ
  have hξp' : isPrincipal ((info (.K m)).seq.big ξ) = true := by rw [hξb]; exact hξp
  have hηp' : isPrincipal ((info (.K m)).seq.big η) = true := by rw [hηb]; exact hηp
  have hξ1' : (info (.K m)).seq.big ξ ≠ .one := by rw [hξb]; exact hξ1
  intro R hR
  induction hR with
  | base =>
    intro _ _
    rw [hξb, hηb]
    exact ⟨hG0, fun g d _ _ _ hd hηd _ => WFY.inC_of_ltY g hηF hd hηd⟩
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hS hRF
    obtain ⟨hN, hR'F, hR's, -, hlev⟩ := psi_levelK hRF hsum hR'
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hR's) hR'F
    have hxp := hR'.prin hξp'
    have hx'p := hR'.prin hηp'
    obtain ⟨hxF, -, hsA, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBigK)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    obtain ⟨-, -, hπy, hyF, -, -⟩ := psi_level_loK hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF hdom hηF hηπ
    rw [hbig ξ (by assumption)] at hπy hyF
    rw [hbig η (by assumption)] at hy'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) ((info R').seq.big ξ)) u →
        Le u (oadd (ofSummands Q) ((info R').seq.big η)) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hxF hxp hx'F hx'p
        (Or.inr hxx') (hSF u hu) hsA hsA' h1 h2
      exact hG' h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, S g → S d → WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) ((info R').seq.big ξ)) g d = true →
        inC (oadd (ofSummands Q) ((info R').seq.big η)) g d = true := by
      intro g d hg hd hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rw [List.mem_singleton.mp hz]
        exact hCT' g d hg hd hgF hdF hηd (hA _ (List.mem_append_right _ List.mem_cons_self))
    have hG := gap_psi0 S hSF hSsub hyF hy'F hAA' hAG fun s κ a hv h1 _ hA => by
      have hvF := hSF _ hv
      exact hCTA a _ (hSsub _ a hv (subs_psi_a (self_mem_subs a))) hv hvF.psi.aF hvF
        (lt_transY hηF hπF hvF hηπ (lt_transY hπF hyF hvF hπy h1)) hA
    rw [hbig ξ (by assumption), hbig η (by assumption)]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_psi_iff.mp hC with h | ⟨hτC, -, hAC, hAg⟩
    · by_cases h' : Lt (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big η))) d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · have hA'g : Lt (oadd (ofSummands Q) ((info R').seq.big η)) g :=
        Classical.byContradiction fun hn => hAG g hg (Or.inr hAg) (le_of_not_ltY hA'F hgF hn)
      exact inC_psi_iff.mpr (Or.inr ⟨hτC, inC_zero _ _, hCTA g d hg hd hgF hdF hηd hAC, hA'g⟩)
  | @psiA τ Y R' c r Q T hsum hπτ hdom hr hrT hc hbig hR' ih =>
    intro hS hRF
    obtain ⟨hN, hR'F, hR's, -, hlev⟩ := psi_levelK hRF hsum hR'
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hR's) hR'F
    have hxp := hR'.prin hξp'
    have hx'p := hR'.prin hηp'
    obtain ⟨hxF, -, -, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, -, hgex'⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBigK)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    obtain ⟨hcF, hcs, hcQ⟩ := adjc_facts hRF.psi.piF hr hrT hc
    obtain ⟨cc, hsx, hsx', hcc⟩ := adj_level_fixed S hSsub hS hr hcF hcs hxF hxp hx'F hx'p hxx'
      (one_lt_of_prin hxF hxp (hR'.big_ne_one hξ1')) hG'
    obtain ⟨hQ', hsA, hsA'⟩ := adj_level_summands hQN hcF hcQ hxF hx'F hxx' hgex' hsx hsx' hcc
    have hcxF := wnf_oadd hcF hxF
    have hcx'F := wnf_oadd hcF hx'F
    have hAF := wnf_oadd hQF hcxF
    have hA'F := wnf_oadd hQF hcx'F
    obtain ⟨-, -, hπy, hyF, -, -⟩ := psi_level_loK hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF hdom hηF hηπ
    rw [hbig ξ] at hπy hyF
    rw [hbig η] at hy'F
    have hAA' := oadd_lt_oadd hQF hcxF hcx'F (oadd_lt_oadd hcF hxF hx'F hxx')
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) (oadd c ((info R').seq.big ξ))) u →
        Le u (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand hQ' hxF hxp hx'F hx'p
        (Or.inr hxx') (hSF u hu) hsA hsA' h1 h2
      exact hG' h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, S g → S d → WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) (oadd c ((info R').seq.big ξ))) g d = true →
        inC (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) g d = true := by
      intro g d hg hd hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rw [List.mem_singleton.mp hz]
        exact hCT' g d hg hd hgF hdF hηd (hA _ (List.mem_append_right _ List.mem_cons_self))
    have hG := gap_psi0 S hSF hSsub hyF hy'F hAA' hAG fun s κ a hv h1 _ hA => by
      have hvF := hSF _ hv
      exact hCTA a _ (hSsub _ a hv (subs_psi_a (self_mem_subs a))) hv hvF.psi.aF hvF
        (lt_transY hηF hπF hvF hηπ (lt_transY hπF hyF hvF hπy h1)) hA
    rw [hbig ξ, hbig η]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_psi_iff.mp hC with h | ⟨hτC, -, hAC, hAg⟩
    · by_cases h' : Lt (.Psi .zero τ (oadd (ofSummands Q) (oadd c ((info R').seq.big η)))) d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · have hA'g : Lt (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) g :=
        Classical.byContradiction fun hn => hAG g hg (Or.inr hAg) (le_of_not_ltY hA'F hgF hn)
      exact inC_psi_iff.mpr (Or.inr ⟨hτC, inC_zero _ _, hCTA g d hg hd hgF hdF hηd hAC, hA'g⟩)
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hS hRF
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, hc'm, hlev⟩ := level_factsK hcF hsum hc
    have hc's : c' ∈ subs (.Om c) := subs_om (mem_subs_of_mem_summands hc'm)
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hc's) hc'F
    have hxp := hc.prin hξp'
    have hx'p := hc.prin hηp'
    obtain ⟨hxF, -, hsA, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F (hc.domBigK)
    have hxx' := hcU.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hsS := summands_sc_of hsA
    have hsS' := summands_sc_of hsA'
    have hsc : ∀ e, S e → Le (sc (oadd (ofSummands Qc) ((info c').seq.big ξ))) e →
        Le e (sc (oadd (ofSummands Qc) ((info c').seq.big η))) → False := by
      intro e he h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs)
        hxF hxp hx'F hx'p (Or.inr hxx') (hSF e he) hsS hsS' h1 h2
      exact hG' h (hSsub e h he (mem_subs_of_mem_summands hm)) hh1 hh2
    rw [hbig ξ, hbig η]
    refine ⟨gap_om_core S hSF hSsub (WNF.om_succT hAF) (WNF.om_succT hA'F)
      (Or.inr (succT_lt_succT hAF hA'F hAA')) hsc, fun g d hg hd hgF hdF hηd hC => ?_⟩
    have hsAF : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big ξ))) := succT_WNF hAF
    have hsA'F : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := succT_WNF hA'F
    rw [inC_om, inC_iff_summands hsAF, hsS] at hC
    rw [inC_om, inC_iff_summands hsA'F, hsS']
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hC z (List.mem_append_left _ hz)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hCT' g d hg hd hgF hdF hηd (hC _ (by simp))
      · exact inC_one _ _


/-- `Ω` の段の添字の列の区間に不動点はない（`K_m` を底にした背骨。`Ω_{K_m}` は標準形でない） -/
theorem spine_nofixK {m : Nat} {ξ η : Tm} (hm : 1 ≤ m) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η)
    (hηK : Lt η (.K m)) (hηp : isPrincipal ((info (.K m)).seq.big η) = true) :
    ∀ c, PSpine (.K m) c → WNF (.Om c) → ∀ z, WNF z → Lt ((info c).seq.big ξ) z → Le z ((info c).seq.big η) →
      omHat z = .Om z := by
  have hKF : WNF (.K m) := WNF.K' hm
  have hξK : Lt ξ (.K m) := lt_transY hξF hηF hKF hξη hηK
  intro c hc
  induction hc with
  | base => intro hO; exact absurd hO (not_wnf_om_K m)
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hO z hz h1 h2
    have hcF := hO.om.1
    by_cases hτ : ∃ e, τ = .Om e
    · obtain ⟨e, rfl⟩ := hτ
      obtain ⟨hcU, -⟩ := seqI_dom_big hcF hdom
      have hyF := (hcU.good.1 ξ hξF hξK).1
      have hy'F := (hcU.good.1 η hηF hηK).1
      simp only [hbig ξ hξF, hbig η hηF] at hyF hy'F h1 h2
      exact nofix_psiOm hyF hy'F hz h1 h2
    · exact absurd (IsOF.psi hcF fun e h => hτ ⟨e, h⟩) (not_OF_of_om hO)
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hO z hz h1 h2
    have hcF := hO.om.1
    by_cases hτ : ∃ e, τ = .Om e
    · obtain ⟨e, rfl⟩ := hτ
      obtain ⟨hcU, -⟩ := seqI_dom_big hcF hdom
      have hyF := (hcU.good.1 ξ hξF hξK).1
      have hy'F := (hcU.good.1 η hηF hηK).1
      rw [hbig] at hyF hy'F h1 h2
      exact nofix_psiOm hyF hy'F hz h1 h2
    · exact absurd (IsOF.psi hcF fun e h => hτ ⟨e, h⟩) (not_OF_of_om hO)
  | @om c₂ c₂' Qc hsum hdom hbig hc ih =>
    intro hO z hz h1 h2
    have hcF := hO.om.1
    have hc2F := hcF.om.1
    have hN : NFL (Qc ++ [c₂']) := hsum ▸ nfl_summands hc2F
    have hQN := nfl_append_left hN
    have hc'm : c₂' ∈ summands c₂ := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c₂' := hc2F.of_mem_subs (mem_subs_of_mem_summands hc'm)
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F hc.domBigK
    have hxF := (hcU.good.1 ξ hξF hξK).1
    have hx'F := (hcU.good.1 η hηF hηK).1
    have hx'c := (hcU.good.1 η hηF hηK).2
    have hx'p := hc.prin hηp
    have hge : ∀ s, s ∈ Qc → Le ((info c₂').seq.big η) s := fun s hs =>
      le_transY hx'F hc'F (hQN.1 s hs).1 (Or.inr hx'c)
        (le_of_ne_gtY hc'F (hQN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs))
    rw [hbig] at h1 h2
    refine nofix_om_gen hQN hxF hx'F rfl rfl hx'p hge (fun hQ0 => ih ?_) hz h1 h2
    subst hQ0
    have e : c₂ = c₂' := by
      have e := ofSummands_summands c₂ hc2F
      rw [hsum] at e
      exact e.symm
    rw [← e]
    exact hcF

/-- `K_m` を底にした背骨に沿った梯子：底の `LBI K_m[ξ] K_m[η]` と、各 `Ψ^0` の段の正則項の性質から `LBI R[ξ] R[η]`。
    `ξ` の列の項は主要項でなくてよい（`K_1[0] = 0`） -/
theorem spine_lbiKp {m : Nat} {ξ η : Tm} (S : Tm → Prop) (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hm : 1 ≤ m) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η) (hηK : Lt η (.K m))
    (hηb : (info (.K m)).seq.big η = η) (hηcl : Cl (.K m) η)
    (hηsh : (∃ n B, η = .Xi n B) ∨ ∃ s ρ a, η = .Psi s ρ a)
    (hL0 : LBI ((info (.K m)).seq.big ξ) ((info (.K m)).seq.big η))
    (hξx : (info (.K m)).seq.big ξ = .zero ∨
      (isPrincipal ((info (.K m)).seq.big ξ) = true ∧ (info (.K m)).seq.big ξ ≠ .one))
    (hReg : ∀ τ Y, PSpine (.K m) (.Psi .zero τ Y) → S (.Psi .zero τ Y) → WNF (.Psi .zero τ Y) →
      RegLB ((info (.Psi .zero τ Y)).seq.big ξ) ((info (.Psi .zero τ Y)).seq.big η)) :
    ∀ R, PSpine (.K m) R → S R → WNF R → (∀ f, f ∈ fr (.K m) R → Lt f η) →
      LBI ((info R).seq.big ξ) ((info R).seq.big η) := by
  have hKF : WNF (.K m) := WNF.K' hm
  have hξK : Lt ξ (.K m) := lt_transY hξF hηF hKF hξη hηK
  have hηp : isPrincipal ((info (.K m)).seq.big η) = true := by
    rw [hηb]
    rcases hηsh with ⟨n, B, e⟩ | ⟨s, ρ, a, e⟩ <;>
    · rw [e]
      rfl
  have hη1 : (info (.K m)).seq.big η ≠ .one := by
    rw [hηb]
    rcases hηsh with ⟨n, B, e⟩ | ⟨s, ρ, a, e⟩ <;>
    · rw [e]
      intro h
      cases h
  intro R hR
  induction hR with
  | base => intro _ _ _; exact hL0
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hS hRF hfrR
    have hRsp : PSpine (.K m) (.Psi .zero τ Y) := PSpine.psi hsum hπτ hdom hbig hR'
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    have hR's : R' ∈ subs (.Psi .zero τ Y) := subs_psi_a (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hxF := (hR'U.good.1 ξ hξF hξK).1
    have hx'F := (hR'U.good.1 η hηF hηK).1
    have hx'R := (hR'U.good.1 η hηF hηK).2
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηK
    obtain ⟨hKR, -, hKy, hyF, -, hRG⟩ := psi_level_loK hRF hdom hξF hξK
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF hdom hηF hηK
    have hReg' := hReg τ Y hRsp hS hRF
    -- `K_m` についての前線
    have hnRK : ¬ Lt (.Psi .zero τ Y) (.K m) := Lt.asymmY hKF hRF hKR
    have hfrY : ∀ f, f ∈ fr (.K m) Y → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRK, ↓reduceIte, List.mem_append]; exact Or.inr hf)
    have hfrτ : ∀ f, f ∈ fr (.K m) τ → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRK, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    have hL := ih (hSsub _ _ hS hR's) hR'F (fun f hf => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf⟩))
    have hL' := lbi_oadd_pre hQN hxF hx'F (Or.inr hxx') (ge_of_last hN hR'F hx'F hx'R) hL
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    -- 前線の条件
    have hfrQY : ∀ f, f ∈ fr τ Y → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2 hRF f hf
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_a (fr_spec hf).1
      exact hRG ξ hξF hξK f hfs hfR.ne hfR
    rw [hbig ξ (by assumption)] at hKy hyF hReg' hfrQY ⊢
    rw [hbig η (by assumption)] at hy'F hReg' ⊢
    have hηy : Lt η (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big ξ))) :=
      lt_transY hηF hKF hyF hηK hKy
    refine lbi_coll hyF hy'F hAA' (fun f hf => Or.inr ?_) hReg' hL'
    rcases mem_fr_oadd hQF hx'F hf with hf | hf
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
      rw [summands_ofSummands Q (nfl_principal hQN)] at hs
      exact hfrQY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    · exact spine_frK hm hηF hηK hηb hηcl hηsh R' hR' hR'F τ _ hRF.psi.piF hRF.psi.tgt hπτ hyF hηy
        hfrτ (fun f hf' => hfrQY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hS hRF hfrR
    have hRsp : PSpine (.K m) (.Psi .zero τ Y) := PSpine.psiA hsum hπτ hdom hr hrT hca hbig hR'
    have hYF := hRF.psi.aF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    have hR's : R' ∈ subs (.Psi .zero τ Y) := subs_psi_a (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hxF := (hR'U.good.1 ξ hξF hξK).1
    have hx'F := (hR'U.good.1 η hηF hηK).1
    have hx'R := (hR'U.good.1 η hηF hηK).2
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηK
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    obtain ⟨hKR, -, hKy, hyF, -, hRG⟩ := psi_level_loK hRF hdom hξF hξK
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF hdom hηF hηK
    have hReg' := hReg τ Y hRsp hS hRF
    -- `K_m` についての前線
    have hnRK : ¬ Lt (.Psi .zero τ Y) (.K m) := Lt.asymmY hKF hRF hKR
    have hfrY : ∀ f, f ∈ fr (.K m) Y → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRK, ↓reduceIte, List.mem_append]; exact Or.inr hf)
    have hfrτ : ∀ f, f ∈ fr (.K m) τ → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRK, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    have hL := ih (hSsub _ _ hS hR's) hR'F (fun f hf => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf⟩))
    -- 前線の条件
    have hfrQY : ∀ f, f ∈ fr τ Y → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2 hRF f hf
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_a (fr_spec hf).1
      exact hRG ξ hξF hξK f hfs hfR.ne hfR
    have hfrτc : ∀ f, f ∈ fr τ ca → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfτ : f ∈ fr τ τ := fr_argR_sub hr (Lt.irrefl τ) f (fr_adjc hrF hrT hca f hf)
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2t hRF f hfτ
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_p (fr_spec hfτ).1
      exact hRG ξ hξF hξK f hfs hfR.ne hfR
    -- 段の列の項の形
    have hxx : (info R').seq.big ξ = .zero ∨ (isPrincipal ((info R').seq.big ξ) = true ∧
        Lt .one ((info R').seq.big ξ)) := by
      rcases hR'.bigK_cases hξx with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, one_lt_of_prin hxF h1 h2⟩
    have hx'x : isPrincipal ((info R').seq.big η) = true ∧ (info R').seq.big η ≠ .one := by
      rcases hR'.bigK_cases (Or.inr ⟨hηp, hη1⟩) with h | h
      · rw [h] at hxx'; exact absurd hxx' (not_lt_zero _)
      · exact h
    have hge := ge_of_last hN hR'F hx'F hx'R
    rw [hbig ξ] at hKy hyF hReg' hfrQY hfrτc ⊢
    rw [hbig η] at hy'F hReg' ⊢
    have hηy : Lt η (.Psi .zero τ (oadd (ofSummands Q) (oadd ca ((info R').seq.big ξ)))) :=
      lt_transY hηF hKF hyF hηK hKy
    refine lbi_level_adj hyF hy'F ?_ (one_lt_of_prin hx'F hx'x.1 hx'x.2) hr hrT hca hxF hxx hxx'
      (fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv hx'F hL h2)) (fun f hf => ?_) hReg'
    · exact nfl_append hQN (nfl_of_wnf_principal hx'F hx'x.1) fun a b ha hb => by
        have hb' : b = (info R').seq.big η := by simpa using hb.symm
        subst hb'
        exact ne_gt_of_le (hge a (List.mem_of_getLast? ha) _
          (by rw [summands_principal hx'x.1]; exact List.mem_singleton.mpr rfl))
    · refine Or.inr ?_
      rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact hfrQY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
      · rcases mem_fr_oadd hcF hx'F hf with hf | hf
        · exact hfrτc f hf
        · exact spine_frK hm hηF hηK hηb hηcl hηsh R' hR' hR'F τ _ hτF hRF.psi.tgt hπτ hyF hηy
            hfrτ (fun f hf' => hfrQY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hS hRF hfrR
    have hcF := hRF.om.1
    have hN : NFL (Qc ++ [c']) := hsum ▸ nfl_summands hcF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hc'm : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c' := hcF.of_mem_subs (mem_subs_of_mem_summands hc'm)
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F hc.domBigK
    have hxF := (hcU.good.1 ξ hξF hξK).1
    have hx'F := (hcU.good.1 η hηF hηK).1
    have hx'c := (hcU.good.1 η hηF hηK).2
    have hxx' := hcU.good.2 ξ η hξF hηF hξη hηK
    have hx'p := hc.prin hηp
    have hge : ∀ s, s ∈ Qc → Le ((info c').seq.big η) s := fun s hs =>
      le_transY hx'F hc'F (hQN.1 s hs).1 (Or.inr hx'c)
        (le_of_ne_gtY hc'F (hQN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs))
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    have hc's : c' ∈ subs (.Om c) := subs_om (mem_subs_of_mem_summands hc'm)
    have hfrc : ∀ f, f ∈ fr (.K m) c' → Lt f η := fun f hf => hfrR f (by
      have h' : f ∈ fr (.K m) c := (mem_fr_iff hcF).mpr ⟨c', hc'm, hf⟩
      simpa [fr] using h')
    have hL := ih (hSsub _ _ hS hc's) hc'F hfrc
    have hL' := lbi_oadd_pre hQN hxF hx'F (Or.inr hxx') (ge_of_last hN hc'F hx'F hx'c) hL
    rw [hbig ξ, hbig η]
    refine lbi_om hAF hA'F (oadd_lt_oadd hQF hxF hx'F hxx') hL' fun z hz h1 h2 => ?_
    by_cases hQ0 : Qc = []
    · subst hQ0
      have e : c = c' := by
        have e := ofSummands_summands c hcF
        rw [hsum] at e
        exact e.symm
      subst e
      have eA : oadd (ofSummands []) ((info c).seq.big ξ) = (info c).seq.big ξ := zero_oadd hxF
      have eA' : oadd (ofSummands []) ((info c).seq.big η) = (info c).seq.big η := zero_oadd hx'F
      rw [eA] at h1
      rw [eA'] at h2
      exact spine_nofixK hm hξF hηF hξη hηK hηp c hc hRF z hz h1 h2
    · refine omHat_eq_of (fun e => by rw [e] at h1; exact not_lt_zero _ h1) fun hpf => ?_
      exact no_prin_pre hQN hQ0 hxF hx'F hx'p hge hz hpf.1 h1 h2

/-- `spine_lbiKp` で、上の添字が `Ξ_m(B)` の場合 -/
theorem spine_lbiK {m : Nat} {ξ η : Tm} (S : Tm → Prop) (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hm : 1 ≤ m) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η) (hηK : Lt η (.K m))
    (hηb : (info (.K m)).seq.big η = η) (hηsh : ∃ B, η = .Xi m B)
    (hL0 : LBI ((info (.K m)).seq.big ξ) ((info (.K m)).seq.big η))
    (hξx : (info (.K m)).seq.big ξ = .zero ∨
      (isPrincipal ((info (.K m)).seq.big ξ) = true ∧ (info (.K m)).seq.big ξ ≠ .one))
    (hReg : ∀ τ Y, PSpine (.K m) (.Psi .zero τ Y) → S (.Psi .zero τ Y) → WNF (.Psi .zero τ Y) →
      RegLB ((info (.Psi .zero τ Y)).seq.big ξ) ((info (.Psi .zero τ Y)).seq.big η)) :
    ∀ R, PSpine (.K m) R → S R → WNF R → (∀ f, f ∈ fr (.K m) R → Lt f η) →
      LBI ((info R).seq.big ξ) ((info R).seq.big η) :=
  spine_lbiKp S hSsub hm hξF hηF hξη hηK hηb
    (by obtain ⟨B, e⟩ := hηsh; rw [e] at hηF ⊢; exact Cl.of_xi hηF)
    (Or.inl (by obtain ⟨B, e⟩ := hηsh; exact ⟨m, B, e⟩)) hL0 hξx hReg

/-! ### Ξ の塔の隙間の一般形 -/

/-- Ξ の塔の隙間（一般形）：`B < X`、`X` の `K_m` についての前線は `B` の前線、`X` の節点の真の部分項で `X` 未満のものは
    `B` 未満なら、`X` の部分項で `Ξ_m(X)` 未満のものは `Ξ_m(B)` 未満。閉包の条件（`B ∈ C(g, d)` なら `X ∈ C(g, d)`）は
    前線から出る（`inC_frY`） -/
theorem xi_gap_gen {m : Nat} {X B : Tm} (htX : WNF (.Xi m X)) (hy1 : WNF (.Xi m B)) (hBX : Lt B X)
    (hfrXB : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) B)
    (hsize : ∀ v a, v ∈ subs X → isPrincipal v = true → v ≠ .K m → a ∈ subs v → a ≠ v →
      WNF a → Lt a X → Lt a B) :
    ∀ v, v ∈ subs X → Lt v (.Xi m X) → Lt v (.Xi m B) := by
  have hm := htX.xi.1
  have hKF := WNF.K' hm
  have hXF := htX.xi.2.1
  have hBF := hy1.xi.2.1
  have hXCK : inC X X (.K m) = true := htX.xi.2.2.2.2
  have hBCK : inC B B (.K m) = true := hy1.xi.2.2.2.2
  -- 閉包への所属の移し替え
  have hCBX : ∀ g d, WNF g → WNF d → Lt d (.K m) → Le B g → Le X g → inC B g d = true → inC X g d = true := by
    intro g d hgF hdF hdK hBg hXg h
    have hB' := (inC_frY hBF hKF hdF hBF hgF hBCK (Or.inr hdK) hBg).mp h
    exact (inC_frY hXF hKF hdF hXF hgF hXCK (Or.inr hdK) hXg).mpr fun w hw => hB' w (hfrXB w hw)
  have hXK : Lt (.Xi m X) (.K m) := (lt_K_iffY htX hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have hyK : Lt (.Xi m B) (.K m) := (lt_K_iffY hy1 hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have hlev1 : lev (.Xi m B) = m := by simp only [lev]
  suffices H : ∀ n v, v.size ≤ n → v ∈ subs X → Lt v (.Xi m X) → Lt v (.Xi m B) from
    fun v hv hlt => H _ v (Nat.le_refl _) hv hlt
  intro n
  induction n with
  | zero =>
    intro v h
    have := Tm.size_pos v
    omega
  | succ n ih =>
    intro v hsz hv hlt
    have hvF := hXF.of_mem_subs hv
    have hvK : Lt v (.K m) := lt_transY hvF htX hKF hlt hXK
    refine Classical.byContradiction fun hn => ?_
    have hyv : Le (.Xi m B) v := le_of_not_ltY hvF hy1 hn
    have hlv : m ≤ lev v := by
      have := lev_le_of_le hyv
      rwa [hlev1] at this
    have hlv' : lev v ≤ m := (lt_K_iffY hvF hm).mp hvK
    cases v with
    | zero => exact hn (zero_lt (by intro e; cases e))
    | one => exact hn (coll_xi0 hy1 _ hvF (inC_one _ _) hvK)
    | K n' => exact hn (coll_xi0 hy1 _ hvF (inC_K _ _ _) hvK)
    | plus a b =>
      refine hn (lt_of_summands_lt hvF hy1 rfl fun u hu => ?_)
      have huF := (summands_WNF _ hvF u hu).1
      have hus : u.size < (Tm.plus a b).size := by
        rw [summands] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simp only [Tm.size]
          omega
        · have := size_le_of_mem_summands b u hu
          simp only [Tm.size]
          omega
      exact ih u (by omega) (subs_trans hv (mem_subs_of_mem_summands hu))
        (lt_of_le_of_ltY huF hvF htX (summand_le hvF hu) hlt)
    | Om e =>
      have heF := hvF.om.1
      have heO : Lt e (.Om e) := hvF.om.2.2
      have hey := ih e (by simp only [Tm.size] at hsz; omega) (subs_trans hv (subs_om (self_mem_subs e)))
        (lt_transY heF hvF htX heO hlt)
      exact hn ((lt_om_OFG (xiOF m B)).mpr hey)
    | Xi n' a =>
      have hl : n' = m := by
        simp only [lev] at hlv hlv'
        omega
      subst hl
      have haF := hvF.xi.2.1
      have hne : a ≠ X := fun e => by rw [e] at hlt; exact Lt.irrefl _ hlt
      rcases (ff_xiY hvF htX hne).mp hlt with ⟨haX, hfa⟩ | ⟨-, f, hf, hnf⟩
      · have haB : Lt a B := hsize _ a hv rfl (by intro e; cases e) (subs_xi (self_mem_subs a))
          (ne_of_size_lt (by simp only [Tm.size]; omega)) haF haX
        have hneB : a ≠ B := fun e => by rw [e] at haB; exact Lt.irrefl _ haB
        refine hn ((ff_xiY hvF hy1 hneB).mpr (Or.inl ⟨haB, fun f hf => ?_⟩))
        have hfs : f ∈ subs a := (fr_spec hf).1
        exact ih f (by have := size_le_of_mem_subs hfs; simp only [Tm.size] at hsz; omega)
          (subs_trans hv (subs_xi hfs)) (hfa f hf)
      · have hfF := hXF.of_mem_subs (fr_spec hf).1
        exact hnf (lt_of_lt_of_leY hfF hy1 hvF (FWOrder.k2x hy1 f (hfrXB f hf)) hyv)
    | Psi s ρ a =>
      have hP := hvF.psi
      have hρF := hP.piF
      have hlρ : lev ρ = m := by
        simp only [lev] at hlv hlv'
        omega
      have hρs : ρ ∈ subs (Tm.Psi s ρ a) := subs_psi_p (self_mem_subs ρ)
      by_cases hρX : Lt ρ (.Xi m X)
      · have hρy := ih ρ (by simp only [Tm.size] at hsz; omega) (subs_trans hv hρs) hρX
        exact hn (lt_transY hvF hρF hy1 (lt_psi_targetY hvF) hρy)
      · rcases (lt_psi_xiY hlρ).mp hlt with h1 | ⟨hXa, hXC⟩
        · exfalso
          have e : ρ = .Xi m X := by
            rcases le_of_ne_gtY hρF htX h1 with e | h
            · exact e
            · exact absurd h hρX
          have h1' := size_le_of_mem_subs (subs_trans hv hρs)
          rw [e] at h1'
          simp only [Tm.size] at h1'
          omega
        · have haF := hP.aF
          have hBa : Lt B a := lt_transY hBF hXF haF hBX hXa
          have hnot : ¬ (cmp ρ (.Xi m B) ≠ .gt ∨ (Lt B a ∧ inC B a (.Psi s ρ a) = false)) :=
            fun h => hn ((lt_psi_xiY hlρ).mpr h)
          have hBC : inC B a (.Psi s ρ a) = true := by
            cases e : inC B a (.Psi s ρ a) with
            | true => rfl
            | false => exact absurd (Or.inr ⟨hBa, e⟩) hnot
          rw [hCBX a _ haF hvF hvK (Or.inr hBa) (Or.inr hXa) hBC] at hXC
          cases hXC


/-! ### 本体 -/

/-- K の正準な塔（始点 0）で最後の加数 `R ≠ K_m` が `K_m` を底にした背骨のとき、塔に沿った内側の梯子
    `LBI R[γ_k] R[γ_{k+1}]`（塔の梯子 `LBI K_m[γ_k] K_m[γ_{k+1}]` と同時に帰納法。正則項の性質は仮想的な頂点 `Ξ_m(X)` の
    隙間 `xi_gap_gen`） -/
theorem ktow_lbi_nonreg {X : Tm} {m : Nat} {pre : List Tm} {R : Tm} (hXF : WNF X) (hsum : summands X = pre ++ [R])
    (hRK : R ≠ .K m) (hsp : PSpine (.K m) R)
    (hXC : inC X X (.K m) = true) (hT : Lt (oadd (ofSummands pre) R) (succK m)) :
    ∀ k, LBI ((info R).seq.big (kTow m pre (info R).seq .zero k))
      ((info R).seq.big (kTow m pre (info R).seq .zero (k + 1))) := by
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  obtain ⟨hKR, -, hRU, hRG, hRx⟩ := kspine_facts hsp hRK hRF
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hB : BigInv R (.K m) (info R).seq := ⟨hRU, hRG⟩
  have H : KCanon m X pre [] R (info R).seq .zero :=
    ⟨hm, hXF, hXC, hsum, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  -- 塔の基本的な性質
  have hγF : ∀ k, WNF (kTow m pre (info R).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info R).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info R).seq.big (kTow m pre (info R).seq .zero k)) := H.x_F
  have hxR : ∀ k, Lt ((info R).seq.big (kTow m pre (info R).seq .zero k)) R := fun k => H.hxR (hγF k) (hγK k)
  have hKx : ∀ k, Lt (.K m) ((info R).seq.big (kTow m pre (info R).seq .zero k)) :=
    fun k => (hRx _ (hγF k) (hγK k)).2.2.1
  have hδ0 : ∀ k, oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k)) ≠ .zero := by
    intro k e
    have h1 := le_oadd_right hpreF (hxF k)
    rw [e] at h1
    rcases h1 with e' | e'
    · have h2 := hKx k
      rw [e'] at h2
      exact not_lt_zero _ h2
    · exact not_lt_zero _ e'
  have hform : ∀ k, kTow m pre (info R).seq .zero (k + 1) =
      .Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k))) ∧
      WNF (.Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k)))) := by
    intro k
    obtain ⟨D, e, hy, hDc⟩ := H.form k
    rcases hDc with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exact absurd h0 (hδ0 k)
    · exact ⟨e, hy⟩
  have hxs : ∀ k, (info (.K m)).seq.big (kTow m pre (info R).seq .zero (k + 1)) =
      kTow m pre (info R).seq .zero (k + 1) := by
    intro k
    rw [info_K_big, (hform k).1]
    exact oadd_base_xi (hform k).2
  have hx0 : (info (.K m)).seq.big (kTow m pre (info R).seq .zero 0) = base (.K m) := by
    show oadd (base (.K m)) .zero = base (.K m)
    exact oadd_zero _
  have hle1 : ∀ k, Le (kTow m pre (info R).seq .zero 1) (kTow m pre (info R).seq .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 1 + 1)) ih (Or.inr (H.mono (k + 1)))
  -- `pre` の加数は `R[γ_k]` の加数以上
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.big (kTow m pre (info R).seq .zero k)) →
      Le u s := fun k => ge_of_last hN hRF (hxF k) (hxR k)
  -- 前線
  have hpreX : ∀ ρ f, f ∈ fr ρ (ofSummands pre) → f ∈ fr ρ X := by
    intro ρ f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    exact (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
  have hRX : ∀ ρ f, f ∈ fr ρ R → f ∈ fr ρ X := fun ρ f hf => (mem_fr_iff hXF).mpr ⟨R, hRm, hf⟩
  have hfrpre : ∀ k f, f ∈ fr (.K m) (ofSummands pre) →
      f ∈ fr (.K m) (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k))) :=
    fun k f hf => fr_oadd_of_pre hpreN (hxF k) (hgex k) hf
  have hXe : X = oadd (ofSummands pre) R := eq_oadd_of_sum hXF hsum
  have hfrX : ∀ k f, f ∈ fr (.K m) X →
      f ∈ fr (.K m) (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k))) := by
    intro k f hf
    rw [hXe] at hf
    rcases mem_fr_oadd hpreF hRF hf with h | h
    · exact hfrpre k f h
    · exact fr_oadd_of_right hpreF (hxF k) (spine_fr_subK hKF (Or.inl rfl) (hγF k) (hγK k) R hsp hRF f h)
  -- 仮想的な頂点 `Ξ_m(X)`
  have hX0 : X ≠ .zero := fun e => by
    rw [e] at hRm
    simp [summands] at hRm
  have htX : WNF (.Xi m X) := wnf_xi_mk hm hXF hX0 (ne_gt_of_le (Or.inr (by rw [hXe]; exact hT))) hXC
  have hBX : ∀ k, Lt (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k))) X := by
    intro k
    rw [hXe]
    exact oadd_lt_oadd hpreF (hxF k) hRF (hxR k)
  -- 塔は頂点の下
  have htop : ∀ k, Lt (kTow m pre (info R).seq .zero (k + 1)) (.Xi m X) := by
    intro k
    induction k with
    | zero =>
      rw [(hform 0).1]
      refine (ff_xiY (hform 0).2 htX (fun e => by have := hBX 0; rw [e] at this; exact Lt.irrefl _ this)).mpr
        (Or.inl ⟨hBX 0, fun f hf => ?_⟩)
      rcases mem_fr_oadd hpreF (hxF 0) hf with h | h
      · exact FWOrder.k2x htX f (hpreX _ f h)
      · rcases spine_fr_botK hKF (Or.inl rfl) (hγF 0) (hγK 0) R hsp hRF f h with h | h
        · exact FWOrder.k2x htX f (hRX _ f h)
        · change f ∈ fr (.K m) .zero at h
          simp [fr] at h
    | succ k ih =>
      rw [(hform (k + 1)).1]
      refine (ff_xiY (hform (k + 1)).2 htX (fun e => by
        have := hBX (k + 1); rw [e] at this; exact Lt.irrefl _ this)).mpr (Or.inl ⟨hBX (k + 1), fun f hf => ?_⟩)
      rcases mem_fr_oadd hpreF (hxF (k + 1)) hf with h | h
      · exact FWOrder.k2x htX f (hpreX _ f h)
      · rcases spine_fr_botK hKF (Or.inl rfl) (hγF (k + 1)) (hγK (k + 1)) R hsp hRF f h with h | h
        · exact FWOrder.k2x htX f (hRX _ f h)
        · have hγK' := hγK (k + 1)
          rw [(hform k).1] at h hγK' ih
          rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγK' h]
          exact ih
  -- Ξ の塔の隙間
  have hgap : ∀ v, v ∈ subs X → Lt v (.Xi m X) → Lt v (kTow m pre (info R).seq .zero 1) := by
    rw [(hform 0).1]
    refine xi_gap_gen htX (hform 0).2 (hBX 0) (hfrX 0) ?_
    intro v a hv hvp _ ha hne haF haX
    obtain ⟨s, hs, hvs⟩ := mem_subs_summand hvp hv
    have has : a ∈ subs s := subs_trans hvs ha
    have hne' : a ≠ s :=
      ne_of_size_lt (Nat.lt_of_lt_of_le (size_lt_of_mem_subs_ne ha hne) (size_le_of_mem_subs hvs))
    have hN' : NFL (pre ++ R :: []) := hN
    have haX' : Lt a (ofSummands (pre ++ R :: [])) := by
      rw [show pre ++ R :: [] = summands X from hsum.symm, ofSummands_summands X hXF]
      exact haX
    rw [hsum] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact lt_pre_of_subs hN' (hxF 0) (hxR 0) hs has hne' haF haX'
    · rw [List.mem_singleton.mp hs] at has hne'
      have hx00 : (info R).seq.big (kTow m pre (info R).seq .zero 0) ≠ .zero := fun e => by
        have h2 := hKx 0
        rw [e] at h2
        exact not_lt_zero _ h2
      exact lt_approx_of_gap hN' (hxF 0) hx00 (hxR 0) (hxF 0) (Or.inl rfl)
        (fun u hu hne hlt => hRG _ (hγF 0) (hγK 0) u hu hne hlt) has hne' haF haX'
  -- 目標の不変量
  have hS0 := tgtOK_self (.Xi m X)
  have hKsub : Tm.K m ∈ subs (.Xi m X) := subs_xi (subs_trans (mem_subs_of_mem_summands hRm) hRU.hσs)
  have hRs : R ∈ subs (.Xi m X) := subs_xi (mem_subs_of_mem_summands hRm)
  have hRT : TgtOK (· ∈ subs (.Xi m X)) R := hS0.sub hRs
  have hpreT : TgtOK (· ∈ subs (.Xi m X)) (ofSummands pre) := tgtOK_ofSummands fun s hs =>
    hS0.sub (subs_xi (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_left _ hs)))
  have hTg : ∀ k, TgtOK (· ∈ subs (.Xi m X)) (kTow m pre (info R).seq .zero k) := by
    intro k
    induction k with
    | zero => exact tgtOK_zero _
    | succ k ih =>
      rw [(hform k).1]
      exact tgtOK_xi (tgtOK_oadd hpreT (tgtOK_spineK hKsub R hsp hRT _ (hγF k) ih))
  -- 塔の段の正則項の性質
  have hRegXi : ∀ k, RegLB (kTow m pre (info R).seq .zero (k + 1)) (kTow m pre (info R).seq .zero (k + 1 + 1)) := by
    intro k
    refine regLB_of_tgt (hγF _) (hγF _) (· ∈ subs (.Xi m X)) (hTg (k + 1)) fun ρ hρ hρF _ h1 h2 => ?_
    have hρX : Lt ρ (.Xi m X) := lt_of_le_of_ltY hρF (hγF _) htX h2 (htop (k + 1))
    have hρs : ρ ∈ subs X := by
      simp only [subs, List.mem_cons] at hρ
      rcases hρ with e | h
      · rw [e] at hρX
        exact absurd hρX (Lt.irrefl _)
      · exact h
    exact Lt.asymmY (hγF _) hρF h1 (lt_of_lt_of_leY hρF (hγF 1) (hγF _) (hgap ρ hρs hρX) (hle1 k))
  -- 背骨の段の正則項の性質（`k = 0` は段の隙間 `BigGap`）
  have hRegLev0 : ∀ τ Y, PSpine (.K m) (.Psi .zero τ Y) → WNF (.Psi .zero τ Y) →
      RegLB ((info (.Psi .zero τ Y)).seq.big (kTow m pre (info R).seq .zero 0))
        ((info (.Psi .zero τ Y)).seq.big (kTow m pre (info R).seq .zero 1)) := by
    intro τ Y hsp' hRF'
    have hdom' := hsp'.domBigK
    obtain ⟨-, -, -, hyF, -, hRG'⟩ := psi_level_loK hRF' hdom' (hγF 0) (hγK 0)
    obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_loK hRF' hdom' (hγF 1) (hγK 1)
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (kTow m pre (info R).seq .zero 0))
      (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
      exact Lt.asymmY hyF hρF h1 (hRG' _ (hγF 0) (hγK 0) ρ hρ hρR.ne hρR)
    · change ρ ∈ subs .zero at hρ
      rw [subs_zero_eq hρ] at hreg
      exact not_xm_zero hreg
  -- 背骨の段の正則項の性質（`k ≥ 1` は段の隙間 `spine_gapK`）
  have hRegLev : ∀ k τ Y, PSpine (.K m) (.Psi .zero τ Y) → (Tm.Psi .zero τ Y) ∈ subs (.Xi m X) →
      WNF (.Psi .zero τ Y) →
      RegLB ((info (.Psi .zero τ Y)).seq.big (kTow m pre (info R).seq .zero (k + 1)))
        ((info (.Psi .zero τ Y)).seq.big (kTow m pre (info R).seq .zero (k + 1 + 1))) := by
    intro k τ Y hsp' hS' hRF'
    have hξF := hγF (k + 1)
    have hηF := hγF (k + 1 + 1)
    have hG0 : ∀ v, v ∈ subs (.Xi m X) → Le (kTow m pre (info R).seq .zero (k + 1)) v →
        Le v (kTow m pre (info R).seq .zero (k + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := htX.of_mem_subs hv
      have hvX : Lt v (.Xi m X) := lt_of_le_of_ltY hvF hηF htX h2 (htop (k + 1))
      have hvs : v ∈ subs X := by
        simp only [subs, List.mem_cons] at hv
        rcases hv with e | h
        · rw [e] at hvX
          exact absurd hvX (Lt.irrefl _)
        · exact h
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) hξF hvF (hle1 k) h1) (hgap v hvs hvX)
    have hξp : isPrincipal (kTow m pre (info R).seq .zero (k + 1)) = true := by rw [(hform k).1]; rfl
    have hηp : isPrincipal (kTow m pre (info R).seq .zero (k + 1 + 1)) = true := by rw [(hform (k + 1)).1]; rfl
    have SG := spine_gapK (· ∈ subs (.Xi m X)) (fun v hv => htX.of_mem_subs hv) (fun v u hv hu => subs_trans hv hu)
      hm hξF hηF (H.mono (k + 1)) (hγK _) (hxs k) (hxs (k + 1)) hξp hηp (by rw [(hform k).1]; intro h; cases h) hG0
    have hG := (SG _ hsp' hS' hRF').1
    have hdom' := hsp'.domBigK
    obtain ⟨-, -, -, hyF, -, -⟩ := psi_level_loK hRF' hdom' hξF (hγK _)
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF' hdom' hηF (hγK _)
    have hPT : TgtOK (· ∈ subs (.Xi m X)) (.Psi .zero τ Y) := hS0.sub hS'
    exact regLB_of_tgt hyF hy'F (· ∈ subs (.Xi m X)) (tgtOK_spineK hKsub _ hsp' hPT _ (by assumption) (hTg (k + 1)))
      fun ρ hρ _ _ h1 h2 => hG ρ hρ (Or.inr h1) h2
  -- `R` の前線は塔の元未満
  have hfrRη : ∀ k f, f ∈ fr (.K m) R → Lt f (kTow m pre (info R).seq .zero (k + 1)) := by
    intro k f hf
    have h1 := hfrX 0 f (hRX _ f hf)
    have h2 : Lt f (.Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero 0)))) :=
      FWOrder.k2x (hform 0).2 f h1
    rw [← (hform 0).1] at h2
    exact lt_of_lt_of_leY (hRF.of_mem_subs (fr_spec hf).1) (hγF 1) (hγF (k + 1)) h2 (hle1 k)
  -- 塔の梯子と内側の梯子（同時に帰納法）
  have hLad : ∀ k, LBI ((info (.K m)).seq.big (kTow m pre (info R).seq .zero k))
        ((info (.K m)).seq.big (kTow m pre (info R).seq .zero (k + 1))) ∧
      LBI ((info R).seq.big (kTow m pre (info R).seq .zero k))
        ((info R).seq.big (kTow m pre (info R).seq .zero (k + 1))) := by
    intro k
    induction k with
    | zero =>
      have hT0 : LBI ((info (.K m)).seq.big (kTow m pre (info R).seq .zero 0))
          ((info (.K m)).seq.big (kTow m pre (info R).seq .zero 1)) := by
        rw [hx0, hxs 0]
        exact lbi_baseK hm (hγF 1) (hγK 1)
      refine ⟨hT0, ?_⟩
      exact spine_lbiK (fun _ => True) (fun _ _ _ _ => trivial) hm (hγF 0) (hγF 1) (H.mono 0) (hγK 1) (hxs 0)
        ⟨_, (hform 0).1⟩ hT0 (by rw [hx0]; exact base_K_cases m) (fun τ Y hsp' _ hRF' => hRegLev0 τ Y hsp' hRF') R hsp trivial hRF (hfrRη 0)
    | succ k ih =>
      obtain ⟨-, hI⟩ := ih
      have hTk : LBI ((info (.K m)).seq.big (kTow m pre (info R).seq .zero (k + 1)))
          ((info (.K m)).seq.big (kTow m pre (info R).seq .zero (k + 1 + 1))) := by
        rw [hxs k, hxs (k + 1)]
        have hR' := hRegXi k
        have hγK1 := hγK (k + 1)
        rw [(hform k).1] at hR' hγK1 ⊢
        rw [(hform (k + 1)).1] at hR' ⊢
        refine lbi_xi_coll floorXi_holds (hform k).2 (hform (k + 1)).2 ?_ hR'
          (lbi_oadd_pre hpreN (hxF _) (hxF _) (Or.inr (H.x_mono _)) (hgex _) hI)
        intro f hf
        rcases mem_fr_oadd hpreF (hxF _) hf with h | h
        · exact Or.inr (FWOrder.k2x (hform k).2 f (hfrpre k f h))
        · rcases spine_fr_botK hKF (Or.inl rfl) (hγF _) (hγK _) R hsp hRF f h with h | h
          · exact Or.inr (FWOrder.k2x (hform k).2 f (fr_oadd_of_right hpreF (hxF k)
              (spine_fr_subK hKF (Or.inl rfl) (hγF k) (hγK k) R hsp hRF f h)))
          · rw [(hform k).1] at h
            exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγK1 h)
      refine ⟨hTk, ?_⟩
      exact spine_lbiK (· ∈ subs (.Xi m X)) (fun v u hv hu => subs_trans hv hu) hm (hγF _) (hγF _)
        (H.mono _) (hγK _) (hxs (k + 1)) ⟨_, (hform (k + 1)).1⟩ hTk (xi_big_cases (hxs k) (hform k).1)
        (fun τ Y hsp' hS' hRF' => hRegLev k τ Y hsp' hS' hRF') R hsp hRs hRF (hfrRη (k + 1))
  exact fun k => (hLad k).2

/-- K の正準な塔で、最後の加数 `R ≠ K_m` が `K_m` を底にした背骨、調整なしの対角化の列の区間の下界。
    列のずらし `i`・`R` の列のずらし `j` は任意 -/
theorem lbi_diag_K_nonreg {π X : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} {R : Tm} (hsum : summands X = pre ++ [R]) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hcan : canonK (.K m) (.psi0 π) pre R = true) (hRK : R ≠ .K m)
    (hsp : PSpine (.K m) R) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hP := ht.psi
  have hXF := hP.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  obtain ⟨hKR, -, hRU, hRG, hRx⟩ := kspine_facts hsp hRK hRF
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K hP.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  have hB : BigInv R (.K m) (info R).seq := ⟨hRU, hRG⟩
  have hXC : inC X X (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hXF hP.Ca
  have hT : Lt (oadd (ofSummands pre) R) (succK m) := by
    have h1 : ¬ leB (succK m) (oadd (ofSummands pre) R) = true := by
      intro h
      have h2 : kOld m pre R = true := h
      have h3 : canonK (.K m) (.psi0 π) pre R = !kOld m pre R := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) ?_
    rw [leB_iff] at h1
    simpa using h1
  have H : KCanon m X pre [] R (info R).seq .zero :=
    ⟨hm, hXF, hXC, hsum, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  -- 塔の基本的な性質
  have hγF : ∀ k, WNF (kTow m pre (info R).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info R).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info R).seq.big (kTow m pre (info R).seq .zero k)) := H.x_F
  have hxR : ∀ k, Lt ((info R).seq.big (kTow m pre (info R).seq .zero k)) R := fun k => H.hxR (hγF k) (hγK k)
  have hKx : ∀ k, Lt (.K m) ((info R).seq.big (kTow m pre (info R).seq .zero k)) :=
    fun k => (hRx _ (hγF k) (hγK k)).2.2.1
  have hδ0 : ∀ k, oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k)) ≠ .zero := by
    intro k e
    have h1 := le_oadd_right hpreF (hxF k)
    rw [e] at h1
    rcases h1 with e' | e'
    · have h2 := hKx k
      rw [e'] at h2
      exact not_lt_zero _ h2
    · exact not_lt_zero _ e'
  have hform : ∀ k, kTow m pre (info R).seq .zero (k + 1) =
      .Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k))) ∧
      WNF (.Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k)))) := by
    intro k
    obtain ⟨D, e, hy, hDc⟩ := H.form k
    rcases hDc with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exact absurd h0 (hδ0 k)
    · exact ⟨e, hy⟩
  -- `pre` の加数は `R[γ_k]` の加数以上
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.big (kTow m pre (info R).seq .zero k)) →
      Le u s := fun k => ge_of_last hN hRF (hxF k) (hxR k)
  -- 前線
  have hpreX : ∀ ρ f, f ∈ fr ρ (ofSummands pre) → f ∈ fr ρ X := by
    intro ρ f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    exact (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
  have hRX : ∀ ρ f, f ∈ fr ρ R → f ∈ fr ρ X := fun ρ f hf => (mem_fr_iff hXF).mpr ⟨R, hRm, hf⟩
  have hLad := ktow_lbi_nonreg hXF hsum hRK hsp hXC hT
  have hk00 : kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero .zero = .zero :=
    kStart_zero_zero fun _ e => by cases e; exact ht.psi.tgt.ne_zero
  -- 主列
  have hnat' : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero (n + i)))) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j _ hrd hlt, app_nat_big hrd hlt _ (Or.inl (startCut_canon0 hcan hk00)), gam_canon hcan, argOf_canon hcan,
      hk00]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
    rw [zero_oadd (hxF _), nsum_zero _ (hxF _)]
  have hI := seqI_dom_nat ht hd
  have hgapX : ∀ n f, f ∈ fr π X → Le f ((info (.Psi .zero π X)).seq.nat n) := by
    intro n f hfX
    have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    exact Or.inr (hI.2 n f hfs' hne hft)
  intro n
  have hy := hnat' n
  have hy2 : (info (.Psi .zero π X)).seq.nat (n + 1) =
      .Psi .zero π (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero (n + i + 1)))) := by
    rw [hnat' (n + 1), show n + 1 + i = n + i + 1 by omega]
  have hyF := (hI.1.good n).1
  rw [hy] at hyF
  refine lbi_seq_coll ht hd n hy hy2 (oadd_lt_oadd hpreF (hxF _) (hxF _) (H.x_mono _)) ?_
    (lbi_oadd_pre hpreN (hxF _) (hxF _) (Or.inr (H.x_mono _)) (hgex _) (hLad _))
  intro f hf
  rcases mem_fr_oadd hpreF (hxF _) hf with h | h
  · rw [← hy]
    exact hgapX n f (hpreX π f h)
  · rcases spine_fr_botK hπF (Or.inr hπK) (hγF _) (hγK _) R hsp hRF f h with h | h
    · rw [← hy]
      exact hgapX n f (hRX π f h)
    · rw [(hform (n + i)).1] at h
      by_cases hγπ : Lt (.Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero (n + i))))) π
      · rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγπ h]
        exact Or.inr (xi_lt_psi_tgt (hform (n + i)).2 hyF hγπ (Lt.irrefl _))
      · rw [← frB_eq_fr] at h
        have hltB : ltB (.Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero (n + i))))) π =
            false := by
          cases e : ltB (.Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero (n + i))))) π with
          | false => rfl
          | true => exact absurd (ltB_iff.mp e) hγπ
        simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte] at h
        rw [frB_eq_fr] at h
        exact Or.inr (FWOrder.k2 hyF f h)


/-! ### 葉の帰着 -/

/-- 対角化の残り（K の正準な塔で `R ≠ K_m` が `K_m` を底にした背骨の場合を除く） -/
def DiagRestGen7 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true) →
    ¬ (σ = π ∧ R ≠ π ∧ c = .zero ∧ i = 0) →
    ¬ (σ ≠ π ∧ IsTgt σ ∧ R ≠ σ ∧ c = .zero ∧ i = 0 ∧ PSpine σ R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ OSp m R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen6_of (h : DiagRestGen7) : DiagRestGen6 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hko hIH
  by_cases hkc : ∃ m, σ = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧
      PSpine (.K m) R
  · obtain ⟨m, rfl, rfl, hcan, hRK, hsp⟩ := hkc
    exact ladL_of_nat fun hd n => lbi_diag_K_nonreg ht hd hsum hdR hl hcan hRK hsp i j he n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hko hkc hIH

/-- 全体の帰着（K の正準な塔の非正則な対角化を証明した後の葉） -/
theorem ladderLB_of_leaves34 (hI : InnerLadRest) (hD : DiagRestGen7) (hS : SeedLimRest2)
    (hSA : SuccAppRest16) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves33 hI (diagRestGen6_of hD) hS hSA hSD hSI hSM hFS hFL hFM


/-! ### 種つきの場合 -/

/-- 種 `P`（主要項、`r'` 未満）を自然な和で足した上端：`LBI r r'` なら `(r, r' # P]` の元は `r` から降りる -/
theorem desc_seed_top {r r' P : Tm} (hrF : WNF r) (hr'F : WNF r') (hPF : WNF P) (hr'p : isPrincipal r' = true)
    (hPp : isPrincipal P = true) (hPr' : Lt P r') (hrr' : Lt r r') (hL : LBI r r') :
    ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' P) → DescT r W₁ := by
  intro W₁ hW₁F h1 h2
  have hns : nsum r' P = oadd r' P := by
    rw [nsum_comm hr'F hPF]
    exact nsum_eq_oadd_of_lt hPF hr'F hr'p fun u hu => by
      rw [summands_principal hPp, List.mem_singleton] at hu
      rw [hu]
      exact hPr'
  rw [hns] at h2
  have hLrP : LBI r (oadd r' P) := by
    intro w hw hw1 hw2
    by_cases hwr : Le w r'
    · exact hL w hw hw1 hwr
    · have hr'w : Lt r' w :=
        (le_of_not_ltY hw hr'F fun h => hwr (Or.inr h)).resolve_left fun e => hwr (Or.inl e.symm)
      have h3 := lbi_oadd hr'F hr'p WNF.zero hPF (fun s hs => by
          rw [summands_principal hPp, List.mem_singleton] at hs
          rw [hs]; exact Or.inr hPr') (lbi_zero _) w hw (by rwa [oadd_zero]) hw2
      rw [oadd_zero] at h3
      exact le_transY hrF hr'F (fund_wnf hw WNF.zero) (Or.inr hrr') h3
  exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (wnf_oadd hr'F hPF) hLrP h2)

/-- 種つきの K の正準な塔（`X - 1 = pre ⊕ R ⊕ rest`、`R ≠ K_m` は `K_m` を底にした背骨、調整なし、塔の始点 0）の共通の事実：
    塔に沿った内側の梯子、列の項 `R[γ_n]` は `K_m` より大きい主要項で `C(X - 1, P)` に入る（`P` は `X - 1` への崩壊） -/
theorem kseed_facts {ξ π X : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (hπF : WNF π) (hXF : WNF X)
    (hP : WNF (.Psi ξ π (pred X))) (hπK : Lt π (.K m)) (hsumY : summands (pred X) = pre ++ R :: rest)
    (hcan : canonK (.K m) (.psi0 π) pre R = true) (hRK : R ≠ .K m) (hsp : PSpine (.K m) R) :
    (∀ k, LBI ((info R).seq.big (kTow m pre (info R).seq .zero k))
      ((info R).seq.big (kTow m pre (info R).seq .zero (k + 1)))) ∧
    (∀ k, WNF ((info R).seq.big (kTow m pre (info R).seq .zero k))) ∧
    (∀ k, Lt ((info R).seq.big (kTow m pre (info R).seq .zero k)) R) ∧
    (∀ k, Lt ((info R).seq.big (kTow m pre (info R).seq .zero k))
      ((info R).seq.big (kTow m pre (info R).seq .zero (k + 1)))) ∧
    (∀ k, Lt (.K m) ((info R).seq.big (kTow m pre (info R).seq .zero k))) ∧
    (∀ k, isPrincipal ((info R).seq.big (kTow m pre (info R).seq .zero k)) = true) ∧
    (∀ k, inC ((info R).seq.big (kTow m pre (info R).seq .zero k)) (pred X) (.Psi ξ π (pred X)) = true) := by
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [R]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hYF.of_mem_subs (mem_subs_of_mem_summands hRm)
  obtain ⟨hKR, hRp, hRU, hRG, hRx⟩ := kspine_facts hsp hRK hRF
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hXC : inC (pred X) (pred X) (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hYF hP.psi.Ca
  have hT : Lt (oadd (ofSummands pre) R) (succK m) := by
    have h1 : ¬ leB (succK m) (oadd (ofSummands pre) R) = true := by
      intro h
      have h2 : kOld m pre R = true := h
      have h3 : canonK (.K m) (.psi0 π) pre R = !kOld m pre R := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) ?_
    rw [leB_iff] at h1
    simpa using h1
  have hB : BigInv R (.K m) (info R).seq := ⟨hRU, hRG⟩
  have hX'F : WNF (oadd (ofSummands pre) R) := wnf_oadd hpreF hRF
  have hsX : summands (oadd (ofSummands pre) R) = pre ++ [R] := by
    rw [summands_oadd_pre hpreN hRF (fun s h' r hs e => ?_), summands_principal hRp]
    rw [summands_principal hRp] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hXC' := inC_prefix hYF hsumY hXC
  have H : KCanon m (oadd (ofSummands pre) R) pre [] R (info R).seq .zero :=
    ⟨hm, hX'F, hXC', hsX, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  have hγF : ∀ k, WNF (kTow m pre (info R).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info R).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info R).seq.big (kTow m pre (info R).seq .zero k)) := H.x_F
  have hxR : ∀ k, Lt ((info R).seq.big (kTow m pre (info R).seq .zero k)) R := fun k => H.hxR (hγF k) (hγK k)
  have hKx : ∀ k, Lt (.K m) ((info R).seq.big (kTow m pre (info R).seq .zero k)) :=
    fun k => (hRx _ (hγF k) (hγK k)).2.2.1
  have hδ0 : ∀ k, oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k)) ≠ .zero := by
    intro k e
    have h1 := le_oadd_right hpreF (hxF k)
    rw [e] at h1
    rcases h1 with e' | e'
    · have h2 := hKx k
      rw [e'] at h2
      exact not_lt_zero _ h2
    · exact not_lt_zero _ e'
  have hform : ∀ k, kTow m pre (info R).seq .zero (k + 1) =
      .Xi m (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero k))) := by
    intro k
    obtain ⟨D, e, -, hDc⟩ := H.form k
    rcases hDc with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exact absurd h0 (hδ0 k)
    · exact e
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  -- 塔の元と列の項は `C(pred X, P)` に入る
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hRC : inC R (pred X) (.Psi ξ π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hR0 : R ≠ .zero := fun e => by rw [e] at hKR; exact not_lt_zero _ hKR
  have hY0 : Lt .zero (pred X) := lt_of_lt_of_leY WNF.zero hRF hYF (zero_lt hR0) (summand_le hYF hRm)
  have hγC : ∀ n, inC (kTow m pre (info R).seq .zero n) (pred X) (.Psi ξ π (pred X)) = true ∧
      inC ((info R).seq.big (kTow m pre (info R).seq .zero n)) (pred X) (.Psi ξ π (pred X)) = true := by
    intro n
    induction n with
    | zero =>
      have h0 : inC (kTow m pre (info R).seq .zero 0) (pred X) (.Psi ξ π (pred X)) = true := inC_zero _ _
      exact ⟨h0, hB.1.ub _ _ _ hYF hP (hγF 0) (hγK 0) hY0 (bigOK_none rfl) hRC h0⟩
    | succ n ih =>
      have hDY : Lt (oadd (ofSummands pre) ((info R).seq.big (kTow m pre (info R).seq .zero n))) (pred X) :=
        lt_of_lt_of_leY (wnf_oadd hpreF (hxF n)) hX'F hYF (oadd_lt_oadd hpreF (hxF n) hRF (hxR n)) hX'le
      have h1 : inC (kTow m pre (info R).seq .zero (n + 1)) (pred X) (.Psi ξ π (pred X)) = true := by
        rw [hform n]
        exact inC_xi_iff.mpr (Or.inr ⟨inC_oadd hpreF (hxF n) hHC ih.2, hDY⟩)
      exact ⟨h1, hB.1.ub _ _ _ hYF hP (hγF _) (hγK _) hY0 (bigOK_none rfl) hRC h1⟩
  exact ⟨ktow_lbi_nonreg hX'F hsX hRK hsp hXC' hT, hxF, hxR, H.x_mono, hKx,
    fun k => (hRx _ (hγF k) (hγK k)).2.2.2, fun k => (hγC k).2⟩

/-- 後者の種 `P = Ψ^0_π(X - 1)`（`mi π = 1`）つきの K の正準な塔で、最後に近い加数 `R ≠ K_m` が `K_m` を底にした背骨
    （`X - 1 = pre ⊕ R ⊕ rest`、調整なし、塔の始点 0）。列は `t[n] = Ψ^0_π(pre ⊕ (R[γ_n] # P))`（`P < K_m < R[γ_n]`）で
    `lbi_seed_gen` に渡す -/
theorem lbi_seed_K_nonreg {π X : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hcan : canonK (.K m) (.psi0 π) pre R = true) (hRK : R ≠ .K m)
    (hsp : PSpine (.K m) R) (hk0 : kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [R]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hYF.of_mem_subs (mem_subs_of_mem_summands hRm)
  obtain ⟨hKR, -, hRU, -, -⟩ := kspine_facts hsp hRK hRF
  have hKF : WNF (.K m) := hRU.hσF
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPK : Lt (.Psi .zero π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hLx, hxF, hxR, hxm, hKx, hxp, hC⟩ := kseed_facts hπF hXF hP hπK hsumY hcan hRK hsp
  have hPx : ∀ k, Lt (.Psi .zero π (pred X)) ((info R).seq.big (kTow m pre (info R).seq .zero k)) :=
    fun k => lt_transY hP hKF (hxF k) hPK (hKx k)
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info R).seq.big (kTow m pre (info R).seq .zero n)) (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_big hrd hlt _ (Or.inl (startCut_canon0 hcan hk0)), gam_canon hcan, argOf_canon hcan, hk0]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi .zero π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psi hP hpreF hHC
  have hfrx : ∀ n f, f ∈ fr π ((info R).seq.big (kTow m pre (info R).seq .zero n)) →
      Lt f (.Psi .zero π (pred X)) := fun n => fr_lt_of_inC_psi hP (hxF n) (hC n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (kTow m pre (info R).seq .zero n)) →
      Lt (.Psi .zero π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (kTow m pre (info R).seq .zero n)) → Lt u (.Psi .zero π (pred X)) :=
    fun n => Or.inl fun u hu => by
      rw [summands_principal (hxp n), List.mem_singleton] at hu
      rw [hu]
      exact hPx n
  -- 本体
  have hI := seqI_dom_nat ht hd
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy']
  refine lbi_seed_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hPx (n + 1))) (hxR n) (hxR (n + 1))
    (lt_transY hP hKF hRF hPK hKR) (Or.inr (lt_transY hπF hKF hRF hπK hKR)) hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n)
    (desc_seed_top (hxF n) (hxF (n + 1)) hP (hxp (n + 1)) rfl (hPx (n + 1)) (hxm n) (hLx n)) hyF hy'F ?_ hmi
  intro u hu hup h1 h2
  exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- Mahlo 型の種 `P = Ψ^ξ_π(X - 1)`（`mi π = ξ + 1`、`ξ < π`）つきの K の正準な塔で、最後に近い加数 `R ≠ K_m` が
    `K_m` を底にした背骨（調整なし、塔の始点 0）。`lbi_seedM_gen` に渡す -/
theorem lbi_seedM_K_nonreg {π X ξ : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X)))
    (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c)
    (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hcan : canonK (.K m) (.psi0 π) pre R = true) (hRK : R ≠ .K m)
    (hsp : PSpine (.K m) R) (hk0 : kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [R]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hYF.of_mem_subs (mem_subs_of_mem_summands hRm)
  obtain ⟨hKR, -, hRU, -, -⟩ := kspine_facts hsp hRK hRF
  have hKF : WNF (.K m) := hRU.hσF
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hLx, hxF, hxR, hxm, hKx, hxp, hC⟩ := kseed_facts hπF hXF hP hπK hsumY hcan hRK hsp
  have hPx : ∀ k, Lt (.Psi ξ π (pred X)) ((info R).seq.big (kTow m pre (info R).seq .zero k)) :=
    fun k => lt_transY hP hKF (hxF k) hPK (hKx k)
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info R).seq.big (kTow m pre (info R).seq .zero n)) (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_big hrd hlt _ (Or.inl (startCut_canon0 hcan hk0)), gam_canon hcan, argOf_canon hcan, hk0]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psiG hP hpreF hHC
  have hfrx : ∀ n f, f ∈ fr π ((info R).seq.big (kTow m pre (info R).seq .zero n)) →
      Lt f (.Psi ξ π (pred X)) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (kTow m pre (info R).seq .zero n)) →
      Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (kTow m pre (info R).seq .zero n)) → Lt u (.Psi ξ π (pred X)) :=
    fun n => Or.inl fun u hu => by
      rw [summands_principal (hxp n), List.mem_singleton] at hu
      rw [hu]
      exact hPx n
  -- 本体
  have hI := seqI_dom_nat ht hd
  have hc4 := idxC4_of_lt hP hξπ
  have hmiP := mi_lt_seed hP hξπ hmiξ
  have hfrP : fr π (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, lt_psi_targetY hP]
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy'] at hR
  have hxP := wnf_nsum (hxF n) hP
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (kTow m pre (info R).seq .zero n)) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hpreF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (kTow m pre (info R).seq .zero n)) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hxP (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hyF hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF hs]) hfrc
  rw [hy'] at hO
  rw [hy, hy']
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hPx (n + 1))) (hxR n) (hxR (n + 1))
    (lt_transY hP hKF hRF hPK hKR) (Or.inr (lt_transY hπF hKF hRF hπK hKR)) hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n)
    (desc_seed_top (hxF n) (hxF (n + 1)) hP (hxp (n + 1)) rfl (hPx (n + 1)) (hxm n) (hLx n)) hyF hy'F ?_
    hmiP hR hO
  intro u hu hup h1 h2
  exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hyF ht h2 hyt)


/-- `SuccAppRest16` のうち、種つき（後者の種・Mahlo 型の種）の K の正準な塔で `R ≠ K_m` が `K_m` を底にした背骨
    （調整なし、始点 0）の場合も除いたもの -/
def SuccAppRest17 : Prop :=
  ∀ π X ξ (pre : List Tm) R r s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = false →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = some s →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → ¬ (mi π = .one ∧ R = π) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ ((∃ c, π = .Om c) ∧ dom R = .omega) →
    ¬ (mi π = .one ∧ dom R = .omega ∧ s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))) →
    ¬ (mi π = .one ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big σ ∧ IsTgt σ ∧
      Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π = .one ∧ ∃ (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big π ∧ R ≠ π ∧
      PSpine π R ∧ Lt (.Psi .zero π (pred X)) R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), R = .K m ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ R = π ∧
      s = .app π (.psi0 π) pre π (info π).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ dom R = .omega ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big σ ∧ IsTgt σ ∧ Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    LadL s

theorem succAppRest16_of (h : SuccAppRest17) : SuccAppRest16 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
    hn14
  by_cases hc : mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero
  · obtain ⟨hmi, m, rest, hsumY, hdR, hcan, hRK, hksp, hk0, hse⟩ := hc
    have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h'⟩ | ⟨h', -, -⟩
      · exact h'
      · exact absurd hmi h'
    subst hξ0
    have C := mctx_succ ht hs hval
    by_cases hlt : ltB (.K m) π = false
    · refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero π X) = .omega := by
        show (info (.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      rw [← he]
      exact lbi_seed_K_nonreg ht hd' hs C.hw0 hmi hsumY hdR hlt hcan hRK hksp hk0 (he.trans hse) n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info R).seq.dom = .big (.K m) from hdR, hlt', ↓reduceIte] at hd
      cases hd
  by_cases hc' : mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero
  · obtain ⟨hmi, hξπ, m, rest, hsumY, hdR, hcan, hRK, hksp, hk0, hse⟩ := hc'
    obtain ⟨hmiξ, hξ0, hπ, hy₁⟩ := seedM_facts ht hs hval hξ hmi
    by_cases hlt : ltB (.K m) π = false
    · refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero π X) = .omega := by
        show (info (.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      rw [← he]
      exact lbi_seedM_K_nonreg ht hd' hs hy₁ hξ0 hmiξ hξπ hπ hsumY hdR hlt hcan hRK hksp hk0 (he.trans hse) n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info R).seq.dom = .big (.K m) from hdR, hlt', ↓reduceIte] at hd
      cases hd
  exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
    hn14 hc hc'

/-- 全体の帰着（種つきの K の正準な塔の非正則な対角化を証明した後の葉） -/
theorem ladderLB_of_leaves35 (hI : InnerLadRest) (hD : DiagRestGen7) (hS : SeedLimRest2)
    (hSA : SuccAppRest17) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves34 hI hD hS (succAppRest16_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
