import Compact.FS.LadKeepFr110

/-! Mahlo 添字の `K_m` の塔の一般形：`t = Ψ^0_π(X)`（`X` 後者、有効）、`mi π = pre ++ R :: rest`、`R` の共終数が `K_m`
（`m = lev π`）、列は `t[n] = Ψ^{pre ⊕ R[γ_n]}_π(X - 1)`、`γ_0 = P`、`γ_{n+1} = t[n]`（`idxT`）。`pre` の加数は任意で、
種 `P` は `0` か `K_m` で閉じた点。

* `cl_lt_idx`：`pre ⊕ R[γ] ≤ w < pre ⊕ R` なら `γ < Ψ^w_π(A)`（`γ` は `0` か閉じた点）。`R` の列の共終性 `SeqC` から、
  `w` の `K_m` についての前線に `γ` 以上の点がある。
* `KIdx`・`KIdx.facts`：塔の文脈と閉じた形。`KIdx.lbi`：段の梯子から塔の梯子。 -/

namespace RTKA.Fund

open Tm W

/-- `pre ⊕ R[γ] ≤ w < pre ⊕ R`（`R` の共終数は `K_m`、`γ` は `0` か `K_m` で閉じた点）なら `γ < Ψ^w_π(A)` -/
theorem cl_lt_idx {m : Nat} {π A w R γ : Tm} {pre : List Tm} (hπt : IsTgt π) (hπO : ∀ c, π ≠ .Om c)
    (hl : lev π = m) (hN : NFL (pre ++ [R])) (hdR : dom R = .big (.K m)) (hw : WNF (.Psi w π A))
    (hγF : WNF γ) (hγK : Lt γ (.K m)) (hγ : γ = .zero ∨ Cl (.K m) γ)
    (h1 : Le (oadd (ofSummands pre) ((info R).seq.big γ)) w) (h2 : Lt w (oadd (ofSummands pre) R)) :
    Lt γ (.Psi w π A) := by
  rcases hγ with rfl | hcl
  · exact zero_lt (by intro e; cases e)
  have hP := hw.psi
  have hπF := hP.piF
  have hwF := hP.xiF
  have hm : 1 ≤ m := hl ▸ lev_posY hπF (IsTgt.ne_zero hπt)
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : Lt π (.K m) := (lt_K_iffY hπF hm).mpr (Nat.le_of_eq hl)
  have hRF : WNF R := (hN.1 R (List.mem_append_right _ (List.mem_singleton_self _))).1
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hxF := ((seqI_dom_big hRF hdR).1.good.1 γ hγF hγK).1
  refine Classical.byContradiction fun hn => ?_
  have hyγ : Le (.Psi w π A) γ := le_of_not_ltY hγF hw hn
  obtain ⟨z', hz', hz'R, hsub, hle⟩ := lt_oadd_split hN hwF h2
  have hfr : ∀ f, f ∈ fr (.K m) z' → Lt f γ := by
    intro f hf
    have hfz : f ∈ fr (.K m) w := by
      obtain ⟨u, hu, hfu⟩ := (mem_fr_iff hz').mp hf
      exact (mem_fr_iff hwF).mpr ⟨u, hsub u hu, hfu⟩
    have hfF := hwF.of_mem_subs (fr_spec hfz).1
    by_cases hfτ : Lt f π
    · exact lt_of_lt_of_leY hfF hw hγF (FWOrder.k2s hw f (fr_of_fr hKF hπF (Or.inr hπK) hwF hfz hfτ)) hyγ
    · exfalso
      have hfC : inC f (mi π) π = true := fr_of_inC w (fun v hv hn hwτ => hn (lt_transY
        (hwF.of_mem_subs hv) hπF hKF hwτ hπK)) hP.mC f hfz
      have := not_lt_K_of_inC_mi hπF hπt hπO f hfF hfC (le_of_not_ltY hfF hπF hfτ)
      rw [hl] at this
      exact this (fr_spec hfz).2
  have hC := seqC_all _ hRF
  unfold SeqC at hC
  rw [show (info R).seq.dom = .big (.K m) from hdR] at hC
  have h3 := hC z' γ hz' hz'R hγF hγK hcl hfr
  exact not_lt_of_leY (wnf_oadd hpreF hxF) hwF h1
    (lt_of_le_of_ltY hwF (wnf_oadd hpreF hz') (wnf_oadd hpreF hxF) hle (oadd_lt_oadd hpreF hz' hxF h3))

/-- `K_m` の添字の塔の文脈 -/
structure KIdx (m : Nat) (π X P R : Tm) (pre rest : List Tm) : Prop where
  ht : WNF (.Psi .zero π X)
  hs : isSucc X = true
  hval : validR π (pred X) = true
  hmi : mi π ≠ .one
  hsum : summands (mi π) = pre ++ R :: rest
  hdR : dom R = .big (.K m)
  hlt : ltB (.K m) π = false
  hPF : WNF P
  hPπ : Lt P π
  hPcl : P = .zero ∨ Cl (.K m) P
  he : (info (.Psi .zero π X)).seq = .app π (.idx π (pred X)) pre R (info R).seq P .zero

namespace KIdx

variable {m : Nat} {π X P R : Tm} {pre rest : List Tm}

/-- 塔 -/
abbrev γ (_ : KIdx m π X P R pre rest) : Nat → Tm := idxT π (pred X) pre (info R).seq P

theorem hπO (H : KIdx m π X P R pre rest) : ∀ c, π ≠ .Om c := fun c e => H.hmi (by rw [e]; rfl)

theorem ctx (H : KIdx m π X P R pre rest) : MCtx π X π (pred X) (mi π) (fun _ _ => False) :=
  mctx_succ H.ht H.hs H.hval

theorem hRm (H : KIdx m π X P R pre rest) : R ∈ summands (mi π) := by
  rw [H.hsum]
  exact List.mem_append_right _ List.mem_cons_self

theorem hRF (H : KIdx m π X P R pre rest) : WNF R := H.ctx.hμF.of_mem_subs (mem_subs_of_mem_summands H.hRm)

theorem hU (H : KIdx m π X P R pre rest) : BigUB R (.K m) (info R).seq := (seqI_dom_big H.hRF H.hdR).1

theorem hKF (H : KIdx m π X P R pre rest) : WNF (.K m) := H.hU.hσF

theorem hm (H : KIdx m π X P R pre rest) : 1 ≤ m := H.hKF.k

theorem hnl (H : KIdx m π X P R pre rest) : ¬ Lt (.K m) π := fun h => by
  have := H.hlt
  rw [ltB_iff.mpr h] at this
  cases this

theorem hπK (H : KIdx m π X P R pre rest) : Lt π (.K m) := H.ctx.τK m H.hm H.hnl

theorem hN (H : KIdx m π X P R pre rest) : NFL (pre ++ R :: rest) := H.hsum ▸ nfl_summands H.ctx.hμF

theorem hN1 (H : KIdx m π X P R pre rest) : NFL (pre ++ [R]) := by
  have h := H.hN
  rw [show pre ++ R :: rest = (pre ++ [R]) ++ rest by simp] at h
  exact nfl_append_left h

theorem hRp (H : KIdx m π X P R pre rest) : isPrincipal R = true :=
  (H.hN.1 R (List.mem_append_right _ List.mem_cons_self)).2

theorem idxG (H : KIdx m π X P R pre rest) : IdxG π (pred X) (mi π) P pre rest R := by
  have C := H.ctx
  have hπF := C.hπF
  exact {
    hv := C.hv
    hYF := C.hYF
    hYC := C.hYC
    hτY := C.hτY
    hμF := C.hμF
    hsum := H.hsum
    hμY := C.hμY H.hmi
    hμm := C.hμm
    hμ1 := C.hμ1
    hμ2 := C.hμ2
    hPF := H.hPF
    hPR := lt_of_lt_of_leY H.hPF hπF H.hRF H.hPπ
      (le_transY hπF H.hKF H.hRF (Or.inr H.hπK) H.hU.hσle)
    hPτ := H.hPπ }

theorem bigInv (H : KIdx m π X P R pre rest) : BigInv R (.K m) (info R).seq := by
  have hI := seqI_all R H.hRF
  unfold SeqI at hI
  rw [show (info R).seq.dom = .big (.K m) from H.hdR] at hI
  exact ⟨hI.1.1, hI.2.1 H.hRp⟩

theorem facts (H : KIdx m π X P R pre rest) :
    lev π = m ∧ (∀ k, WNF (H.γ k) ∧ Lt (H.γ k) π) ∧ ∀ n, (info (.Psi .zero π X)).seq.nat n = H.γ (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := idx_K_data H.ctx H.idxG H.hdR H.hlt H.bigInv H.hPπ
  exact ⟨h1, h2, fun n => by rw [H.he]; exact h3 n⟩

theorem hl (H : KIdx m π X P R pre rest) : lev π = m := H.facts.1
theorem hγF (H : KIdx m π X P R pre rest) (k : Nat) : WNF (H.γ k) := (H.facts.2.1 k).1
theorem hγπ (H : KIdx m π X P R pre rest) (k : Nat) : Lt (H.γ k) π := (H.facts.2.1 k).2
theorem hγK (H : KIdx m π X P R pre rest) (k : Nat) : Lt (H.γ k) (.K m) :=
  lt_transY (H.hγF k) H.ctx.hπF H.hKF (H.hγπ k) H.hπK

theorem hpreF (H : KIdx m π X P R pre rest) : WNF (ofSummands pre) := H.idxG.hpreF

theorem hxF (H : KIdx m π X P R pre rest) (k : Nat) : WNF ((info R).seq.big (H.γ k)) :=
  (H.hU.good.1 _ (H.hγF k) (H.hγK k)).1
theorem hxR (H : KIdx m π X P R pre rest) (k : Nat) : Lt ((info R).seq.big (H.γ k)) R :=
  (H.hU.good.1 _ (H.hγF k) (H.hγK k)).2

theorem γ_succ (H : KIdx m π X P R pre rest) (k : Nat) :
    H.γ (k + 1) = .Psi (oadd (ofSummands pre) ((info R).seq.big (H.γ k))) π (pred X) := by
  show Tm.Psi (approx pre .zero ((info R).seq.big (H.γ k))) π (pred X) = _
  rw [approx_zero_eq (H.hxF k)]

theorem hzT (H : KIdx m π X P R pre rest) (k : Nat) :
    Lt (oadd (ofSummands pre) ((info R).seq.big (H.γ k))) (oadd (ofSummands pre) R) :=
  oadd_lt_oadd H.hpreF (H.hxF k) H.hRF (H.hxR k)

theorem γ_cl (H : KIdx m π X P R pre rest) (k : Nat) : H.γ k = .zero ∨ Cl (.K m) (H.γ k) := by
  cases k with
  | zero => exact H.hPcl
  | succ k =>
    refine Or.inr ?_
    have hF := H.hγF (k + 1)
    rw [H.γ_succ k] at hF ⊢
    have h := Cl_K_psi hF H.hπO
    rwa [H.hl] at h

theorem mono (H : KIdx m π X P R pre rest) (k : Nat) : Lt (H.γ k) (H.γ (k + 1)) := by
  rw [H.γ_succ k]
  have hF := H.hγF (k + 1)
  rw [H.γ_succ k] at hF
  exact cl_lt_idx H.ht.psi.tgt H.hπO H.hl H.hN1 H.hdR hF (H.hγF k) (H.hγK k) (H.γ_cl k) (Or.inl rfl) (H.hzT k)

theorem xmono (H : KIdx m π X P R pre rest) (k : Nat) :
    Lt ((info R).seq.big (H.γ k)) ((info R).seq.big (H.γ (k + 1))) :=
  H.hU.good.2 _ _ (H.hγF k) (H.hγF (k + 1)) (H.mono k) (H.hγK (k + 1))

/-- 塔の元の閉包：`d` が `π` の前線と `γ_n` より大きければ、添字 `pre ⊕ R[γ_n]` は `C(X - 1, d)` に入る -/
theorem idx_inC (H : KIdx m π X P R pre rest) (k : Nat) {d : Tm} (hd : WNF d)
    (hu : ∀ u, u ∈ summands (mi π) → inC u (pred X) d = true) (hγ : Lt (H.γ k) d) :
    inC (oadd (ofSummands pre) ((info R).seq.big (H.γ k))) (pred X) d = true := by
  have hYF := H.ctx.hYF
  have hKY : Le (.K m) (pred X) := by
    have h1 := le_ofSummands_of_mem (nfl_summands H.ctx.hμF) H.hRm
    rw [ofSummands_summands _ H.ctx.hμF] at h1
    exact le_transY H.hKF H.hRF hYF H.hU.hσle (le_transY H.hRF H.ctx.hμF hYF h1 (H.ctx.hμY H.hmi))
  have hY0 : Lt .zero (pred X) := lt_of_lt_of_leY WNF.zero H.hKF hYF (zero_lt (by intro e; cases e)) hKY
  refine inC_oadd H.hpreF (H.hxF k) ((inC_ofSummands pre).mpr fun u h => hu u ?_) ?_
  · rw [H.hsum]
    exact List.mem_append_left _ h
  · exact H.hU.ub (pred X) d _ hYF hd (H.hγF k) (H.hγK k) hY0 (bigOK_none rfl) (hu R H.hRm)
      (WFY.inC_of_ltY _ (H.hγF k) hd hγ)

/-- 塔の梯子：最初の段 `LBI P t[0]` と、`R` の列に沿った段の写し `LBI γ_n γ_{n+1} → LBI R[γ_n] R[γ_{n+1}]` から -/
theorem lbi (H : KIdx m π X P R pre rest) (hd : dom (.Psi .zero π X) = .omega) (hL0 : LBI (H.γ 0) (H.γ 1))
    (hIn : ∀ n, LBI (H.γ n) (H.γ (n + 1)) → LBI ((info R).seq.big (H.γ n)) ((info R).seq.big (H.γ (n + 1)))) :
    ∀ n, LBI (H.γ n) (H.γ (n + 1)) := by
  intro n
  induction n with
  | zero => exact hL0
  | succ n ih =>
    have hyF := H.hγF (n + 1)
    have hy'F := H.hγF (n + 1 + 1)
    have hge := ge_of_last H.hN1 H.hRF (H.hxF (n + 1)) (H.hxR (n + 1))
    have hL := lbi_oadd_pre (nfl_append_left H.hN1) (H.hxF n) (H.hxF (n + 1)) (Or.inr (H.xmono n)) hge (hIn n ih)
    have hR : RegLB (H.γ (n + 1)) (H.γ (n + 1 + 1)) := by
      intro w hw hreg h1 h2
      rw [← H.facts.2.2 n] at h1 ⊢
      rw [← H.facts.2.2 (n + 1)] at h2
      exact lt_base_of_interval H.ht hd n hw hreg h1 h2
    have hyd : ∀ d, WNF d → Lt (H.γ (n + 1)) d → ∀ u, u ∈ summands (mi π) → inC u (pred X) d = true := by
      intro d hdF hyd u hu
      have hyF' := hyF
      rw [H.γ_succ n] at hyF' hyd
      exact inC_mi_summand H.ht H.hs H.hval hu hyF' (fun w hw => FWOrder.k2t hyF' w hw) hdF hyd
    have hz'C : ∀ d, WNF d → Lt (H.γ (n + 1)) d →
        inC (oadd (ofSummands pre) ((info R).seq.big (H.γ (n + 1)))) (pred X) d = true := fun d hdF hy =>
      H.idx_inC (n + 1) hdF (hyd d hdF hy) hy
    have hz'F := wnf_oadd H.hpreF (H.hxF (n + 1))
    have hz'0 : oadd (ofSummands pre) ((info R).seq.big (H.γ (n + 1))) ≠ .zero := by
      have h := approx_pos H.hpreF (H.hxF (n + 1)) WNF.zero (ne_zero_of_lt (H.xmono n))
      rw [approx_zero_eq (H.hxF (n + 1))] at h
      exact ne_zero_of_lt h
    suffices h : LBI (.Psi (oadd (ofSummands pre) ((info R).seq.big (H.γ n))) π (pred X))
        (.Psi (oadd (ofSummands pre) ((info R).seq.big (H.γ (n + 1)))) π (pred X)) by
      rwa [← H.γ_succ (n + 1), ← H.γ_succ n] at h
    have hR' : RegLB (.Psi (oadd (ofSummands pre) ((info R).seq.big (H.γ n))) π (pred X))
        (.Psi (oadd (ofSummands pre) ((info R).seq.big (H.γ (n + 1)))) π (pred X)) := by
      rwa [← H.γ_succ (n + 1), ← H.γ_succ n]
    replace hz'C : ∀ d, WNF d → Lt (.Psi (oadd (ofSummands pre) ((info R).seq.big (H.γ n))) π (pred X)) d →
        inC (oadd (ofSummands pre) ((info R).seq.big (H.γ (n + 1)))) (pred X) d = true := fun d hdF hy =>
      hz'C d hdF (by rwa [← H.γ_succ n] at hy)
    clear hR
    have hR := hR'
    rw [H.γ_succ (n + 1)] at hy'F
    rw [H.γ_succ n] at hyF
    refine lbi_idx_core hyF hy'F H.hπO hz'0 hR hz'C (idxC4_gen hyF) (idx_top_at hyF hL hz'F ?_)
    intro w hwF hzw hwz
    have hwT := lt_transY hwF.psi.xiF hz'F (wnf_oadd H.hpreF H.hRF) hwz (H.hzT (n + 1))
    exact H.idx_inC n hwF (fun u hu => inC_mi_at H.ht H.hs H.hval hu hwF)
      (cl_lt_idx H.ht.psi.tgt H.hπO H.hl H.hN1 H.hdR hwF (H.hγF n) (H.hγK n) (H.γ_cl n) hzw hwT)

/-- 種の段：`mi π` が後者で `P = Ψ^{mi π - 1}_π(X - 1)` のとき `LBI P t[0]`（鎖の端の添字は `(mi π - 1, z_0]` に入れず空） -/
theorem seed_lbi (H : KIdx m π X P R pre rest) (hd : dom (.Psi .zero π X) = .omega) (hr : rest ≠ [])
    (hP : P = .Psi (pred (mi π)) π (pred X)) : LBI (H.γ 0) (H.γ 1) := by
  have C := H.ctx
  have hPF := H.hPF
  have hy'F := H.hγF 1
  have hz'F := wnf_oadd H.hpreF (H.hxF 0)
  have hy't : Lt (H.γ 1) (.Psi .zero π X) := by
    rw [← H.facts.2.2 0]
    exact ((seqI_dom_nat H.ht hd).1.good 0).2.1
  have hz'0 : oadd (ofSummands pre) ((info R).seq.big (H.γ 0)) ≠ .zero := by
    intro e
    have h0 : (info R).seq.big (H.γ 0) = .zero := by
      have h1 := le_oadd_right H.hpreF (H.hxF 0)
      rw [e] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (not_lt_zero _)
    have h := H.hU.good.2 .zero (H.γ 0) WNF.zero (H.hγF 0) (by
      show Lt .zero P
      rw [hP]
      exact zero_lt (by intro e; cases e)) (H.hγK 0)
    rw [h0] at h
    exact not_lt_zero _ h
  have hz'C : ∀ d, WNF d → Lt P d →
      inC (oadd (ofSummands pre) ((info R).seq.big (H.γ 0))) (pred X) d = true := fun d hdF hy => by
    refine H.idx_inC 0 hdF (fun u hu => ?_) hy
    rw [hP] at hPF hy
    exact inC_mi_summand H.ht H.hs H.hval hu hPF (fun w hw => FWOrder.k2t hPF w hw) hdF hy
  have hpF := wnf_pred C.hμF
  have hle : Le (oadd (ofSummands pre) R) (pred (mi π)) := by
    refine top_le (rest := rest.dropLast) hpF ?_
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands C.hμF) x (List.dropLast_subset _ hx), H.hsum,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil hr]
  have hzl := lt_of_lt_of_leY hz'F (wnf_oadd H.hpreF H.hRF) hpF (H.hzT 0) hle
  have hzP := H.hγF 0
  rw [H.γ_succ 0] at hy'F hy't ⊢
  show LBI P _
  generalize hz : oadd (ofSummands pre) ((info R).seq.big (H.γ 0)) = z' at *
  subst hP
  refine lbi_idx_core hPF hy'F H.hπO hz'0 ?_ hz'C (idxC4_gen hPF) ?_
  · exact regLB_seed H.ht H.hs C.hw0 hPF (fun u hu hX => xm_subs_mi (xm_subs_pred hu hX) hX) hy'F hy't
  · intro ζ₀ hk _ h1 h2
    have hζF := hk.psi.xiF
    exact absurd (lt_transY hz'F hpF hζF hzl h1) (not_lt_of_leY hζF hz'F h2)

end KIdx

/-! ### 底 `K_m[γ]` の吸収と、背骨の段 -/

/-- 階 `m` の目標への崩壊は `K_m` の底を吸収する -/
theorem oadd_base_psi {m : Nat} {s ρ a : Tm} (hF : WNF (.Psi s ρ a)) (hl : lev ρ = m) :
    oadd (base (.K m)) (.Psi s ρ a) = .Psi s ρ a := by
  by_cases hm1 : m ≤ 1
  · have e : base (.K m) = .zero := by simp [base, hm1]
    rw [e]
    exact zero_oadd hF
  · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
    rw [e]
    exact oadd_absorb rfl (WNF.K' (by omega)) hF rfl (bot_ltY rfl (by simp [lev]; omega) rfl rfl hF)

/-- `K_m` を底にした背骨 `R` の段の写し：`LBI ξ η → LBI R[ξ] R[η]`（`ξ < η < K_m` は崩壊の節点で `η` は閉じた点、
    `S` の元は `[ξ, η]` にない） -/
theorem inner_stepK {m : Nat} {R ξ η : Tm} (hm : 1 ≤ m) (hsp : PSpine (.K m) R) (hRF : WNF R)
    (S : Tm → Prop) (hSF : ∀ v, S v → WNF v) (hSsub : ∀ v u, S v → u ∈ subs v → S u) (hRS : S R)
    (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η) (hηK : Lt η (.K m))
    (hξb : (info (.K m)).seq.big ξ = ξ) (hηb : (info (.K m)).seq.big η = η)
    (hξsh : ∃ s ρ a, ξ = .Psi s ρ a) (hηsh : ∃ s ρ a, η = .Psi s ρ a) (hηcl : Cl (.K m) η)
    (hG0 : ∀ v, S v → Le ξ v → Le v η → False) (hfrR : ∀ f, f ∈ fr (.K m) R → Lt f η)
    (htw : ∀ u, u ∈ subs ξ → IsXM u → S u ∨ Lt u (.K m)) (hL : LBI ξ η) :
    LBI ((info R).seq.big ξ) ((info R).seq.big η) := by
  have hKF : WNF (.K m) := WNF.K' hm
  have hξp : isPrincipal ξ = true := by obtain ⟨s, ρ, a, e⟩ := hξsh; rw [e]; rfl
  have hηp : isPrincipal η = true := by obtain ⟨s, ρ, a, e⟩ := hηsh; rw [e]; rfl
  have hξ1 : ξ ≠ .one := by obtain ⟨s, ρ, a, e⟩ := hξsh; rw [e]; intro h; cases h
  have hξK := lt_transY hξF hηF hKF hξη hηK
  have SG := spine_gapK S hSF hSsub hm hξF hηF hξη hηK hξb hηb hξp hηp hξ1 hG0
  refine spine_lbiKp S hSsub hm hξF hηF hξη hηK hηb hηcl (Or.inr hηsh) (by rw [hξb, hηb]; exact hL)
    (Or.inr ⟨by rw [hξb]; exact hξp, by rw [hξb]; exact hξ1⟩) ?_ R hsp hRS hRF hfrR
  intro τ Y hsp' hS' hRF'
  have hG := (SG _ hsp' hS' hRF').1
  have hdom' := hsp'.domBigK
  obtain ⟨-, -, hKy, hyF, -, -⟩ := psi_level_loK hRF' hdom' hξF hξK
  obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF' hdom' hηF hηK
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs ξ)
    (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | hρ
  · exact hG ρ (hSsub _ _ hS' hρ) (Or.inr h1) h2
  · rcases htw ρ hρ hreg with h | h
    · exact hG ρ h (Or.inr h1) h2
    · exact Lt.asymmY hyF hρF h1 (lt_transY hρF hKF hyF h hKy)

/-- 背骨の最初の段（`ξ = 0`） -/
theorem inner_step0K {m : Nat} {R η : Tm} (hm : 1 ≤ m) (hsp : PSpine (.K m) R) (hRF : WNF R)
    (hηF : WNF η) (hηK : Lt η (.K m)) (hηb : (info (.K m)).seq.big η = η)
    (hηsh : ∃ s ρ a, η = .Psi s ρ a) (hηcl : Cl (.K m) η) (hfrR : ∀ f, f ∈ fr (.K m) R → Lt f η) :
    LBI ((info R).seq.big .zero) ((info R).seq.big η) := by
  have hK0 : Lt .zero (.K m) := zero_lt (by intro e; cases e)
  have h0η : Lt .zero η := by obtain ⟨s, ρ, a, e⟩ := hηsh; rw [e]; exact zero_lt (by intro e; cases e)
  refine spine_lbiKp (fun _ => True) (fun _ _ _ _ => trivial) hm WNF.zero hηF h0η hηK hηb hηcl (Or.inr hηsh)
    (by rw [info_K_big, oadd_zero, hηb]; exact lbi_baseK hm hηF hηK)
    (by rw [info_K_big, oadd_zero]; exact base_K_cases m) ?_ R hsp trivial hRF hfrR
  intro τ Y hsp' _ hRF'
  have hdom' := hsp'.domBigK
  obtain ⟨-, -, -, hyF, -, hRG'⟩ := psi_level_loK hRF' hdom' WNF.zero hK0
  obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_loK hRF' hdom' hηF hηK
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs .zero) (tgtInv_big _ _)
    fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | hρ
  · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
    exact Lt.asymmY hyF hρF h1 (hRG' _ WNF.zero hK0 ρ hρ hρR.ne hρR)
  · rw [subs_zero_eq hρ] at hreg
    exact not_xm_zero hreg

end RTKA.Fund
