import Compact.FS.LadKeepFr111

/-! 葉 `SuccIdxRest14` を、`mi π` が後者で種つき、`π` 以上の最後の加数 `R` が ω 型の場合（`SuccIdxRest15`）だけに狭める。

* `summand_big_K`：`mi π` の加数 `R` の共終数が `π` 以上の正則項 `σ` なら、`σ = K_m`（`m = lev π`）で、`R = K_m` か
  `K_m` を底にした背骨（`π = Ξ_m(K_m⁺)` を除く）。
* `KIdx.inner`：段の写し（`R = K_m` は底の吸収、背骨は `inner_stepK`・`inner_step0K`）。
* `succIdxRest14_of`・`ladderLB_of_leaves234`。 -/

namespace RTKA.Fund

open Tm W

/-- `C(mi π, π)` の元で `π` 以上のものは `K_{lev π}` 以上 -/
theorem ge_K_of_inC_mi {π u : Tm} (hπF : WNF π) (hπt : IsTgt π) (hπO : ∀ c, π ≠ .Om c) (hu : WNF u)
    (hC : inC u (mi π) π = true) (h : Le π u) : Le (.K (lev π)) u :=
  le_of_not_ltY hu (WNF.K' (lev_posY hπF (IsTgt.ne_zero hπt))) (not_lt_K_of_inC_mi hπF hπt hπO u hu hC h)

/-- `Ξ_m(K_m⁺)` でない `Ω` 以外の目標の添字の上限は `K_m⁺` でない -/
theorem mi_ne_succK {π : Tm} (hπF : WNF π) (hπt : IsTgt π) (hπO : ∀ c, π ≠ .Om c)
    (hπS : ∀ m, π ≠ .Xi m (succK m)) : mi π ≠ succK (lev π) := by
  intro e
  rcases hπt with ⟨c, h, -⟩ | ⟨n, q, h⟩ | ⟨ζ, κ, b, h, -⟩
  · exact hπO c h
  · subst h
    have e' : q = succK n := e
    exact hπS n (by rw [e'])
  · subst h
    have e' : ζ = succK (lev κ) := e
    have h1 : Lt ζ (mi κ) := hπF.psi.mlt
    have hκF := hπF.psi.piF
    have h2 := mi_le_succK κ hκF hπF.psi.tgt
    rw [e'] at h1
    exact not_lt_of_leY (WFY.WNF.mi hκF) (e' ▸ hπF.psi.xiF) h2 h1

/-- `mi π` の加数 `R` の共終数が `π` 以上の正則項 `σ` なら `σ = K_m`、`R` は `K_m` か `K_m` を底にした背骨 -/
theorem summand_big_K {π X R σ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hπO : ∀ c, π ≠ .Om c) (hπS : ∀ m, π ≠ .Xi m (succK m))
    (hRm : R ∈ summands (mi π)) (hdR : dom R = .big σ) (hσ : ¬ Lt σ π) :
    σ = .K (lev π) ∧ (R = .K (lev π) ∨ PSpine (.K (lev π)) R) := by
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have hm : 1 ≤ lev π := lev_posY hπF (IsTgt.ne_zero hπt)
  have hKF := WNF.K' hm
  have hSF := WNF.succK hm
  have hπK : Lt π (.K (lev π)) := (lt_K_iffY hπF hm).mpr (Nat.le_refl _)
  have hRN := (nfl_summands hμF).1 R hRm
  have hRF := hRN.1
  obtain ⟨hU, -⟩ := seqI_dom_big hRF hdR
  have hσF := hU.hσF
  have hRC : inC R (mi π) π = true := inC_of_mem_summands hμF C.hμ2 hRm
  have hσC : inC σ (mi π) π = true := hU.hσC _ _ hμF hπF hRC
  have hKσ : Le (.K (lev π)) σ := ge_K_of_inC_mi hπF hπt hπO hσF hσC (le_of_not_ltY hσF hπF hσ)
  have hKR : Le (.K (lev π)) R := le_transY hKF hσF hRF hKσ hU.hσle
  have hRμ : Le R (mi π) := summand_le hμF hRm
  have hμS : Le (mi π) (succK (lev π)) := mi_le_succK π hπF hπt
  have hdK : dom (.K (lev π)) = .big (.K (lev π)) := rfl
  rcases hKR with e | hKR
  · rw [← e, hdK] at hdR
    cases hdR
    exact ⟨rfl, Or.inl e.symm⟩
  · have hRS : Lt R (succK (lev π)) := by
      rcases le_transY hRF hμF hSF hRμ hμS with e | h
      · exfalso
        have hμe : mi π = succK (lev π) := by
          rcases hμS with h | h
          · exact h
          · rw [e] at hRμ
            exact absurd h (not_lt_of_leY hSF hμF hRμ)
        exact mi_ne_succK hπF hπt hπO hπS hμe
      · exact h
    obtain ⟨W, hW⟩ := xiChain_of_tgt π hπF hπt hπO
    have hWF := hW.wnf hπF
    have hπW := hW.le hπF
    have hWK : Lt (.Xi (lev π) W) (.K (lev π)) := (lt_K_iffY hWF hm).mpr (Nat.le_refl _)
    have hRCK : inC R (mi π) (.K (lev π)) = true :=
      inC_of_mem_summands hμF (C.hμσ _ hKF (Or.inr hπK)) hRm
    have hgood : ∀ f, f ∈ fr (.K (lev π)) R → Lt f (.Xi (lev π) W) := by
      intro f hf
      have hfF := hRF.of_mem_subs (fr_spec hf).1
      refine lt_of_lt_of_leY hfF hπF hWF ?_ hπW
      refine Classical.byContradiction fun hfπ => ?_
      have hfC : inC f (mi π) π = true := fr_of_inC R (fun v hv hn hvπ => hn (lt_transY
        (hRF.of_mem_subs hv) hπF hKF hvπ hπK)) hRC f hf
      exact not_lt_K_of_inC_mi hπF hπt hπO f hfF hfC (le_of_not_ltY hfF hπF hfπ) (fr_spec hf).2
    obtain ⟨h1, h2⟩ := ksp_classify hm hWF hμF hμS R.size R σ (Nat.le_refl _) hRF hRN.2 hKR hRS hRCK hgood hdR
      (le_transY hWF hKF hσF (Or.inr hWK) hKσ)
    exact ⟨h1, Or.inr h2⟩

namespace KIdx

variable {m : Nat} {π X P R : Tm} {pre rest : List Tm}

/-- `K_m` の底の吸収 -/
theorem absorb (H : KIdx m π X P R pre rest) (hP : P = .zero ∨ ∃ s a, P = .Psi s π a) (k : Nat) :
    H.γ k = .zero ∨ (info (.K m)).seq.big (H.γ k) = H.γ k := by
  cases k with
  | zero =>
    rcases hP with h | ⟨s, a, h⟩
    · exact Or.inl h
    · refine Or.inr ?_
      show (info (.K m)).seq.big P = P
      have hPF := H.hPF
      rw [h] at hPF ⊢
      exact oadd_base_psi hPF H.hl
  | succ k =>
    refine Or.inr ?_
    have hF := H.hγF (k + 1)
    rw [H.γ_succ k] at hF ⊢
    exact oadd_base_psi hF H.hl

theorem shape (H : KIdx m π X P R pre rest) (k : Nat) : ∃ s ρ a, H.γ (k + 1) = .Psi s ρ a :=
  ⟨_, _, _, H.γ_succ k⟩

/-- 段の写し -/
theorem inner (H : KIdx m π X P R pre rest) (hd : dom (.Psi .zero π X) = .omega)
    (hR : R = .K m ∨ PSpine (.K m) R)
    (hP : P = .zero ∨ (P = .Psi (pred (mi π)) π (pred X))) :
    ∀ n, LBI (H.γ n) (H.γ (n + 1)) → LBI ((info R).seq.big (H.γ n)) ((info R).seq.big (H.γ (n + 1))) := by
  intro n hL
  have hP' : P = .zero ∨ ∃ s a, P = .Psi s π a := by
    rcases hP with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_, _, h⟩
  have hηb : (info (.K m)).seq.big (H.γ (n + 1)) = H.γ (n + 1) := by
    rcases H.absorb hP' (n + 1) with h | h
    · obtain ⟨s, ρ, a, e⟩ := H.shape n
      rw [e] at h
      cases h
    · exact h
  have hηcl : Cl (.K m) (H.γ (n + 1)) := by
    rcases H.γ_cl (n + 1) with h | h
    · obtain ⟨s, ρ, a, e⟩ := H.shape n
      rw [e] at h
      cases h
    · exact h
  have hm := H.hm
  have hπF := H.ctx.hπF
  have hI := seqI_dom_nat H.ht hd
  have htn : ∀ k, H.γ (k + 1) = (info (.Psi .zero π X)).seq.nat k := fun k => (H.facts.2.2 k).symm
  by_cases hγ0 : H.γ n = .zero
  · rw [hγ0]
    rcases hR with rfl | hsp
    · rw [info_K_big, oadd_zero, hηb]
      exact lbi_baseK hm (H.hγF _) (H.hγK _)
    · refine inner_step0K hm hsp H.hRF (H.hγF _) (H.hγK _) hηb (H.shape n) hηcl fun f hf => ?_
      exact frlt n f hf
  · have hξb : (info (.K m)).seq.big (H.γ n) = H.γ n := (H.absorb hP' n).resolve_left hγ0
    rcases hR with rfl | hsp
    · rw [hξb, hηb]
      exact hL
    · have hξsh : ∃ s ρ a, H.γ n = .Psi s ρ a := by
        cases n with
        | zero =>
          rcases hP' with h | ⟨s, a, h⟩
          · exact absurd h hγ0
          · exact ⟨s, π, a, h⟩
        | succ n => exact H.shape n
      have hRs : R ∈ subs (.Psi .zero π X) :=
        subs_psi_p (subs_mi_of_tgt H.hπO H.ht.psi.tgt (mem_subs_of_mem_summands H.hRm))
      refine inner_stepK hm hsp H.hRF (· ∈ subs (.Psi .zero π X)) (fun v hv => H.ht.of_mem_subs hv)
        (fun v u hv hu => subs_trans hv hu) hRs (H.hγF _) (H.hγF _) (H.mono n) (H.hγK _) hξb hηb hξsh (H.shape n) hηcl
        ?_ (frlt n) (htw n hsp hP) hL
      -- `t` の部分項は区間にない
      intro v hv h1 h2
      have hvF := H.ht.of_mem_subs hv
      have hvt : Lt v (.Psi .zero π X) := by
        rw [htn n] at h2
        exact lt_of_le_of_ltY hvF (hI.1.good n).1 H.ht h2 (hI.1.good n).2.1
      cases n with
      | zero =>
        rcases hP with h | h
        · exact hγ0 h
        · have hPF := H.hPF
          have h1' : Le P v := h1
          have hle0 : Le (.Psi .zero π (pred X)) (.Psi (pred (mi π)) π (pred X)) := by
            by_cases hξ0 : pred (mi π) = .zero
            · rw [hξ0]
              exact Or.inl rfl
            · exact Or.inr (psi0_lt_idx H.ctx.hw0 (h ▸ hPF) hξ0)
          have hG := gp_succ H.ht H.hs H.ctx.hw0 (h ▸ hPF) rfl hle0
          rw [h] at h1' hPF
          exact not_lt_of_leY hPF hvF h1' (hG v hv hvt.ne hvt)
      | succ n =>
        rw [htn n] at h1
        exact not_lt_of_leY (hI.1.good n).1 hvF h1 (hI.2 n v hv hvt.ne hvt)
where
  frlt {m : Nat} {π X P R : Tm} {pre rest : List Tm} {H : KIdx m π X P R pre rest} (n : Nat) :
      ∀ f, f ∈ fr (.K m) R → Lt f (H.γ (n + 1)) := by
    intro f hf
    have hπF := H.ctx.hπF
    have hRC : inC R (mi π) π = true := inC_of_mem_summands H.ctx.hμF H.ctx.hμ2 H.hRm
    have hfF := H.hRF.of_mem_subs (fr_spec hf).1
    have hfπ : Lt f π := by
      refine Classical.byContradiction fun hfπ => ?_
      have hfC : inC f (mi π) π = true := fr_of_inC R (fun v hv hn hvπ => hn (lt_transY
        (H.hRF.of_mem_subs hv) hπF H.hKF hvπ H.hπK)) hRC f hf
      have h := not_lt_K_of_inC_mi hπF H.ht.psi.tgt H.hπO f hfF hfC (le_of_not_ltY hfF hπF hfπ)
      rw [H.hl] at h
      exact h (fr_spec hf).2
    have h1 : f ∈ fr π R := fr_of_fr H.hKF hπF (Or.inr H.hπK) H.hRF hf hfπ
    have h2 : f ∈ fr π (mi π) := (mem_fr_iff H.ctx.hμF).mpr ⟨R, H.hRm, h1⟩
    have hF := H.hγF (n + 1)
    rw [H.γ_succ n] at hF ⊢
    exact FWOrder.k2t hF f (fr_mi_sub H.ht.psi.tgt h2)
  htw {m : Nat} {π X P R : Tm} {pre rest : List Tm} {H : KIdx m π X P R pre rest} (n : Nat)
      (hsp : PSpine (.K m) R) (hP : P = .zero ∨ (P = .Psi (pred (mi π)) π (pred X))) :
      ∀ u, u ∈ subs (H.γ n) → IsXM u → u ∈ subs (.Psi .zero π X) ∨ Lt u (.K m) := by
    have hself : ∀ z, WNF (.Psi z π (pred X)) → Lt (.Psi z π (pred X)) (.K m) := fun z hz =>
      lt_transY hz H.ctx.hπF H.hKF (lt_psi_targetY hz) H.hπK
    have hμs : ∀ u, u ∈ subs (mi π) → IsXM u → u ∈ subs (.Psi .zero π X) := fun u hu hX =>
      subs_psi_p (xm_subs_mi hu hX)
    have hpsi : ∀ z u, WNF (.Psi z π (pred X)) → u ∈ subs (.Psi z π (pred X)) → IsXM u →
        (u ∈ subs z → u ∈ subs (.Psi .zero π X) ∨ Lt u (.K m)) →
        u ∈ subs (.Psi .zero π X) ∨ Lt u (.K m) := by
      intro z u hz hu hX hzu
      simp only [subs, List.mem_cons, List.mem_append] at hu
      rcases hu with e | (h | h) | h
      · rw [e]
        exact Or.inr (hself z hz)
      · exact hzu h
      · exact Or.inl (subs_psi_p h)
      · exact Or.inl (subs_psi_a (xm_subs_pred h hX))
    induction n with
    | zero =>
      intro u hu hX
      have hu' : u ∈ subs P := hu
      rcases hP with h | h
      · rw [h] at hu'
        rw [subs_zero_eq hu'] at hX
        exact absurd hX not_xm_zero
      · rw [h] at hu'
        exact hpsi _ u (h ▸ H.hPF) hu' hX fun h' => Or.inl (hμs u (xm_subs_pred h' hX) hX)
    | succ n ih =>
      intro u hu hX
      have hF := H.hγF (n + 1)
      rw [H.γ_succ n] at hF hu
      refine hpsi _ u hF hu hX fun h => ?_
      rcases xm_subs_oadd h hX with h | h
      · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands pre h hX
        exact Or.inl (hμs u (subs_trans (mem_subs_of_mem_summands (by
          rw [H.hsum]; exact List.mem_append_left _ hx)) hux) hX)
      · rcases spine_xm_subsK R hsp _ u (H.hγF n) h hX with h | h
        · exact Or.inl (hμs u (subs_trans (mem_subs_of_mem_summands H.hRm) h) hX)
        · exact ih u h hX

end KIdx

/-- `SuccIdxRest14` のうち、`mi π = pre ++ R :: rest` が後者で、`π` 以上の最後の加数 `R ∈ (K_m, K_m⁺)` が ω 型の場合
    （列は `Ψ^{pre ⊕ (R[n] # P)}_π(X - 1)`、`P = Ψ^{mi π - 1}_π(X - 1)`） -/
def SuccIdxRest15 : Prop :=
  ∀ π X (pre rest : List Tm) R, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    mi π ≠ .one → isSucc (mi π) = true → summands (mi π) = pre ++ R :: rest → rest ≠ [] →
    Lt (.K (lev π)) R → Lt R (succK (lev π)) → dom R = .omega → WNF (.Psi (pred (mi π)) π (pred X)) →
    (info (.Psi .zero π X)).seq =
      .app π (.idx π (pred X)) pre R (info R).seq (.Psi (pred (mi π)) π (pred X)) .zero →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

/-- `K_m` の添字の塔の梯子（種なし・種つき） -/
theorem ladL_kidx {m : Nat} {π X P R : Tm} {pre rest : List Tm} (H : KIdx m π X P R pre rest)
    (hR : R = .K m ∨ PSpine (.K m) R)
    (hP : P = .zero ∨ (P = .Psi (pred (mi π)) π (pred X) ∧ rest ≠ [])) : LadL (info (.Psi .zero π X)).seq := by
  refine ladL_of_nat fun hd n => ?_
  have hL0 : LBI (H.γ 0) (H.γ 1) := by
    rcases hP with h | ⟨h, hr⟩
    · have h0 : H.γ 0 = .zero := h
      rw [h0]
      exact lbi_zero _
    · exact H.seed_lbi hd hr h
  have h := H.lbi hd hL0 (H.inner hd hR (hP.imp id And.left)) (n + 1)
  rw [H.facts.2.2 n, H.facts.2.2 (n + 1)]
  exact h

theorem succIdxRest14_of (h : SuccIdxRest15) : SuccIdxRest14 := by
  intro π X s ht hs hval hmi _ hπS _ _ _ _ _ _ _ _ hcase he hsub
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have hπp : isPrincipal π = true := hπt.principal
  have hπO : ∀ c, π ≠ .Om c := fun c e => hmi (by rw [e]; rfl)
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have hm : 1 ≤ lev π := lev_posY hπF (IsTgt.ne_zero hπt)
  have hKF := WNF.K' hm
  have hSF := WNF.succK hm
  have hπK : Lt π (.K (lev π)) := (lt_K_iffY hπF hm).mpr (Nat.le_refl _)
  have hltK : ltB (.K (lev π)) π = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF hKF hπK (ltB_iff.mp h)
  -- 列の共終数が `σ < π` なら自明
  have hbig : ∀ (pre : List Tm) (R P σ : Tm), dom R = .big σ → Lt σ π →
      s = .app π (.idx π (pred X)) pre R (info R).seq P .zero → LadL s := by
    intro pre R P σ hdR hσ hse
    have hd : s.dom = .big σ := by
      rw [hse]
      show (match (info R).seq.dom with | .big σ => if ltB σ π then Cof.big σ else .omega | _ => .omega) = _
      rw [show (info R).seq.dom = .big σ from hdR]
      simp [ltB_iff.mpr hσ]
    unfold LadL
    rw [hd]
    trivial
  rcases hcase with ⟨hsμ, pre, R, r, hsp, hmk⟩ | ⟨hns, hse⟩
  · -- `mi π` は後者
    obtain ⟨L, rest₀, hys, hLp, hπR, hrest⟩ := splitPosD_rest hsp
    have hpS : summands (pred (mi π)) = (summands (mi π)).dropLast := by
      rw [summands_pred_sums hμF, List.map_dropLast, info_sums_fst]
    have hdl : (summands (mi π)).dropLast = pre ++ R :: rest₀.map Prod.fst := by
      rw [← info_sums_fst, ← List.map_dropLast, hys, List.map_append, hLp]
      rfl
    have hsum : summands (mi π) = pre ++ R :: (rest₀.map Prod.fst ++ [.one]) := by
      rw [summands_eq_dropLast_one hsμ, hdl]
      simp
    have hRm : R ∈ summands (mi π) := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hRN := (nfl_summands hμF).1 R hRm
    have hRF := hRN.1
    have hr : r = (info R).seq := by
      have hc := coh_sums (mi π) (R, r) (List.dropLast_subset _ (by
        rw [hys]; exact List.mem_append_right _ List.mem_cons_self))
      exact hc
    subst hr
    have hPF : WNF (.Psi (pred (mi π)) π (pred X)) :=
      C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hsμ) hmi (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
    have hPπ := lt_psi_targetY hPF
    have hπR' : Le π R := le_of_ne_gtY hπF hRF (leB_iff.mp hπR)
    have hPR := lt_of_lt_of_leY hPF hπF hRF hPπ hπR'
    rw [mkApp_idx (Or.inr (ltB_iff.mpr hPR))] at hmk
    have hse := (Option.some.inj hmk).symm
    have hrne : (rest₀.map Prod.fst ++ [Tm.one]) ≠ [] := by simp
    have hKR : Le (.K (lev π)) R :=
      ge_K_of_inC_mi hπF hπt hπO hRF (inC_of_mem_summands hμF C.hμ2 hRm) hπR'
    cases hdR : dom R with
    | zero =>
      rw [(dom_eq_zero_iff hRF).mp hdR] at hKR
      exact absurd (zero_lt (by intro e; cases e)) (not_lt_of_leY hKF WNF.zero hKR)
    | one =>
      have h1 := (dom_eq_one_iff hRF).mp hdR
      rw [isSucc_principal hRN.2] at h1
      rw [show R = .one by simpa using h1] at hKR
      exact absurd (lt_of_lev_lt' (by simp only [lev]; omega)) (not_lt_of_leY hKF WNF.one hKR)
    | omega =>
      have hKR' : Lt (.K (lev π)) R := by
        rcases hKR with e | h
        · rw [← e] at hdR
          cases hdR
        · exact h
      have hRS : Lt R (succK (lev π)) := by
        rcases le_transY hRF hμF hSF (summand_le hμF hRm) (mi_le_succK π hπF hπt) with e | h
        · rw [e] at hdR
          exact absurd hdR (by
            show dom (.Om (.plus (.K (lev π)) .one)) ≠ _
            rw [dom_om, if_pos (show isSucc (.plus (.K (lev π)) .one) = true from by simp [isSucc, summands])]
            intro h; cases h)
        · exact h
      have h1 := h π X pre _ R ht hs hval hmi hsμ hsum hrne hKR' hRS hdR hPF (he.trans hse) hsub
      rwa [he] at h1
    | big σ =>
      by_cases hσ : Lt σ π
      · exact hbig pre R _ σ hdR hσ hse
      · obtain ⟨rfl, hR⟩ := summand_big_K ht hs hval hπO hπS hRm hdR hσ
        have hcl := Cl_K_psi hPF hπO
        have H : KIdx (lev π) π X (.Psi (pred (mi π)) π (pred X)) R pre (rest₀.map Prod.fst ++ [.one]) :=
          { ht := ht, hs := hs, hval := hval, hmi := hmi, hsum := hsum, hdR := hdR, hlt := hltK, hPF := hPF,
            hPπ := hPπ, hPcl := Or.inr hcl, he := he.trans hse }
        have h1 := ladL_kidx H hR (Or.inr ⟨rfl, hrne⟩)
        rwa [he] at h1
  · -- `mi π` は極限
    have hμ0 : mi π ≠ .zero := mi_ne_zero hπF hπt
    have hsum := summands_pre_last hμ0
    rw [lastS_coh (coh_sums (mi π)), mkApp_idx_zero] at hse
    have hse : s = .app π (.idx π (pred X)) (preT (info (mi π)).sums) (lastT (info (mi π)).sums)
      (info (lastT (info (mi π)).sums)).seq .zero .zero := hse
    generalize preT (info (mi π)).sums = pre at hsum hse
    generalize lastT (info (mi π)).sums = R at hsum hse
    have hRm : R ∈ summands (mi π) := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hRN := (nfl_summands hμF).1 R hRm
    have hRF := hRN.1
    cases hdR : dom R with
    | zero =>
      have h0 := hRN.2
      rw [(dom_eq_zero_iff hRF).mp hdR] at h0
      cases h0
    | one =>
      have h1 := (dom_eq_one_iff hRF).mp hdR
      rw [isSucc_principal hRN.2] at h1
      exact absurd (by unfold isSucc; rw [hsum]; simpa using h1) hns
    | omega =>
      have h1 := ladL_idxOmG ht hs hval hmi hsum hdR (he.trans hse) hsub
      rwa [he] at h1
    | big σ =>
      by_cases hσ : Lt σ π
      · exact hbig pre R _ σ hdR hσ hse
      · obtain ⟨rfl, hR⟩ := summand_big_K ht hs hval hπO hπS hRm hdR hσ
        have H : KIdx (lev π) π X .zero R pre [] :=
          { ht := ht, hs := hs, hval := hval, hmi := hmi, hsum := hsum, hdR := hdR, hlt := hltK, hPF := WNF.zero,
            hPπ := zero_lt (IsTgt.ne_zero hπt), hPcl := Or.inl rfl, he := he.trans hse }
        have h1 := ladL_kidx H hR (Or.inl rfl)
        rwa [he] at h1

/-- 全体の帰着（添字の `K_m` の塔と ω 型の極限の塔を証明した後の葉） -/
theorem ladderLB_of_leaves234 (hI : InnerLadRest5) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest15) (hFL : FloorXiLimRest14)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves233 hI hD hS hSA hSD (succIdxRest14_of hSI) hFL hFM

end RTKA.Fund
