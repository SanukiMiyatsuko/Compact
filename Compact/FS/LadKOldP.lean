import Compact.FS.LadKCanon

/-! K の対角化の旧方式（`kOld`：近似が `K_m⁺` 以上）で、最後の加数 `R` が `K_m` を底にした一般の背骨
（`PSpine (.K m) R`：素の `Ψ^0` の段と `Ω` の段）の場合。`Ω` だけの背骨（`OSp`、`LadKOld`）の一般化。

* 旧方式の塔の元（`Ξ_m(K_m⁺)`・`virtK m k`）の `Ξ`・Mahlo 型の部分項は `K_m` 未満（`KOld.xm_lt_K`）。
* `KOld.psp_facts`：内側の梯子 `LBI R[γ_k] R[γ_{k+1}]`。`spine_lbiK` の段の正則項の性質は、目標の不変量
  `tgtInv_big`（列の項の目標は段の部分項か塔の元の部分項）と段の隙間 `BigGap`（塔の元の正則な部分項は `K_m` 未満）。
  前線の条件は「`R` の `K_m` についての前線は `Ξ_m(K_m⁺)` 未満」を仮定する（塔の元は全て `Ξ_m(K_m⁺)` 以上）。
* 極限 `lbi_diag_Kold_psp`、後者の種 `lbi_seed_Kold_psp`、Mahlo 型の種 `lbi_seedM_Kold_psp`（`OSp` 版と同じ証明で
  内側の梯子だけ取り替える）。 -/

namespace RTKA.Fund

open Tm W

/-! ### 旧方式の塔の部分項 -/

theorem not_xm_subs_succK {m : Nat} {u : Tm} (h : u ∈ subs (succK m)) : ¬ IsXM u := by
  have h' : u ∈ subs (.Om (.plus (.K m) .one)) := h
  simp only [subs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h'
  rintro (⟨n, q, rfl⟩ | ⟨s, ρ, a, rfl, -⟩) <;> rcases h' with e | e | e | e <;> cases e

theorem not_xm_subs_psi0K {m : Nat} {a u : Tm} (ha : ∀ v, v ∈ subs a → ¬ IsXM v)
    (h : u ∈ subs (.Psi .zero (succK m) a)) : ¬ IsXM u := by
  rcases mem_subs_psi_iff.mp h with e | h | h | h
  · subst e
    exact not_xm_psi0
  · rw [subs_zero_eq h]
    exact not_xm_zero
  · exact not_xm_subs_succK h
  · exact ha u h

theorem not_xm_subs_virtG (m : Nat) : ∀ k u, u ∈ subs (virtG m k) → ¬ IsXM u
  | 0, u, h => by
    have h' : u ∈ subs .zero := h
    rw [subs_zero_eq h']
    exact not_xm_zero
  | k + 1, u, h => by
    have h' : u ∈ subs (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m k))) := h
    refine not_xm_subs_psi0K (fun v hv hX => ?_) h'
    rcases xm_subs_oadd hv hX with hv | hv
    · exact not_xm_subs_psi0K (fun w hw => by rw [subs_zero_eq hw]; exact not_xm_zero) hv hX
    · exact not_xm_subs_virtG m k v hv hX

/-- `virtK m k` の `Ξ`・Mahlo 型の部分項は自分自身か `Ξ_m(K_m⁺)` -/
theorem xm_subs_virtK {m k : Nat} {u : Tm} (h : u ∈ subs (virtK m k)) (hX : IsXM u) :
    u = virtK m k ∨ u = .Xi m (succK m) := by
  have h' : u ∈ subs (.Xi m (nsum (oadd (.Psi .zero (succK m) .zero) (virtG m k)) (.Xi m (succK m)))) := h
  simp only [subs, List.mem_cons] at h'
  rcases h' with e | h'
  · exact Or.inl e
  · rcases xm_subs_nsum h' hX with h1 | h1
    · exfalso
      rcases xm_subs_oadd h1 hX with h2 | h2
      · exact not_xm_subs_psi0K (fun w hw => by rw [subs_zero_eq hw]; exact not_xm_zero) h2 hX
      · exact not_xm_subs_virtG m k u h2 hX
    · simp only [subs, List.mem_cons] at h1
      rcases h1 with e | h1
      · exact Or.inr e
      · exact absurd hX (not_xm_subs_succK h1)

namespace KOld

variable {m : Nat} {X c P : Tm} {pre rest : List Tm} {R : Tm}

/-- 旧方式の塔の元の `Ξ`・Mahlo 型の部分項は `K_m` 未満 -/
theorem xm_lt_K (H : KOld m X c P pre rest R (info R).seq) :
    ∀ k u, u ∈ subs (oT m pre (info R).seq c P k) → IsXM u → Lt u (.K m) := by
  intro k u hu hX
  cases k with
  | zero =>
    have h' : u ∈ subs .zero := hu
    rw [subs_zero_eq h'] at hX
    exact absurd hX not_xm_zero
  | succ k =>
    obtain ⟨hγ, hγK⟩ := H.tower k
    rcases H.form hγ hγK with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e] at hu
      simp only [subs, List.mem_cons] at hu
      rcases hu with e' | hu
      · rw [e']
        exact xiS_lt_K H.hm
      · exact absurd hX (not_xm_subs_succK hu)
    · rw [e] at hu
      rcases xm_subs_virtK hu hX with e' | e'
      · rw [e']
        exact virtK_lt_K H.hm k
      · rw [e']
        exact xiS_lt_K H.hm

/-- 旧方式の塔の 1 段目以降は `Ξ_m(K_m⁺)` 以上 -/
theorem xiS_le (H : KOld m X c P pre rest R (info R).seq) (k : Nat) :
    Le (.Xi m (succK m)) (oT m pre (info R).seq c P (k + 1)) := by
  obtain ⟨hγ, hγK⟩ := H.tower k
  rcases H.form hγ hγK with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]
    exact Or.inl rfl
  · rw [e]
    exact Or.inr (xiS_lt_virtK H.hm k)

/-- `K_m` を底にした背骨の内側の梯子（旧方式の塔）。`R` の `K_m` についての前線は `Ξ_m(K_m⁺)` 未満とする -/
theorem psp_facts (H : KOld m X c P pre rest R (info R).seq) (hsp : PSpine (.K m) R)
    (hfr : ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) :
    (∀ k, (info (.K m)).seq.big (oT m pre (info R).seq c P (k + 1)) = oT m pre (info R).seq c P (k + 1)) ∧
    (∀ k, isPrincipal (oT m pre (info R).seq c P (k + 1)) = true) ∧
    (∀ k, LBI ((info R).seq.big (oT m pre (info R).seq c P k))
      ((info R).seq.big (oT m pre (info R).seq c P (k + 1)))) := by
  have hm := H.hm
  have hKF : WNF (.K m) := WNF.K' hm
  have hγF : ∀ k, WNF (oT m pre (info R).seq c P k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq c P k) (.K m) := fun k => (H.tower k).2
  have hγ1 : ∀ k, oT m pre (info R).seq c P (k + 1) = .Xi m (succK m) ∨
      oT m pre (info R).seq c P (k + 1) = virtK m k := by
    intro k
    rcases H.form (hγF k) (hγK k) with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hbx : ∀ k, (info (.K m)).seq.big (oT m pre (info R).seq c P (k + 1)) =
      oT m pre (info R).seq c P (k + 1) := by
    intro k
    show oadd (base (.K m)) _ = _
    rcases hγ1 k with e | e <;> rw [e]
    · exact oadd_base_xi (wnf_xiS hm)
    · exact oadd_base_xi (wnf_virtK hm k)
  have hp : ∀ k, isPrincipal (oT m pre (info R).seq c P (k + 1)) = true := by
    intro k
    rcases hγ1 k with e | e <;> rw [e] <;> rfl
  have hsh : ∀ k, ∃ B, oT m pre (info R).seq c P (k + 1) = .Xi m B := by
    intro k
    rcases hγ1 k with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  have hL0 : ∀ k, LBI ((info (.K m)).seq.big (oT m pre (info R).seq c P k))
      ((info (.K m)).seq.big (oT m pre (info R).seq c P (k + 1))) := by
    intro k
    rw [hbx k]
    rcases k with _ | k
    · have e0 : (info (.K m)).seq.big (oT m pre (info R).seq c P 0) = base (.K m) := by
        show oadd (base (.K m)) .zero = base (.K m)
        exact oadd_zero _
      rw [e0]
      exact lbi_baseK hm (hγF 1) (hγK 1)
    · rw [hbx k, H.form2 k]
      rcases hγ1 k with e | e <;> rw [e]
      · exact lbi_xi_top_K hm (wnf_virtK hm (k + 1)) (virtK_lt_K hm (k + 1))
      · exact lbi_virtK hm k
  refine ⟨hbx, hp, fun k => ?_⟩
  refine spine_lbiK (fun _ => True) (fun _ _ _ _ => trivial) hm (hγF k) (hγF (k + 1)) (H.mono k) (hγK (k + 1))
    (hbx k) (hsh k) (hL0 k) (by
      cases k with
      | zero =>
        have e0 : (info (.K m)).seq.big (oT m pre (info R).seq c P 0) = base (.K m) := by
          show oadd (base (.K m)) .zero = base (.K m)
          exact oadd_zero _
        rw [e0]
        exact base_K_cases m
      | succ j =>
        obtain ⟨B, e⟩ := hsh j
        exact xi_big_cases (hbx j) e) ?_ R hsp trivial H.hRF fun f hf =>
      lt_of_lt_of_leY ((H.hRF).of_mem_subs (fr_spec hf).1) (wnf_xiS hm) (hγF (k + 1)) (hfr f hf) (H.xiS_le k)
  intro τ Y hsp' _ hRF'
  have hdom' := hsp'.domBigK
  obtain ⟨-, -, hKy, hyF, -, hRG'⟩ := psi_level_loK hRF' hdom' (hγF k) (hγK k)
  obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_loK hRF' hdom' (hγF (k + 1)) (hγK (k + 1))
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (oT m pre (info R).seq c P k))
    (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | hρ
  · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
    exact Lt.asymmY hyF hρF h1 (hRG' _ (hγF k) (hγK k) ρ hρ hρR.ne hρR)
  · exact Lt.asymmY hyF hρF h1 (lt_transY hρF hKF hyF (H.xm_lt_K k ρ hρ hreg) hKy)

end KOld


/-- `K_m` を底にした背骨の列の 0 番目は `0` か主要項で、`K_m` 未満の `Ψ` の節点でない -/
theorem psp_zero_facts {m : Nat} {R : Tm} (hsp : PSpine (.K m) R) (hRF : WNF R) :
    ((info R).seq.big .zero = .zero ∨ isPrincipal ((info R).seq.big .zero) = true) ∧
    ∀ s p a, Lt (.Psi s p a) (.K m) → (info R).seq.big .zero ≠ .Psi s p a := by
  by_cases hRK : R = .K m
  · subst hRK
    obtain ⟨h1, h2⟩ := osp_zero_facts (OSp.base (m := m))
    exact ⟨h1, fun s p a _ => h2 s p a⟩
  · obtain ⟨-, -, hRU, -, hRx⟩ := kspine_facts hsp hRK hRF
    have hKF : WNF (.K m) := hRU.hσF
    obtain ⟨hF0, -, hK0, hp0⟩ := hRx .zero WNF.zero (zero_lt (by intro e; cases e))
    refine ⟨Or.inr hp0, fun s p a hlt e => ?_⟩
    rw [e] at hK0 hF0
    exact Lt.asymmY hKF hF0 hK0 hlt

/-! ### 本体 -/

/-- 旧方式の K の対角化（調整なし）で `R` が `K_m` を底にした背骨の列の区間の下界 -/
theorem lbi_diag_Kold_psp {π X : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} {R : Tm} (hsum : summands X = pre ++ [R]) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hsp : PSpine (.K m) R) (hfr : ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hXF := ht.psi.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).2
  have H : KOld m X .zero .zero pre [] R (info R).seq :=
    ⟨hm, hXF, hsum, hB, WNF.zero, WNF.zero,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq .zero .zero k) (.K m) := fun k => (H.tower k).2
  obtain ⟨-, -, hLx⟩ := H.psp_facts hsp hfr
  -- 共終性
  have hRC : SeqC R (info R).seq := seqC_all R hRF
  unfold SeqC at hRC
  rw [hrd] at hRC
  have hcof : ∀ c, WNF c → Lt c R → ∃ k, Lt c ((info R).seq.big (oT m pre (info R).seq .zero .zero k)) := by
    intro c hcF hcR
    obtain ⟨N, hN'⟩ := virt_bound hm (fr (.K m) c) fun f hf =>
      ⟨hcF.of_mem_subs (fr_spec hf).1, (fr_spec hf).2⟩
    refine ⟨N + 1 + 1, ?_⟩
    have e := H.form2 N
    refine hRC c _ hcF hcR (hγF _) (hγK _) (by rw [e]; exact Cl.of_xi (wnf_virtK hm _)) fun f hf => ?_
    rw [e]
    exact lt_transY (hcF.of_mem_subs (fr_spec hf).1) (wnf_virtK hm N) (wnf_virtK hm _) (hN' f hf)
      (virtK_mono hm N)
  -- 列の項は `Ψ^0_π(pre ⊕ R[γ_{n+i}])`
  have hval : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) ((info R).seq.big (oT m pre (info R).seq .zero .zero (n + i)))) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j (n + i) hrd hlt, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)),
      gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
    rw [zero_oadd (H.x_F _), nsum_zero _ (H.x_F _)]
  have hXe : X = oadd (ofSummands pre) R := eq_oadd_of_sum hXF hsum
  intro n
  refine lbi_psi_of_tside ht hd n (hval n) fun c hcF h1 h2 _ => ?_
  rw [hXe] at h2
  obtain ⟨c', hc'F, hxc', hc'R, hce, hge⟩ :=
    between_pre hN (H.x_F (n + i)) (H.hxR (hγF _) (hγK _)) hcF (Or.inr h1) h2
  have hxc : Lt ((info R).seq.big (oT m pre (info R).seq .zero .zero (n + i))) c' := by
    rcases hxc' with e | h
    · rw [hce, ← e] at h1
      exact absurd h1 (Lt.irrefl _)
    · exact h
  have hD := desc_of_tower (x := fun k => (info R).seq.big (oT m pre (info R).seq .zero .zero k))
    H.x_F H.x_mono hLx hcof (n + i) c' hc'F hxc hc'R
  rw [hce]
  exact desc_oadd_pre hpreN hD hc'F hge

/-- 後者の種つきの旧方式の K の対角化で `R` が `K_m` を底にした背骨の列の区間の下界 -/
theorem lbi_seed_Kold_psp {π X : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hsp : PSpine (.K m) R) (hfr : ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m)))
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero)
    (hgt : ∀ n, Lt (.Psi .zero π (pred X))
      ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) :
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
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hKR : Le (.K m) R := hRU.hσle
  have hPK : Lt (.Psi .zero π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hPR : Lt (.Psi .zero π (pred X)) R := lt_of_lt_of_leY hP hKF hRF hPK hKR
  have hπR : Le π R := Or.inr (lt_of_lt_of_leY hπF hKF hRF hπK hKR)
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN0.1 R (List.mem_append_right _ List.mem_cons_self)).2
  have H : KOld m (pred X) .zero (.Psi .zero π (pred X)) pre rest R (info R).seq :=
    ⟨hm, hYF, hsumY, hB, WNF.zero, hP,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) k) (.K m) := fun k => (H.tower k).2
  obtain ⟨hbx, hγp, hLx⟩ := H.psp_facts hsp hfr
  have hxF := H.x_F
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  have hSY : Lt (succK m) (pred X) :=
    lt_of_lt_of_leY (WNF.succK hm) (wnf_oadd hpreF hRF) hYF H.hTgt hX'le
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)), gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi .zero π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psi hP hpreF hHC
  -- 列の項は `C(pred X, P)` に入るので、前線は種未満
  have hRC : inC R (pred X) (.Psi .zero π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hY0 : Lt .zero (pred X) := lt_of_le_of_ltY WNF.zero (WNF.succK hm) hYF (zero_le _) hSY
  have hγC : ∀ k, inC (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) k) (pred X)
      (.Psi .zero π (pred X)) = true := by
    intro k
    cases k with
    | zero => exact inC_zero _ _
    | succ k => exact H.inC_step hYF k hSY
  have hC : ∀ n, inC ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) (pred X)
      (.Psi .zero π (pred X)) = true := fun n =>
    hB.1.ub _ _ _ hYF hP (hγF n) (hγK n) hY0 (bigOK_none rfl) hRC (hγC n)
  have hfrx : ∀ n f, f ∈ fr π ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
      Lt f (.Psi .zero π (pred X)) := fun n => fr_lt_of_inC_psi hP (hxF n) (hC n)
  -- 加数の均質性
  have hr'p : ∀ n, isPrincipal ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1))) =
      true := fun n => hsp.prin (hζ := hγF (n + 1)) (by rw [hbx n]; exact hγp n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
      Lt (.Psi .zero π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
        Lt u (.Psi .zero π (pred X)) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := psp_zero_facts hsp hRF
      exact split_single (hxF 0) hP h1 (h2 _ _ _ hPK)
    | succ n =>
      exact split_single (hxF _) hP (Or.inr (hr'p n)) fun e => by
        have := hgt n
        rw [e] at this
        exact Lt.irrefl _ this
  -- 降下列の仮定
  have hD : ∀ n W₁, WNF W₁ → Lt ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) W₁ →
      Le W₁ (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
        (.Psi .zero π (pred X))) →
      DescT ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hr'F := hxF (n + 1)
    have hPr' := hgt n
    have hns : nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
        (.Psi .zero π (pred X)) =
        oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1))) (.Psi .zero π (pred X)) := by
      rw [nsum_comm hr'F hP]
      exact nsum_eq_oadd_of_lt hP hr'F (hr'p n) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]; exact hPr'
    rw [hns] at h2
    have hLrP : LBI ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n))
        (oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
          (.Psi .zero π (pred X))) := by
      intro w hw hw1 hw2
      by_cases hwr : Le w ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
      · exact hLx n w hw hw1 hwr
      · have h3 := lbi_oadd hr'F (hr'p n) WNF.zero hP (fun s hs => by
            rw [summands_principal rfl, List.mem_singleton] at hs
            rw [hs]; exact Or.inr hPr') (lbi_zero _) w hw (by
              rw [oadd_zero]
              exact (le_of_not_ltY hw hr'F fun h => hwr (Or.inr h)).resolve_left fun e => hwr (Or.inl e.symm)) hw2
        rw [oadd_zero] at h3
        exact le_transY (hxF n) hr'F (fund_wnf hw WNF.zero) (Or.inr (H.x_mono n)) h3
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (wnf_oadd hr'F hP) hLrP h2)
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
  refine lbi_seed_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hgt n)) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPR hπR hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmi
  intro u hu hup h1 h2
  exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- Mahlo 型の種つきの旧方式の K の対角化で `R` が `K_m` を底にした背骨の列の区間の下界 -/
theorem lbi_seedM_Kold_psp {π X ξ : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X)))
    (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hsp : PSpine (.K m) R) (hfr : ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m)))
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero)
    (hgt : ∀ n, Lt (.Psi ξ π (pred X))
      ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) :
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
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hKR : Le (.K m) R := hRU.hσle
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hPR : Lt (.Psi ξ π (pred X)) R := lt_of_lt_of_leY hP hKF hRF hPK hKR
  have hπR : Le π R := Or.inr (lt_of_lt_of_leY hπF hKF hRF hπK hKR)
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN0.1 R (List.mem_append_right _ List.mem_cons_self)).2
  have H : KOld m (pred X) .zero (.Psi ξ π (pred X)) pre rest R (info R).seq :=
    ⟨hm, hYF, hsumY, hB, WNF.zero, hP,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) (.K m) := fun k => (H.tower k).2
  obtain ⟨hbx, hγp, hLx⟩ := H.psp_facts hsp hfr
  have hxF := H.x_F
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  have hSY : Lt (succK m) (pred X) :=
    lt_of_lt_of_leY (WNF.succK hm) (wnf_oadd hpreF hRF) hYF H.hTgt hX'le
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)), gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psiG hP hpreF hHC
  -- 列の項は `C(pred X, P)` に入るので、前線は種未満
  have hRC : inC R (pred X) (.Psi ξ π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hY0 : Lt .zero (pred X) := lt_of_le_of_ltY WNF.zero (WNF.succK hm) hYF (zero_le _) hSY
  have hγC : ∀ k, inC (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) (pred X)
      (.Psi ξ π (pred X)) = true := by
    intro k
    cases k with
    | zero => exact inC_zero _ _
    | succ k => exact H.inC_step hYF k hSY
  have hC : ∀ n, inC ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (pred X)
      (.Psi ξ π (pred X)) = true := fun n =>
    hB.1.ub _ _ _ hYF hP (hγF n) (hγK n) hY0 (bigOK_none rfl) hRC (hγC n)
  have hfrx : ∀ n f, f ∈ fr π ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
      Lt f (.Psi ξ π (pred X)) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  -- 加数の均質性
  have hr'p : ∀ n, isPrincipal ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1))) =
      true := fun n => hsp.prin (hζ := hγF (n + 1)) (by rw [hbx n]; exact hγp n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
      Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
        Lt u (.Psi ξ π (pred X)) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := psp_zero_facts hsp hRF
      exact split_single (hxF 0) hP h1 (h2 _ _ _ hPK)
    | succ n =>
      exact split_single (hxF _) hP (Or.inr (hr'p n)) fun e => by
        have := hgt n
        rw [e] at this
        exact Lt.irrefl _ this
  -- 降下列の仮定
  have hD : ∀ n W₁, WNF W₁ → Lt ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) W₁ →
      Le W₁ (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
        (.Psi ξ π (pred X))) →
      DescT ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hr'F := hxF (n + 1)
    have hPr' := hgt n
    have hns : nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
        (.Psi ξ π (pred X)) =
        oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1))) (.Psi ξ π (pred X)) := by
      rw [nsum_comm hr'F hP]
      exact nsum_eq_oadd_of_lt hP hr'F (hr'p n) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]; exact hPr'
    rw [hns] at h2
    have hLrP : LBI ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n))
        (oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
          (.Psi ξ π (pred X))) := by
      intro w hw hw1 hw2
      by_cases hwr : Le w ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
      · exact hLx n w hw hw1 hwr
      · have h3 := lbi_oadd hr'F (hr'p n) WNF.zero hP (fun s hs => by
            rw [summands_principal rfl, List.mem_singleton] at hs
            rw [hs]; exact Or.inr hPr') (lbi_zero _) w hw (by
              rw [oadd_zero]
              exact (le_of_not_ltY hw hr'F fun h => hwr (Or.inr h)).resolve_left fun e => hwr (Or.inl e.symm)) hw2
        rw [oadd_zero] at h3
        exact le_transY (hxF n) hr'F (fund_wnf hw WNF.zero) (Or.inr (H.x_mono n)) h3
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (wnf_oadd hr'F hP) hLrP h2)
  -- 本体
  have hI := seqI_dom_nat ht hd
  have hXF' := ht.psi.aF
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
      (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hpreF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hxP (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hyF hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF' hs]) hfrc
  rw [hy'] at hO
  rw [hy, hy']
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hgt n)) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPR hπR hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmiP hR hO
  intro u hu hup h1 h2
  exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-! ### 葉の帰着 -/

/-- 対角化の残り（旧方式の K の対角化で `R` が `K_m` を底にした背骨（前線は `Ξ_m(K_m⁺)` 未満）の場合も除く） -/
def DiagRestGen8 : Prop :=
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
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen7_of (h : DiagRestGen8) : DiagRestGen7 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hko hkc hIH
  by_cases hkp : ∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))
  · obtain ⟨m, rfl, rfl, hold, hsp, hfr⟩ := hkp
    exact ladL_of_nat fun hd n => lbi_diag_Kold_psp ht hd hsum hdR hl hold hsp hfr i j he n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hko hkc hkp hIH

/-- 全体の帰着（旧方式の K の対角化で `R` が一般の背骨の場合を証明した後の葉） -/
theorem ladderLB_of_leaves36 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest17) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves35 hI (diagRestGen7_of hD) hS hSA hSD hSI hSM hFS hFL hFM


/-- `SuccAppRest17` のうち、種つき（後者の種・Mahlo 型の種）の旧方式の K の対角化で `R` が `K_m` を底にした背骨
    （前線は `Ξ_m(K_m⁺)` 未満、塔の元は種より大きい）の場合も除いたもの -/
def SuccAppRest18 : Prop :=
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
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ PSpine (.K m) R ∧ (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    LadL s

theorem succAppRest17_of (h : SuccAppRest18) : SuccAppRest17 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
    hn14 hn15 hn16
  by_cases hc : mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
  · obtain ⟨hmi, m, rest, hsumY, hdR, hold, hksp, hfr, hse, hgt⟩ := hc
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
      exact lbi_seed_Kold_psp ht hd' hs C.hw0 hmi hsumY hdR hlt hold hksp hfr (he.trans hse) hgt n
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
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
  · obtain ⟨hmi, hξπ, m, rest, hsumY, hdR, hold, hksp, hfr, hse, hgt⟩ := hc'
    obtain ⟨hmiξ, hξ0, hπ, hy₁⟩ := seedM_facts ht hs hval hξ hmi
    by_cases hlt : ltB (.K m) π = false
    · refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero π X) = .omega := by
        show (info (.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      rw [← he]
      exact lbi_seedM_Kold_psp ht hd' hs hy₁ hξ0 hmiξ hξπ hπ hsumY hdR hlt hold hksp hfr (he.trans hse) hgt n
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
    hn14 hn15 hn16 hc hc'

/-- 全体の帰着（種つきの旧方式の K の対角化で `R` が一般の背骨の場合を証明した後の葉） -/
theorem ladderLB_of_leaves37 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest18) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves36 hI hD hS (succAppRest17_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
