import Compact.FS.LadIdx4

/-! K の対角化の旧方式（`kOld`：近似が `K_m⁺` 以上）で、最後の加数 `R` が `K_m` を底にした `Ω` だけの背骨
（`OSp`：`R[ζ] = Ω_{(Q ⊕ c'[ζ])+1}` の段を重ねたもの）の場合。

* 塔は項によらない旧方式の塔 `oT`（`γ_0 = 0`、`γ_{k+1}` は `Ξ_m(K_m⁺)` か `virtK m k`、`KOld`）。
* `ospine_lbi`：背骨に沿った梯子。`Ω` の段は `lbi_om`（添字の区間 `(Q ⊕ x, Q ⊕ x']` に不動点はない：
  `Q ≠ []` なら主要項がなく、`Q = []` なら下の段の区間）。底の梯子は旧方式の塔の梯子（`lbi_baseK`・
  `lbi_xi_top_K`・`lbi_virtK`）。`γ_0 = 0` で `K_1[0] = 0` が主要項でなくてもよいように、加数の分解は使わない。
* `lbi_diag_Kold_osp`：極限の引数の列 `t[n] = Ψ^0_π(pre ⊕ R[γ_n])`。列の側の性質は、内側の梯子の鎖と
  共終性（`R` の列の共終性 `SeqC` と旧方式の塔の共終性 `virt_all`）から `desc_of_tower` で出る。 -/

namespace RTKA.Fund

open Tm W

/-- `K_m` を底にした `Ω` だけの背骨 -/
inductive OSp (m : Nat) : Tm → Prop
  | base : OSp m (.K m)
  | om {c c' : Tm} {Q : List Tm} : summands c = Q ++ [c'] → dom (.Om c) = .big (.K m) →
      (∀ ζ, (info (.Om c)).seq.big ζ = .Om (sc (oadd (ofSummands Q) ((info c').seq.big ζ)))) →
      OSp m c' → OSp m (.Om c)

theorem OSp.domBig {m : Nat} {R : Tm} (h : OSp m R) : dom R = .big (.K m) := by
  cases h with
  | base => rfl
  | om _ hd _ _ => exact hd

theorem OSp.prin {m : Nat} {R ζ : Tm} (h : OSp m R)
    (h0 : isPrincipal ((info (.K m)).seq.big ζ) = true) : isPrincipal ((info R).seq.big ζ) = true := by
  cases h with
  | base => exact h0
  | om _ _ hb _ => rw [hb]; rfl

/-- `Ω_{K_m}` は標準形でない -/
theorem not_wnf_om_K (m : Nat) : ¬ WNF (.Om (.K m)) := fun h =>
  Lt.irrefl _ ((lt_K_omY h.om.1.k h.om.1).mp h.om.2.2)

/-- `Q ≠ []` なら区間 `(Q ⊕ x, Q ⊕ x']` に主要項はない（`x'` は主要項で `Q` の各加数以下） -/
theorem no_prin_pre {Q : List Tm} {x x' z : Tm} (hQN : NFL Q) (hQ0 : Q ≠ []) (hxF : WNF x) (hx'F : WNF x')
    (hx'p : isPrincipal x' = true) (hge : ∀ s, s ∈ Q → Le x' s) (hz : WNF z) (hzp : isPrincipal z = true)
    (h1 : Lt (oadd (ofSummands Q) x) z) (h2 : Le z (oadd (ofSummands Q) x')) : False := by
  obtain ⟨q, qs, rfl⟩ : ∃ q qs, Q = q :: qs := by
    cases Q with
    | nil => exact absurd rfl hQ0
    | cons q qs => exact ⟨q, qs, rfl⟩
  have hQF := wnf_ofSummands hQN
  have hAF := wnf_oadd hQF hxF
  have hA'F := wnf_oadd hQF hx'F
  have hqN := hQN.1 q List.mem_cons_self
  have hs' : summands (oadd (ofSummands (q :: qs)) x') = q :: (qs ++ [x']) := by
    rw [summands_oadd_pre hQN hx'F (fun s h r hs e => by
      rw [summands_principal hx'p, List.cons.injEq] at e
      rw [← e.1]
      exact leB_iff.mpr (ne_gt_of_le (hge s hs))), summands_principal hx'p]
    rfl
  have hzq : Le z q := le_of_not_ltY hqN.1 hz fun hlt =>
    not_lt_of_leY hz hA'F h2 (lt_prin_of_head hs' hzp hqN.2 hlt)
  have hqA : Le q (oadd (ofSummands (q :: qs)) x) :=
    le_transY hqN.1 hQF hAF (le_ofSummands_of_mem hQN List.mem_cons_self) (le_oadd_left hQF hxF)
  exact not_lt_of_leY hz hAF (le_transY hz hqN.1 hAF hzq hqA) h1

/-- `Ω` の段：添字の区間 `(Q ⊕ x, Q ⊕ x']` に不動点がなければ（`Q ≠ []` なら主要項がない）、
    `(Ω_{A+1}, Ω_{A'+1}]` にもない（`x` は主要項でなくてよい） -/
theorem nofix_om_gen {Q : List Tm} {x x' A A' z : Tm} (hQN : NFL Q) (hxF : WNF x) (hx'F : WNF x')
    (hA : A = oadd (ofSummands Q) x) (hA' : A' = oadd (ofSummands Q) x')
    (hx'p : isPrincipal x' = true) (hge : ∀ s, s ∈ Q → Le x' s)
    (hfix : Q = [] → ∀ z, WNF z → Lt x z → Le z x' → omHat z = .Om z) (hz : WNF z)
    (h1 : Lt (.Om (sc A)) z) (h2 : Le z (.Om (sc A'))) : omHat z = .Om z := by
  have hQF := wnf_ofSummands hQN
  have hAF : WNF A := hA ▸ wnf_oadd hQF hxF
  have hA'F : WNF A' := hA' ▸ wnf_oadd hQF hx'F
  have hsA : WNF (sc A) := succT_WNF hAF
  have hsA' : WNF (sc A') := succT_WNF hA'F
  refine Classical.byContradiction fun hn => ?_
  have hpf : isPrincipal z = true ∧ omegaFixed z = true := Classical.byContradiction fun h =>
    hn (omHat_eq_of (fun e => by rw [e] at h1; exact not_lt_zero _ h1) h)
  have hAz : Lt A z ∧ Le z A' := by
    rcases om_fixed_cases hz hpf.1 hpf.2 with ⟨k, rfl⟩ | hOF
    · have hk := hz.k
      have h1' : ¬ Lt (.K k) (.Om (sc A)) := Lt.asymmY (WNF.om_succT hAF) hz h1
      rw [lt_K_omY hk hsA] at h1'
      have hsK : Le (sc A) (.K k) := le_of_not_ltY hz hsA h1'
      have h2' : Lt (.K k) (.Om (sc A')) := h2.resolve_left (by intro e; cases e)
      rw [lt_K_omY hk hsA'] at h2'
      exact ⟨lt_of_lt_of_leY hAF hsA hz (lt_succT A) hsK, le_of_lt_succT hz hA'F h2'⟩
    · have h1' := (lt_om_OFG hOF).mp h1
      have hne : z ≠ .Om (sc A') := by
        rintro rfl
        rcases hOF with ⟨n, a, e'⟩ | ⟨ξ, π, a, e', -, -⟩ <;> cases e'
      have h2' := (lt_OF_omG hOF hz hsA').mp (h2.resolve_left hne)
      exact ⟨lt_transY hAF hsA hz (lt_succT A) h1', le_of_lt_succT hz hA'F h2'⟩
  subst hA hA'
  cases Q with
  | nil =>
    have e1 : oadd (ofSummands []) x = x := zero_oadd hxF
    have e2 : oadd (ofSummands []) x' = x' := zero_oadd hx'F
    rw [e1, e2] at hAz
    exact hn (hfix rfl z hz hAz.1 hAz.2)
  | cons q qs => exact no_prin_pre hQN (by simp) hxF hx'F hx'p hge hz hpf.1 hAz.1 hAz.2

/-- `Ω` だけの背骨に沿った梯子：底の `LBI K_m[ξ] K_m[η]` から `LBI R[ξ] R[η]`。
    同時に、`Ω_R` が標準形なら区間 `(R[ξ], R[η]]` に `Ω` の不動点はない -/
theorem ospine_lbi {m : Nat} {ξ η : Tm} (hm : 1 ≤ m) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η)
    (hηK : Lt η (.K m)) (hηp : isPrincipal ((info (.K m)).seq.big η) = true)
    (hL0 : LBI ((info (.K m)).seq.big ξ) ((info (.K m)).seq.big η)) :
    ∀ R, OSp m R → WNF R →
      LBI ((info R).seq.big ξ) ((info R).seq.big η) ∧
      (WNF (.Om R) → ∀ z, WNF z → Lt ((info R).seq.big ξ) z → Le z ((info R).seq.big η) →
        omHat z = .Om z) := by
  have hξK : Lt ξ (.K m) := lt_transY hξF hηF (WNF.K' hm) hξη hηK
  intro R hR
  induction hR with
  | base =>
    intro _
    exact ⟨hL0, fun hO => absurd hO (not_wnf_om_K m)⟩
  | @om c c' Q hsum hdom hbig hc ih =>
    intro hRF
    have hcF := hRF.om.1
    have hN : NFL (Q ++ [c']) := hsum ▸ nfl_summands hcF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hc'm : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c' := hcF.of_mem_subs (mem_subs_of_mem_summands hc'm)
    obtain ⟨hL, hfix'⟩ := ih hc'F
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F hc.domBig
    have hxF := (hcU.good.1 ξ hξF hξK).1
    have hx'F := (hcU.good.1 η hηF hηK).1
    have hx'c := (hcU.good.1 η hηF hηK).2
    have hxx' := hcU.good.2 ξ η hξF hηF hξη hηK
    have hx'p := hc.prin hηp
    have hge : ∀ s, s ∈ Q → Le ((info c').seq.big η) s := fun s hs =>
      le_transY hx'F hc'F (hQN.1 s hs).1 (Or.inr hx'c)
        (le_of_ne_gtY hc'F (hQN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs))
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hL' := lbi_oadd_pre hQN hxF hx'F (Or.inr hxx')
      (fun s hs u hu => by
        rw [summands_principal hx'p, List.mem_singleton] at hu
        rw [hu]
        exact hge s hs) hL
    have hceq : Q = [] → c = c' := fun hQ0 => by
      have e := ofSummands_summands c hcF
      rw [hsum, hQ0] at e
      exact e.symm
    have hfixQ : Q = [] → ∀ z, WNF z → Lt ((info c').seq.big ξ) z → Le z ((info c').seq.big η) →
        omHat z = .Om z := fun hQ0 => hfix' (hceq hQ0 ▸ hRF)
    -- 添字の区間に不動点はない
    have hnofixI : ∀ z, WNF z → Lt (oadd (ofSummands Q) ((info c').seq.big ξ)) z →
        Le z (oadd (ofSummands Q) ((info c').seq.big η)) → omHat z = .Om z := by
      intro z hz h1 h2
      cases Q with
      | nil =>
        have e1 : oadd (ofSummands []) ((info c').seq.big ξ) = (info c').seq.big ξ := zero_oadd hxF
        have e2 : oadd (ofSummands []) ((info c').seq.big η) = (info c').seq.big η := zero_oadd hx'F
        rw [e1] at h1
        rw [e2] at h2
        exact hfixQ rfl z hz h1 h2
      | cons q qs =>
        refine omHat_eq_of (fun e => by rw [e] at h1; exact not_lt_zero _ h1) fun hpf => ?_
        exact no_prin_pre hQN (by simp) hxF hx'F hx'p hge hz hpf.1 h1 h2
    rw [hbig ξ, hbig η]
    exact ⟨lbi_om hAF hA'F hAA' hL' hnofixI, fun _ z hz h1 h2 =>
      nofix_om_gen hQN hxF hx'F rfl rfl hx'p hge hfixQ hz h1 h2⟩

/-- 前線の有限な並びは旧方式の仮想的な塔のある項で抑えられる -/
theorem virt_bound {m : Nat} (hm : 1 ≤ m) :
    ∀ (l : List Tm), (∀ f, f ∈ l → WNF f ∧ Lt f (.K m)) → ∃ N, ∀ f, f ∈ l → Lt f (virtK m N)
  | [], _ => ⟨0, fun f hf => by cases hf⟩
  | a :: l, h => by
    obtain ⟨N, hN⟩ := virt_bound hm l fun f hf => h f (List.mem_cons_of_mem _ hf)
    obtain ⟨n, hn⟩ := virt_all hm a (h a List.mem_cons_self).1 (h a List.mem_cons_self).2
    have hvF : ∀ k, WNF (virtK m k) := wnf_virtK hm
    have hvm : ∀ k, Lt (virtK m k) (virtK m (k + 1)) := virtK_mono hm
    refine ⟨N + n, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact lt_of_lt_of_leY (h f List.mem_cons_self).1 (hvF n) (hvF _) hn
        (mono_le_seq hvF hvm (by omega))
    · exact lt_of_lt_of_leY (h f (List.mem_cons_of_mem _ hf)).1 (hvF N) (hvF _) (hN f hf)
        (mono_le_seq hvF hvm (by omega))

/-- 旧方式の塔の底の項・主要項であること・内側の梯子（`R` は `Ω` だけの背骨） -/
theorem KOld.osp_facts {m : Nat} {X c P : Tm} {pre rest : List Tm} {R : Tm}
    (H : KOld m X c P pre rest R (info R).seq) (hsp : OSp m R) :
    (∀ k, (info (.K m)).seq.big (oT m pre (info R).seq c P (k + 1)) = oT m pre (info R).seq c P (k + 1)) ∧
    (∀ k, isPrincipal (oT m pre (info R).seq c P (k + 1)) = true) ∧
    (∀ k, LBI ((info R).seq.big (oT m pre (info R).seq c P k))
      ((info R).seq.big (oT m pre (info R).seq c P (k + 1)))) := by
  have hm := H.hm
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
  exact ⟨hbx, hp, fun k => (ospine_lbi hm (hγF k) (hγF (k + 1)) (H.mono k) (hγK (k + 1))
    (by rw [hbx k]; exact hp k) (hL0 k) R hsp H.hRF).1⟩

/-- `Ω` だけの背骨の列の 0 番目は `0` か主要項で、`Ψ` の節点でない -/
theorem osp_zero_facts {m : Nat} {R : Tm} (h : OSp m R) :
    ((info R).seq.big .zero = .zero ∨ isPrincipal ((info R).seq.big .zero) = true) ∧
    ∀ s p a, (info R).seq.big .zero ≠ .Psi s p a := by
  cases h with
  | base =>
    have e : (info (.K m)).seq.big .zero = base (.K m) := by
      show oadd (base (.K m)) .zero = base (.K m)
      exact oadd_zero _
    rw [e]
    by_cases hm1 : m ≤ 1
    · have e' : base (.K m) = .zero := by simp [base, hm1]
      rw [e']
      exact ⟨Or.inl rfl, fun s p a h => by cases h⟩
    · have e' : base (.K m) = .K (m - 1) := by simp [base, hm1]
      rw [e']
      exact ⟨Or.inr rfl, fun s p a h => by cases h⟩
  | om _ _ hb _ =>
    rw [hb]
    exact ⟨Or.inr rfl, fun s p a h => by cases h⟩

/-- 旧方式の K の対角化で、最後の加数 `R` が `Ω` だけの背骨の場合の列の区間の下界（調整なし、ずらし任意） -/
theorem lbi_diag_Kold_osp {π X : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} {R : Tm} (hsum : summands X = pre ++ [R]) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hsp : OSp m R) (i j : Nat)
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
  obtain ⟨-, -, hLx⟩ := H.osp_facts hsp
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

/-- 対角化の残り（旧方式の K の対角化で `R` が `Ω` だけの背骨の場合を除く） -/
def DiagRestGen6 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true) →
    ¬ (σ = π ∧ R ≠ π ∧ c = .zero ∧ i = 0) →
    ¬ (σ ≠ π ∧ IsTgt σ ∧ R ≠ σ ∧ c = .zero ∧ i = 0 ∧ PSpine σ R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ OSp m R) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen5_of (h : DiagRestGen6) : DiagRestGen5 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hIH
  by_cases hko : ∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ OSp m R
  · obtain ⟨m, rfl, rfl, hold, hsp⟩ := hko
    exact ladL_of_nat fun hd n => lbi_diag_Kold_osp ht hd hsum hdR hl hold hsp i j he n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hko hIH

/-- 全体の帰着（旧方式の K の対角化で `R` が `Ω` だけの背骨の場合を証明した後の葉） -/
theorem ladderLB_of_leaves25 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest8) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves24 hI (diagRestGen5_of hD) hS hSA hSD hSI hSM hFS hFL hFM

/-! ### 後者の種つきの旧方式 -/

/-- 後者の種 `P = Ψ^0_π(X - 1)`（`mi π = 1`）つきの旧方式の K の対角化（`X - 1 = pre ⊕ R ⊕ rest`、`R` は
    `K_m` か `Ω` だけの背骨、調整なし、塔の元は種より大きい）。種は全ての項に残り
    `t[n] = Ψ^0_π(pre ⊕ (R[γ_n] # P))`、`lbi_seed_gen` に渡す -/
theorem lbi_seed_Kold_osp {π X : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hsp : OSp m R)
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
  obtain ⟨hbx, hγp, hLx⟩ := H.osp_facts hsp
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
      true := fun n => hsp.prin (by rw [hbx n]; exact hγp n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
      Lt (.Psi .zero π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
        Lt u (.Psi .zero π (pred X)) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := osp_zero_facts hsp
      exact split_single (hxF 0) hP h1 (h2 _ _ _)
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

/-- `SuccAppRest8` のうち、後者の種つきの旧方式の K の対角化（`R` は `K_m` か `Ω` だけの背骨）の場合も除いたもの -/
def SuccAppRest9 : Prop :=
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
    LadL s

theorem succAppRest8_of (h : SuccAppRest9) : SuccAppRest8 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6
  by_cases hc : mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
  · obtain ⟨hmi, m, rest, hsumY, hdR, hold, hosp, hse, hgt⟩ := hc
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
      exact lbi_seed_Kold_osp ht hd' hs C.hw0 hmi hsumY hdR hlt hold hosp (he.trans hse) hgt n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info R).seq.dom = .big (.K m) from hdR, hlt', ↓reduceIte] at hd
      cases hd
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hc

/-- 全体の帰着（後者の種つきの旧方式の K の対角化を証明した後の葉） -/
theorem ladderLB_of_leaves26 (hI : InnerLadRest) (hD : DiagRestGen6) (hS : SeedLimRest2)
    (hSA : SuccAppRest9) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves25 hI hD hS (succAppRest8_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
