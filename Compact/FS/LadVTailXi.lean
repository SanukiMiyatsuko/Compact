import Compact.FS.LadXiSeedGen

/-! 底の列（`Ξ_m(q)`、`q` 極限）の種の挿入の近似で、最後の加数が種 `p = Ξ_m(V)` の場合（`q = pre ⊕ R ⊕ p`）。

* `vtail_xi_arg_gt`：隙間により `V > q`（`q[0]+1 < V < q` なら `V = pre ⊕ R ⊕ v` の `v ∈ (p[0]+1, p)` が `p` の部分項で
  隙間に反し、`V < q[0]+1` で `V` の前線が最初の近似以上なら、その前線は `p` の部分項で `p[0]` 未満）。
* `R` が ω 型なら種つきの Ξ の列 `lbi_xi_seed_nat_gen`、`R = K_m` なら塔の始点が種の対角化 `lbi_xi_seedK`。 -/

namespace RTKA.Fund

open Tm W

theorem ofSummands_suffix_subs : ∀ (pre : List Tm) {L : List Tm}, L ≠ [] →
    ofSummands L ∈ subs (ofSummands (pre ++ L))
  | [], L, _ => by simpa using self_mem_subs (ofSummands L)
  | a :: pre, L, hL => by
    have hne : pre ++ L ≠ [] := by simp [hL]
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, pre ++ L = b :: rest := by
      cases h : pre ++ L with
      | nil => exact absurd h hne
      | cons b rest => exact ⟨b, rest, rfl⟩
    have e : ofSummands (a :: (pre ++ L)) = .plus a (ofSummands (pre ++ L)) := by
      rw [hbr]
      rfl
    rw [List.cons_append, e]
    exact subs_plus_r (ofSummands_suffix_subs pre hL)

/-- 連結の和の後ろの部分は部分項 -/
theorem mem_subs_oadd_right {pre : List Tm} {v : Tm} (hpreN : NFL pre) (hv : WNF v) (hv0 : v ≠ .zero)
    (hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands v → Le u s) : v ∈ subs (oadd (ofSummands pre) v) := by
  have hN : NFL (pre ++ summands v) := nfl_append hpreN (nfl_summands hv) fun a b ha hb => by
    have haF := List.mem_of_getLast? ha
    have hbF := List.mem_of_head? hb
    exact ne_gt_of_le (hge a haF b hbF)
  have e := oadd_assoc_pre (pre := pre) (M := summands v) hN WNF.zero (fun s _ u hu => by simp [summands] at hu)
  rw [oadd_zero, oadd_zero, ofSummands_summands v hv] at e
  rw [e]
  have hL : summands v ≠ [] := fun h => hv0 (eq_zero_of_summands_nil h)
  have := ofSummands_suffix_subs pre hL
  rwa [ofSummands_summands v hv] at this

/-- 底の列の種の挿入で最後の加数が種 `Ξ_m(V)` なら `V > q` -/
theorem vtail_xi_arg_gt {m : Nat} {q V : Tm} {Q : List Tm} (hq : WNF (.Xi m q)) (hs : ¬ isSucc q = true)
    (hsum : summands q = Q ++ [.Xi m V]) (hlt : Lt (s0X (.Xi m q) m q).first (.Xi m V)) : Lt q V := by
  have ht := wnf_base_xi hq
  have hm := hq.xi.1
  have hKF := WNF.K' hm
  have hqF := hq.xi.2.1
  have hq0 := hq.xi.2.2.1
  have hc0 : Chain (.Xi m q) (.Xi m q) := .refl _
  have hIS : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIS hc0
  obtain ⟨pre, R, hsum', hR1, -, -, hs0, o0⟩ := s0x_out ht hc0 hS hqs hqσ hq0 hs
  obtain ⟨-, -, -, -, hsF1, -⟩ := o0.form _ o0.mem
  obtain ⟨hpre, hRe⟩ := List.append_inj' (hsum.symm.trans hsum') rfl
  have hRe' : R = .Xi m V := by simpa using hRe.symm
  subst hpre hRe'
  have hN : NFL (Q ++ [.Xi m V]) := hsum ▸ nfl_summands hqF
  have hpm : Tm.Xi m V ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hP : WNF (.Xi m V) := ((nfl_summands hqF).1 _ hpm).1
  have hVF := hP.xi.2.1
  have hPK : Lt (.Xi m V) (.K m) := (lt_K_iffY hP hm).mpr (Nat.le_refl _)
  have hpreN : NFL Q := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  -- `p[0] = base p`
  have hfp : fund (.Xi m V) .zero = base (.Xi m V) := fund_reg_zero (info_reg_of (Or.inl ⟨m, V, rfl⟩))
  have hbF : WNF (base (.Xi m V)) := wnf_base_xi hP
  have hdR : dom (.Xi m V) = .omega ∨ ∃ σ, dom (.Xi m V) = .big σ := Or.inr ⟨_, rfl⟩
  have hfq : fund q .zero = oadd (ofSummands Q) (base (.Xi m V)) := by
    rw [fund_of_summands_last Q hqF hsum, hfp]
  have hRle : ∀ s, s ∈ Q → Le (.Xi m V) s := fun s hs' =>
    le_of_ne_gtY hP (hpreN.1 s hs').1 (le_of_nfl_append (rest := []) hN s hs')
  have hbP : Lt (base (.Xi m V)) (.Xi m V) := by
    have := fund_zero_lt hP (by intro e; cases e)
    rwa [hfp] at this
  have hge : ∀ s, s ∈ Q → ∀ u, u ∈ summands (base (.Xi m V)) → Le u s := by
    intro s hs' u hu
    rw [summands_principal rfl, List.mem_singleton] at hu
    rw [hu]
    exact Or.inr (lt_of_lt_of_leY hbF hP (hpreN.1 s hs').1 hbP (hRle s hs'))
  have h1pre : ∀ s, s ∈ Q → Le .one s := fun s hs' =>
    le_transY WNF.one hP (hpreN.1 s hs').1 (Or.inr (one_lt_of_prin hP rfl (by intro e; cases e))) (hRle s hs')
  have hV₀ : xA .one Q .zero (fund (.Xi m V) .zero) = succT (fund q .zero) := by
    unfold xA
    rw [hfp, zero_nsum _ hbF, nsum_one_left hbF, hfq]
    exact oadd_succT hpreN hbF hge h1pre
  have hfirst : (s0X (.Xi m q) m q).first = .Xi m (succT (fund q .zero)) := by
    rw [hs0, app_xi_first hdR, hV₀]
  rw [hfirst] at hsF1 hlt
  have hz0F : WNF (fund q .zero) := fund_wnf hqF WNF.zero
  have hsz : summands (fund q .zero) = Q ++ summands (base (.Xi m V)) := by
    rw [hfq]
    exact summands_oadd_le hpreN hbF hge
  -- `p[0]` は最初の近似未満
  have hbX : Lt (base (.Xi m V)) (.Xi m (succT (fund q .zero))) := by
    refine lt_xi_of_frK hsF1 hbF (lt_transY hbF hP hKF hbP hPK) fun f hf => ?_
    have hfz : f ∈ fr (.K m) (fund q .zero) := (mem_fr_iff hz0F).mpr
      ⟨base (.Xi m V), by rw [hsz]; exact List.mem_append_right _ (by rw [summands_principal rfl]; exact List.mem_singleton.mpr rfl), hf⟩
    exact FWOrder.k2x hsF1 f (by rw [fr_succT]; exact hfz)
  -- `p` の隙間
  have hdp0 : dom (.Xi m V) ≠ .zero := fun e => by cases e
  have hdp1 : dom (.Xi m V) ≠ .one := fun e => by cases e
  have hgap : ∀ v, v ∈ subs V → Lt v (.Xi m V) → Lt v (base (.Xi m V)) := fun v hv hlt' => by
    have := gap_first hP rfl hdp0 hdp1 (subs_xi hv) (ne_of_size_lt (by
      have := size_le_of_mem_subs hv
      simp only [Tm.size]
      omega)) hlt'
    rwa [hfp] at this
  have hVq : V ≠ q := fun e => by
    have h1 := size_le_of_mem_subs (mem_subs_of_mem_summands hpm)
    rw [← e] at h1
    simp only [Tm.size] at h1
    omega
  rcases triY hqF hVF with h | e | h
  · exact h
  · exact absurd e.symm hVq
  · exfalso
    have hne : succT (fund q .zero) ≠ V := fun e => by
      rw [e] at hlt
      exact Lt.irrefl _ hlt
    rcases (ff_xiY hsF1 hP hne).mp hlt with ⟨haV, -⟩ | ⟨-, w, hw, hnw⟩
    · -- `q[0] + 1 < V < q`
      have hsb : Lt (succT (base (.Xi m V))) (.Xi m V) :=
        succT_lt_of_not_succ hbF hP (by simp [isSucc, summands]) hbP
      have hqe : q = oadd (ofSummands Q) (.Xi m V) := eq_oadd_last hqF hsum
      have ha_eq : succT (fund q .zero) = oadd (ofSummands Q) (succT (base (.Xi m V))) := by
        rw [hfq]
        exact (oadd_succT hpreN hbF hge h1pre).symm
      obtain ⟨v, hvF, hbv, hvp, hVe, hge'⟩ := between_pre hN (succT_WNF hbF) hsb hVF
        (by rw [← ha_eq]; exact Or.inr haV) (by rw [← hqe]; exact h)
      have hv0 : v ≠ .zero := fun e => by
        rw [e] at hbv
        rcases hbv with e' | e'
        · have := isSucc_succT (base (.Xi m V))
          rw [e'] at this
          simp [isSucc, summands] at this
        · exact not_lt_zero _ e'
      have hvs : v ∈ subs V := by
        rw [hVe]
        exact mem_subs_oadd_right hpreN hvF hv0 hge'
      have hvb := hgap v hvs hvp
      exact not_lt_of_leY (succT_WNF hbF) hvF hbv (lt_transY hvF hbF (succT_WNF hbF) hvb (lt_succT _))
    · -- `V < q[0] + 1` で `V` の前線が最初の近似以上
      have hwF : WNF w := hVF.of_mem_subs (fr_spec hw).1
      have hwp : Lt w (.Xi m V) := FWOrder.k2x hP w hw
      have hwb := hgap w (fr_spec hw).1 hwp
      exact hnw (lt_transY hwF hbF hsF1 hwb hbX)

/-- 底の列の最初の近似は `Ξ_m(q[0] + 1)`（`q` 極限） -/
theorem s0_first_xi {m : Nat} {q : Tm} (hq : WNF (.Xi m q)) (hs : ¬ isSucc q = true) :
    (s0X (.Xi m q) m q).first = .Xi m (succT (fund q .zero)) ∧ WNF (.Xi m (succT (fund q .zero))) := by
  have ht := wnf_base_xi hq
  have hqF := hq.xi.2.1
  have hq0 := hq.xi.2.2.1
  have hc0 : Chain (.Xi m q) (.Xi m q) := .refl _
  have hIS : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIS hc0
  obtain ⟨pre, R, hsum, hR1, -, -, hs0, o0⟩ := s0x_out ht hc0 hS hqs hqσ hq0 hs
  obtain ⟨-, -, -, -, hsF1, -⟩ := o0.form _ o0.mem
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hRm : R ∈ summands q := by
    rw [hsum]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRN := (nfl_summands hqF).1 R hRm
  have hRF := hRN.1
  have hR0 : R ≠ .zero := fun e' => by
    have := hRN.2
    rw [e'] at this
    cases this
  have hRs : ¬ isSucc R = true := fun h' => by
    rw [isSucc_principal hRN.2] at h'
    exact hR1 (beq_iff_eq.mp h')
  have hdR : dom R = .omega ∨ ∃ σ, dom R = .big σ := by
    cases hd : dom R with
    | zero => exact absurd ((dom_eq_zero_iff hRF).mp hd) hR0
    | one => exact absurd ((dom_eq_one_iff hRF).mp hd) hRs
    | omega => exact Or.inl rfl
    | big σ => exact Or.inr ⟨σ, rfl⟩
  have hx0F := fund_wnf hRF WNF.zero
  have hpreN : NFL pre := nfl_append_left hN
  have hfq : fund q .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hqF hsum
  have hRle : ∀ s, s ∈ pre → Le R s := fun s hs' =>
    le_of_ne_gtY hRF (hpreN.1 s hs').1 (le_of_nfl_append (rest := []) hN s hs')
  have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (fund R .zero) → Le u s := by
    intro s hs' u hu
    have hsF := (hpreN.1 s hs').1
    have huF := ((nfl_summands hx0F).1 u hu).1
    exact le_transY huF hRF hsF (le_transY huF hx0F hRF (summand_le hx0F hu) (fund_zero_le hRF)) (hRle s hs')
  have h1R : Lt .one R := one_lt_of_prin hRF hRN.2 hR1
  have h1pre : ∀ s, s ∈ pre → Le .one s := fun s hs' =>
    le_transY WNF.one hRF (hpreN.1 s hs').1 (Or.inr h1R) (hRle s hs')
  have hV₀ : xA .one pre .zero (fund R .zero) = succT (fund q .zero) := by
    unfold xA
    rw [zero_nsum _ hx0F, nsum_one_left hx0F, hfq]
    exact oadd_succT hpreN hx0F hge h1pre
  have hfirst : (s0X (.Xi m q) m q).first = .Xi m (succT (fund q .zero)) := by
    rw [hs0, app_xi_first hdR, hV₀]
  rw [hfirst] at hsF1
  exact ⟨hfirst, hsF1⟩

/-- 底の列の種の挿入で `q = pre ⊕ R ⊕ p`（`p = Ξ_m(V)`）、`R` が ω 型か `K_m` の場合 -/
theorem ladL_vtail_xi {m : Nat} {q V : Tm} {pre₂ : List Tm} {R₂ : Tm} {r₂ : SeqD}
    (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    (hsum : summands q = pre₂ ++ [R₂, .Xi m V])
    (hlt : Lt (s0X (.Xi m q) m q).first (.Xi m V))
    (hsp : splitGtD (.Xi m V) (info q).sums = some (pre₂, R₂, r₂))
    (he : (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q (.Xi m V))
    (hR : dom R₂ = .omega ∨ R₂ = .K m) (hIH : SubLad (.Psi .zero (.Xi m q) (sc q))) :
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hKF := WNF.K' hm
  have hqF := hρ.xi.2.1
  have hQ : summands q = (pre₂ ++ [R₂]) ++ [.Xi m V] := by rw [hsum]; simp
  have hqV := vtail_xi_arg_gt hρ hs hQ hlt
  obtain ⟨hfirst, hsF1⟩ := s0_first_xi hρ hs
  rw [hfirst] at hlt
  have hpm : Tm.Xi m V ∈ summands q := by rw [hsum]; simp
  have hP : WNF (.Xi m V) := ((nfl_summands hqF).1 _ hpm).1
  have hVF := hP.xi.2.1
  have hPK : Lt (.Xi m V) (.K m) := (lt_K_iffY hP hm).mpr (Nat.le_refl _)
  have hRm : R₂ ∈ summands q := by rw [hsum]; simp
  have hRN := (nfl_summands hqF).1 R₂ hRm
  have hRF := hRN.1
  have hNQ : NFL ((pre₂ ++ [R₂]) ++ [.Xi m V]) := hQ ▸ nfl_summands hqF
  have hN2 : NFL (pre₂ ++ [R₂]) := nfl_append_left hNQ
  have hpreN : NFL pre₂ := nfl_append_left hN2
  have hpreF := wnf_ofSummands hpreN
  have hRle : ∀ s, s ∈ pre₂ → Le R₂ s := fun s hs' =>
    le_of_ne_gtY hRF (hpreN.1 s hs').1 (le_of_nfl_append (rest := []) hN2 s hs')
  -- `q[0] = (pre₂ ⊕ R₂) ⊕ p[0]` の前線は種未満
  have hz0F : WNF (fund q .zero) := fund_wnf hqF WNF.zero
  have hfrz : ∀ f, f ∈ fr (.K m) (fund q .zero) → Lt f (.Xi m V) := fun f hf =>
    lt_transY (hz0F.of_mem_subs (fr_spec hf).1) hsF1 hP (FWOrder.k2x hsF1 f (by rw [fr_succT]; exact hf)) hlt
  have hfp : fund (.Xi m V) .zero = base (.Xi m V) := fund_reg_zero (info_reg_of (Or.inl ⟨m, V, rfl⟩))
  have hfq : fund q .zero = oadd (ofSummands (pre₂ ++ [R₂])) (base (.Xi m V)) := by
    rw [fund_of_summands_last (pre₂ ++ [R₂]) hqF hQ, hfp]
  have hbF : WNF (base (.Xi m V)) := wnf_base_xi hP
  have hbP : Lt (base (.Xi m V)) (.Xi m V) := by
    have := fund_zero_lt hP (by intro e; cases e)
    rwa [hfp] at this
  have hRle2 : ∀ s, s ∈ pre₂ ++ [R₂] → Le (.Xi m V) s := fun s hs' =>
    le_of_ne_gtY hP ((hN2.1 s hs').1) (le_of_nfl_append (rest := []) hNQ s hs')
  have hsz : summands (fund q .zero) = (pre₂ ++ [R₂]) ++ [base (.Xi m V)] := by
    rw [hfq, summands_oadd_le hN2 hbF (fun s hs' u hu => by
      rw [summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact Or.inr (lt_of_lt_of_leY hbF hP (hN2.1 s hs').1 hbP (hRle2 s hs'))), summands_principal rfl]
  have hfrQ : ∀ s f, s ∈ pre₂ ++ [R₂] → f ∈ fr (.K m) s → Lt f (.Xi m V) := fun s f hs' hf =>
    hfrz f ((mem_fr_iff hz0F).mpr ⟨s, by rw [hsz]; exact List.mem_append_left _ hs', hf⟩)
  have hfrR : ∀ f, f ∈ fr (.K m) R₂ → Lt f (.Xi m V) := fun f hf => hfrQ R₂ f (by simp) hf
  have hfrpre : ∀ f, f ∈ fr (.K m) (ofSummands pre₂) → Lt f (.Xi m V) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    exact hfrQ s f (List.mem_append_left _ hs') hfs
  -- `q` の前線は種以下
  have hfrq : ∀ f, f ∈ fr (.K m) q → Le f (.Xi m V) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hqF).mp hf
    rw [hQ] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · exact Or.inr (hfrQ s f hs' hfs)
    · rw [List.mem_singleton] at hs'
      rw [hs'] at hfs
      exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, V, rfl⟩) hPK hfs)
  -- `R₂ > p`、`K_m ≤ R₂`
  obtain ⟨L₀, rest₀, -, -, hpR₂, -, -⟩ := splitGtD_spec hsp
  have hpR : Lt (.Xi m V) R₂ := ltB_iff.mp hpR₂
  have hKR : Le (.K m) R₂ := by
    refine le_of_not_ltY hRF hKF fun hRK => ?_
    obtain ⟨f, hf, hPf⟩ := front_ge_xi hP hRF (Or.inr hpR) hRK
    exact not_lt_of_leY hP (hRF.of_mem_subs (fr_spec hf).1) hPf (hfrR f hf)
  -- 列の形
  have hr₂ : r₂ = (info R₂).seq := by
    obtain ⟨L, rest, hys, -, -, -, -⟩ := splitGtD_spec hsp
    exact coh_sums q (R₂, r₂) (by rw [hys]; simp)
  subst hr₂
  have hv : vTail (.Xi m q) m q (.Xi m V) = .app (.Xi m q) (.xi m) pre₂ R₂ (info R₂).seq (.Xi m V) .zero := by
    unfold vTail
    rw [hsp]
    dsimp only
    rw [mkApp_xi (Or.inr hpR₂)]
  -- 種の厳密な戻りの上界：`Ξ_m(q) ≤ Ξ_m(V+1)`
  have hρle : Lt V (succK m) → Le (.Xi m q) (.Xi m (succT V)) := fun hVS => by
    have hz := wnf_xi_succT hP hVS
    have hne : V ≠ succT V := fun e => by
      have := lt_succT V
      rw [← e] at this
      exact Lt.irrefl _ this
    have hPz : Lt (.Xi m V) (.Xi m (succT V)) := (ff_xiY hP hz hne).mpr
      (Or.inl ⟨lt_succT V, fun f hf => FWOrder.k2x hz f (by rw [fr_succT]; exact hf)⟩)
    refine le_xi_of_fr hρ hz (Or.inr (lt_transY hqF hVF (succT_WNF hVF) hqV (lt_succT V))) fun f hf => ?_
    exact lt_of_le_of_ltY (hqF.of_mem_subs (fr_spec hf).1) hP hz (hfrq f hf) hPz
  refine ladL_of_nat fun hd n => ?_
  have htI := seqI_dom_nat ht hd
  have htF : ∀ k, WNF ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) := fun k => (htI.1.good k).1
  have htρ : ∀ k, Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) (.Xi m q) := fun k =>
    lt_transY (htF k) ht hρ (htI.1.good k).2.1 (lt_psi_targetY ht)
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have hSR0 : ∀ k, LBI (.Xi m V) ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) := fun k =>
    lbi_xi_seed_ret hP (htF k) (lt_transY (htF k) hρ hKF (htρ k) hρK) fun hVS =>
      le_transY (htF k) hρ (wnf_xi_succT hP hVS) (Or.inr (htρ k)) (hρle hVS)
  have hseq0 : (info (.Psi .zero (.Xi m q) (sc q))).seq =
      .app (.Xi m q) (.xi m) pre₂ R₂ (info R₂).seq (.Xi m V) .zero := by rw [he, hv]
  rcases hR with hdR | rfl
  · -- `R₂` が ω 型
    have hRK' : Lt (.K m) R₂ := by
      rcases hKR with e | h
      · rw [← e] at hdR
        cases hdR
      · exact h
    have hRS : Lt R₂ (succK m) := by
      have hqS : Le q (succK m) := le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1
      rcases le_transY hRF hqF (WNF.succK hm) (summand_le hqF hRm) hqS with e | h
      · rw [e] at hdR
        exact absurd hdR (by simp [dom, info, SeqD.dom, succK, isSucc, summands])
      · exact h
    have hRs : R₂ ∈ subs (.Psi .zero (.Xi m q) (sc q)) := subs_psi_p (subs_xi (mem_subs_of_mem_summands hRm))
    have hRne : R₂ ≠ .Psi .zero (.Xi m q) (sc q) := ne_of_size_lt (by
      have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
      simp only [Tm.size]
      omega)
    have hLR := (hIH R₂ hRs hRne).nat hdR
    have hRC : inC R₂ V (.Xi m V) = true := by
      have hqC : inC (ofSummands (summands q)) q (.K m) = true := by
        rw [ofSummands_summands q hqF]
        exact hρ.xi.2.2.2.2
      have h0 : inC R₂ q (.K m) = true := (inC_ofSummands _).mp hqC R₂ hRm
      exact inC_of_fr_lt hRF hKF hP hqF hVF h0 (Or.inr hPK) (Or.inr hqV) hfrR
    have hpRV : Le (oadd (ofSummands pre₂) R₂) V := by
      have hAF := wnf_ofSummands hN2
      have hAe : ofSummands (pre₂ ++ [R₂]) = oadd (ofSummands pre₂) R₂ :=
        eq_oadd_last hAF (summands_ofSummands _ (nfl_principal hN2))
      have hqe : q = oadd (ofSummands (pre₂ ++ [R₂])) (.Xi m V) := eq_oadd_last hqF hQ
      have hAq : Lt (ofSummands (pre₂ ++ [R₂])) q := by
        have h1 := oadd_lt_oadd hAF WNF.zero hP (zero_lt (by intro e; cases e))
        rw [oadd_zero, ← hqe] at h1
        exact h1
      rw [← hAe]
      exact Or.inr (lt_transY hAF hqF hVF hAq hqV)
    have hnb : ∀ σ, (info R₂).seq.dom ≠ .big σ := fun σ e => by
      rw [show (info R₂).seq.dom = dom R₂ from rfl, hdR] at e
      cases e
    have hseq : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
        .Xi m (xA .zero pre₂ (.Xi m V) ((info R₂).seq.nat k)) := fun k => by
      rw [hseq0, app_nat_of_not_big hnb k]
      rfl
    exact lbi_xi_seed_nat_gen ht hd hP hpreN hRF hRN.2 hRle hRK' hRS hdR hLR hfrpre hRC hpRV hseq hSR0 n
  · -- `R₂ = K_m`：塔の始点が種の対角化
    have hltK : ltB (.K m) (.Xi m q) = false := by
      cases e : ltB (.K m) (.Xi m q) with
      | false => rfl
      | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hρ hKF hρK)
    have hgap : ∀ k f, f ∈ fr (.K m) (ofSummands pre₂) →
        Lt f ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) := fun k f hf => by
      obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact floor_gap_fr ht hd k f ((mem_fr_iff hqF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs', hfs⟩)
    exact lbi_xi_seedK ht hd hseq0 (fun _ => rfl) rfl hltK hpreN hRle rfl hP hgap (hSR0 0) n

end RTKA.Fund

namespace RTKA.Fund

open Tm W

/-- 底の場合（`q` 極限）の残り：`R` の対角化か、種が `Ξ_m(V)` で最後の加数が種・`R` が ω 型か `K_m` でない種の挿入 -/
def FloorXiLimRest5 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) →
    ((∃ σ, dom R = .big σ ∧ ltB σ (.Xi m q) = false ∧ R ≠ .K m ∧ R ≠ succK m ∧
      ((info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq .zero .one ∨
       (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (.shift (info R).seq) .zero .one)) ∨
     (∃ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p ∧ Lt (s0X (.Xi m q) m q).first p ∧
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) ∧
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p ∧
      ¬ (∃ V, p = .Xi m V ∧ summands q = pre₂ ++ [R₂, .Xi m V] ∧ (dom R₂ = .omega ∨ R₂ = .K m)))) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest4_of (h : FloorXiLimRest5) : FloorXiLimRest4 := by
  intro m q pre R ht hq hsum hIH hc
  rcases hc with hd | ⟨p, x, hp, hlt, hsp, he⟩
  · exact h m q pre R ht hq hsum hIH (Or.inl hd)
  · obtain ⟨pre₂, R₂, r₂⟩ := x
    by_cases hx : ∃ V, p = .Xi m V ∧ summands q = pre₂ ++ [R₂, .Xi m V] ∧ (dom R₂ = .omega ∨ R₂ = .K m)
    · obtain ⟨V, rfl, hsum2, hR⟩ := hx
      exact ladL_vtail_xi ht hq hsum2 hlt hsp he hR hIH
    · exact h m q pre R ht hq hsum hIH (Or.inr ⟨p, pre₂, R₂, r₂, hp, hlt, hsp, he, hx⟩)

/-- 全体の帰着（底の種の挿入の種 `Ξ_m(V)` の場合を証明した後の葉） -/
theorem ladderLB_of_leaves10 (hA : AdjCaseGen) (hD : DiagRestGen3) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves9 hA hD hS hSA hSD hSI hSM hFS (floorXiLimRest4_of hFL) hFM

end RTKA.Fund
