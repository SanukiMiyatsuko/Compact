import Compact.FS.LadKspDom

/-! 底の列（`q` 極限）の種の挿入で、`q = pre ⊕ R ⊕ Ξ_m(V)`、`R` が `K_m` を底にした背骨の場合。

* `inner_towerKS`：`inner_towerK0` の一般化。段ごとに部分項の集合 `S k` を取り替え、隙間を直接仮定する。 -/

namespace RTKA.Fund

open Tm W

/-- 塔 `γ` の各段の内側の下界（段ごとの集合 `S k` と隙間の仮定） -/
theorem inner_towerKS {m : Nat} {R : Tm} (hm : 1 ≤ m) (hsp : PSpine (.K m) R) (hRF : WNF R)
    (S : Nat → Tm → Prop) (hSF : ∀ k v, S k v → WNF v) (hSsub : ∀ k v u, S k v → u ∈ subs v → S k u)
    (hRS : ∀ k, S k R)
    (γ : Nat → Tm) (hγF : ∀ k, WNF (γ k)) (hγK : ∀ k, Lt (γ k) (.K m))
    (hmono : ∀ k, Lt (γ k) (γ (k + 1))) (hT : ∀ k, ∃ B, γ k = .Xi m B)
    (hG : ∀ k v, S k v → Le (γ k) v → Le v (γ (k + 1)) → False)
    (hfrR : ∀ f, f ∈ fr (.K m) R → Lt f (γ 0))
    (htw : ∀ n u, u ∈ subs (γ n) → IsXM u → S n u ∨ Lt u (.K m)) :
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
  have SG := spine_gapK (S k) (hSF k) (hSsub k) hm hξF hηF (hmono k) (hγK _) (hγb k) (hγb (k + 1)) (hγp k)
    (hγp (k + 1)) (by obtain ⟨B, e⟩ := hT k; rw [e]; intro h; cases h) (hG k)
  refine spine_lbiK (S k) (hSsub k) hm hξF hηF (hmono k) (hγK _) (hγb (k + 1)) (hT (k + 1)) hL
    (by obtain ⟨B, e⟩ := hT k; exact xi_big_cases (hγb k) e) ?_ R hsp (hRS k) hRF
    fun f hf => lt_of_lt_of_leY (hRF.of_mem_subs (fr_spec hf).1) (hγF 0) hηF (hfrR f hf) (hle0 (k + 1))
  intro τ Y hsp' hS' hRF'
  have hG' := (SG _ hsp' hS' hRF').1
  have hdom' := hsp'.domBigK
  obtain ⟨-, -, hKy, hyF, -, -⟩ := psi_level_loK hRF' hdom' hξF (hγK _)
  obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_loK hRF' hdom' hηF (hγK _)
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (γ k))
    (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | hρ
  · exact hG' ρ (hSsub k _ _ hS' hρ) (Or.inr h1) h2
  · rcases htw k ρ hρ hreg with h | h
    · exact hG' ρ h (Or.inr h1) h2
    · exact Lt.asymmY hyF hρF h1 (lt_transY hρF hKF hyF h hKy)

/-- 種 `Ξ_m(V)` と `t[0] = Ξ_m(A)`（`A < V`、`A` の前線は `Ξ_m(V)` 以下）の間の区間 `[Ξ_m(V), Ξ_m(A)]` には、
    部分項で閉じた集合 `S` の元は無い（`Ξ_m(V)` 自身が `S` に無いとき） -/
theorem xi_seed_gap {m : Nat} {V A : Tm} (hP : WNF (.Xi m V)) (hA : WNF (.Xi m A)) (hAV : Lt A V)
    (hfrA : ∀ w, w ∈ fr (.K m) A → Le w (.Xi m V))
    (S : Tm → Prop) (hSF : ∀ v, S v → WNF v) (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hnot : ¬ S (.Xi m V)) :
    ∀ v, S v → Le (.Xi m V) v → Le v (.Xi m A) → False := by
  have hm := hP.xi.1
  have hKF := WNF.K' hm
  have hVF := hP.xi.2.1
  have hAF := hA.xi.2.1
  have hAK : Lt (.Xi m A) (.K m) := (lt_K_iffY hA hm).mpr (Nat.le_refl _)
  have hlev1 : lev (.Xi m V) = m := by simp only [lev]
  suffices H : ∀ n v, v.size ≤ n → S v → Le (.Xi m V) v → Le v (.Xi m A) → False from
    fun v hv h1 h2 => H _ v (Nat.le_refl _) hv h1 h2
  intro n
  induction n with
  | zero =>
    intro v h
    have := Tm.size_pos v
    omega
  | succ n ih =>
    intro v hsz hv h1 h2
    have hvF := hSF v hv
    have hvK : Lt v (.K m) := lt_of_le_of_ltY hvF hA hKF h2 hAK
    have hlv : m ≤ lev v := by
      have := lev_le_of_le h1
      rwa [hlev1] at this
    have hlv' : lev v ≤ m := (lt_K_iffY hvF hm).mp hvK
    have hnl : ¬ Lt v (.Xi m V) := fun h => not_lt_of_leY hP hvF h1 h
    -- 部分項への帰着
    have hsub : ∀ u, u ∈ subs v → u.size < v.size → Le (.Xi m V) u → Le u (.Xi m A) → False :=
      fun u hu hus h1' h2' => ih u (by omega) (hSsub v u hv hu) h1' h2'
    cases v with
    | zero => exact hnl (zero_lt (by intro e; cases e))
    | one => exact hnl (coll_xi0 hP _ hvF (inC_one _ _) hvK)
    | K n' => exact hnl (coll_xi0 hP _ hvF (inC_K _ _ _) hvK)
    | plus a b =>
      refine hnl (lt_of_summands_lt hvF hP rfl fun u hu => ?_)
      have huF := (summands_WNF _ hvF u hu).1
      have hus : u.size < (Tm.plus a b).size := by
        rw [summands] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · simp only [Tm.size]
          omega
        · have := size_le_of_mem_summands b u hu
          simp only [Tm.size]
          omega
      refine Classical.byContradiction fun hn => ?_
      exact hsub u (mem_subs_of_mem_summands hu) hus (le_of_not_ltY huF hP hn)
        (le_transY huF hvF hA (summand_le hvF hu) h2)
    | Om e =>
      have heF := hvF.om.1
      have heO : Lt e (.Om e) := hvF.om.2.2
      refine hnl ((lt_om_OFG (xiOF m V)).mpr (Classical.byContradiction fun hn => ?_))
      exact hsub e (subs_om (self_mem_subs e)) (by simp only [Tm.size]; omega) (le_of_not_ltY heF hP hn)
        (Or.inr (lt_of_lt_of_leY heF hvF hA heO h2))
    | Xi n' a =>
      have hl : n' = m := by
        simp only [lev] at hlv hlv'
        omega
      subst hl
      have haF := hvF.xi.2.1
      have hne : V ≠ a := fun e => by subst e; exact hnot hv
      have hlt : Lt (.Xi n' V) (.Xi n' a) := by
        rcases h1 with e | h
        · exact absurd (by cases e; rfl) hne
        · exact h
      rcases (ff_xiY hP hvF hne).mp hlt with ⟨hVa, -⟩ | ⟨-, w, hw, hnw⟩
      · -- `V < a`
        rcases h2 with e | h2
        · cases e
          exact Lt.asymmY hAF hVF hAV hVa
        have hneA : a ≠ A := fun e => by subst e; exact Lt.irrefl _ h2
        rcases (ff_xiY hvF hA hneA).mp h2 with ⟨haA, -⟩ | ⟨-, w, hw, hnw⟩
        · exact Lt.asymmY hAF hVF hAV (lt_transY hVF haF hAF hVa haA)
        · have hwF := hAF.of_mem_subs (fr_spec hw).1
          exact hnw (lt_of_le_of_ltY hwF hP hvF (hfrA w hw) hlt)
      · -- `a < V`：`a` の前線に区間の元
        have hws := (fr_spec hw).1
        have hwF := haF.of_mem_subs hws
        have hwv : Lt w (.Xi n' a) := FWOrder.k2x hvF w hw
        exact hsub w (subs_xi hws) (by have := size_le_of_mem_subs hws; simp only [Tm.size]; omega)
          (le_of_not_ltY hwF hP hnw) (Or.inr (lt_of_lt_of_leY hwF hvF hA hwv h2))
    | Psi s ρ a =>
      have hPs := hvF.psi
      have hρF := hPs.piF
      have hlρ : lev ρ = m := by
        simp only [lev] at hlv hlv'
        omega
      have hρs : ρ ∈ subs (Tm.Psi s ρ a) := subs_psi_p (self_mem_subs ρ)
      have hvρ : Lt (.Psi s ρ a) ρ := lt_psi_targetY hvF
      by_cases hρA : Le ρ (.Xi m A)
      · exact hsub ρ hρs (by simp only [Tm.size]; omega)
          (Or.inr (lt_of_le_of_ltY hP hvF hρF h1 hvρ)) hρA
      · have hAρ : Lt (.Xi m A) ρ := Classical.byContradiction fun hn => hρA (le_of_not_ltY hA hρF hn)
        have h2' : Lt (.Psi s ρ a) (.Xi m A) := by
          rcases h2 with e | h
          · cases e
          · exact h
        rcases (lt_psi_xiY hlρ).mp h2' with h | ⟨hAa, hC⟩
        · exact hρA (le_of_ne_gtY hρF hA h)
        · have haF := hPs.aF
          have hC' : inC A a (.Psi s ρ a) = true := by
            refine (inC_frY hAF hKF hvF hAF haF hA.xi.2.2.2.2 (Or.inr hvK) (Or.inr hAa)).mpr fun w hw => ?_
            have hwF := hAF.of_mem_subs (fr_spec hw).1
            have hwv : Le w (.Psi s ρ a) := le_transY hwF hP hvF (hfrA w hw) h1
            rcases hwv with e | hwv
            · exfalso
              have hwV := hfrA w hw
              rw [e] at hwV
              have := le_antisymmY hvF hP hwV h1
              cases this
            · exact WFY.inC_of_ltY a hwF hvF hwv
          rw [hC'] at hC
          cases hC

/-- 底の列の種の挿入で `q = pre ⊕ R ⊕ p`（`p = Ξ_m(V)`）、`R ≠ K_m` が `K_m` を底にした背骨の場合。
    `Ξ_m(V)` が `R` の部分項でないことを仮定する。 -/
theorem ladL_vtail_xi_Ksp {m : Nat} {q V : Tm} {pre₂ : List Tm} {R₂ : Tm} {r₂ : SeqD}
    (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    (hsum : summands q = pre₂ ++ [R₂, .Xi m V])
    (hlt : Lt (s0X (.Xi m q) m q).first (.Xi m V))
    (hsp : splitGtD (.Xi m V) (info q).sums = some (pre₂, R₂, r₂))
    (he : (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q (.Xi m V))
    (hksp : PSpine (.K m) R₂) (hRK : R₂ ≠ .K m)
    (hnotR : Tm.Xi m V ∉ subs R₂) :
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
  have hltK : ltB (.K m) (.Xi m q) = false := by
    cases e : ltB (.K m) (.Xi m q) with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hρ hKF hρK)
  obtain ⟨-, -, hRU, -, hRx⟩ := kspine_facts hksp hRK hRF
  have hrd : (info R₂).seq.dom = .big (.K m) := hksp.domBigK
  have htK : ∀ k, Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) (.K m) := fun k =>
    lt_transY (htF k) hρ hKF (htρ k) hρK
  obtain ⟨γ, hγ⟩ : ∃ γ : Nat → Tm, ∀ k, γ k = gam (.Xi m q) (.K m) (.xi m) pre₂ R₂ (info R₂).seq .zero
      (.Xi m V) k := ⟨_, fun _ => rfl⟩
  have hnat : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (xA .zero pre₂ .zero ((info R₂).seq.big (γ k))) := by
    intro k
    rw [hseq0, app_nat_big hrd hltK _ (Or.inl (startCut_noseed rfl)), argOf_xi_KP, hγ]
    rfl
  have hγs : ∀ k, γ (k + 1) = (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k := by
    intro k
    have hyk := htF k
    rw [hnat k, hγ k] at hyk
    rw [hγ (k + 1), gam_xi_KP k hyk.xi.2.2.1 (leB_iff.mpr hyk.xi.2.2.2.1), hnat k, hγ k]
  have hγ0 : γ 0 = .Xi m V := by rw [hγ]; exact gam_xi_KP0
  have hγF : ∀ k, WNF (γ k) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact hP
    | succ k => rw [hγs k]; exact htF k
  have hγK : ∀ k, Lt (γ k) (.K m) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact hPK
    | succ k => rw [hγs k]; exact htK k
  have hxF : ∀ k, WNF ((info R₂).seq.big (γ k)) := fun k => (hRx _ (hγF k) (hγK k)).1
  have hxR : ∀ k, Lt ((info R₂).seq.big (γ k)) R₂ := fun k => (hRx _ (hγF k) (hγK k)).2.1
  have hA : ∀ k, xA .zero pre₂ .zero ((info R₂).seq.big (γ k)) = oadd (ofSummands pre₂) ((info R₂).seq.big (γ k)) := by
    intro k
    unfold xA
    rw [zero_nsum _ (hxF k), zero_nsum _ (hxF k)]
  have hnat' : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (oadd (ofSummands pre₂) ((info R₂).seq.big (γ k))) := fun k => by rw [hnat k, hA k]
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
      have h1' := spine_fr_topK hKF (Or.inl rfl) (hγF 0) (hγK 0) R₂ hksp hRF _ hPfr
      exact FWOrder.k2x hy0 _ (fr_oadd_of_right hpreF (hxF 0) h1')
    | succ k =>
      rw [hγs k, hγs (k + 1)]
      exact (htI.1.good k).2.2
  have hle1 : ∀ k, Le (γ 1) (γ (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 1 + 1)) ih (Or.inr (hmono (k + 1)))
  -- 段ごとの部分項の集合
  have hqs' : ∀ u, u ∈ subs q → u ∈ subs (.Psi .zero (.Xi m q) (sc q)) := fun u hu => subs_psi_p (subs_xi hu)
  have hRs : R₂ ∈ subs q := mem_subs_of_mem_summands hRm
  have hVs : V ∈ subs q := subs_trans (mem_subs_of_mem_summands hpm) (subs_xi (self_mem_subs V))
  let S : Nat → Tm → Prop := fun k v =>
    (k = 0 ∧ (v ∈ subs R₂ ∨ v ∈ subs V)) ∨ (k ≠ 0 ∧ v ∈ subs (.Psi .zero (.Xi m q) (sc q)))
  have hSt : ∀ k v, S k v → v ∈ subs (.Psi .zero (.Xi m q) (sc q)) := by
    rintro k v (⟨-, h | h⟩ | ⟨-, h⟩)
    · exact hqs' v (subs_trans hRs h)
    · exact hqs' v (subs_trans hVs h)
    · exact h
  have hSF : ∀ k v, S k v → WNF v := fun k v h => ht.of_mem_subs (hSt k v h)
  have hSsub : ∀ k v u, S k v → u ∈ subs v → S k u := by
    rintro k v u (⟨h0, h | h⟩ | ⟨h0, h⟩) hu
    · exact Or.inl ⟨h0, Or.inl (subs_trans h hu)⟩
    · exact Or.inl ⟨h0, Or.inr (subs_trans h hu)⟩
    · exact Or.inr ⟨h0, subs_trans h hu⟩
  have hRS : ∀ k, S k R₂ := by
    intro k
    cases k with
    | zero => exact Or.inl ⟨rfl, Or.inl (self_mem_subs R₂)⟩
    | succ k => exact Or.inr ⟨by omega, hqs' R₂ hRs⟩
  -- 始点の隙間：`R` と `V` の部分項は区間 `[Ξ_m(V), t[0]]` に無い
  have hgap : ∀ v, (v ∈ subs R₂ ∨ v ∈ subs V) → Le (.Xi m V) v →
      Le v ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat 0) → False := by
    have hA := htF 0
    rw [hnat' 0] at hA ⊢
    have hAF := wnf_ofSummands hN2
    have hAe : ofSummands (pre₂ ++ [R₂]) = oadd (ofSummands pre₂) R₂ :=
      eq_oadd_last hAF (summands_ofSummands _ (nfl_principal hN2))
    have hqe : q = oadd (ofSummands (pre₂ ++ [R₂])) (.Xi m V) := eq_oadd_last hqF hQ
    have hAq : Lt (ofSummands (pre₂ ++ [R₂])) q := by
      have h1 := oadd_lt_oadd hAF WNF.zero hP (zero_lt (by intro e; cases e))
      rw [oadd_zero, ← hqe] at h1
      exact h1
    have h0 : Lt (oadd (ofSummands pre₂) ((info R₂).seq.big (γ 0))) (oadd (ofSummands pre₂) R₂) :=
      oadd_lt_oadd hpreF (hxF 0) hRF (hxR 0)
    rw [← hAe] at h0
    have hAV := lt_transY hA.xi.2.1 hqF hVF (lt_transY hA.xi.2.1 hAF hqF h0 hAq) hqV
    refine xi_seed_gap hP hA hAV (fun w hw => ?_) (fun v => v ∈ subs R₂ ∨ v ∈ subs V)
      (fun v hv => by rcases hv with hv | hv; exact hRF.of_mem_subs hv; exact hVF.of_mem_subs hv)
      (fun v u hv hu => by rcases hv with hv | hv; exact Or.inl (subs_trans hv hu); exact Or.inr (subs_trans hv hu))
      (fun h => by
        rcases h with h | h
        · exact hnotR h
        · have := size_le_of_mem_subs h
          simp only [Tm.size] at this
          omega)
    rcases mem_fr_oadd hpreF (hxF 0) hw with h | h
    · exact Or.inr (hfrpre w h)
    · rcases spine_fr_botK hKF (Or.inl rfl) (hγF 0) (hγK 0) R₂ hksp hRF w h with h | h
      · exact Or.inr (hfrR w h)
      · rw [hγ0] at h
        exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hPK h)
  have hG : ∀ k v, S k v → Le (γ k) v → Le v (γ (k + 1)) → False := by
    intro k v hv h1 h2
    cases k with
    | zero =>
      rcases hv with ⟨-, hv⟩ | ⟨h0, -⟩
      · rw [hγ0] at h1
        rw [hγs 0] at h2
        exact hgap v hv h1 h2
      · exact h0 rfl
    | succ k =>
      have hvs := hSt _ v hv
      have hvF := ht.of_mem_subs hvs
      rw [hγs (k + 1)] at h2
      have hvt : Lt v (.Psi .zero (.Xi m q) (sc q)) :=
        lt_of_le_of_ltY hvF (htF (k + 1)) ht h2 (htI.1.good (k + 1)).2.1
      have hv0 := htI.2 0 v hvs hvt.ne hvt
      rw [← hγs 0] at hv0
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) (hγF (k + 1)) hvF (hle1 k) h1) hv0
  have hqsub : ∀ u, u ∈ subs (ofSummands pre₂) → IsXM u → u ∈ subs q := fun u h hX => by
    obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands pre₂ h hX
    exact subs_trans (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_left _ hx)) hux
  have htw : ∀ n u, u ∈ subs (γ n) → IsXM u → S n u ∨ Lt u (.K m) := by
    intro n
    induction n with
    | zero =>
      intro u hu _
      rw [hγ0] at hu
      simp only [subs, List.mem_cons] at hu
      rcases hu with e | hu
      · rw [e]
        exact Or.inr hPK
      · exact Or.inl (Or.inl ⟨rfl, Or.inr hu⟩)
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
        · exact Or.inl (Or.inr ⟨by omega, hqs' u (hqsub u h hX)⟩)
        · rcases spine_xm_subsK R₂ hksp _ u (hγF n) h hX with h | h
          · exact Or.inl (Or.inr ⟨by omega, hqs' u (subs_trans hRs h)⟩)
          · rcases ih u h hX with h | h
            · exact Or.inl (Or.inr ⟨by omega, hSt n u h⟩)
            · exact Or.inr h
  have hfrR' : ∀ f, f ∈ fr (.K m) R₂ → Lt f (γ 0) := fun f hf => by rw [hγ0]; exact hfrR f hf
  have IT := inner_towerKS hm hksp hRF S hSF hSsub hRS γ hγF hγK hmono hT hG hfrR' htw
  have hγb : ∀ k, (info (.K m)).seq.big (γ k) = γ k := by
    intro k
    obtain ⟨B, e⟩ := hT k
    have h := hγF k
    rw [info_K_big, e]
    rw [e] at h
    exact oadd_base_xi h
  have hge : ∀ k, ∀ s, s ∈ pre₂ → ∀ u, u ∈ summands ((info R₂).seq.big (γ k)) → Le u s :=
    fun k => ge_of_last hN2 hRF (hxF k) (hxR k)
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
    · obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      have := floor_gap_fr ht hd n f
        ((mem_fr_iff hqF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs', hfs⟩)
      rw [hnat' n] at this
      exact Or.inr this
    · rcases spine_fr_botK hKF (Or.inl rfl) (hγF (n + 1)) (hγK (n + 1)) R₂ hksp hRF f h with h | h
      · have := floor_gap_fr ht hd n f ((mem_fr_iff hqF).mpr ⟨R₂, hRm, h⟩)
        rw [hnat' n] at this
        exact Or.inr this
      · rw [hγs n, hnat' n] at h
        have hk := htK n
        rw [hnat' n] at hk
        exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hk h)
  induction n with
  | zero =>
    refine hstep 0 ?_
    rw [hγb 0, hγb 1, hγ0, hγs 0]
    exact hSR0 0
  | succ n ih =>
    refine hstep (n + 1) ?_
    rw [hγb, hγb, hγs n, hγs (n + 1)]
    exact ih

/-! ### 葉の帰着 -/

/-- 底の場合（`q` 極限）の種の挿入の残り：`FloorXiLimRest7` から、列が ω 型でない場合と、種が `Ξ_m(V)` で
    `R` が `K_m` を底にした背骨（`Ξ_m(V)` を部分項に持たない）の場合を除いたもの -/
def FloorXiLimRest8 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    (∃ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p ∧ Lt (s0X (.Xi m q) m q).first p ∧
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) ∧
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p ∧
      ¬ (∃ V, p = .Xi m V ∧ summands q = pre₂ ++ [R₂, .Xi m V] ∧
        (dom R₂ = .omega ∨ R₂ = .K m ∨ (PSpine (.K m) R₂ ∧ Tm.Xi m V ∉ subs R₂)))) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest7_of (h : FloorXiLimRest8) : FloorXiLimRest7 := by
  intro m q pre R ht hs hsum hIH hc
  by_cases hd : (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega
  · obtain ⟨p, pre₂, R₂, r₂, hp, hlt, hsp, he, hx⟩ := hc
    by_cases hk : ∃ V, p = .Xi m V ∧ summands q = pre₂ ++ [R₂, .Xi m V] ∧ PSpine (.K m) R₂ ∧ R₂ ≠ .K m ∧
        Tm.Xi m V ∉ subs R₂
    · obtain ⟨V, rfl, hsum2, hksp, hRK, hnot⟩ := hk
      exact ladL_vtail_xi_Ksp ht hs hsum2 hlt hsp he hksp hRK hnot
    · refine h m q pre R ht hs hsum hIH hd ⟨p, pre₂, R₂, r₂, hp, hlt, hsp, he, ?_⟩
      rintro ⟨V, hpV, hsum2, hR | hR | ⟨hksp, hnot⟩⟩
      · exact hx ⟨V, hpV, hsum2, Or.inl hR⟩
      · exact hx ⟨V, hpV, hsum2, Or.inr hR⟩
      · by_cases hRK : R₂ = .K m
        · exact hx ⟨V, hpV, hsum2, Or.inr hRK⟩
        · exact hk ⟨V, hpV, hsum2, hksp, hRK, hnot⟩
  · exact ladL_of_nat fun hd' => absurd hd' hd

/-- 全体の帰着（種の挿入で `R` が `K_m` を底にした背骨の場合を証明した後の 8 個の葉） -/
theorem ladderLB_of_leaves91 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest8) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves90 hI hD hS hSA hSD hSI (floorXiLimRest7_of hFL) hFM

end RTKA.Fund
