import Compact.FS.LadKTowDiag
import Compact.FS.LadAdjT

/-! 極限の引数の対角化で、`K_m` の正準な塔が 0 から始まり、外側に調整 `c = T + 1`（`T` は目標の引数の下限 `pre ⊕ T` の残り）
がある場合。列は `Ψ^0_π(pre ⊕ (c ⊕ x_n))`（`x_n = K_m[γ_n]`）。0 番目の項が `Ψ^0_π(pre ⊕ (T + 1))` なら `lbi_adjS0`、
それ以外は `lbi_adjT1`（降下列は塔の梯子の連鎖で `x_M` 未満、`x_M` は調整 `c` を越える塔の項）。 -/

namespace RTKA.Fund

open Tm W

/-- 目標の引数の前線は目標の前線 -/
theorem fr_argR_self {π r f : Tm} (hr : argR? π = some r) (hf : f ∈ fr π r) : f ∈ fr π π := by
  rw [← frB_eq_fr] at hf ⊢
  have hlt : ltB π π = false := by
    cases e : ltB π π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.irrefl _)
  cases π with
  | Xi m q =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    simp only [frB, hlt, Bool.false_eq_true, ↓reduceIte]
    exact hf
  | Psi s κ γ =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    simp only [frB, hlt, Bool.false_eq_true, ↓reduceIte, List.mem_append]
    exact Or.inr hf
  | _ => simp [argR?] at hr

/-- `xi_lt_psi_tgt` の一般形：`B < A` でも `B ∈ C(A, Ψ(A))` なら良い -/
theorem xi_lt_psi_tgtC {m : Nat} {π A B : Tm} (hy : WNF (.Xi m B)) (ht : WNF (.Psi .zero π A))
    (hlt : Lt (.Xi m B) π) (hBA : ¬ Lt B A ∨ inC B A (.Psi .zero π A) = true) :
    Lt (.Xi m B) (.Psi .zero π A) := by
  have hπF := ht.psi.piF
  rcases Nat.lt_trichotomy (lev π) m with hl | hl | hl
  · exfalso
    have h' : Lt π (.Xi m B) := lt_of_lev_lt' (by simp only [lev]; exact hl)
    exact Lt.asymmY hy hπF hlt h'
  · rw [lt_xi_psiY hl, lt_psi_xiY hl]
    rintro (h | ⟨h, h2⟩)
    · exact not_lt_of_leY hπF hy (le_of_ne_gtY hπF hy h) hlt
    · rcases hBA with h' | hc
      · exact h' h
      · rw [hc] at h2
        cases h2
  · exact lt_of_lev_lt' (by simp only [lev]; exact hl)

/-- `K_m` の正準な塔が 0 から始まり、外側に調整 `c = T + 1` がある対角化の列の区間の下界 -/
theorem lbi_diag_K_succT {π X c : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [.K m]) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true) (i j : Nat)
    (hk0 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) c .zero = .zero)
    (hcT : ∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧ c = succT (ofSummands T))
    (hcN : ∃ N, Lt c ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N)))
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre (.K m) (shiftN j (info (.K m)).seq) .zero c)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hP := ht.psi
  have hXF := hP.aF
  have hN : NFL (pre ++ [.K m]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hKF : WNF (.K m) := (hN.1 (.K m) (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K hP.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hXC : inC X X (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hXF hP.Ca
  have hT : Lt (oadd (ofSummands pre) (.K m)) (succK m) := by
    have h1 : ¬ leB (succK m) (oadd (ofSummands pre) (.K m)) = true := by
      intro h
      have h2 : kOld m pre (.K m) = true := h
      have h3 : canonK (.K m) (.psi0 π) pre (.K m) = !kOld m pre (.K m) := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hKF) ?_
    rw [leB_iff] at h1
    simpa using h1
  have H : KCanon m X pre [] (.K m) (info (.K m)).seq .zero :=
    ⟨hm, hXF, hXC, hsum, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  -- 塔の基本的な性質
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) := H.x_F
  have hbF : WNF (base (.K m)) := wnf_base_K m
  have hx0 : (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero 0) = base (.K m) := by
    show oadd (base (.K m)) .zero = base (.K m)
    exact oadd_zero _
  have hxs : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)) =
      kTow m pre (info (.K m)).seq .zero (k + 1) := by
    intro k
    obtain ⟨D, e, hy, -⟩ := H.form k
    show oadd (base (.K m)) (kTow m pre (info (.K m)).seq .zero (k + 1)) = _
    rw [e]
    exact oadd_base_xi hy
  have hmono : ∀ j d, Le (kTow m pre (info (.K m)).seq .zero j) (kTow m pre (info (.K m)).seq .zero (j + d)) := by
    intro j d
    induction d with
    | zero => exact Or.inl rfl
    | succ d ih => exact le_transY (hγF j) (hγF (j + d)) (hγF (j + d + 1)) ih (Or.inr (H.mono (j + d)))
  -- `pre` の加数は `K_m` 以上
  have hKs : ∀ s, s ∈ pre → Le (.K m) s := fun s hs =>
    le_of_ne_gtY hKF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)
  have hgeK : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u (.K m) → Le u s := fun s hs u huF hu =>
    Or.inr (lt_of_lt_of_leY huF hKF (hpreN.1 s hs).1 hu (hKs s hs))
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) →
      Le u s := by
    intro k s hs u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact hgeK s hs u huF (lt_of_le_of_ltY huF (hxF k) hKF (summand_le (hxF k) hu)
      (H.hxR (hγF k) (hγK k)))
  -- `D_0 = 0` は `X = K_1` のときだけ
  have hD0 : oadd (ofSummands pre) (base (.K m)) = .zero → pre = [] ∧ m = 1 := by
    intro h0
    have h1 := le_oadd_right hpreF hbF
    have h2 := le_oadd_left hpreF hbF
    rw [h0] at h1 h2
    have hb0 : base (.K m) = .zero := by
      rcases h1 with e | e
      · exact e
      · exact absurd e (not_lt_zero _)
    have hp0 : ofSummands pre = .zero := by
      rcases h2 with e | e
      · exact e
      · exact absurd e (not_lt_zero _)
    refine ⟨?_, ?_⟩
    · have := summands_ofSummands _ (nfl_principal hpreN)
      rw [hp0] at this
      exact this.symm
    · by_cases hm1 : m ≤ 1
      · omega
      · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
        rw [e] at hb0
        cases hb0
  have hDk : ∀ k, oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) = .zero →
      k = 0 ∧ pre = [] ∧ m = 1 := by
    intro k h0
    cases k with
    | zero =>
      rw [hx0] at h0
      exact ⟨rfl, hD0 h0⟩
    | succ k =>
      exfalso
      obtain ⟨D, e, -, -⟩ := H.form k
      have h1 := le_oadd_right hpreF (hxF (k + 1))
      rw [h0, hxs k, e] at h1
      rcases h1 with e' | e'
      · cases e'
      · exact not_lt_zero _ e'
  -- 仮想的な頂点 `Ξ_m(X)`
  have hXe : X = oadd (ofSummands pre) (.K m) := eq_oadd_of_sum hXF hsum
  have hX0 : X ≠ .zero := fun e => by
    rw [e] at hKm
    simp [summands] at hKm
  have htX : WNF (.Xi m X) := wnf_xi_mk hm hXF hX0 (ne_gt_of_le (Or.inr (by rw [hXe]; exact hT))) hXC
  have hfrX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Lt f (.Xi m X) := by
    intro f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    exact FWOrder.k2x htX f ((mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
  -- 塔は頂点の下
  have htop : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero (k + 1)) (.Xi m X) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨B, eB, hyB, hBc⟩ := H.form 0
      rw [eB]
      rcases hBc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · have h1X : Lt .one X := lt_of_lt_of_leY WNF.one hKF hXF
          (lt_of_lev_lt' (by simp only [lev]; omega)) (summand_le hXF hKm)
        exact (ff_xiY hyB htX (fun e => by rw [← e] at h1X; exact Lt.irrefl _ h1X)).mpr
          (Or.inl ⟨h1X, fun f hf => by simp [fr] at hf⟩)
      · have hDX : Lt (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero 0))) X := by
          rw [hXe]
          exact oadd_lt_oadd hpreF (hxF 0) hKF (H.hxR (hγF 0) (hγK 0))
        refine (ff_xiY hyB htX (fun e => by rw [e] at hDX; exact Lt.irrefl _ hDX)).mpr (Or.inl ⟨hDX, fun f hf => ?_⟩)
        rcases mem_fr_oadd hpreF (hxF 0) hf with h | h
        · exact hfrX f h
        · rw [hx0] at h
          exfalso
          by_cases hm1 : m ≤ 1
          · have e : base (.K m) = .zero := by simp [base, hm1]
            rw [e] at h
            simp [fr] at h
          · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
            rw [e] at h
            simp [fr] at h
    | succ k ih =>
      obtain ⟨B, eB, hyB, hBc⟩ := H.form (k + 1)
      rw [eB]
      rcases hBc with ⟨h0, -⟩ | ⟨-, rfl⟩
      · exact absurd (hDk _ h0).1 (by omega)
      · have hDX : Lt (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)))) X := by
          rw [hXe]
          exact oadd_lt_oadd hpreF (hxF _) hKF (H.hxR (hγF _) (hγK _))
        refine (ff_xiY hyB htX (fun e => by rw [e] at hDX; exact Lt.irrefl _ hDX)).mpr (Or.inl ⟨hDX, fun f hf => ?_⟩)
        rcases mem_fr_oadd hpreF (hxF _) hf with h | h
        · exact hfrX f h
        · rw [hxs k] at h
          obtain ⟨B', eB', -, -⟩ := H.form k
          rw [eB'] at h
          have hfe := eq_of_mem_fr_node (Or.inl ⟨m, B', rfl⟩) (by rw [← eB']; exact hγK (k + 1)) h
          rw [hfe, ← eB']
          exact ih
  -- 目標の不変量
  have hS0 := tgtOK_self (.Xi m X)
  have hKsub : Tm.K m ∈ subs (.Xi m X) := subs_xi (mem_subs_of_mem_summands hKm)
  have hpreT : TgtOK (· ∈ subs (.Xi m X)) (ofSummands pre) := tgtOK_ofSummands fun s hs =>
    hS0.sub (subs_xi (mem_subs_of_mem_summands (by rw [hsum]; exact List.mem_append_left _ hs)))
  have hTg : ∀ k, TgtOK (· ∈ subs (.Xi m X)) (kTow m pre (info (.K m)).seq .zero k) := by
    intro k
    induction k with
    | zero => exact tgtOK_zero _
    | succ k ih =>
      show TgtOK _ (col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (kTow m pre (info (.K m)).seq .zero k))) k)
      exact tgtOK_col k hKsub (tgtOK_K _ m) (tgtOK_oadd hpreT (tgtOK_oadd (tgtOK_base hKsub (tgtOK_K _ m)) ih))
  -- 塔の区間の下界
  have hLx : ∀ k, LBI ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k))
      ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) := by
    intro k
    induction k with
    | zero =>
      rw [hx0, hxs 0]
      exact lbi_baseK hm (hγF 1) (hγK 1)
    | succ k ih =>
      rw [hxs k, hxs (k + 1)]
      obtain ⟨B, eB, hyB, hBc⟩ := H.form k
      obtain ⟨B', eB', hyB', hBc'⟩ := H.form (k + 1)
      have hB'e : B' = oadd (ofSummands pre) (kTow m pre (info (.K m)).seq .zero (k + 1)) := by
        rcases hBc' with ⟨h0, -⟩ | ⟨-, h⟩
        · exact absurd (hDk _ h0).1 (by omega)
        · rw [h, hxs k]
      have hge' : ∀ s, s ∈ pre → ∀ u, u ∈ summands (kTow m pre (info (.K m)).seq .zero (k + 1)) → Le u s := by
        intro s hs u hu
        rw [eB, summands_principal rfl, List.mem_singleton] at hu
        rw [hu, ← eB]
        exact hgeK s hs _ (hγF _) (hγK _)
      have hTk := hTg (k + 1)
      rw [eB'] at ⊢
      rw [eB] at hTk ⊢
      subst hB'e
      refine lbi_xi_coll floorXi_holds hyB hyB' ?_ ?_ ?_
      · -- `B'` の前線は `Ξ_m(B)` 以下
        intro f hf
        rcases mem_fr_oadd hpreF (hγF _) hf with h | h
        · rcases hBc with ⟨h0, rfl⟩ | ⟨-, rfl⟩
          · obtain ⟨-, hp, -⟩ := hDk _ h0
            subst hp
            simp [ofSummands, fr] at h
          · exact Or.inr (FWOrder.k2x hyB f (fr_oadd_of_pre hpreN (hxF k) (hgex k) h))
        · rw [eB] at h
          exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, B, rfl⟩) (by rw [← eB]; exact hγK _) h)
      · -- 正則項の下界：目標の不変量と Ξ の塔の隙間
        refine regLB_of_tgt hyB hyB' (· ∈ subs (.Xi m X)) hTk fun ρ hρ hρF hregρ h1 h2 => ?_
        have hρX : Lt ρ (.Xi m X) := by
          have := htop (k + 1)
          rw [eB'] at this
          exact lt_of_le_of_ltY hρF hyB' htX h2 this
        have hρs : ρ ∈ subs X := by
          simp only [subs, List.mem_cons] at hρ
          rcases hρ with e | h
          · rw [e] at hρX
            exact absurd hρX (Lt.irrefl _)
          · exact h
        by_cases hD00 : oadd (ofSummands pre) (base (.K m)) = .zero
        · obtain ⟨hp, hm1⟩ := hD0 hD00
          subst hp
          subst hm1
          have hX1 : X = .K 1 := by rw [hXe]; exact zero_oadd hKF
          rw [hX1] at hρs
          simp [subs] at hρs
          rw [hρs] at hregρ
          rcases hregρ with ⟨_, _, e⟩ | ⟨_, _, _, e, _⟩ <;> cases e
        · obtain ⟨B₁, eB₁, hyB₁, hB₁c⟩ := H.form 0
          rw [hx0] at hB₁c
          have hB₁e : B₁ = oadd (ofSummands pre) (base (.K m)) := by
            rcases hB₁c with ⟨h0, -⟩ | ⟨-, h⟩
            · exact absurd h0 hD00
            · exact h
          have hg := xi_gap hN hXe hB₁e htX hyB₁ ρ hρs hρX
          have hle1 : Le (.Xi m B₁) (.Xi m B) := by
            have := hmono 1 k
            rw [eB₁, show 1 + k = k + 1 by omega, eB] at this
            exact this
          exact Lt.asymmY hyB hρF h1 (lt_of_lt_of_leY hρF hyB₁ hyB hg hle1)
      · -- 引数の区間の下界
        rcases hBc with ⟨h0, rfl⟩ | ⟨-, rfl⟩
        · obtain ⟨hk, hp, hm1⟩ := hDk _ h0
          subst hk
          subst hp
          subst hm1
          have e1 : oadd (ofSummands []) (kTow 1 [] (info (.K 1)).seq .zero (0 + 1)) =
              kTow 1 [] (info (.K 1)).seq .zero (0 + 1) := zero_oadd (hγF _)
          rw [e1]
          exact lbi_one_K1 (hγF _) (hγK _)
        · have := lbi_oadd_pre hpreN (hxF k) (hxF (k + 1)) (Or.inr (H.x_mono k)) (hgex (k + 1)) ih
          rw [hxs k] at this
          exact this
  -- 主列
  obtain ⟨r, T, hr, hrT, hcE⟩ := hcT
  obtain ⟨N, hcNl⟩ := hcN
  have hrF := wnf_of_argR hπF hr
  have hrN : NFL (pre ++ T) := hrT ▸ nfl_summands hrF
  have hTN := nfl_append_right hrN
  have hTF := wnf_ofSummands hTN
  have hcF : WNF c := by rw [hcE]; exact succT_WNF hTF
  have hxm : ∀ k, Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k))
      ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) := H.x_mono
  have hxK : ∀ k, Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) (.K m) :=
    fun k => H.hxR (hγF k) (hγK k)
  have hxp : ∀ k, isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) = true := by
    intro k
    rw [hxs k]
    obtain ⟨D, e, -, -⟩ := H.form k
    rw [e]
    rfl
  obtain ⟨hbF', -, hb0, -, hbC, -⟩ := base_K_facts hm
  -- `x_k = 0` は `k = 0`・底が 0 のときだけ。それ以外は 1 より大きい主要項
  have hxc : ∀ k, (k = 0 ∧ base (.K m) = .zero) ∨
      (isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) = true ∧
        Lt .one ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k))) := by
    intro k
    cases k with
    | zero =>
      rcases hb0 with h | h
      · exact Or.inl ⟨rfl, h⟩
      · rw [hx0]
        have hm2 : ¬ m ≤ 1 := fun hm1 => by
          have e : base (.K m) = .zero := by simp [base, hm1]
          rw [e] at h
          cases h
        have e : base (.K m) = .K (m - 1) := by simp [base, hm2]
        refine Or.inr ⟨h, ?_⟩
        rw [e]
        exact one_lt_of_prin (WNF.K' (by omega)) rfl (by intro e'; cases e')
    | succ k =>
      refine Or.inr ⟨hxp k, one_lt_of_prin (hxF _) (hxp k) ?_⟩
      rw [hxs k]
      obtain ⟨D, e, -, -⟩ := H.form k
      rw [e]
      intro e'
      cases e'
  -- 列の項
  have hinner : ∀ k, (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero c).nat k =
      .Psi .zero π (oadd (ofSummands pre) (oadd c ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)))) := by
    intro k
    rw [app_nat_big hdK hlt _ (Or.inl (startCut_canon0 hcan hk0)), gam_canon hcan, argOf_canon hcan, hk0]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c _) .zero)) = _
    rw [nsum_zero _ (wnf_oadd hcF (hxF _))]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))))) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j _ hdK hlt, hinner]
  have hI := seqI_dom_nat ht hd
  have hgapX : ∀ n f, f ∈ fr π X → Le f ((info (.Psi .zero π X)).seq.nat n) := by
    intro n f hfX
    have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    exact Or.inr (hI.2 n f hfs' hne hft)
  have hpreX : ∀ f, f ∈ fr π (ofSummands pre) → f ∈ fr π X := fun f h => by
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    exact (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
  -- 塔の項の `C` への所属
  have hxC : ∀ k g d, WNF g → inC (ofSummands pre) g d = true →
      Le (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k))) g →
      inC ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) g d = true := by
    intro k g d hgF hpC
    induction k with
    | zero => intro _; rw [hx0]; exact hbC g d
    | succ k ih =>
      intro hle
      have hlt' : Lt (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k))) g :=
        lt_of_lt_of_leY (wnf_oadd hpreF (hxF _)) (wnf_oadd hpreF (hxF _)) hgF
          (oadd_lt_oadd hpreF (hxF _) (hxF _) (hxm k)) hle
      rw [hxs k]
      obtain ⟨D, e, hyD, hDc⟩ := H.form k
      rw [e]
      refine inC_xi_iff.mpr (Or.inr ?_)
      rcases hDc with ⟨h0, rfl⟩ | ⟨-, rfl⟩
      · refine ⟨inC_one _ _, ?_⟩
        have h1 : Lt .one (.Xi m .one) := one_lt_of_prin hyD rfl (by intro e'; cases e')
        have h2 : Le (.Xi m .one) (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)))) := by
          rw [hxs k, e]
          exact le_oadd_right hpreF hyD
        exact lt_of_lt_of_leY WNF.one hyD hgF h1 (le_transY hyD (wnf_oadd hpreF (hxF _)) hgF h2 hle)
      · exact ⟨inC_oadd hpreF (hxF _) hpC (ih (Or.inr hlt')), hlt'⟩
  intro n
  have hy := hnat n
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  rcases hxc (n + i) with ⟨hk, hb⟩ | ⟨hxpk, h1k⟩
  · -- 0 番目の項 `Ψ^0_π(pre ⊕ (T + 1))`
    have hx00 : (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i)) = .zero := by
      rw [hk, hx0, hb]
    rw [hx00] at hy
    exact lbi_adjS0 ht hsum hd n hy ⟨r, T, hr, hrT, hcE⟩
  · -- 調整の `+1` は列の項に吸収される
    have hab : ∀ k, Lt .one ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) →
        oadd c ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) =
          oadd (ofSummands T) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) := by
      intro k h1
      rcases hxc k with ⟨hk', hb⟩ | ⟨hp, -⟩
      · exfalso
        rw [hk', hx0, hb] at h1
        exact not_lt_zero _ h1
      · rw [hcE]
        exact oadd_succT_absorb hTF (hxF _) hp h1
    have hx'1 : Lt .one ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + 1))) :=
      lt_transY WNF.one (hxF _) (hxF _) h1k (hxm _)
    have hy2 : (info (.Psi .zero π X)).seq.nat (n + 1) =
        .Psi .zero π (oadd (ofSummands pre) (oadd (ofSummands T)
          ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + 1))))) := by
      rw [hnat (n + 1), show n + 1 + i = n + i + 1 by omega, hab _ hx'1]
    rw [hab _ h1k] at hy
    -- 上界 `B = x_M`
    have hM := lbi_chain_seq hxF hxm hLx (N + 1) (n + i)
    have hcM : Lt c ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + (N + 1) + 1))) :=
      lt_of_lt_of_leY hcF (hxF _) (hxF _) hcNl (mono_le_seq hxF hxm (by omega))
    have hTM := lt_transY hTF hcF (hxF _) (by rw [hcE]; exact lt_succT _) hcM
    have hx'M : Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + 1)))
        ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + (N + 1) + 1))) :=
      lt_seq_of_lt hxF hxm (by omega)
    have hpM : isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + (N + 1) + 1))) = true :=
      hxp _
    have hA'B := oadd_lt_oadd hpreF (wnf_oadd hTF (hxF _)) (hxF _) (oadd_lt_prin hTF (hxF _) hpM hTM hx'M)
    have hD : ∀ v, WNF v → Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))) v →
        Lt v ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + (N + 1) + 1))) →
        DescT ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))) v :=
      fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv (hxF _) hM (Or.inr h2))
    have hyF' := hyF
    rw [hy] at hyF'
    -- `t[n+1]` の引数の前線は `t[n]` 以下
    have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands pre) (oadd (ofSummands T)
        ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i + 1))))) →
        Le f ((info (.Psi .zero π X)).seq.nat n) := by
      intro f hf
      rcases mem_fr_oadd hpreF (wnf_oadd hTF (hxF _)) hf with h | h
      · exact hgapX n f (hpreX f h)
      rcases mem_fr_oadd hTF (hxF _) h with h | h
      · -- `T` の部分は目標の前線
        have hfr : f ∈ fr π r := by
          obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hTF).mp h
          rw [summands_ofSummands _ (nfl_principal hTN)] at hs
          exact (mem_fr_iff hrF).mpr ⟨s, by rw [hrT]; exact List.mem_append_right _ hs, hfs⟩
        rw [hy]
        exact Or.inr (FWOrder.k2t hyF' f (fr_argR_self hr hfr))
      · rw [hxs (n + i)] at h
        obtain ⟨D, eD, hyD, hDc⟩ := H.form (n + i)
        rw [eD] at h
        have hD0 : oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))) ≠ .zero :=
          fun e0 => by
            have := H.x_zero_of (hxF _) e0
            rw [this] at h1k
            exact not_lt_zero _ h1k
        have hDe : D = oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))) := by
          rcases hDc with ⟨h0, -⟩ | ⟨-, h⟩
          · exact absurd h0 hD0
          · exact h
        subst hDe
        have hAF : WNF (oadd (ofSummands pre) (oadd (ofSummands T)
            ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))))) :=
          wnf_oadd hpreF (wnf_oadd hTF (hxF _))
        by_cases hγπ : Lt (.Xi m (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))))) π
        · rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγπ h, hy]
          refine Or.inr (xi_lt_psi_tgtC hyD hyF' hγπ (Or.inr ?_))
          have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (oadd (ofSummands T)
              ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i)))) → Le u s := by
            intro s hs u hu
            rcases mem_summands_oadd hTF (hxF _) hu with h' | h'
            · rw [summands_ofSummands _ (nfl_principal hTN)] at h'
              obtain ⟨T1, T2, rfl⟩ := List.append_of_mem h'
              have hN' : NFL ((pre ++ T1) ++ u :: T2) := by rw [List.append_assoc]; exact hrN
              exact le_of_ne_gtY (hTN.1 u (List.mem_append_right _ (List.mem_cons_self))).1 (hpreN.1 s hs).1
                (le_of_nfl_append hN' s (List.mem_append_left _ hs))
            · exact hgex (n + i) s hs u h'
          rw [inC_iff_summands (wnf_oadd hpreF (hxF _))]
          intro u hu
          refine inC_of_mem_summands hAF (inC_arg_psi hyF') ?_
          rcases mem_summands_oadd hpreF (hxF _) hu with h' | h'
          · rw [summands_ofSummands _ (nfl_principal hpreN)] at h'
            rw [summands_oadd_le hpreN (wnf_oadd hTF (hxF _)) hge]
            exact List.mem_append_left _ h'
          · exact mem_summands_oadd_right hpreF (wnf_oadd hTF (hxF _)) (mem_summands_oadd_right hTF (hxF _) h')
        · rw [← frB_eq_fr] at h
          have hltB : ltB (.Xi m (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))))) π = false := by
            cases e : ltB (.Xi m (oadd (ofSummands pre) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + i))))) π with
            | false => rfl
            | true => exact absurd (ltB_iff.mp e) hγπ
          simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte] at h
          rw [frB_eq_fr] at h
          rcases mem_fr_oadd hpreF (hxF _) h with h' | h'
          · exact hgapX n f (hpreX f h')
          · rw [hy]
            exact Or.inr (FWOrder.k2 hyF' f (fr_oadd_of_right hpreF (wnf_oadd hTF (hxF _))
              (fr_oadd_of_right hTF (hxF _) h')))
    refine lbi_adjT1 ht hsum hd n hy (hxF _) (hxK _) (fun e => by rw [e] at h1k; exact not_lt_zero _ h1k)
      hxpk ?_ (hxF _) hD hy2 hA'B hfrA' ⟨r, T, T.length, hr, hrT, by rw [List.take_length]⟩
    intro g d hgF _ _ _ hpC hle
    exact hxC _ g d hgF hpC (le_transY (wnf_oadd hpreF (hxF _)) (wnf_oadd hpreF (wnf_oadd hTF (hxF _))) hgF
      (oadd_le_oadd hpreF (hxF _) (wnf_oadd hTF (hxF _)) (le_oadd_right hTF (hxF _))) hle)


/-- 対角化の残り（`K_m` の正準な塔が 0 から始まり、調整が `T + 1` 形のものを除く） -/
def DiagRestGen12 : Prop :=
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
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ KOldLad m R) →
    ¬ (∃ m, σ = .K m ∧ kOld m pre R = true ∧ KOldLad m R ∧ ∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧
      ((∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T))) →
    ¬ (∃ m w, R = .K m ∧ c = .Xi m w ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ (∀ s, s ∈ pre → s = .K m) ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
        .Xi m w) →
    ¬ (∃ m, R = .K m ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) c .zero = .zero ∧
      (∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧ c = succT (ofSummands T)) ∧
      ∃ N, Lt c ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen11_of (h : DiagRestGen12) : DiagRestGen11 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he
  by_cases hc : ∃ m, R = .K m ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) c .zero = .zero ∧
      (∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧ c = succT (ofSummands T)) ∧
      ∃ N, Lt c ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))
  · obtain ⟨m, rfl, hcan, hk0, hcT, hcN⟩ := hc
    have e : (Cof.big (Tm.K m) : Cof Tm) = .big σ := hdR
    cases e
    intros
    exact ladL_of_nat fun hd n => lbi_diag_K_succT ht hd hsum hl hcan i j hk0 hcT hcN he n
  · have h' := h π X pre R σ c i j ht hs hsum hdR hl he
    intros
    apply h' <;> assumption

/-- 全体の帰着（`K_m` の正準な塔が 0 から始まる調整 `T + 1` 形の対角化を証明した後の葉） -/
theorem ladderLB_of_leaves69 (hI : InnerLadRest) (hD : DiagRestGen12) (hS : SeedLimRest7)
    (hSA : SuccAppRest23) (hSD : SuccDeadRest3) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves68 hI (diagRestGen11_of hD) hS hSA hSD hSI hFS hFL hFM

end RTKA.Fund
