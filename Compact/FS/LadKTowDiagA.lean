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


/-- `K_m` の正準な塔が調整 `c = Ξ_m(w)` から始まり、0 番目の近似が `pre ⊕ 0` になる対角化の列の区間の下界 -/
theorem lbi_diag_ktow0 {π X w : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [.K m]) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hG : WNF (.Xi m w)) (hTw : Le (oadd (ofSummands pre) (.K m)) w)
    (hk : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w)
    (hadj0 : oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
      .zero) (hcπ : Lt (.Xi m w) π) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre (.K m) (shiftN j (info (.K m)).seq) .zero (.Xi m w))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hP := ht.psi
  have hXF := hP.aF
  have hN : NFL (pre ++ [.K m]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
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
  have hGK : Lt (.Xi m w) (.K m) := (lt_K_iffY hG hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have H : KCanon m X pre [] (.K m) (info (.K m)).seq (.Xi m w) :=
    ⟨hm, hXF, hXC, hsum, hB, hT, hG, hGK⟩
  -- 塔
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq (.Xi m w) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq (.Xi m w) k) (.K m) := fun k => (H.tower k).2
  have hγX : ∀ k, ∃ b, kTow m pre (info (.K m)).seq (.Xi m w) k = .Xi m b := fun k => by
    cases k with
    | zero => exact ⟨w, rfl⟩
    | succ k => exact kTow_succ_xi _ _ _ _ k
  have hbig : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq (.Xi m w) k) =
      kTow m pre (info (.K m)).seq (.Xi m w) k := by
    intro k
    obtain ⟨b, hb⟩ := hγX k
    show oadd (base (.K m)) _ = _
    rw [hb]
    exact oadd_base_xi (hb ▸ hγF k)
  have hγs : ∀ k, kTow m pre (info (.K m)).seq (.Xi m w) (k + 1) =
      .Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) k)) := by
    intro k
    obtain ⟨D, e, -, hD⟩ := H.form k
    rw [e, hbig k] at *
    rcases hD with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exfalso
      have h1 := le_oadd_right hpreF (hγF k)
      rw [h0] at h1
      obtain ⟨b, hb⟩ := hγX k
      rw [hb] at h1
      rcases h1 with e1 | e1
      · cases e1
      · exact not_lt_zero _ e1
    · rfl
  have hγL := tow_lbi hpreK hpreN hG hTw rfl hγs hγF hγK H.mono
  have hγp : ∀ k, isPrincipal (kTow m pre (info (.K m)).seq (.Xi m w) k) = true := fun k => by
    obtain ⟨b, hb⟩ := hγX k; rw [hb]; rfl
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands (kTow m pre (info (.K m)).seq (.Xi m w) k) → Le u s := by
    intro k s hs u hu
    rw [summands_principal (hγp k), List.mem_singleton] at hu
    rw [hu, hpreK s hs]
    exact Or.inr (hγK k)
  -- 列の項
  have hcut : startCut π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq (.Xi m w) .zero = true := by
    simp [startCut, hcan, gam_canon hcan, kTow, hk]
  have hinner0 : (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero (.Xi m w)).nat 0 =
      .Psi .zero π (oadd (ofSummands pre) .zero) := by
    rw [app_nat_cut hdK hlt hcut]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd _ _) .zero)) = _
    rw [hadj0, nsum_zero _ WNF.zero]
  have hinner : ∀ k, (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero (.Xi m w)).nat (k + 1) =
      .Psi .zero π (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1))) := by
    intro k
    have hseed : seedN π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq (.Xi m w) .zero = .zero := by
      unfold seedN
      split <;> rfl
    rw [app_nat_big hdK hlt _ (Or.inr ⟨Nat.succ_ne_zero k, hseed⟩), gam_canon hcan, argOf_canon hcan, hk, hbig]
    have hGlt : Lt (.Xi m w) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)) :=
      lt_seq_of_lt hγF H.mono (Nat.succ_pos k)
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd (.Xi m w) _) .zero)) = _
    rw [oadd_absorb rfl hG (hγF _) (hγp _) hGlt, nsum_zero _ (hγF _)]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero (.Xi m w)).nat (n + i) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j _ hdK hlt]
  have hI := seqI_dom_nat ht hd
  have hgapX : ∀ n f, f ∈ fr π X → Le f ((info (.Psi .zero π X)).seq.nat n) := by
    intro n f hfX
    have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    exact Or.inr (hI.2 n f hfs' hne hft)
  intro n
  rcases Nat.eq_zero_or_pos (n + i) with h0 | hpos
  · -- 0 番目の項 `Ψ^0_π(pre ⊕ 0)`
    have hn0 : n = 0 := by omega
    have hi0 : i = 0 := by omega
    subst hn0 hi0
    have hy := hnat 0
    rw [hinner0] at hy
    have hy2 := hnat 1
    rw [hinner 0] at hy2
    have hyF := (hI.1.good 0).1
    rw [hy] at hyF
    have hγ1 : Lt .zero (kTow m pre (info (.K m)).seq (.Xi m w) 1) :=
      lt_of_le_of_ltY WNF.zero hG (hγF 1) (zero_le _) (H.mono 0)
    refine lbi_seq_coll ht hd 0 hy hy2 (oadd_lt_oadd hpreF WNF.zero (hγF 1) hγ1) ?_
      (lbi_oadd_pre hpreN WNF.zero (hγF 1) (Or.inr hγ1) (hgex 1) (fun _ _ _ _ => zero_le _))
    have hA0F : WNF (oadd (ofSummands pre) .zero) := wnf_oadd hpreF WNF.zero
    intro f hf
    rcases mem_fr_oadd hpreF (hγF _) hf with h | h
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
      rw [← hy]
      exact hgapX 0 f hfX
    · have hyB := hγF 1
      rw [hγs 0] at h hyB
      have hB0 : Le (oadd (ofSummands pre) .zero) (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) 0)) :=
        oadd_le_oadd hpreF WNF.zero (hγF 0) (zero_le _)
      by_cases hγπ : Lt (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) 0))) π
      · rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγπ h]
        exact Or.inr (xi_lt_psi_tgtC hyB hyF hγπ (Or.inl (not_lt_of_leY hA0F (wnf_oadd hpreF (hγF 0)) hB0)))
      · rw [← frB_eq_fr] at h
        have hltB : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) 0))) π = false := by
          cases e : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) 0))) π with
          | false => rfl
          | true => exact absurd (ltB_iff.mp e) hγπ
        simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte] at h
        rw [frB_eq_fr] at h
        rcases mem_fr_oadd hpreF (hγF 0) h with h' | h'
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h'
          rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
          have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
          rw [← hy]
          exact hgapX 0 f hfX
        · -- 始点 `Ξ_m(w)` は目標未満
          have h'' : f ∈ fr π (.Xi m w) := h'
          rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hcπ h'']
          have hAw : Le (oadd (ofSummands pre) .zero) w :=
            le_transY hA0F (wnf_oadd hpreF hKF) hG.xi.2.1 (oadd_le_oadd hpreF WNF.zero hKF (zero_le _)) hTw
          exact Or.inr (xi_lt_psi_tgtC hG hyF hcπ (Or.inl (not_lt_of_leY hA0F hG.xi.2.1 hAw)))
  obtain ⟨k, hk'⟩ : ∃ k, n + i = k + 1 := ⟨n + i - 1, by omega⟩
  have hy := hnat n
  rw [hk', hinner k, ← hk'] at hy
  have hy2 : (info (.Psi .zero π X)).seq.nat (n + 1) =
      .Psi .zero π (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i + 1))) := by
    rw [hnat (n + 1), show n + 1 + i = k + 1 + 1 by omega, hinner (k + 1), hk']
  have hyF := (hI.1.good n).1
  rw [hy] at hyF
  refine lbi_seq_coll ht hd n hy hy2 (oadd_lt_oadd hpreF (hγF _) (hγF _) (H.mono _)) ?_
    (lbi_oadd_pre hpreN (hγF _) (hγF _) (Or.inr (H.mono _)) (hgex _) (hγL _))
  intro f hf
  rcases mem_fr_oadd hpreF (hγF _) hf with h | h
  · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
    have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
    rw [← hy]
    exact hgapX n f hfX
  · have hyB := hγF (n + i + 1)
    rw [hγs (n + i)] at h hyB
    by_cases hγπ : Lt (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i)))) π
    · rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγπ h]
      exact Or.inr (xi_lt_psi_tgt hyB hyF hγπ (Lt.irrefl _))
    · rw [← frB_eq_fr] at h
      have hltB : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i)))) π = false := by
        cases e : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (n + i)))) π with
        | false => rfl
        | true => exact absurd (ltB_iff.mp e) hγπ
      simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte] at h
      rw [frB_eq_fr] at h
      exact Or.inr (FWOrder.k2 hyF f h)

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


/-- 種で 1 を超えた `γ_k` は調整の最後の加数を吸収する -/
theorem tw_tw_one {p q : Tm → Bool} {b : Tm} (hb : p b = false) :
    ∀ A : List Tm, (∀ s, s ∈ A → p s = true → q s = true) → ((A.takeWhile q) ++ [b]).takeWhile p = A.takeWhile p
  | [] => by simp [List.takeWhile, hb]
  | a :: A => by
    intro hpq
    have ih := tw_tw_one hb A (fun s hs => hpq s (List.mem_cons_of_mem _ hs))
    cases hq : q a <;> cases hp : p a
    · simp [List.takeWhile_cons, hq, hp, hb]
    · have := hpq a (List.mem_cons_self) hp
      rw [hq] at this
      cases this
    · simp [List.takeWhile_cons, hq, hp]
    · simp [List.takeWhile_cons, hq, hp, ih]

theorem oadd_oadd_absorb {a b y : Tm} (haF : WNF a) (hbF : WNF b) (hbp : isPrincipal b = true) (hyF : WNF y)
    (hyp : isPrincipal y = true) (hby : Lt b y) : oadd (oadd a b) y = oadd a y := by
  have hyb : leB y b = false := by
    cases e : leB y b with
    | false => rfl
    | true => exact absurd hby (not_lt_of_leY hyF hbF (le_of_ne_gtY hyF hbF (leB_iff.mp e)))
  have hpq : ∀ s, s ∈ summands a → leB y s = true → leB b s = true := fun s hs h => by
    have hsF := ((nfl_summands haF).1 s hs).1
    exact leB_iff.mpr (ne_gt_of_le (Or.inr (lt_of_lt_of_leY hbF hyF hsF hby (le_of_ne_gtY hyF hsF (leB_iff.mp h)))))
  have hyP : ∀ s, s ∈ summands y → isPrincipal s = true := fun s hs => by
    rw [summands_principal hyp, List.mem_singleton] at hs; rw [hs]; exact hyp
  have hbP : ∀ s, s ∈ summands b → isPrincipal s = true := fun s hs => by
    rw [summands_principal hbp, List.mem_singleton] at hs; rw [hs]; exact hbp
  refine eq_of_summands_eq (wnf_oadd (wnf_oadd haF hbF) hyF) (wnf_oadd haF hyF) ?_
  rw [summands_oadd (summands_principal hyp) (nfl_principal (nfl_summands (wnf_oadd haF hbF))) hyP,
    summands_oadd (summands_principal hyp) (nfl_principal (nfl_summands haF)) hyP,
    summands_oadd (summands_principal hbp) (nfl_principal (nfl_summands haF)) hbP,
    summands_principal hbp]
  exact congrArg (· ++ summands y) (tw_tw_one hyb _ hpq)

/-- `K_m` の正準な塔が `Ξ_m(w)` から始まり、調整が `c = T + Ξ_m(w)`、0 番目の近似が `pre ⊕ (T + 1)` の対角化の列の区間の下界 -/
theorem lbi_diag_ktowc {π X w c : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [.K m]) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hG : WNF (.Xi m w)) (hTw : Le (oadd (ofSummands pre) (.K m)) w)
    {r : Tm} {T : List Tm} (hr : argR? π = some r) (hrT : summands r = pre ++ T)
    (hcE : c = oadd (ofSummands T) (.Xi m w))
    (hk : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) c .zero = .Xi m w)
    (hadjT : oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) c) ((info (.K m)).seq.big .zero) =
      succT (ofSummands T))
    (hcN : ∃ N, Lt c (kTow m pre (info (.K m)).seq (.Xi m w) N))
    (hSC : ∀ g d, WNF g → WNF d → Le d π → inC π g d = true → inC (.Xi m w) g d = true) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre (.K m) (shiftN j (info (.K m)).seq) .zero c)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hP := ht.psi
  have hXF := hP.aF
  have hN : NFL (pre ++ [.K m]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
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
  have hGK : Lt (.Xi m w) (.K m) := (lt_K_iffY hG hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have H : KCanon m X pre [] (.K m) (info (.K m)).seq (.Xi m w) :=
    ⟨hm, hXF, hXC, hsum, hB, hT, hG, hGK⟩
  -- 塔
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq (.Xi m w) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq (.Xi m w) k) (.K m) := fun k => (H.tower k).2
  have hγX : ∀ k, ∃ b, kTow m pre (info (.K m)).seq (.Xi m w) k = .Xi m b := fun k => by
    cases k with
    | zero => exact ⟨w, rfl⟩
    | succ k => exact kTow_succ_xi _ _ _ _ k
  have hbig : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq (.Xi m w) k) =
      kTow m pre (info (.K m)).seq (.Xi m w) k := by
    intro k
    obtain ⟨b, hb⟩ := hγX k
    show oadd (base (.K m)) _ = _
    rw [hb]
    exact oadd_base_xi (hb ▸ hγF k)
  have hγs : ∀ k, kTow m pre (info (.K m)).seq (.Xi m w) (k + 1) =
      .Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) k)) := by
    intro k
    obtain ⟨D, e, -, hD⟩ := H.form k
    rw [e, hbig k] at *
    rcases hD with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exfalso
      have h1 := le_oadd_right hpreF (hγF k)
      rw [h0] at h1
      obtain ⟨b, hb⟩ := hγX k
      rw [hb] at h1
      rcases h1 with e1 | e1
      · cases e1
      · exact not_lt_zero _ e1
    · rfl
  have hγL := tow_lbi hpreK hpreN hG hTw rfl hγs hγF hγK H.mono
  have hγp : ∀ k, isPrincipal (kTow m pre (info (.K m)).seq (.Xi m w) k) = true := fun k => by
    obtain ⟨b, hb⟩ := hγX k; rw [hb]; rfl
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands (kTow m pre (info (.K m)).seq (.Xi m w) k) → Le u s := by
    intro k s hs u hu
    rw [summands_principal (hγp k), List.mem_singleton] at hu
    rw [hu, hpreK s hs]
    exact Or.inr (hγK k)
  -- 調整
  obtain ⟨N, hcNl⟩ := hcN
  have hrF := wnf_of_argR hπF hr
  have hrN : NFL (pre ++ T) := hrT ▸ nfl_summands hrF
  have hTN := nfl_append_right hrN
  have hTF := wnf_ofSummands hTN
  have hcF : WNF c := by rw [hcE]; exact wnf_oadd hTF hG
  -- 列の項
  have hcut : startCut π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq c .zero = true := by
    simp [startCut, hcan, gam_canon hcan, kTow, hk]
  have hinner0 : (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero c).nat 0 =
      .Psi .zero π (oadd (ofSummands pre) (oadd (succT (ofSummands T)) .zero)) := by
    rw [app_nat_cut hdK hlt hcut]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd _ _) .zero)) = _
    rw [hadjT, nsum_zero _ (succT_WNF hTF)]
    rfl
  have hinner : ∀ k, (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero c).nat (k + 1) =
      .Psi .zero π (oadd (ofSummands pre) (oadd (ofSummands T) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)))) := by
    intro k
    have hseed : seedN π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq c .zero = .zero := by
      unfold seedN
      split <;> rfl
    rw [app_nat_big hdK hlt _ (Or.inr ⟨Nat.succ_ne_zero k, hseed⟩), gam_canon hcan, argOf_canon hcan, hk, hbig]
    have hGlt : Lt (.Xi m w) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)) :=
      lt_seq_of_lt hγF H.mono (Nat.succ_pos k)
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c _) .zero)) = _
    rw [nsum_zero _ (wnf_oadd hcF (hγF _)), hcE, oadd_oadd_absorb hTF hG rfl (hγF _) (hγp _) hGlt]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      (SeqD.app π (.psi0 π) pre (.K m) (info (.K m)).seq .zero c).nat (n + i) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j _ hdK hlt]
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
  have hxC : ∀ k g d, WNF g → WNF d → Le d π → inC π g d = true → inC (ofSummands pre) g d = true →
      Le (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) k)) g →
      inC (kTow m pre (info (.K m)).seq (.Xi m w) k) g d = true := by
    intro k g d hgF hdF hdπ hπC hpC
    induction k with
    | zero => intro _; exact hSC g d hgF hdF hdπ hπC
    | succ k ih =>
      intro hle
      have hlt' : Lt (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) k)) g :=
        lt_of_lt_of_leY (wnf_oadd hpreF (hγF _)) (wnf_oadd hpreF (hγF _)) hgF
          (oadd_lt_oadd hpreF (hγF _) (hγF _) (H.mono k)) hle
      rw [hγs k]
      exact inC_xi_iff.mpr (Or.inr ⟨inC_oadd hpreF (hγF _) hpC (ih (Or.inr hlt')), hlt'⟩)
  intro n
  rcases Nat.eq_zero_or_pos (n + i) with h0 | hpos
  · have hn0 : n = 0 := by omega
    have hi0 : i = 0 := by omega
    subst hn0 hi0
    have hy := hnat 0
    rw [hinner0] at hy
    exact lbi_adjS0 ht hsum hd 0 hy ⟨r, T, hr, hrT, rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k, n + i = k + 1 := ⟨n + i - 1, by omega⟩
  have hy := hnat n
  rw [hk', hinner k] at hy
  have hy2 : (info (.Psi .zero π X)).seq.nat (n + 1) =
      .Psi .zero π (oadd (ofSummands pre) (oadd (ofSummands T) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1 + 1)))) := by
    rw [hnat (n + 1), show n + 1 + i = k + 1 + 1 by omega, hinner (k + 1)]
  have hyF := (hI.1.good n).1
  rw [hy] at hyF
  -- 上界 `B = γ_M`
  have hM := lbi_chain_seq hγF H.mono hγL (N + 1) (k + 1)
  have hTM : Lt (ofSummands T) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1 + (N + 1) + 1)) :=
    lt_of_le_of_ltY hTF hcF (hγF _) (by rw [hcE]; exact le_oadd_left hTF hG)
      (lt_of_lt_of_leY hcF (hγF _) (hγF _) hcNl (mono_le_seq hγF H.mono (by omega)))
  have hx'M : Lt (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1 + 1))
      (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1 + (N + 1) + 1)) := lt_seq_of_lt hγF H.mono (by omega)
  have hA'B := oadd_lt_oadd hpreF (wnf_oadd hTF (hγF _)) (hγF _) (oadd_lt_prin hTF (hγF _) (hγp _) hTM hx'M)
  have hD : ∀ v, WNF v → Lt (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)) v →
      Lt v (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1 + (N + 1) + 1)) →
      DescT (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)) v :=
    fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv (hγF _) hM (Or.inr h2))
  have hAF : WNF (oadd (ofSummands pre) (oadd (ofSummands T) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)))) :=
    wnf_oadd hpreF (wnf_oadd hTF (hγF _))
  have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands pre) (oadd (ofSummands T)
      (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1 + 1)))) → Le f ((info (.Psi .zero π X)).seq.nat n) := by
    intro f hf
    rcases mem_fr_oadd hpreF (wnf_oadd hTF (hγF _)) hf with h | h
    · exact hgapX n f (hpreX f h)
    rcases mem_fr_oadd hTF (hγF _) h with h | h
    · have hfr : f ∈ fr π r := by
        obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hTF).mp h
        rw [summands_ofSummands _ (nfl_principal hTN)] at hs
        exact (mem_fr_iff hrF).mpr ⟨s, by rw [hrT]; exact List.mem_append_right _ hs, hfs⟩
      rw [hy]
      exact Or.inr (FWOrder.k2t hyF f (fr_argR_self hr hfr))
    · have hyB := hγF (k + 1 + 1)
      rw [hγs (k + 1)] at h hyB
      by_cases hγπ : Lt (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)))) π
      · rw [eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hγπ h, hy]
        refine Or.inr (xi_lt_psi_tgtC hyB hyF hγπ (Or.inr ?_))
        have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (oadd (ofSummands T)
            (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1))) → Le u s := by
          intro s hs u hu
          rcases mem_summands_oadd hTF (hγF _) hu with h' | h'
          · rw [summands_ofSummands _ (nfl_principal hTN)] at h'
            obtain ⟨T1, T2, rfl⟩ := List.append_of_mem h'
            have hN' : NFL ((pre ++ T1) ++ u :: T2) := by rw [List.append_assoc]; exact hrN
            exact le_of_ne_gtY (hTN.1 u (List.mem_append_right _ (List.mem_cons_self))).1 (hpreN.1 s hs).1
              (le_of_nfl_append hN' s (List.mem_append_left _ hs))
          · exact hgex (k + 1) s hs u h'
        rw [inC_iff_summands (wnf_oadd hpreF (hγF _))]
        intro u hu
        refine inC_of_mem_summands hAF (inC_arg_psi hyF) ?_
        rcases mem_summands_oadd hpreF (hγF _) hu with h' | h'
        · rw [summands_ofSummands _ (nfl_principal hpreN)] at h'
          rw [summands_oadd_le hpreN (wnf_oadd hTF (hγF _)) hge]
          exact List.mem_append_left _ h'
        · exact mem_summands_oadd_right hpreF (wnf_oadd hTF (hγF _)) (mem_summands_oadd_right hTF (hγF _) h')
      · rw [← frB_eq_fr] at h
        have hltB : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)))) π = false := by
          cases e : ltB (.Xi m (oadd (ofSummands pre) (kTow m pre (info (.K m)).seq (.Xi m w) (k + 1)))) π with
          | false => rfl
          | true => exact absurd (ltB_iff.mp e) hγπ
        simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte] at h
        rw [frB_eq_fr] at h
        rcases mem_fr_oadd hpreF (hγF _) h with h' | h'
        · exact hgapX n f (hpreX f h')
        · rw [hy]
          exact Or.inr (FWOrder.k2 hyF f (fr_oadd_of_right hpreF (wnf_oadd hTF (hγF _))
            (fr_oadd_of_right hTF (hγF _) h')))
  have hx0 : kTow m pre (info (.K m)).seq (.Xi m w) (k + 1) ≠ .zero := by
    obtain ⟨b, hb⟩ := hγX (k + 1)
    rw [hb]
    intro e
    cases e
  refine lbi_adjT1 ht hsum hd n hy (hγF _) (hγK _) hx0 (hγp _) ?_ (hγF _) hD hy2 hA'B hfrA'
    ⟨r, T, T.length, hr, hrT, by rw [List.take_length]⟩
  intro g d hgF hdF hdπ hπC hpC hle
  exact hxC _ g d hgF hdF hdπ hπC hpC (le_transY (wnf_oadd hpreF (hγF _)) hAF hgF
    (oadd_le_oadd hpreF (hγF _) (wnf_oadd hTF (hγF _)) (le_oadd_right hTF (hγF _))) hle)

/-- 対角化の残り（`K_m` の正準な塔が調整 `c = Ξ_m(w)` から始まり、0 番目の近似が `pre ⊕ 0` のものも除く） -/
def DiagRestGen13 : Prop :=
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
    ¬ (∃ m w, R = .K m ∧ c = .Xi m w ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ (∀ s, s ∈ pre → s = .K m) ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
        .zero ∧ Lt (.Xi m w) π) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen12_of (h : DiagRestGen13) : DiagRestGen12 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he
  by_cases hc : ∃ m w, R = .K m ∧ c = .Xi m w ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ (∀ s, s ∈ pre → s = .K m) ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
        .zero ∧ Lt (.Xi m w) π
  · obtain ⟨m, w, rfl, rfl, hcan, hpreK, hG, hTw, hk, hadj, hcπ⟩ := hc
    have e : (Cof.big (Tm.K m) : Cof Tm) = .big σ := hdR
    cases e
    intros
    exact ladL_of_nat fun hd n => lbi_diag_ktow0 ht hd hsum hl hcan hpreK hG hTw hk hadj hcπ i j he n
  · have h' := h π X pre R σ c i j ht hs hsum hdR hl he
    intros
    apply h' <;> assumption

/-- 全体の帰着（0 番目の近似が `pre ⊕ 0` の `K_m` の正準な塔の対角化を証明した後の葉） -/
theorem ladderLB_of_leaves70 (hI : InnerLadRest) (hD : DiagRestGen13) (hS : SeedLimRest7)
    (hSA : SuccAppRest23) (hSD : SuccDeadRest3) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves69 hI (diagRestGen12_of hD) hS hSA hSD hSI hFS hFL hFM


/-- 対角化の残り（調整が `T + Ξ_m(w)` で `Ξ_m(w)` が `K_m` の正準な塔の始点のものも除く） -/
def DiagRestGen14 : Prop :=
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
    ¬ (∃ m w, R = .K m ∧ c = .Xi m w ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ (∀ s, s ∈ pre → s = .K m) ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) (.Xi m w)) ((info (.K m)).seq.big .zero) =
        .zero ∧ Lt (.Xi m w) π) →
    ¬ (∃ m w r T, R = .K m ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ (∀ s, s ∈ pre → s = .K m) ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      argR? π = some r ∧ summands r = pre ++ T ∧ c = oadd (ofSummands T) (.Xi m w) ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) c .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) c) ((info (.K m)).seq.big .zero) =
        succT (ofSummands T) ∧
      (∃ N, Lt c (kTow m pre (info (.K m)).seq (.Xi m w) N)) ∧
      ∀ g d, WNF g → WNF d → Le d π → inC π g d = true → inC (.Xi m w) g d = true) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen13_of (h : DiagRestGen14) : DiagRestGen13 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he
  by_cases hc : ∃ m w r T, R = .K m ∧ canonK (.K m) (.psi0 π) pre (.K m) = true ∧ (∀ s, s ∈ pre → s = .K m) ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧
      argR? π = some r ∧ summands r = pre ++ T ∧ c = oadd (ofSummands T) (.Xi m w) ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) c .zero = .Xi m w ∧
      oadd (adjCut (.psi0 π) pre .zero ((info (.K m)).seq.big .zero) c) ((info (.K m)).seq.big .zero) =
        succT (ofSummands T) ∧
      (∃ N, Lt c (kTow m pre (info (.K m)).seq (.Xi m w) N)) ∧
      ∀ g d, WNF g → WNF d → Le d π → inC π g d = true → inC (.Xi m w) g d = true
  · obtain ⟨m, w, r, T, rfl, hcan, hpreK, hG, hTw, hr, hrT, hcE, hk, hadj, hcN, hSC⟩ := hc
    have e : (Cof.big (Tm.K m) : Cof Tm) = .big σ := hdR
    cases e
    intros
    exact ladL_of_nat fun hd n =>
      lbi_diag_ktowc ht hd hsum hl hcan hpreK hG hTw hr hrT hcE hk hadj hcN hSC i j he n
  · have h' := h π X pre R σ c i j ht hs hsum hdR hl he
    intros
    apply h' <;> assumption

/-- 全体の帰着（調整 `T + Ξ_m(w)` の `K_m` の正準な塔の対角化を証明した後の葉） -/
theorem ladderLB_of_leaves71 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest23) (hSD : SuccDeadRest3) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves70 hI (diagRestGen13_of hD) hS hSA hSD hSI hFS hFL hFM

end RTKA.Fund
