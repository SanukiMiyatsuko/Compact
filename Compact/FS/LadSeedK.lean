import Compact.FS.LadDiagOutNonreg

/-! 後者の引数の種つきの `K_m` の正準な塔。

* `ktow_lbi`：`K_m` の正準な塔（始点 0）の、`K_m` の列の項の区間の下界（`lbi_diag_K` の内部から取り出したもの）。
* `lbi_seed_K`：後者の種 `P = Ψ^0_π(X - 1)`（`mi π = 1`）つきの `K_m` の正準な塔（`X - 1 = pre ⊕ K_m`、調整なし、塔の始点 0、
  塔の元は種より大きい）。列は `t[n] = Ψ^0_π(pre ⊕ (K_m[γ_n] # P))` で `lbi_seed_gen`（塔の項は `C(X - 1, P)` に入るので
  前線は種未満、降下列は塔の梯子と `lbi_oadd`、種の戻りは `seed_return_mi1`）。
* `SuccAppRest5`・`succAppRest4_of`・`ladderLB_of_leaves16`。
* `inC_prefix_K`（`X - 1 = pre ⊕ K_m ⊕ rest` から `X' = pre ⊕ K_m ∈ C(X', K_m)`、大きさの議論）で `K_m` の後に加数がある場合も
  同じ塔（`ktow_lbi` を `X'` に使う）。`SuccAppRest6`・`succAppRest5_of`・`ladderLB_of_leaves17`。 -/

namespace RTKA.Fund

open Tm W

/-- `K_m` の正準な塔（始点 0）の、列の項の区間の下界 -/
theorem ktow_lbi {X : Tm} {m : Nat} {pre : List Tm} (hXF : WNF X) (hsum : summands X = pre ++ [.K m])
    (hXC : inC X X (.K m) = true) (hT : Lt (oadd (ofSummands pre) (.K m)) (succK m)) :
    ∀ k, LBI ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k))
      ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) := by
  have hN : NFL (pre ++ [.K m]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hKF : WNF (.K m) := (hN.1 (.K m) (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hm : 1 ≤ m := hKF.k
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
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
  exact hLx

/-- 加数が 2 個以上の和の加数は、和より小さい -/
theorem size_lt_of_mem_summands_two : ∀ {v s : Tm}, s ∈ summands v → 2 ≤ (summands v).length → s.size < v.size
  | .zero, _, _, h => by simp [summands] at h
  | .plus a b, s, hs, _ => by
    rw [summands_plus, List.mem_cons] at hs
    simp only [Tm.size]
    rcases hs with rfl | hs
    · have := Tm.size_pos b
      omega
    · have := size_le_of_mem_summands b s hs
      omega
  | .one, _, _, h | .K _, _, _, h | .Om _, _, _, h | .Xi _ _, _, _, h | .Psi _ _ _, _, _, h => by
    simp [summands] at h

/-- `Y = pre ⊕ K_m ⊕ rest` が `C(Y, d)` に入れば、`X' = pre ⊕ K_m` は `C(X', d)` に入る（`pre` の加数の部分項は
    `[X', Y)` に入らない：入れば、その部分項は元の加数を加数に持つ和になり大きさが矛盾する） -/
theorem inC_prefix_K {Y d : Tm} {m : Nat} {pre rest : List Tm} (hY : WNF Y) (hsum : summands Y = pre ++ .K m :: rest)
    (h : inC Y Y d = true) : inC (oadd (ofSummands pre) (.K m)) (oadd (ofSummands pre) (.K m)) d = true := by
  have hN : NFL (pre ++ .K m :: rest) := hsum ▸ nfl_summands hY
  have hN' : NFL ((pre ++ [.K m]) ++ rest) := by simpa using hN
  have hNQ : NFL (pre ++ [.K m]) := nfl_append_left hN'
  have hpreN := nfl_append_left hNQ
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K m) := hY.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hX'F : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hsX : summands (oadd (ofSummands pre) (.K m)) = pre ++ [.K m] := by
    rw [summands_oadd_pre hpreN hKF (fun s h' r hs e => ?_), summands_principal rfl]
    rw [summands_principal rfl] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hNQ s hs)
  have hsY : summands Y = (pre ++ [.K m]) ++ rest := by rw [hsum]; simp
  rw [inC_iff_summands hX'F, hsX]
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · have hsF := (hpreN.1 s hs).1
    have hpre1 : 1 ≤ pre.length := List.length_pos_of_mem hs
    have hsYm : s ∈ summands Y := by rw [hsum]; exact List.mem_append_left _ hs
    have hC := inC_of_mem_summands hY h hsYm
    refine inC_mono s Y d (oadd (ofSummands pre) (.K m)) d hC (fun v _ hv => hv) fun v hv hvY => ?_
    have hvF := hsF.of_mem_subs hv
    refine Classical.byContradiction fun hn => ?_
    have hle : Le (oadd (ofSummands pre) (.K m)) v := le_of_not_ltY hvF hX'F hn
    have hvs : v.size ≤ s.size := size_le_of_mem_subs hv
    rcases hle with e | hlt
    · have hsv : s ∈ summands v := by rw [← e, hsX]; exact List.mem_append_left _ hs
      have := size_lt_of_mem_summands_two hsv (by rw [← e, hsX]; simp; omega)
      omega
    · unfold Lt at hlt hvY
      rw [cmp_eq, hsX] at hlt
      rw [cmp_eq, hsY] at hvY
      have hall : ∀ s', s' ∈ (pre ++ [.K m]) ++ summands v → WNF s' ∧ isPrincipal s' = true := by
        intro s' hs'
        rcases List.mem_append.mp hs' with hs' | hs'
        · exact hNQ.1 s' hs'
        · exact ⟨hvF.of_mem_subs (mem_subs_of_mem_summands hs'), ((nfl_summands hvF).1 s' hs').2⟩
      obtain ⟨Z, hZ, -, -⟩ := cmpList_sandwich (pre ++ [.K m]) (Z₁ := []) hall (by simpa using hlt) hvY
      have hsv : s ∈ summands v := by rw [hZ]; exact List.mem_append_left _ (List.mem_append_left _ hs)
      have := size_lt_of_mem_summands_two hsv (by rw [hZ]; simp; omega)
      omega
  · rw [List.mem_singleton.mp hs]
    exact inC_K _ _ _

/-- 単項か 0 の項の加数は、種より全て大きいか全て小さい -/
theorem split_single {x P : Tm} (hxF : WNF x) (hPF : WNF P) (hx : x = .zero ∨ isPrincipal x = true)
    (hne : x ≠ P) :
    (∀ u, u ∈ summands x → Lt P u) ∨ ∀ u, u ∈ summands x → Lt u P := by
  rcases hx with rfl | hxp
  · exact Or.inl fun u hu => by simp [summands] at hu
  · rw [summands_principal hxp]
    rcases triY hPF hxF with h | h | h
    · exact Or.inl fun u hu => by rw [List.mem_singleton.mp hu]; exact h
    · exact absurd h.symm hne
    · exact Or.inr fun u hu => by rw [List.mem_singleton.mp hu]; exact h

/-- 後者の種つきの `K_m` の正準な塔（`mi π = 1`、調整なし、`pred X = pre ⊕ K_m`、塔の始点 0、塔の元は種より大きい）の
    列の区間の下界 -/
theorem lbi_seed_K {π X : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ .K m :: rest) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true)
    (hk0 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero)
    (hgt : ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ .K m :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [.K m]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [.K m]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands (pred X) := by
    rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K m) := hYF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPF := hP
  have hPK : Lt (.Psi .zero π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hXC : inC (pred X) (pred X) (.K m) = true := inC_mono_d hπF hKF (Or.inr hπK) hYF hP.psi.Ca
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
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hX'F : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hsX : summands (oadd (ofSummands pre) (.K m)) = pre ++ [.K m] := by
    rw [summands_oadd_pre hpreN hKF (fun s h' r hs e => ?_), summands_principal rfl]
    rw [summands_principal rfl] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hXC' := inC_prefix_K hYF hsumY hXC
  have H : KCanon m (oadd (ofSummands pre) (.K m)) pre [] (.K m) (info (.K m)).seq .zero :=
    ⟨hm, hX'F, hXC', hsX, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  have hLx := ktow_lbi hX'F hsX hXC' hT
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) := H.x_F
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
  have hX'le : Le (oadd (ofSummands pre) (.K m)) (pred X) := top_le hYF hsumY
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_big hdK hlt _ (Or.inl (startCut_canon0 hcan hk0)), gam_canon hcan, argOf_canon hcan, hk0]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi .zero π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psi hP hpreF hHC
  -- 塔の項は `C(pred X, P)` に入るので、前線は種未満
  have hC : ∀ n, inC ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) (pred X)
      (.Psi .zero π (pred X)) = true := by
    intro n
    induction n with
    | zero =>
      rw [hx0]
      by_cases hm1 : m ≤ 1
      · have e : base (.K m) = .zero := by simp [base, hm1]
        rw [e]; exact inC_zero _ _
      · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
        rw [e]; exact inC_K _ _ _
    | succ n ih =>
      rw [hxs n]
      obtain ⟨D, eD, hyD, hDc⟩ := H.form n
      rw [eD]
      have hDY : Lt D (pred X) := by
        rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact lt_of_lt_of_leY WNF.one hKF hYF (lt_of_lev_lt' (by simp only [lev]; omega))
            (summand_le hYF hKm)
        · exact lt_of_lt_of_leY (wnf_oadd hpreF (hxF n)) hX'F hYF
            (oadd_lt_oadd hpreF (hxF n) hKF (H.hxR (hγF n) (hγK n))) hX'le
      have hDC : inC D (pred X) (.Psi .zero π (pred X)) = true := by
        rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact inC_one _ _
        · exact inC_oadd hpreF (hxF n) hHC ih
      exact inC_xi_iff.mpr (Or.inr ⟨hDC, hDY⟩)
  have hfrx : ∀ n f, f ∈ fr π ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt f (.Psi .zero π (pred X)) := fun n => fr_lt_of_inC_psi hP (hxF n) (hC n)
  -- 加数の均質性
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt (.Psi .zero π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
        Lt u (.Psi .zero π (pred X)) := by
    intro n
    cases n with
    | zero =>
      rw [hx0]
      by_cases hm1 : m ≤ 1
      · have e : base (.K m) = .zero := by simp [base, hm1]
        rw [e]
        exact Or.inl fun u hu => by simp [summands] at hu
      · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
        rw [e]
        exact split_single (WNF.K' (by omega)) hP (Or.inr rfl) (by intro e'; cases e')
    | succ n =>
      rw [hxs n]
      obtain ⟨D, eD, -, -⟩ := H.form n
      rw [eD]
      exact split_single (by rw [← eD]; exact hγF _) hP (Or.inr rfl) (by intro e'; cases e')
  -- 降下列の仮定
  have hD : ∀ n W₁, WNF W₁ → Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ →
      Le W₁ (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π (pred X))) →
      DescT ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hr'F := hxF (n + 1)
    have hr'p : isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) = true := by
      rw [hxs n]
      obtain ⟨D, eD, -, -⟩ := H.form n
      rw [eD]; rfl
    have hPr' := hgt n
    have hns : nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π (pred X)) =
        oadd ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π (pred X)) := by
      rw [nsum_comm hr'F hP]
      exact nsum_eq_oadd_of_lt hP hr'F hr'p fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]; exact hPr'
    rw [hns] at h2
    have hLrP : LBI ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n))
        (oadd ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π (pred X))) := by
      intro w hw hw1 hw2
      by_cases hwr : Le w ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))
      · exact hLx n w hw hw1 hwr
      · have hr'w : Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) w :=
          (le_of_not_ltY hw hr'F fun h => hwr (Or.inr h)).resolve_left fun e => hwr (Or.inl e.symm)
        have h3 := lbi_oadd hr'F hr'p WNF.zero hP (fun s hs => by
            rw [summands_principal rfl, List.mem_singleton] at hs
            rw [hs]; exact Or.inr hPr') (lbi_zero _) w hw (by rwa [oadd_zero]) hw2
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
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPK (Or.inr hπK) hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmi
  intro u hu hup h1 h2
  exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- `SuccAppRest4` のうち、後者の種つきの `K_m` の正準な塔（`pred X = pre ⊕ K_m`、調整なし、始点 0、塔の元は種より
    大きい）の場合を除いたもの -/
def SuccAppRest5 : Prop :=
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
    ¬ (∃ m, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ [.K m] ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))) →
    LadL s

theorem succAppRest4_of (h : SuccAppRest5) : SuccAppRest4 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4
  by_cases hK : ∃ m, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ [.K m] ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))
  · obtain ⟨m, rfl, hmi, hsumY, hse, hcan, hk0, hgt⟩ := hK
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
      exact lbi_seed_K ht hd' hs C.hw0 hmi hsumY hlt hcan hk0 (he.trans hse) hgt n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info (Tm.K m)).seq.dom = .big (.K m) from rfl, hlt', ↓reduceIte] at hd
      cases hd
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hK

/-- 全体の帰着（後者の種つきの `K_m` の正準な塔を証明した後の葉） -/
theorem ladderLB_of_leaves16 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest)
    (hSA : SuccAppRest5) (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves15 hI hD hS (succAppRest4_of hSA) hSD hSI hSM hFS hFL hFM

/-- `SuccAppRest5` のうち、後者の種つきの `K_m` の正準な塔で `K_m` の後に加数がある場合も除いたもの -/
def SuccAppRest6 : Prop :=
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
    LadL s

theorem succAppRest5_of (h : SuccAppRest6) : SuccAppRest5 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 _
  by_cases hK : ∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))
  · obtain ⟨m, rest, rfl, hmi, hsumY, hse, hcan, hk0, hgt⟩ := hK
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
      exact lbi_seed_K ht hd' hs C.hw0 hmi hsumY hlt hcan hk0 (he.trans hse) hgt n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info (Tm.K m)).seq.dom = .big (.K m) from rfl, hlt', ↓reduceIte] at hd
      cases hd
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hK

/-- 全体の帰着（後者の種つきの `K_m` の正準な塔を全て証明した後の葉） -/
theorem ladderLB_of_leaves17 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest)
    (hSA : SuccAppRest6) (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves16 hI hD hS (succAppRest5_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
