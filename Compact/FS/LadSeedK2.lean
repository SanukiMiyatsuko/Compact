import Compact.FS.LadIdx5M

/-! 後者の種 `P = Ψ^0_π(X - 1)`（`mi π = 1`）つきの `K_m` の正準な塔で、塔の元が「いずれ」種を越える場合
（`LadSeedK` の `lbi_seed_K` は全ての元が種を越える場合）。`LadSeedM` の `lbi_seedM_K` と同じく、降下列の仮定は
塔の梯子の連鎖 `LBI x_n x_N`（`x_N > P`）で出る。`SuccAppRest20`・`ladderLB_of_leaves42`。 -/

namespace RTKA.Fund

open Tm W

/-- 後者の種つきの `K_m` の正準な塔（調整なし、始点 0、塔の元はいずれ種を越える）の列の区間の下界 -/
theorem lbi_seed_K2 {π X : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ .K m :: rest) (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true)
    (hk0 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero)
    (hgtN : ∃ N, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) :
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
  have hfrH := fr_lt_of_inC_psiG hP hpreF hHC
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
      Lt f (.Psi .zero π (pred X)) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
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
  -- 降下列の仮定：塔の梯子の連鎖で、種を越える塔の元まで
  obtain ⟨N, hPN⟩ := hgtN
  have hxp : ∀ k, isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) = true := by
    intro k
    rw [hxs k]
    obtain ⟨D, eD, -, -⟩ := H.form k
    rw [eD]; rfl
  have hx0' : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)) ≠ .zero := by
    intro k
    rw [hxs k]
    obtain ⟨D, eD, -, -⟩ := H.form k
    rw [eD]
    intro e
    cases e
  have hPx : ∀ j, N ≤ j → Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero j)) :=
    fun j hj => lt_of_lt_of_leY hP (hxF N) (hxF j) hPN (mono_le_seq hxF H.x_mono hj)
  have hD : ∀ n W₁, WNF W₁ → Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ →
      Le W₁ (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π (pred X))) →
      DescT ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hL := lbi_chain_seq hxF H.x_mono hLx (N + 1) n
    have hlt : Lt (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi .zero π (pred X)))
        ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + (N + 1) + 1))) :=
      nsum_lt_prin (hxF _) hP (hxp _) (H.x_lt (by omega)) (hPx _ (by omega))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1)
      (LBI.mono hW₁F (hxF _) hL (Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF _) hP) (hxF _) h2 hlt)))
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
  refine lbi_seed_gen hP hN (hxF n) (hxF (n + 1)) (hx0' n) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPK (Or.inr hπK) hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmi
  intro u hu hup h1 h2
  exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- `SuccAppRest19` のうち、後者の種つきの `K_m` の正準な塔で塔の元がいずれ種を越える場合も除いたもの -/
def SuccAppRest20 : Prop :=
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
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    LadL s

theorem succAppRest19_of (h : SuccAppRest20) : SuccAppRest19 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13
    hn14 hn15 hn16 hn17 hn18 hn19 hn20
  by_cases hK : ∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))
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
      exact lbi_seed_K2 ht hd' hs C.hw0 hmi hsumY hlt hcan hk0 (he.trans hse) hgt n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info (Tm.K m)).seq.dom = .big (.K m) from rfl, hlt', ↓reduceIte] at hd
      cases hd
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12
      hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hK

/-- 全体の帰着（後者の種つきの `K_m` の正準な塔で塔の最初の元が種以下の場合も証明した後の葉） -/
theorem ladderLB_of_leaves42 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest20) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves41 hI hD hS (succAppRest19_of hSA) hSD hSI hSM hFS hFL hFM

end RTKA.Fund
