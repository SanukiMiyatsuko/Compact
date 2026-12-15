import Compact.FS.LadKTow

/-! 後者の種つきの対角化で、列の項が `Ψ^0_π(pre ⊕ (x_n # P))` の形をとる場合の区間の下界。

`lbi_seed_K`・`lbi_seedM_K` の本体を、塔の列 `x_n` の性質だけで書き直したもの（塔の始点が 0 でない場合にも使う）。 -/

namespace RTKA.Fund

open Tm W

/-- 単調な列は、番号が小さい項ほど小さい -/
theorem lt_seq_of_lt {x : Nat → Tm} (hxF : ∀ k, WNF (x k)) (hxm : ∀ k, Lt (x k) (x (k + 1))) {j : Nat} :
    ∀ {n : Nat}, j < n → Lt (x j) (x n)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    by_cases hj : j = n
    · rw [hj]; exact hxm n
    · exact lt_transY (hxF j) (hxF n) (hxF (n + 1)) (lt_seq_of_lt hxF hxm (by omega)) (hxm n)

/-- 降下列の仮定：列の梯子の連鎖で、種を越える列の項まで -/
theorem descT_seq_seed {x : Nat → Tm} {P : Tm} (hxF : ∀ k, WNF (x k)) (hxm : ∀ k, Lt (x k) (x (k + 1)))
    (hLx : ∀ k, LBI (x k) (x (k + 1))) (hxp : ∀ k, isPrincipal (x (k + 1)) = true) (hPF : WNF P)
    (hgtN : ∃ N, Lt P (x N)) :
    ∀ n W₁, WNF W₁ → Lt (x n) W₁ → Le W₁ (nsum (x (n + 1)) P) → DescT (x n) W₁ := by
  obtain ⟨N, hPN⟩ := hgtN
  have hPx : ∀ j, N ≤ j → Lt P (x j) :=
    fun j hj => lt_of_lt_of_leY hPF (hxF N) (hxF j) hPN (mono_le_seq hxF hxm hj)
  intro n W₁ hW₁F h1 h2
  have hL := lbi_chain_seq hxF hxm hLx (N + 1) n
  have hlt : Lt (nsum (x (n + 1)) P) (x (n + (N + 1) + 1)) :=
    nsum_lt_prin (hxF _) hPF (hxp _) (lt_seq_of_lt hxF hxm (by omega)) (hPx _ (by omega))
  exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1)
    (LBI.mono hW₁F (hxF _) hL (Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF _) hPF) (hxF _) h2 hlt)))

/-- Mahlo 型の種 `P = Ψ^ξ_π(X - 1)` つきで、列の項が `Ψ^0_π(pre ⊕ (x_n # P))`（`X - 1 = pre ⊕ K_m ⊕ rest`）の
    対角化の区間の下界 -/
theorem lbi_seedM_seq {π X ξ : Tm} {m : Nat} {pre rest : List Tm} {x : Nat → Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X)))
    (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c)
    (hsumY : summands (pred X) = pre ++ .K m :: rest) (hlt : ltB (.K m) π = false)
    (hxF : ∀ n, WNF (x n)) (hxK : ∀ n, Lt (x n) (.K m)) (hxm : ∀ n, Lt (x n) (x (n + 1)))
    (hLx : ∀ n, LBI (x n) (x (n + 1))) (hxp : ∀ n, isPrincipal (x (n + 1)) = true)
    (hx0 : x 0 = .zero ∨ isPrincipal (x 0) = true) (hxP : ∀ n, x n ≠ .Psi ξ π (pred X))
    (hC : ∀ n, inC (x n) (pred X) (.Psi ξ π (pred X)) = true)
    (hgtN : ∃ N, Lt (.Psi ξ π (pred X)) (x N))
    (hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (nsum (x n) (.Psi ξ π (pred X))))) :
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
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hX'le : Le (oadd (ofSummands pre) (.K m)) (pred X) := top_le hYF hsumY
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psiG hP hpreF hHC
  have hfrx : ∀ n f, f ∈ fr π (x n) → Lt f (.Psi ξ π (pred X)) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  have hsplit : ∀ n, (∀ u, u ∈ summands (x n) → Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands (x n) → Lt u (.Psi ξ π (pred X)) := by
    intro n
    cases n with
    | zero => exact split_single (hxF 0) hP hx0 (hxP 0)
    | succ n => exact split_single (hxF _) hP (Or.inr (hxp n)) (hxP _)
  have hx0' : ∀ n, x (n + 1) ≠ .zero := fun n e => by
    have := hxp n; rw [e] at this; cases this
  have hD := descT_seq_seed hxF hxm hLx hxp hP hgtN
  have hI := seqI_dom_nat ht hd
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
  have hxPF := wnf_nsum (hxF n) hP
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre) (nsum (x n) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hpreF hxPF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands pre) (nsum (x n) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hxPF (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hyF hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF hs]) hfrc
  rw [hy'] at hO
  rw [hy, hy']
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (hx0' n) (hxK n) (hxK (n + 1)) hPK (Or.inr hπK) hX'le
    hfrH (hfrx n) (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmiP hR hO
  intro u hu hup h1 h2
  exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- 引数の種 `P = Ψ^0_π(X - 1)`（`mi π = 1`）つきで、列の項が `Ψ^0_π(pre ⊕ (x_n # P))` の対角化の区間の下界 -/
theorem lbi_seed_seq {π X : Tm} {m : Nat} {pre rest : List Tm} {x : Nat → Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ .K m :: rest) (hlt : ltB (.K m) π = false)
    (hxF : ∀ n, WNF (x n)) (hxK : ∀ n, Lt (x n) (.K m)) (hxm : ∀ n, Lt (x n) (x (n + 1)))
    (hLx : ∀ n, LBI (x n) (x (n + 1))) (hxp : ∀ n, isPrincipal (x (n + 1)) = true)
    (hx0 : x 0 = .zero ∨ isPrincipal (x 0) = true) (hxP : ∀ n, x n ≠ .Psi .zero π (pred X))
    (hC : ∀ n, inC (x n) (pred X) (.Psi .zero π (pred X)) = true)
    (hgtN : ∃ N, Lt (.Psi .zero π (pred X)) (x N))
    (hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (nsum (x n) (.Psi .zero π (pred X))))) :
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
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPK : Lt (.Psi .zero π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hX'le : Le (oadd (ofSummands pre) (.K m)) (pred X) := top_le hYF hsumY
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi .zero π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psi hP hpreF hHC
  have hfrx : ∀ n f, f ∈ fr π (x n) → Lt f (.Psi .zero π (pred X)) := fun n => fr_lt_of_inC_psi hP (hxF n) (hC n)
  have hsplit : ∀ n, (∀ u, u ∈ summands (x n) → Lt (.Psi .zero π (pred X)) u) ∨
      ∀ u, u ∈ summands (x n) → Lt u (.Psi .zero π (pred X)) := by
    intro n
    cases n with
    | zero => exact split_single (hxF 0) hP hx0 (hxP 0)
    | succ n => exact split_single (hxF _) hP (Or.inr (hxp n)) (hxP _)
  have hx0' : ∀ n, x (n + 1) ≠ .zero := fun n e => by
    have := hxp n; rw [e] at this; cases this
  have hD := descT_seq_seed hxF hxm hLx hxp hP hgtN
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
  refine lbi_seed_gen hP hN (hxF n) (hxF (n + 1)) (hx0' n) (hxK n) (hxK (n + 1)) hPK (Or.inr hπK) hX'le
    hfrH (hfrx n) (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmi
  intro u hu hup h1 h2
  exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- 閉じた点 `Ξ_m(w)` から始まる `K_m` の正準な塔を、0 番目だけ底 `base K_m` に置き換えた列 -/
def kTowX (m : Nat) (pre : List Tm) (w : Tm) : Nat → Tm
  | 0 => base (.K m)
  | n + 1 => kTow m pre (info (.K m)).seq (.Xi m w) (n + 1)

/-- `K_m` の底の性質 -/
theorem base_K_facts {m : Nat} (hm : 1 ≤ m) :
    WNF (base (.K m)) ∧ Lt (base (.K m)) (.K m) ∧ (base (.K m) = .zero ∨ isPrincipal (base (.K m)) = true) ∧
      (∀ A, WNF (.Xi m A) → Lt (base (.K m)) (.Xi m A)) ∧ (∀ g d, inC (base (.K m)) g d = true) ∧
      (∀ ξ π a, base (.K m) ≠ .Psi ξ π a) := by
  by_cases hm1 : m ≤ 1
  · have e : base (.K m) = .zero := by simp [base, hm1]
    rw [e]
    refine ⟨WNF.zero, zero_lt (by intro e; cases e), Or.inl rfl, fun A _ => zero_lt (by intro e; cases e),
      fun g d => inC_zero _ _, fun _ _ _ e => by cases e⟩
  · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
    rw [e]
    refine ⟨WNF.K' (by omega), lt_of_lev_lt' (by simp only [lev]; omega), Or.inr rfl,
      fun A hA => K_lt_xi hA (by omega), fun g d => inC_K _ _ _, fun _ _ _ e => by cases e⟩

/-- 調整 `c = Ξ_m(w)` が塔の始点で、0 番目の調整が 0 の `K_m` の正準な塔の対角化（種 `P = Ψ^ξ_π(X - 1)`）の列の性質 -/
theorem kTowX_facts {π X ξ w : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hP : WNF (.Psi ξ π (pred X))) (hsumY : summands (pred X) = pre ++ .K m :: rest) (hlt : ltB (.K m) π = false)
    (hpreK : ∀ s, s ∈ pre → s = .K m) (hG : WNF (.Xi m w)) (hTw : Le (oadd (ofSummands pre) (.K m)) w)
    (hGC : inC (.Xi m w) (pred X) (.Psi ξ π (pred X)) = true)
    (hcan : canonK (.K m) (.psi0 π) pre (.K m) = true)
    (hk : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) (.Psi ξ π (pred X)) = .Xi m w)
    (hadj : adjCut (.psi0 π) pre (.Psi ξ π (pred X)) ((info (.K m)).seq.big .zero) (.Xi m w) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) (.Xi m w)) :
    (∀ n, WNF (kTowX m pre w n)) ∧ (∀ n, Lt (kTowX m pre w n) (.K m)) ∧
      (∀ n, Lt (kTowX m pre w n) (kTowX m pre w (n + 1))) ∧
      (∀ n, LBI (kTowX m pre w n) (kTowX m pre w (n + 1))) ∧
      (∀ n, isPrincipal (kTowX m pre w (n + 1)) = true) ∧
      (kTowX m pre w 0 = .zero ∨ isPrincipal (kTowX m pre w 0) = true) ∧
      (∀ n, kTowX m pre w n ≠ .Psi ξ π (pred X)) ∧
      (∀ n, inC (kTowX m pre w n) (pred X) (.Psi ξ π (pred X)) = true) ∧
      (∀ n, (info (.Psi .zero π X)).seq.nat n =
        .Psi .zero π (oadd (ofSummands pre) (nsum (kTowX m pre w n) (.Psi ξ π (pred X))))) := by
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
  have hGK : Lt (.Xi m w) (.K m) := (lt_K_iffY hG hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  have H : KCanon m (oadd (ofSummands pre) (.K m)) pre [] (.K m) (info (.K m)).seq (.Xi m w) :=
    ⟨hm, hX'F, hXC', hsX, hB, hT, hG, hGK⟩
  have hX'le : Le (oadd (ofSummands pre) (.K m)) (pred X) := top_le hYF hsumY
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
  obtain ⟨hbF, hbK, hb0, hbX, hbC, hbP⟩ := base_K_facts hm
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_ofSummands pre).mpr fun s hs => by rw [hpreK s hs]; exact inC_K _ _ _
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => hγp (n + 1), hb0, fun n => ?_, fun n => ?_,
    fun n => ?_⟩
  · cases n with
    | zero => exact hbF
    | succ n => exact hγF _
  · cases n with
    | zero => exact hbK
    | succ n => exact hγK _
  · cases n with
    | zero =>
      show Lt (base (.K m)) (kTow m pre (info (.K m)).seq (.Xi m w) 1)
      rw [hγs 0]
      exact hbX _ (hγs 0 ▸ hγF 1)
    | succ n => exact H.mono (n + 1)
  · cases n with
    | zero => exact lbi_baseK hm (hγF 1) (hγK 1)
    | succ n => exact hγL (n + 1)
  · cases n with
    | zero => exact hbP _ _ _
    | succ n =>
      obtain ⟨b, hb⟩ := hγX (n + 1)
      show kTow m pre (info (.K m)).seq (.Xi m w) (n + 1) ≠ _
      rw [hb]; intro e; cases e
  · have hγC : ∀ k, inC (kTow m pre (info (.K m)).seq (.Xi m w) k) (pred X) (.Psi ξ π (pred X)) = true := by
      intro k
      induction k with
      | zero => exact hGC
      | succ k ih =>
        rw [hγs k]
        refine inC_xi_iff.mpr (Or.inr ⟨inC_oadd hpreF (hγF k) hHC ih, ?_⟩)
        exact lt_of_lt_of_leY (wnf_oadd hpreF (hγF k)) hX'F hYF (oadd_lt_oadd hpreF (hγF k) hKF (hγK k)) hX'le
    cases n with
    | zero => exact hbC _ _
    | succ n => exact hγC _
  · have hcut : startCut π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq (.Xi m w) (.Psi ξ π (pred X)) = true := by
      simp [startCut, hcan, gam_canon hcan, kTow, hk]
    cases n with
    | zero =>
      rw [he, app_nat_cut hdK hlt hcut, hadj]
      have hb0' : (info (.K m)).seq.big .zero = base (.K m) := oadd_zero _
      rw [hb0']
      show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
      rw [zero_oadd hbF]
      rfl
    | succ n =>
      have hseed : seedN π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq (.Xi m w) (.Psi ξ π (pred X)) =
          .Psi ξ π (pred X) := by
        simp [seedN, hcut, gam_canon hcan, kTow, hk]
      rw [he, app_nat_big hdK hlt _ (Or.inr ⟨Nat.succ_ne_zero n, hseed⟩), gam_canon hcan, argOf_canon hcan, hk,
        hbig]
      have hGlt : Lt (.Xi m w) (kTow m pre (info (.K m)).seq (.Xi m w) (n + 1)) :=
        lt_seq_of_lt hγF H.mono (Nat.succ_pos n)
      show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd (.Xi m w) _) _)) = _
      rw [oadd_absorb rfl hG (hγF _) (hγp _) hGlt]
      rfl

end RTKA.Fund
