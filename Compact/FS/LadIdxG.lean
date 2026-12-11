import Compact.FS.LadDead

/-! Mahlo 添字の塔（`LadIdx3M` の `sKGm`）の目標を、`Ξ_m(q)` から `Ξ_m` について閉じた一般の目標に広げる。

* `XiCl m π`：`π < K_m`、階 `m`、`Ξ_m(A) < π`（`A = 1`、または `A < mi π` で `A ∈ C(mi π, π)`）。
  `Ξ_m(q)`（`K_m ≤ q`）と Mahlo 型の `Ψ^ζ_{Ξ_m(q')}(γ)`（`K_m ≤ q'`）が満たす。
* `xm_lt_psi_qG`・`xm_lt_psi_idxG`：`xm_lt_psi_q`・`xm_lt_psi_idx` の一般形。
* `sKGm_formG`・`lbi_sKGmG`・`lbi_seed_idxGmG`：`LadIdx3M` の三つの定理の目標を一般に。 -/

namespace RTKA.Fund

open Tm W

/-- `Ξ_m` について閉じた目標 -/
structure XiCl (m : Nat) (π : Tm) : Prop where
  hm : 1 ≤ m
  hπF : WNF π
  hπt : IsTgt π
  hπO : ∀ c, π ≠ .Om c
  hπK : Lt π (.K m)
  hlev : lev π = m
  hcl : ∀ A, WNF (.Xi m A) → (A = .one ∨ (Lt A (mi π) ∧ inC A (mi π) π = true)) → Lt (.Xi m A) π

theorem xmq_factsG {m : Nat} {π : Tm} (hc : XiCl m π) : Lt π (.K m) ∧ ltB (.K m) π = false :=
  ⟨hc.hπK, Bool.eq_false_iff.mpr fun h => Lt.asymmY hc.hπF (WNF.K' hc.hm) hc.hπK (ltB_iff.mp h)⟩

/-- `Ξ_m(b) < π`、`b ∈ C(Y, Ψ^γ_π(Y))` なら `Ξ_m(b) < Ψ^γ_π(Y)` -/
theorem xm_lt_psi_qG {m : Nat} {π b γ Y : Tm} (hc : XiCl m π) (hq : WNF (.Psi γ π Y)) (hxF : WNF (.Xi m b))
    (hbπ : Lt (.Xi m b) π) (hbC : inC b Y (.Psi γ π Y) = true) : Lt (.Xi m b) (.Psi γ π Y) := by
  have hπF := hc.hπF
  rcases triY hxF hq with h | h | h
  · exact h
  · cases h
  · exfalso
    rcases (lt_psi_xiY hc.hlev).mp h with h' | ⟨-, hn⟩
    · exact not_lt_of_leY hπF hxF (le_of_ne_gtY hπF hxF h') hbπ
    · rw [hbC] at hn
      cases hn

/-- 値の帰還：標準形の `Ψ^A_π(Y)` は `Ξ_m(A)` より大きい -/
theorem xm_lt_psi_idxG {m : Nat} {π A Y : Tm} (hc : XiCl m π) (hq : WNF (.Psi A π Y)) (hxF : WNF (.Xi m A)) :
    Lt (.Xi m A) (.Psi A π Y) := by
  have hP := hq.psi
  have hC : inC A Y (.Psi A π Y) = true :=
    inC_of_fr_lt hP.xiF hP.piF hq hP.aF hP.aF hP.Cxi (Or.inr (lt_psi_targetY hq)) (Or.inl rfl) (FWOrder.k2s hq)
  exact xm_lt_psi_qG hc hq hxF (hc.hcl A hxF (Or.inr ⟨hP.mlt, hP.mC⟩)) hC

/-- `Ξ_m(q)`（`K_m ≤ q`）は `Ξ_m` について閉じる -/
theorem xiCl_xi {m : Nat} {q : Tm} (hπF : WNF (.Xi m q)) (hKq : Le (.K m) q) : XiCl m (.Xi m q) where
  hm := hπF.xi.1
  hπF := hπF
  hπt := Or.inr (Or.inl ⟨m, q, rfl⟩)
  hπO := fun c e => by cases e
  hπK := (xmq_facts hπF).1
  hlev := rfl
  hcl := by
    intro A hxF hA
    have hm := hπF.xi.1
    have hqF : WNF q := hπF.xi.2.1
    have hK : WNF (.K m) := WNF.K' hm
    have hAF : WNF A := hxF.xi.2.1
    obtain ⟨hAq, hAC⟩ : Lt A q ∧ inC A q (.Xi m q) = true := by
      rcases hA with rfl | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_leY WNF.one hK hqF (lt_of_lev_lt' (by simp only [lev]; omega)) hKq, inC_one _ _⟩
      · exact ⟨h1, h2⟩
    have hne : A ≠ q := fun e => by
      rw [e] at hAq
      exact Lt.irrefl _ hAq
    exact (lt_xi_xi0 hne).mpr (Or.inl ⟨hAq, hAC⟩)

/-- Mahlo 型の `Ψ^ζ_{Ξ_m(q)}(γ)`（`K_m ≤ q`）は `Ξ_m` について閉じる -/
theorem xiCl_psi {m : Nat} {ζ q γ : Tm} (hπ : WNF (.Psi ζ (.Xi m q) γ)) (hζ : ζ ≠ .zero) (hKq : Le (.K m) q) :
    XiCl m (.Psi ζ (.Xi m q) γ) where
  hm := hπ.psi.piF.xi.1
  hπF := hπ
  hπt := Or.inr (Or.inr ⟨ζ, .Xi m q, γ, rfl, hζ⟩)
  hπO := fun c e => by cases e
  hπK := lt_transY hπ hπ.psi.piF (WNF.K' hπ.psi.piF.xi.1) (lt_psi_targetY hπ) (xmq_facts hπ.psi.piF).1
  hlev := rfl
  hcl := by
    intro A hxF hA
    have hκF := hπ.psi.piF
    have hκ := xiCl_xi hκF hKq
    have hAF : WNF A := hxF.xi.2.1
    -- `Ξ_m(A) < Ξ_m(q)`
    have hAκ : Lt (.Xi m A) (.Xi m q) := by
      refine hκ.hcl A hxF ?_
      rcases hA with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · -- `A < ζ < mi(Ξ_m(q)) = q`、`A ∈ C(ζ, π) ⊆ C(q, Ξ_m(q))`
        refine Or.inr ⟨lt_transY hAF hπ.psi.xiF hκ.hπF.xi.2.1 h1 hπ.psi.mlt, ?_⟩
        exact inC_mono_d hπ hκF (Or.inr (lt_psi_targetY hπ)) hAF
          (inC_mono A ζ _ q _ h2 (fun v _ hv => hv) fun v hv hvζ =>
            lt_transY (hAF.of_mem_subs hv) hπ.psi.xiF hκ.hπF.xi.2.1 hvζ hπ.psi.mlt)
    have hAC : inC A γ (.Psi ζ (.Xi m q) γ) = true := by
      rcases hA with rfl | ⟨h1, h2⟩
      · exact inC_one _ _
      · exact inC_mono A ζ _ γ _ h2 (fun v _ hv => hv) fun v hv hvζ =>
          lt_of_lt_of_leY (hAF.of_mem_subs hv) hπ.psi.xiF hπ.psi.aF hvζ (le_of_ne_gtY hπ.psi.xiF hπ.psi.aF hπ.psi.le)
    exact xm_lt_psi_qG (xiCl_xi hκF hKq) hπ hxF hAκ hAC


/-- 接頭辞つきの `K_m` の塔の閉じた形（目標は `Ξ_m` について閉じる一般の `π`、`mi π = q`）-/
theorem sKGm_formG {m : Nat} {π q Y P : Tm} {pre : List Tm} (hXc : XiCl m π) (hmq : mi π = q) (hKq : Le (.K m) q)
    (hN : NFL (pre ++ [.K m])) (hpreK : ∀ s, s ∈ pre → s = .K m) (hPF : WNF P)
    (hPπ : Lt P π) (hW : ∀ n, WNF ((sKGm m π Y pre P).nat n)) :
    ∀ n, WNF (gKGm m π Y pre P n) ∧ Lt (gKGm m π Y pre P n) π ∧
      gKGm m π Y pre P (n + 1) = (sKGm m π Y pre P).nat n := by
  have hπF := hXc.hπF
  obtain ⟨hπK, hlt⟩ := xmq_factsG hXc
  have hm := hXc.hm
  have hK : WNF (.K m) := WNF.K' hm
  have hqF : WNF q := hmq ▸ WFY.WNF.mi hXc.hπF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hbF : WNF (base (.K m)) := wnf_base_K m
  -- 塔の 1 段
  have hstep : ∀ k, WNF (gKGm m π Y pre P k) → Lt (gKGm m π Y pre P k) π →
      WNF (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) π Y) →
      gKGm m π Y pre P (k + 1) =
        .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) π Y := by
    intro k hγF hγπ h1
    rw [gKGm_succ k hγF]
    have hγK : Lt (gKGm m π Y pre P k) (.K m) := lt_transY hγF hπF hK hγπ hπK
    have hxF := wnf_oadd hbF hγF
    have hxK : Lt (oadd (base (.K m)) (gKGm m π Y pre P k)) (.K m) :=
      oadd_lt_prin hbF hγF rfl (base_K_lt m) hγK
    have hAF := wnf_oadd hpreF hxF
    have hKB := (kbm_oadd_pre hm hpreK hpreN hxF hxK).1
    have hqK : Lt (.Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) π Y)
        (.K m) := lt_transY h1 hπF hK (lt_psi_targetY h1) hπK
    by_cases hA0 : oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k)) = .zero
    · have hc : col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) k =
          .Xi m .one := by
        show (if oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k)) = .zero then Tm.Xi m .one
          else if leB (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) (succK m) = true
            then .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k)))
          else virtK m k) = _
        rw [ite_eq_left hA0]
      have h1K : Lt .one (.K m) := lt_of_lev_lt' (by simp only [lev]; omega)
      have h1q : Lt .one q := lt_of_lt_of_leY WNF.one hK hqF h1K hKq
      have hq1 := xm_lt_psi_qG hXc h1 (wnf_xi_one hm) (hXc.hcl _ (wnf_xi_one hm) (Or.inl rfl)) (inC_one _ _)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
    · have hc : col (.K m) (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) k =
          .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) := by
        show (if oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k)) = .zero then Tm.Xi m .one
          else if leB (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k))) (succK m) = true
            then .Xi m (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π Y pre P k)))
          else virtK m k) = _
        rw [ite_eq_right hA0, ite_eq_left (leB_iff.mpr (ne_gt_of_le (Or.inr (hKB.lt_succK hm hAF))))]
      have hq1 := xm_lt_psi_idxG hXc h1 (hKB.wnf_xi hm hAF hA0)
      rw [hc, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨ltB_iff.mpr hq1, ltB_iff.mpr hqK⟩)]
  intro n
  induction n with
  | zero =>
    have h0F : WNF (gKGm m π Y pre P 0) := hPF
    refine ⟨h0F, hPπ, ?_⟩
    have h0 := hW 0
    rw [sKGm_nat hlt 0 h0F] at h0 ⊢
    exact hstep 0 h0F hPπ h0
  | succ n ih =>
    obtain ⟨hnF, -, he⟩ := ih
    have hγF : WNF (gKGm m π Y pre P (n + 1)) := he ▸ hW n
    have hγπ : Lt (gKGm m π Y pre P (n + 1)) π := by
      rw [he, sKGm_nat hlt n hnF]
      exact lt_psi_targetY ((sKGm_nat hlt n hnF) ▸ hW n)
    refine ⟨hγF, hγπ, ?_⟩
    have h1 := hW (n + 1)
    rw [sKGm_nat hlt (n + 1) hγF] at h1 ⊢
    exact hstep (n + 1) hγF hγπ h1

/-- 接頭辞つきの `K_m` の塔の梯子：最初の段の添字の区間の下界 `LBI K_m[P] t[0]` から、全ての段 -/
theorem lbi_sKGmG {m : Nat} {π q X P : Tm} {pre : List Tm} (hXc : XiCl m π) (hmq : mi π = q) (ht : WNF (.Psi .zero π X)) (hKq : Le (.K m) q)
    (hN : NFL (pre ++ [.K m])) (hpreK : ∀ s, s ∈ pre → s = .K m) (hPF : WNF P) (hPπ : Lt P π)
    (he : (info (.Psi .zero π X)).seq = sKGm m π (pred X) pre P)
    (hd : dom (.Psi .zero π X) = .omega)
    (hL0 : LBI (oadd (base (.K m)) P) ((sKGm m π (pred X) pre P).nat 0)) :
    ∀ n, LBI ((sKGm m π (pred X) pre P).nat n) ((sKGm m π (pred X) pre P).nat (n + 1)) := by
  have hπF := ht.psi.piF
  obtain ⟨hπK, hlt⟩ := xmq_factsG hXc
  have hm := hXc.hm
  have hK : WNF (.K m) := WNF.K' hm
  have hbF : WNF (base (.K m)) := wnf_base_K m
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sKGm m π (pred X) pre P).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hF := sKGm_formG hXc hmq hKq hN hpreK hPF hPπ hW
  have hnat : ∀ n, (sKGm m π (pred X) pre P).nat n =
      .Psi (oadd (ofSummands pre) (oadd (base (.K m)) (gKGm m π (pred X) pre P n))) π (pred X) :=
    fun n => sKGm_nat hlt n (hF n).1
  have hRn : ∀ n, RegLB ((sKGm m π (pred X) pre P).nat n)
      ((sKGm m π (pred X) pre P).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  -- 1 段目以降の添字は `pre ⊕ γ_{n+1}`（`K_m` の底は吸収される）
  have hab : ∀ n, oadd (base (.K m)) (gKGm m π (pred X) pre P (n + 1)) =
      gKGm m π (pred X) pre P (n + 1) := by
    intro n
    have hyF : WNF (gKGm m π (pred X) pre P (n + 1)) := (hF (n + 1)).1
    have hyp : isPrincipal (gKGm m π (pred X) pre P (n + 1)) = true := by
      rw [(hF n).2.2, hnat n]
      rfl
    by_cases hm1 : m ≤ 1
    · have e : base (.K m) = .zero := by simp [base, hm1]
      rw [e]
      exact zero_oadd hyF
    · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
      have hKF' : WNF (.K (m - 1)) := WNF.K' (by omega)
      have hlt : Lt (.K (m - 1)) (gKGm m π (pred X) pre P (n + 1)) := by
        have h1 := (hF n).2.2
        rw [hnat n] at h1
        rw [h1] at hyF ⊢
        exact bot_ltY rfl (by simp [lev, hXc.hlev]; omega) rfl rfl hyF
      rw [e]
      exact oadd_absorb rfl hKF' hyF hyp hlt
  have step : ∀ n, LBI (oadd (base (.K m)) (gKGm m π (pred X) pre P n))
      ((sKGm m π (pred X) pre P).nat n) →
      LBI ((sKGm m π (pred X) pre P).nat n) ((sKGm m π (pred X) pre P).nat (n + 1)) := by
    intro n hL
    obtain ⟨hγF, hγπ, hγe⟩ := hF n
    obtain ⟨hγ'F, hγ'π, -⟩ := hF (n + 1)
    have hγK : Lt (gKGm m π (pred X) pre P n) (.K m) := lt_transY hγF hπF hK hγπ hπK
    have hxF := wnf_oadd hbF hγF
    have hxK : Lt (oadd (base (.K m)) (gKGm m π (pred X) pre P n)) (.K m) :=
      oadd_lt_prin hbF hγF rfl (base_K_lt m) hγK
    have hyF := hW n
    have hy'F := hW (n + 1)
    have hR := hRn n
    rw [hnat n] at hyF hR ⊢
    rw [hnat (n + 1), hab n] at hy'F hR ⊢
    rw [← hγe] at hL
    obtain ⟨hKB, -⟩ := kbm_oadd_pre hm hpreK hpreN hxF hxK
    have hγ'K : Lt (gKGm m π (pred X) pre P (n + 1)) (.K m) := lt_transY hγ'F hπF hK hγ'π hπK
    obtain ⟨-, hs'⟩ := kbm_oadd_pre hm hpreK hpreN hγ'F hγ'K
    have hz'0 : oadd (ofSummands pre) (gKGm m π (pred X) pre P (n + 1)) ≠ .zero := by
      have hγ'0 : gKGm m π (pred X) pre P (n + 1) ≠ .zero := by
        rw [hγe, hnat n]
        intro e'
        cases e'
      intro e
      have h0 : summands (oadd (ofSummands pre) (gKGm m π (pred X) pre P (n + 1))) = [] := by
        rw [e]
        rfl
      rw [hs'] at h0
      exact hγ'0 (eq_zero_of_summands_nil (List.append_eq_nil_iff.mp h0).2)
    have hL' : LBI (oadd (base (.K m)) (gKGm m π (pred X) pre P n))
        (gKGm m π (pred X) pre P (n + 1)) := hL
    refine lbi_idx_core hyF hy'F hXc.hπO hz'0 hR ?_
      (idxC4_of_KBm hm hyF hXc.hlev hKB)
      (idx_top_preM hm hN hpreK hyF hxF hxK hγ'F hγ'π hπK hL')
    intro d hdF hyd
    have hdP : ∀ u, u ∈ summands (gKGm m π (pred X) pre P (n + 1)) → inC u (pred X) d = true := by
      intro u hu
      rw [hγe, hnat n, summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact WFY.inC_of_ltY _ hyF hdF hyd
    refine (inC_iff_summands (wnf_oadd hpreF hγ'F)).mpr fun u hu => ?_
    rw [hs'] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · exact hdP u hu
  intro n
  induction n with
  | zero => exact step 0 hL0
  | succ k ih =>
    refine step (k + 1) ?_
    rw [hab k, (hF k).2.2]
    exact ih


/-! ### 接頭辞つきの種の段と、葉の帰着 -/

/-- 種の段（接頭辞つき）：`q = pre ⊕ K_m ⊕ 1`（`pre` は `K_m` の並び）、`P = Ψ^{q-1}_π(X - 1)` のとき
    `LBI(P, Ψ^{pre ⊕ P}_π(X - 1))`（鎖の端の添字は `(pre ⊕ K_m, pre ⊕ P]` に入れないので空） -/
theorem lbi_seed_idxGmG {m : Nat} {π q X : Tm} {pre : List Tm} (hXc : XiCl m π) (hmq : mi π = q) (ht : WNF (.Psi .zero π X))
    (hs : isSucc X = true) (hp0 : WNF (.Psi .zero π (pred X)))
    (hsq : summands q = pre ++ [.K m, .one]) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hPF : WNF (.Psi (pred q) π (pred X)))
    (hy'F : WNF (.Psi (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) π (pred X)))
    (hy't : Lt (.Psi (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) π (pred X))
      (.Psi .zero π X)) :
    LBI (.Psi (pred q) π (pred X))
      (.Psi (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) π (pred X)) := by
  have hπF := ht.psi.piF
  have hm := hXc.hm
  have hqF : WNF q := hmq ▸ WFY.WNF.mi hXc.hπF
  obtain ⟨hπK, -⟩ := xmq_factsG hXc
  have hK : WNF (.K m) := WNF.K' hm
  have hPπ := lt_psi_targetY hPF
  have hPK : Lt (.Psi (pred q) π (pred X)) (.K m) := lt_transY hPF hπF hK hPπ hπK
  have hNq : NFL (pre ++ [.K m, .one]) := hsq ▸ nfl_summands hqF
  have hN : NFL (pre ++ [.K m]) := by
    have : NFL ((pre ++ [.K m]) ++ [.one]) := by simpa using hNq
    exact nfl_append_left this
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hpqF := wnf_pred hqF
  have hsp : summands (pred q) = pre ++ [.K m] := by
    unfold pred
    rw [summands_ofSummands _ fun x hx => nfl_principal (nfl_summands hqF) x (List.dropLast_subset _ hx), hsq]
    simp
  have hpqe : pred q = oadd (ofSummands pre) (.K m) := eq_oadd_of_summands hpqF hsp
  have hKB : KBm m (pred q) := fun u hu => by
    rw [hsp] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact Or.inl (hpreK u hu)
    · exact Or.inl (List.mem_singleton.mp hu)
  have hz'sum := (kbm_oadd_pre hm hpreK hpreN hPF hPK).2
  refine lbi_idx_core hPF hy'F hXc.hπO ?_ ?_ ?_ (idxC4_of_KBm hm hPF hXc.hlev hKB) ?_
  · intro e
    have h0 : summands (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) = [] := by
      rw [e]
      rfl
    rw [hz'sum, summands_principal rfl] at h0
    simp at h0
  · refine regLB_seed ht hs hp0 hPF (fun u hu hX => ?_) hy'F hy't
    exfalso
    have hu' : u ∈ subs (ofSummands (summands (pred q))) := by
      rw [ofSummands_summands _ hpqF]
      exact hu
    rw [hsp] at hu'
    obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands _ hu' hX
    have hxK : x = .K m := by
      rcases List.mem_append.mp hx with hx | hx
      · exact hpreK x hx
      · exact List.mem_singleton.mp hx
    rw [hxK] at hux
    simp only [subs, List.mem_singleton] at hux
    subst hux
    rcases hX with ⟨m', q', e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  · intro d hdF hyd
    refine (inC_iff_summands (wnf_oadd hpreF hPF)).mpr fun u hu => ?_
    rw [hz'sum] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · rw [summands_principal rfl, List.mem_singleton] at hu
      rw [hu]
      exact WFY.inC_of_ltY _ hPF hdF hyd
  · intro ζ₀ hk _ h1 h2
    exfalso
    have hζF := hk.psi.xiF
    have hlt : Lt (oadd (ofSummands pre) (.Psi (pred q) π (pred X))) (pred q) := by
      have h3 := oadd_lt_oadd hpreF hPF hK hPK
      rwa [← hpqe] at h3
    exact not_lt_of_leY hζF (wnf_oadd hpreF hPF) h2 (lt_transY (wnf_oadd hpreF hPF) hpqF hζF hlt h1)


/-- `SuccIdxRest8` のうち、Mahlo 型の目標 `Ψ^ζ_{Ξ_m(q′)}(γ)`（`K_m ≤ q′`、`ζ` の加数は `K_m` の並びに `1` を付けてもよい）の場合も除いたもの -/
def SuccIdxRest9 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ¬ (∃ (m : Nat) (q : Tm) (pre rest : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands q = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc q = true) →
    ¬ (∃ q γ, π = .Psi (.K 1) (.Xi 1 q) γ ∧ Le (.K 1) q) →
    ¬ (∃ (m : Nat) (q q' γ : Tm) (pre : List Tm), π = .Psi q (.Xi m q') γ ∧ Le (.K m) q' ∧
      (∀ s, s ∈ pre → s = .K m) ∧ (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest8_of (h : SuccIdxRest9) : SuccIdxRest8 := by
  intro π X s ht hs hval hmi hn1 hπS hn2 hn3 hcase he hsub
  by_cases hc : ∃ (m : Nat) (q q' γ : Tm) (pre : List Tm), π = .Psi q (.Xi m q') γ ∧ Le (.K m) q' ∧
      (∀ s, s ∈ pre → s = .K m) ∧ (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])
  · obtain ⟨m, q, q', γ, pre, rfl, hKq', hpreK, hsq⟩ := hc
    have hπF := ht.psi.piF
    have hm := hπF.psi.piF.xi.1
    have hqF : WNF q := hπF.psi.xiF
    have hq0 : q ≠ .zero := fun e => by
      rw [e] at hsq
      rcases hsq with hsq | hsq <;> simp [summands] at hsq
    have hXc := xiCl_psi hπF hq0 hKq'
    obtain ⟨hπK, hlt⟩ := xmq_factsG hXc
    have hK : WNF (.K m) := WNF.K' hm
    have hleB : leB (Tm.Psi q (.Xi m q') γ) (.K m) = true := leB_iff.mpr (ne_gt_of_le (Or.inr hπK))
    have hKm : Tm.K m ∈ summands q := by
      rcases hsq with hsq | hsq <;> rw [hsq] <;> simp
    have hKq : Le (.K m) q := summand_le hqF hKm
    rcases hsq with hsq | hsq
    · -- `q = pre ⊕ K_m`（極限）：種なし
      have hN : NFL (pre ++ [.K m]) := hsq ▸ nfl_summands hqF
      have hns : ¬ isSucc q = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
      · exact absurd hsμ hns
      · have hpre : preT (info q).sums = pre := by
          rw [preT_info, hsq]
          simp
        have hR : lastT (info q).sums = .K m := by
          rw [lastT_info, hsq]
          simp
        have hr : lastS (info q).sums = (info (.K m)).seq := by
          rw [lastS_coh (coh_sums q), hR]
        have hse' : s = (mkApp (.Psi q (.Xi m q') γ) (.idx (.Psi q (.Xi m q') γ) (pred X)) (preT (info q).sums)
            (lastT (info q).sums) (lastS (info q).sums) .zero .zero).getD .none := hse
        rw [hpre, hR, hr, mkApp_idx_zero] at hse'
        have hs1 : s = sKGm m (.Psi q (.Xi m q') γ) (pred X) pre .zero := hse'
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        have hd2 : dom (.Psi .zero (.Psi q (.Xi m q') γ) X) = .omega := by
          show (info (Tm.Psi .zero (.Psi q (.Xi m q') γ) X)).seq.dom = _
          rw [he]
          exact hd
        have hI := seqI_dom_nat ht hd2
        have h0 := hI.1.good 0
        rw [he] at h0
        have hL0 : LBI (oadd (base (.K m)) .zero) ((sKGm m (.Psi q (.Xi m q') γ) (pred X) pre .zero).nat 0) := by
          rw [oadd_zero]
          have h0π : Lt ((sKGm m (.Psi q (.Xi m q') γ) (pred X) pre .zero).nat 0) (.Psi q (.Xi m q') γ) :=
            lt_transY h0.1 ht hπF h0.2.1 (lt_psi_targetY ht)
          have h0K : Lt ((sKGm m (.Psi q (.Xi m q') γ) (pred X) pre .zero).nat 0) (.K m) :=
            lt_transY h0.1 hπF hK h0π hπK
          exact lbi_baseK hm h0.1 h0K
        exact lbi_sKGmG hXc rfl ht hKq hN hpreK WNF.zero (zero_lt (by intro e; cases e)) he hd2 hL0 n
    · -- `q = pre ⊕ K_m ⊕ 1`（後者）：種 `P = Ψ^{q-1}_π(X - 1)`
      have hNq : NFL (pre ++ [.K m, .one]) := hsq ▸ nfl_summands hqF
      have hN : NFL (pre ++ [.K m]) := by
        have : NFL ((pre ++ [.K m]) ++ [.one]) := by simpa using hNq
        exact nfl_append_left this
      have hsμ : isSucc q = true := by
        unfold isSucc
        rw [hsq]
        simp
      rcases hcase with ⟨-, pre', R, r, hsp, hmk⟩ | ⟨hns, -⟩
      · have hdl : (info q).sums.dropLast = (pre ++ [Tm.K m]).map fun s => (s, (info s).seq) := by
          rw [sums_eq q, ← List.map_dropLast, hsq]
          simp
        have hall : ∀ x, x ∈ pre ++ [.K m] → x = .K m := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hpreK x hx
          · exact List.mem_singleton.mp hx
        have hsp' : splitPosD (.Psi q (.Xi m q') γ) ((pre ++ [Tm.K m]).map fun s => (s, (info s).seq)) =
            some (pre', R, r) := by
          rw [← hdl]
          exact hsp
        unfold splitPosD at hsp'
        rw [takeWhile_Km hleB _ hall] at hsp'
        simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append, List.getLast?_singleton,
          Option.some_or, List.dropLast_concat, Option.some.injEq, Prod.mk.injEq] at hsp'
        obtain ⟨hp', rfl, rfl⟩ := hsp'
        have hpre' : pre' = pre := by
          rw [← hp', List.map_map]
          exact List.map_id'' (fun _ => rfl) pre
        subst hpre'
        have C := mctx_succ ht hs hval
        have hPF : WNF (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)) := by
          have hμF := C.hμF
          have hsμ' : isSucc (mi (Tm.Psi q (.Xi m q') γ)) = true := hsμ
          have h1 : mi (Tm.Psi q (.Xi m q') γ) ≠ .one := hmi
          exact C.nfI (wnf_pred hμF) (pred_lt hμF hsμ') h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
        have hPπ := lt_psi_targetY hPF
        have hPK : Lt (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)) (.K m) := lt_transY hPF hπF hK hPπ hπK
        have hmk' : mkApp (.Psi q (.Xi m q') γ) (.idx (.Psi q (.Xi m q') γ) (pred X)) pre' (.K m) (info (.K m)).seq
            (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)) .zero = some s := hmk
        rw [mkApp_idx (Or.inr (ltB_iff.mpr hPK))] at hmk'
        have hs1 : s = sKGm m (.Psi q (.Xi m q') γ) (pred X) pre' (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)) :=
          (Option.some.inj hmk').symm
        subst hs1
        refine ladL_of_nat fun hd n => ?_
        have hd2 : dom (.Psi .zero (.Psi q (.Xi m q') γ) X) = .omega := by
          show (info (Tm.Psi .zero (.Psi q (.Xi m q') γ) X)).seq.dom = _
          rw [he]
          exact hd
        have hI := seqI_dom_nat ht hd2
        have h0 := hI.1.good 0
        have hab0 : oadd (base (.K m)) (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)) = .Psi (pred q) (.Psi q (.Xi m q') γ) (pred X) := by
          by_cases hm1 : m ≤ 1
          · have e : base (.K m) = .zero := by simp [base, hm1]
            rw [e]
            exact zero_oadd hPF
          · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
            rw [e]
            exact oadd_absorb rfl (WNF.K' (by omega)) hPF rfl (bot_ltY rfl (by simp [lev]; omega) rfl rfl hPF)
        rw [he, sKGm_nat hlt 0 hPF] at h0
        rw [show gKGm m (.Psi q (.Xi m q') γ) (pred X) pre' (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)) 0 =
          .Psi (pred q) (.Psi q (.Xi m q') γ) (pred X) from rfl, hab0] at h0
        have hL0 : LBI (oadd (base (.K m)) (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)))
            ((sKGm m (.Psi q (.Xi m q') γ) (pred X) pre' (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X))).nat 0) := by
          rw [sKGm_nat hlt 0 hPF, show gKGm m (.Psi q (.Xi m q') γ) (pred X) pre' (.Psi (pred q) (.Psi q (.Xi m q') γ) (pred X)) 0 =
            .Psi (pred q) (.Psi q (.Xi m q') γ) (pred X) from rfl, hab0]
          exact lbi_seed_idxGmG hXc rfl ht hs C.hw0 hsq hpreK hPF h0.1 h0.2.1
        exact lbi_sKGmG hXc rfl ht hKq hN hpreK hPF hPπ he hd2 hL0 n
      · exact absurd hsμ hns
  · exact h π X s ht hs hval hmi hn1 hπS hn2 hn3 hc hcase he hsub

/-- 全体の帰着（Mahlo 型の目標の接頭辞つきの添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves55 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7) (hDF : DeadFloor)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest9) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest) : LadderLB :=
  ladderLB_of_leaves54 hI hD hS hDF hSA hSD (succIdxRest8_of hSI) hSM hFS hFL hFM

/-- 塞がった列の端 `T = Ψ^P_π(c)`（`P = Ψ^0_π(Y)`、`c` の前線は `P` 未満）の前線の最大は `P` -/
theorem deadT_frmax {π Y c : Tm} (hP : WNF (.Psi .zero π Y)) (hk : WNF (.Psi (.Psi .zero π Y) π c))
    (hfrc : ∀ f, f ∈ fr π c → Lt f (.Psi .zero π Y)) :
    maxL (frB (.Psi (.Psi .zero π Y) π c) (.Psi (.Psi .zero π Y) π c)) = some (.Psi .zero π Y) := by
  have hπF := hk.psi.piF
  have hcF := hk.psi.aF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hPT : Lt (.Psi .zero π Y) (.Psi (.Psi .zero π Y) π c) := idx_lt_psi hk hPπ
  have hTπ : Lt (.Psi (.Psi .zero π Y) π c) π := lt_psi_targetY hk
  have e1 : frB (.Psi (.Psi .zero π Y) π c) (.Psi (.Psi .zero π Y) π c) =
      frB (.Psi (.Psi .zero π Y) π c) (.Psi .zero π Y) ++ frB (.Psi (.Psi .zero π Y) π c) π ++
        frB (.Psi (.Psi .zero π Y) π c) c := by
    show (if ltB (.Psi (.Psi .zero π Y) π c) (.Psi (.Psi .zero π Y) π c) then _ else _) = _
    rw [ltB_self]
    rfl
  have e2 : frB (.Psi (.Psi .zero π Y) π c) (.Psi .zero π Y) = [.Psi .zero π Y] := by
    show (if ltB (.Psi .zero π Y) (.Psi (.Psi .zero π Y) π c) then _ else _) = _
    rw [ltB_iff.mpr hPT]
    rfl
  have hfrπ : ∀ f, f ∈ frB π π → Lt f (.Psi .zero π Y) := fun f hf => by
    rw [frB_eq_fr] at hf
    exact FWOrder.k2t hP f hf
  have hfrc' : ∀ f, f ∈ frB π c → Lt f (.Psi .zero π Y) := fun f hf => by
    rw [frB_eq_fr] at hf
    exact hfrc f hf
  have e3 := frB_lower hk hπF hTπ π hπF fun f hf =>
    lt_transY ((hπF.of_mem_subs (fr_spec (by rw [frB_eq_fr] at hf; exact hf)).1)) hP hk (hfrπ f hf) hPT
  have e4 := frB_lower hk hπF hTπ c hcF fun f hf =>
    lt_transY ((hcF.of_mem_subs (fr_spec (by rw [frB_eq_fr] at hf; exact hf)).1)) hP hk (hfrc' f hf) hPT
  rw [e1, e2, e3, e4, List.singleton_append, List.cons_append]
  refine maxL_head hP fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · rw [frB_eq_fr] at hx
    exact ⟨hπF.of_mem_subs (fr_spec hx).1, FWOrder.k2t hP x hx⟩
  · rw [frB_eq_fr] at hx
    exact ⟨hcF.of_mem_subs (fr_spec hx).1, hfrc x hx⟩

/-- 塞がった列の端 `T = Ψ^P_π(c)`（`P = Ψ^0_π(Y)` は ω 型、`c < Y`、`c` の前線は `P` 未満、`c` の加数は `P[0]` より大きい
    ものがある）の底の列は `insertAtM`：`mahloSeq` の極限の添字 `P` の塔の 0 番目 `Ψ^{P[0]}_π(c)` は `P` 未満 -/
theorem deadT_base_ins {π Y c : Tm} (hP : WNF (.Psi .zero π Y)) (hk : WNF (.Psi (.Psi .zero π Y) π c))
    (hfrc : ∀ f, f ∈ fr π c → Lt f (.Psi .zero π Y)) (hdP : dom (.Psi .zero π Y) = .omega)
    (hcY : Lt c Y) (hP0c : Lt ((info (.Psi .zero π Y)).seq.nat 0) c) :
    (info (.Psi .zero (.Psi (.Psi .zero π Y) π c) (sc c))).seq =
      insertAtM π (info π).fam (.Psi (.Psi .zero π Y) π c) (.Psi .zero π Y) c (info c).sums := by
  have hπF := hk.psi.piF
  have hcF := hk.psi.aF
  have hYF := hP.psi.aF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hdP' : (info (.Psi .zero π Y)).seq.dom = .omega := hdP
  have hPI := seqI_dom_nat hP hdP
  obtain ⟨ha0F, ha0P⟩ := (hPI.1.good 0).1, (hPI.1.good 0).2.1
  have ha0π : Lt ((info (.Psi .zero π Y)).seq.nat 0) π := lt_transY ha0F hP hπF ha0P hPπ
  -- 添字の塔の 0 番目
  have hdr : ∀ σ, (info (.Psi .zero π Y)).seq.dom ≠ .big σ := fun σ e => by
    rw [hdP'] at e
    cases e
  have hs0 : s0Of (.Psi (.Psi .zero π Y) π c) π c (.Psi .zero π Y) =
      .app (.Psi (.Psi .zero π Y) π c) (.idx π c) [] (.Psi .zero π Y) (info (.Psi .zero π Y)).seq .zero .zero := by
    show (mkApp (.Psi (.Psi .zero π Y) π c) (.idx π c) [] (.Psi .zero π Y) (info (.Psi .zero π Y)).seq
      .zero .zero).getD .none = _
    rw [mkApp_idx_zero]
    rfl
  have hfirst : (s0Of (.Psi (.Psi .zero π Y) π c) π c (.Psi .zero π Y)).first =
      .Psi ((info (.Psi .zero π Y)).seq.nat 0) π c := by
    rw [hs0, first_of_nat (app_dom_nat hdr), app_nat_of_not_big hdr]
    show Tm.Psi (oadd (ofSummands []) (nsum .zero (nsum .zero _))) π c = _
    rw [zero_nsum _ ha0F, zero_nsum _ ha0F]
    exact congrArg (fun z => Tm.Psi z π c) (zero_oadd ha0F)
  -- `Ψ^{P[0]}_π(c)` は標準形で `P` 未満
  have hM : WNF (.Psi ((info (.Psi .zero π Y)).seq.nat 0) π c) := WNF.mk_psi {
    tgt := hk.psi.tgt
    xiF := ha0F
    piF := hπF
    aF := hcF
    le := ne_gt_of_le (Or.inr hP0c)
    Ca := hk.psi.Ca
    Cxi := WFY.inC_of_ltY _ ha0F hπF ha0π
    Cpi := hk.psi.Cpi
    mlt := lt_transY ha0F hP (WFY.WNF.mi hπF) ha0P hk.psi.mlt
    mC := WFY.inC_of_ltY _ ha0F hπF ha0π }
  have hcC : inC c Y (.Psi .zero π Y) = true :=
    inC_of_fr_lt hcF hπF hP hcF hYF hk.psi.Ca (Or.inr hPπ) (Or.inr hcY) hfrc
  have hπCP : inC π Y (.Psi .zero π Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
  have hne : Tm.Psi ((info (.Psi .zero π Y)).seq.nat 0) π c ≠ .Psi .zero π Y := fun e => by
    have e3 := (Tm.Psi.inj e).2.2
    rw [e3] at hcY
    exact Lt.irrefl _ hcY
  have hMP : Lt (.Psi ((info (.Psi .zero π Y)).seq.nat 0) π c) (.Psi .zero π Y) := by
    rw [lt_psi_psiY rfl hne]
    exact Or.inr ⟨hPπ, lt_psi_targetY hM, Or.inl ⟨hcY, hcC, WFY.inC_of_ltY _ ha0F hP ha0P, hπCP⟩⟩
  rw [info_base_psiM hk (by intro e; cases e), deadT_frmax hP hk hfrc]
  refine mahloSeq_ins (by intro e; cases e) (by simp [isSucc, summands]) ?_ ?_ ?_
  · rw [hfirst]
    exact fun h => Lt.asymmY hM hP hMP (ltB_iff.mp h)
  · rw [hfirst]
    exact fun e => by
      rw [e] at hMP
      exact Lt.irrefl _ hMP
  · show (match (List.takeWhile (fun s => ltB (Tm.Psi .zero π Y) s.1)
      [(Tm.Psi .zero π Y, (info (.Psi .zero π Y)).seq)]).getLast? with
      | none => none
      | some (R, r) => some ((List.takeWhile (fun s => ltB (Tm.Psi .zero π Y) s.1)
          [(Tm.Psi .zero π Y, (info (.Psi .zero π Y)).seq)]).dropLast.map Prod.fst, R, r)) = none
    simp [ltB_self]

/-- Mahlo 型の生成関数の近似の列の 0 番目（`R` の共終数が天井未満なら対角化なし）：`Ψ^ξ_π(pre ⊕ (k ⊕ r[0]) # P)` -/
theorem first_app_mahloS (τ ξ π : Tm) (pre : List Tm) (R : Tm) (r : SeqD) (P k : Tm)
    (hd0 : r.dom ≠ .zero) (hd1 : r.dom ≠ .one) (hlt : ∀ σ, r.dom = .big σ → ltB σ τ = true) :
    (SeqD.app τ (.mahlo ξ π) pre R r P k).first = .Psi ξ π (combine (.mahlo ξ π) pre k P r.first) := by
  cases hd : r.dom with
  | zero => exact absurd hd hd0
  | one => exact absurd hd hd1
  | big σ =>
    have hl := hlt σ hd
    have e : (SeqD.app τ (.mahlo ξ π) pre R r P k).dom = .big σ := by simp [SeqD.dom, hd, hl]
    rw [first_of_big e, first_of_big hd]
    rfl
  | omega =>
    have e : (SeqD.app τ (.mahlo ξ π) pre R r P k).dom = .omega := by simp [SeqD.dom, hd]
    rw [first_of_nat e, first_of_nat hd]
    show SeqD.nat (.app τ (.mahlo ξ π) pre R r P k) 0 = _
    simp only [SeqD.nat, hd]
    rfl

/-- 塞がった近似（Mahlo 型の生成関数、種なし、`R < ceil`）の `mkApp` の 0 番目：`Ψ^ξ_π(pre ⊕ (k ⊕ x))`、
    `R[0] = x`（`c = pre ⊕ R` は `π` への標準形の崩壊の引数） -/
theorem app_first_mahloD {π X ξ ceil : Tm} {pre : List Tm} {R : Tm} {s : SeqD}
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ [R]) (hR1 : R ≠ .one) (hRc : Lt R ceil)
    (hceil : WNF ceil)
    (h : mkApp ceil (.mahlo ξ π) pre R (info R).seq .zero .zero = some s) :
    ∃ k, s.first = .Psi ξ π (oadd (ofSummands pre) (oadd k (fund R .zero))) ∧ WNF k ∧
      Lt (oadd k (fund R .zero)) R := by
  have hXF := ht.psi.aF
  have hπ := ht.psi.piF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hRI := seqI_all R hRN.1
  obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
  have hS : SeedHyp π X .zero R := seed_zero ht.psi.tgt.ne_zero hR0
  have hsum' : summands X = pre ++ R :: [] := hsum
  have hk := kAdj_spec (ceil := ceil) (g := .mahlo ξ π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  -- 共終数は天井未満
  have hlt : ∀ σ, (info R).seq.dom = .big σ → ltB σ ceil = true := fun σ hd => by
    have hσR := (seqI_dom_big hRN.1 hd).1.hσle
    exact ltB_iff.mpr (lt_of_le_of_ltY (seqI_dom_big hRN.1 hd).1.hσF hRN.1 hceil hσR hRc)
  have hR0e : (info R).seq.first = fund R .zero := (fund_zero_first hd0 hd1).symm
  obtain ⟨c, adj, -, -, ⟨rfl, -⟩ | ⟨rfl, hcsv⟩⟩ :=
    mkApp_psi (Or.inr rfl : GenPsi (.mahlo ξ π) ξ π) ht hsum' hS hR1 hx0F hx0R hk h
  · refine ⟨c, ?_, adj.hF, ?_⟩
    · rw [first_app_mahloS ceil ξ π pre R (info R).seq .zero c hd0 hd1 hlt, hR0e]
      show Tm.Psi ξ π (oadd (ofSummands pre) (nsum (oadd c (fund R .zero)) .zero)) = _
      rw [nsum_zero _ (wnf_oadd adj.hF (fund_wnf hRN.1 WNF.zero))]
    · rw [← hR0e]
      exact oadd_lt_prin adj.hF hx0F hRN.2 adj.hR hx0R
  · exfalso
    obtain ⟨m, hd, hlt', -, -⟩ := canonSecond_spec hcsv
    rw [hlt _ hd] at hlt'
    cases hlt'

/-- 挿入が引数の下限で塞がる分岐：`insertAtM` は `deadSeqM` -/
theorem insertAtM_dead {τ ceil p Y' : Tm} {τf : Fam} {ys : DL} (hsp : splitGtD p ys ≠ none)
    (hl : ltB p (lastT ys) = false) (hidx : idxOK τ p = true) :
    insertAtM τ τf ceil p Y' ys = deadSeqM τ τf ceil p Y' ys := by
  unfold insertAtM
  cases h : splitGtD p ys with
  | none => exact absurd h hsp
  | some q =>
    obtain ⟨pre, R, r⟩ := q
    simp only [hl, hidx, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- 塞がった分岐の極限の引数：`deadSeqM` は `mkApp` の Mahlo 型の近似 -/
theorem deadSeqM_lim {τ ceil p Y' : Tm} {τf : Fam} {ys : DL} {s : SeqD} (hidx : idxOK τ p = true)
    (hd1 : (lastS ys).dom ≠ .one)
    (hm : mkApp ceil (.mahlo p τ) (preT ys) (lastT ys) (lastS ys) .zero .zero = some s) :
    deadSeqM τ τf ceil p Y' ys = s := by
  unfold deadSeqM
  rw [ite_eq_left hidx]
  cases hd : (lastS ys).dom with
  | one => exact absurd hd hd1
  | zero => simp only [hm]
  | omega => simp only [hm]
  | big σ => simp only [hm]

/-- `DeadFloor` の `ζ = P`、`c` が極限の場合：底の列は `insertAtM` → `deadSeqM` → Mahlo 型の近似で、
    0 番目は `Ψ^P_π(c' ⊕ (k ⊕ l[0]))`（`c = c' ⊕ l`）、`A ≤ c[0]` から `y` 以上 -/
theorem deadFloor_eqL {π Y a a' c : Tm} {pre : List Tm}
    (hP : WNF (.Psi .zero π Y)) (hNR : NFL (pre ++ [.Psi .zero π Y])) (hpreπ : ∀ s, s ∈ pre → Le π s)
    (hidx : idxOK π (.Psi .zero π Y) = true) (hdP : dom (.Psi .zero π Y) = .omega)
    (haF : WNF a) (ha'F : WNF a') (haP : Lt a (.Psi .zero π Y)) (ha'P : Lt a' (.Psi .zero π Y))
    (hL : LBI a a')
    (hfrH : ∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π Y))
    (hy : WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)))
    (hA'Y : Lt (oadd (ofSummands pre) a') Y)
    (hk : WNF (.Psi (.Psi .zero π Y) π c)) (hAc : Lt (oadd (ofSummands pre) a) c)
    (hcA' : Le c (oadd (ofSummands pre) a')) (hcs : ¬ isSucc c = true) :
    Le (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (fund (base (.Psi (.Psi .zero π Y) π c)) .zero) := by
  have hπF := hP.psi.piF
  have hYF := hP.psi.aF
  have hcF := hk.psi.aF
  have hAF := hy.psi.aF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hPT : Lt (.Psi .zero π Y) (.Psi (.Psi .zero π Y) π c) := idx_lt_psi hk hPπ
  have hTπ : Lt (.Psi (.Psi .zero π Y) π c) π := lt_psi_targetY hk
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hPHF := wnf_oadd hHF hP
  have hA'F : WNF (oadd (ofSummands pre) a') := wnf_oadd hHF ha'F
  -- `pre ⊕ x`（`x < P`）の前線は `P` 未満
  have hfrS : ∀ x, WNF x → Lt x (.Psi .zero π Y) → ∀ f, f ∈ fr π (oadd (ofSummands pre) x) →
      Lt f (.Psi .zero π Y) := by
    intro x hxF hxP f hf
    rcases mem_fr_oadd hHF hxF hf with h | h
    · exact hfrH f h
    · exact lt_of_le_of_ltY (hxF.of_mem_subs (fr_spec h).1) hxF hP (fr_leY hπF hxF h) hxP
  -- `pre` は空でない（`y` の添字は引数以下）
  have hpre0 : pre ≠ [] := by
    rintro rfl
    have hle := hy.psi.le
    have e : oadd (ofSummands []) a = a := zero_oadd haF
    rw [e] at hle
    exact not_lt_of_leY hP haF (le_of_ne_gtY hP haF hle) haP
  -- `c = pre ⊕ c₁`
  have hA'HP : Lt (oadd (ofSummands pre) a') (oadd (ofSummands pre) (.Psi .zero π Y)) :=
    oadd_lt_oadd hHF ha'F hP ha'P
  obtain ⟨c₁, hc₁F, hac₁, hc₁P, hce, hge⟩ :=
    between_pre hNR haF haP hcF (Or.inr hAc) (lt_of_le_of_ltY hcF hA'F hPHF hcA' hA'HP)
  have hc₁0 : c₁ ≠ .zero := by
    rintro rfl
    rw [hce, oadd_zero] at hAc
    exact not_lt_of_leY hHF hAF (le_oadd_left hHF haF) hAc
  have hfrc : ∀ f, f ∈ fr π c → Lt f (.Psi .zero π Y) := by
    rw [hce]
    exact hfrS c₁ hc₁F hc₁P
  have hcY : Lt c Y := lt_of_le_of_ltY hcF hA'F hYF hcA' hA'Y
  -- `π ≤ c`
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∈ pre := List.exists_mem_of_ne_nil pre hpre0
  have hs₀F : WNF s₀ := (hHN.1 s₀ hs₀).1
  have hs₀H : Le s₀ (ofSummands pre) :=
    summand_le hHF (by rw [summands_ofSummands _ (nfl_principal hHN)]; exact hs₀)
  have hπc : Le π c := le_transY hπF hs₀F hcF (hpreπ s₀ hs₀)
    (le_transY hs₀F hHF hcF hs₀H (hce ▸ le_oadd_left hHF hc₁F))
  have hPI := seqI_dom_nat hP hdP
  obtain ⟨ha0F, ha0P⟩ := (hPI.1.good 0).1, (hPI.1.good 0).2.1
  have hP0c : Lt ((info (.Psi .zero π Y)).seq.nat 0) c :=
    lt_of_lt_of_leY ha0F hπF hcF (lt_transY ha0F hP hπF ha0P hPπ) hπc
  -- 底の列
  have hbase := deadT_base_ins hP hk hfrc hdP hcY hP0c
  -- `c` の加数の分け方
  have hc0 : c ≠ .zero := fun e => by
    rw [e] at hπc
    exact not_lt_zero _ (lt_of_lt_of_leY WNF.zero hπF WNF.zero (zero_lt hk.psi.tgt.ne_zero) hπc)
  have hsumc := summands_pre_last hc0
  have hlast : lastS (info c).sums = (info (lastT (info c).sums)).seq := lastS_coh (coh_sums c)
  have hlm : lastT (info c).sums ∈ summands c := by
    rw [hsumc]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hlN := (nfl_summands hcF).1 _ hlm
  have hl0 : lastT (info c).sums ≠ .zero := fun e => by
    have h2 := hlN.2
    rw [e] at h2
    cases h2
  have hl1 : lastT (info c).sums ≠ .one := by
    intro e
    apply hcs
    show (summands c).getLast? == some Tm.one
    rw [hsumc, e]
    simp
  -- 最後の加数は `P` 未満（`c₁` の加数 `u` 以下）
  have hsc : summands c = pre ++ summands c₁ := by
    rw [hce]
    exact summands_oadd_pre hHN hc₁F fun s h r hs e => leB_iff.mpr (ne_gt_of_le (hge s hs h (by
      rw [e]; exact List.mem_cons_self)))
  have hlP : Lt (lastT (info c).sums) (.Psi .zero π Y) := by
    obtain ⟨u, hu⟩ : ∃ u, u ∈ summands c₁ := by
      cases e : summands c₁ with
      | nil => exact absurd (by rw [← ofSummands_summands c₁ hc₁F, e]; rfl) hc₁0
      | cons u _ => exact ⟨u, List.mem_cons_self⟩
    have huF := ((nfl_summands hc₁F).1 u hu).1
    have huc : u ∈ summands c := by rw [hsc]; exact List.mem_append_right _ hu
    have hlu : Le (lastT (info c).sums) u := by
      rw [hsumc] at huc
      rcases List.mem_append.mp huc with h | h
      · exact le_of_ne_gtY hlN.1 huF (le_of_nfl_append (rest := []) (by rw [← hsumc]; exact nfl_summands hcF) u h)
      · rw [List.mem_singleton.mp h]
        exact Or.inl rfl
    exact lt_of_le_of_ltY hlN.1 huF hP hlu (lt_of_le_of_ltY huF hc₁F hP (summand_le hc₁F hu) hc₁P)
  -- `insertAtM` は `deadSeqM`
  have hsp : splitGtD (.Psi .zero π Y) (info c).sums ≠ none := by
    intro h
    obtain ⟨q, tl, hq⟩ : ∃ q tl, (info c).sums = q :: tl := by
      cases e : (info c).sums with
      | nil =>
        have := info_sums_fst c
        rw [e] at this
        exact absurd this.symm (by
          intro h'
          have : summands c = [] := h'
          rw [hsumc] at this
          simp at this)
      | cons q tl => exact ⟨q, tl, rfl⟩
    rw [hq] at h
    have h1 := splitGtD_none_head h
    have hq1 : q.1 = s₀ ∨ q.1 ∈ pre := by
      have := info_sums_fst c
      rw [hq] at this
      have hsc : summands c = pre ++ summands c₁ := by
        rw [hce]
        exact summands_oadd_pre hHN hc₁F fun s h r hs e => leB_iff.mpr (ne_gt_of_le (hge s hs h (by
          rw [e]; exact List.mem_cons_self)))
      rw [hsc] at this
      obtain ⟨p0, ptl, hp⟩ : ∃ p0 ptl, pre = p0 :: ptl := by
        cases e : pre with
        | nil => exact absurd e hpre0
        | cons p0 ptl => exact ⟨p0, ptl, rfl⟩
      rw [hp] at this
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at this
      right
      rw [hp, ← this.1]
      exact List.mem_cons_self
    rcases hq1 with e | hmem
    · exact absurd (ltB_iff.mpr (lt_of_lt_of_leY hP hπF ((hHN.1 s₀ hs₀).1) hPπ (hpreπ s₀ hs₀))) (by
        rw [← e, h1]; decide)
    · have hsF := (hHN.1 _ hmem).1
      exact absurd (ltB_iff.mpr (lt_of_lt_of_leY hP hπF hsF hPπ (hpreπ _ hmem))) (by rw [h1]; decide)
  have hlB : ltB (.Psi .zero π Y) (lastT (info c).sums) = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hlN.1 hP hlP (ltB_iff.mp h)
  rw [insertAtM_dead hsp hlB hidx] at hbase
  -- 最後の加数の列は 1 でない
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hlN.1 hlN.2 hl1
  have hd1' : (lastS (info c).sums).dom ≠ .one := by rw [hlast]; exact hd1
  -- `mkApp` は `none` でない
  have hc0F : WNF (.Psi .zero π c) := WNF.mk_psi {
    tgt := hk.psi.tgt, xiF := WNF.zero, piF := hπF, aF := hcF, le := ne_gt_of_le (zero_le c),
    Ca := hk.psi.Ca, Cxi := inC_zero _ _, Cpi := hk.psi.Cpi,
    mlt := zero_lt (fun e => by
      have := hk.psi.mlt
      rw [e] at this
      exact not_lt_zero _ this),
    mC := inC_zero _ _ }
  have hlT : Lt (lastT (info c).sums) (.Psi (.Psi .zero π Y) π c) := lt_transY hlN.1 hP hk hlP hPT
  cases hm : mkApp (.Psi (.Psi .zero π Y) π c) (.mahlo (.Psi .zero π Y) π) (preT (info c).sums)
      (lastT (info c).sums) (lastS (info c).sums) .zero .zero with
  | none =>
    exfalso
    have h := (mkApp_none (rest := []) rfl hc0F hsumc (zero_lt hl0) hm).2
    exact h rfl
  | some s =>
    rw [deadSeqM_lim hidx hd1' hm] at hbase
    rw [hlast] at hm
    obtain ⟨k, hfirst, hkF, hkl⟩ := app_first_mahloD hc0F hsumc hl1 hlT hk hm
    -- `fund (base T) 0 = s.first`
    have hbF : WNF (base (.Psi (.Psi .zero π Y) π c)) := wnf_base_psi hk (by intro e; cases e)
    have hb1 : base (.Psi (.Psi .zero π Y) π c) ≠ .one := by intro e; cases e
    obtain ⟨hbd0, hbd1⟩ := dom_ne_of_principal hbF rfl hb1
    have hfe : fund (base (.Psi (.Psi .zero π Y) π c)) .zero = s.first := by
      rw [fund_zero_first hbd0 hbd1]
      show (info (.Psi .zero (.Psi (.Psi .zero π Y) π c) (sc c))).seq.first = _
      rw [hbase]
    rw [hfe, hfirst]
    -- `A ≤ c[0] ≤ pre' ⊕ (k ⊕ l[0])`
    have hpreTN : NFL (preT (info c).sums) := by
      have h := nfl_summands hcF
      rw [hsumc] at h
      exact nfl_append_left h
    have hpreTF := wnf_ofSummands hpreTN
    have hl0F := fund_wnf hlN.1 WNF.zero
    have hBF := wnf_oadd hpreTF (wnf_oadd hkF hl0F)
    have hc0e : fund c .zero = oadd (ofSummands (preT (info c).sums)) (fund (lastT (info c).sums) .zero) := by
      have hcE : c = oadd (ofSummands (preT (info c).sums)) (lastT (info c).sums) := eq_oadd_of_summands hcF hsumc
      conv => lhs; rw [hcE]
      refine fund_oadd_pre hpreTN hlN.1 hl0 fun s hs u hu => ?_
      rw [summands_principal hlN.2, List.mem_singleton] at hu
      rw [hu]
      exact le_of_ne_gtY hlN.1 (hpreTN.1 s hs).1 (le_of_nfl_append (rest := []) (by rw [← hsumc]; exact nfl_summands hcF) s hs)
    have hc₁0e : fund c .zero = oadd (ofSummands pre) (fund c₁ .zero) := by
      rw [hce]
      exact fund_oadd_pre hHN hc₁F hc₁0 hge
    have hac₁' : Lt a c₁ := by
      rcases hac₁ with e | h
      · exfalso
        rw [hce, ← e] at hAc
        exact Lt.irrefl _ hAc
      · exact h
    have hc₁a' : Le c₁ a' := by
      rw [hce] at hcA'
      exact le_of_oadd_le hHF hc₁F ha'F hcA'
    have hD : DescT a c₁ := descT_of_LBI ⟨c₁, hc₁F⟩ (Or.inr hac₁') (LBI.mono hc₁F ha'F hL hc₁a')
    have ha0 : Le a (fund c₁ .zero) := DescT.le haF (fund_wnf hc₁F WNF.zero) (hD.of_ne fun e => by
      rw [e] at hac₁'; exact Lt.irrefl _ hac₁')
    have hAc0 : Le (oadd (ofSummands pre) a) (fund c .zero) := by
      rw [hc₁0e]
      exact oadd_le_oadd hHF haF (fund_wnf hc₁F WNF.zero) ha0
    have hc0B : Le (fund c .zero) (oadd (ofSummands (preT (info c).sums)) (oadd k (fund (lastT (info c).sums) .zero))) := by
      rw [hc0e]
      exact oadd_le_oadd hpreTF hl0F (wnf_oadd hkF hl0F) (le_oadd_right hkF hl0F)
    have hAB := le_transY hAF (fund_wnf hcF WNF.zero) hBF hAc0 hc0B
    have hyB : WNF (.Psi (.Psi .zero π Y) π
        (oadd (ofSummands (preT (info c).sums)) (oadd k (fund (lastT (info c).sums) .zero)))) := by
      have := fund_wnf hbF WNF.zero
      rw [hfe, hfirst] at this
      exact this
    rcases hAB with e | hlt
    · rw [e]
      exact Or.inl rfl
    · exact Or.inr (psi_lt_psi_of_arg hy hyB hlt fun f hf =>
        lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hyB (hfrS a haF haP f hf) (idx_lt_psi hyB hPπ))

/-- 塞がった列の床の型の義務の残り（`ζ < P` は起きず、`ζ = P` で `c` が極限の場合は `deadFloor_eqL`） -/
def DeadFloorRest : Prop :=
  ∀ (π Y a a' : Tm) (pre : List Tm), WNF (.Psi .zero π Y) → (∀ c, π ≠ .Om c) →
    NFL (pre ++ [.Psi .zero π Y]) → (∀ s, s ∈ pre → Le π s) → Le π (mi π) →
    idxOK π (.Psi .zero π Y) = true →
    dom (.Psi .zero π Y) = .omega →
    WNF a → WNF a' → Lt a (.Psi .zero π Y) → Lt a' (.Psi .zero π Y) → Lt a a' → LBI a a' →
    (∀ f, f ∈ fr π (ofSummands pre) → Lt f (.Psi .zero π Y)) →
    WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) →
    WNF (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a')) →
    Lt (oadd (ofSummands pre) a') Y →
    ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero →
      Lt (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (.Psi ζ π c) →
      MinOver (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (.Psi ζ π c) →
      (Lt (oadd (ofSummands pre) a) c ∨ (c = oadd (ofSummands pre) a ∧ Lt (.Psi .zero π Y) ζ)) →
      Le c (oadd (ofSummands pre) a') →
      ¬ (ζ = .Psi .zero π Y ∧ ¬ isSucc c = true) → Le (.Psi .zero π Y) ζ →
      Le (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) (fund (base (.Psi ζ π c)) .zero)

theorem deadFloor_of (h : DeadFloorRest) : DeadFloor := by
  intro π Y a a' pre hP hπO hNR hpreπ hπm hidx hdP haF ha'F haP ha'P haa' hL hfrH hy hy' hA'Y
    ζ c hk hζ0 hyk hminT hc hcA'
  have hπF := hP.psi.piF
  have hYF := hP.psi.aF
  have hζF := hk.psi.xiF
  have hcF := hk.psi.aF
  have hAF := hy.psi.aF
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hPy : Lt (.Psi .zero π Y) (.Psi (.Psi .zero π Y) π (oadd (ofSummands pre) a)) := idx_lt_psi hy hPπ
  rcases triY hζF hP with hlt | heq | hgt
  · -- `ζ < P`：`T < P` となり矛盾
    exfalso
    have hHN := nfl_append_left hNR
    have hHF := wnf_ofSummands hHN
    have hA'F : WNF (oadd (ofSummands pre) a') := wnf_oadd hHF ha'F
    have hAc : Le (oadd (ofSummands pre) a) c := by
      rcases hc with h' | ⟨e, -⟩
      · exact Or.inr h'
      · exact Or.inl e.symm
    obtain ⟨c₁, hc₁F, -, hc₁P, hce, -⟩ := between_pre hNR haF haP hcF hAc
      (lt_of_le_of_ltY hcF hA'F (wnf_oadd hHF hP) hcA' (oadd_lt_oadd hHF ha'F hP ha'P))
    have hfrc : ∀ f, f ∈ fr π c → Lt f (.Psi .zero π Y) := by
      rw [hce]
      intro f hf
      rcases mem_fr_oadd hHF hc₁F hf with h' | h'
      · exact hfrH f h'
      · exact lt_of_le_of_ltY (hc₁F.of_mem_subs (fr_spec h').1) hc₁F hP (fr_leY hπF hc₁F h') hc₁P
    have hcY : Lt c Y := lt_of_le_of_ltY hcF hA'F hYF hcA' hA'Y
    have hcC : inC c Y (.Psi .zero π Y) = true :=
      inC_of_fr_lt hcF hπF hP hcF hYF hk.psi.Ca (Or.inr hPπ) (Or.inr hcY) hfrc
    have hπCP : inC π Y (.Psi .zero π Y) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
    have hne : Tm.Psi ζ π c ≠ .Psi .zero π Y := fun e => by
      have e3 := (Tm.Psi.inj e).2.2
      rw [e3] at hcY
      exact Lt.irrefl _ hcY
    have hTP : Lt (.Psi ζ π c) (.Psi .zero π Y) := by
      rw [lt_psi_psiY rfl hne]
      exact Or.inr ⟨hPπ, lt_psi_targetY hk, Or.inl ⟨hcY, hcC, WFY.inC_of_ltY _ hζF hP hlt, hπCP⟩⟩
    exact Lt.asymmY hk hP hTP (lt_transY hP hy hk hPy hyk)
  · -- `ζ = P`
    subst heq
    by_cases hcs : isSucc c = true
    · exact h π Y a a' pre hP hπO hNR hpreπ hπm hidx hdP haF ha'F haP ha'P haa' hL hfrH hy hy' hA'Y
        _ c hk hζ0 hyk hminT hc hcA' (fun ⟨_, h'⟩ => h' hcs) (Or.inl rfl)
    · have hAc : Lt (oadd (ofSummands pre) a) c := by
        rcases hc with h' | ⟨-, h'⟩
        · exact h'
        · exact absurd h' (Lt.irrefl _)
      exact deadFloor_eqL hP hNR hpreπ hidx hdP haF ha'F haP ha'P hL hfrH hy hA'Y hk hAc hcA' hcs
  · -- `ζ > P`
    exact h π Y a a' pre hP hπO hNR hpreπ hπm hidx hdP haF ha'F haP ha'P haa' hL hfrH hy hy' hA'Y
      ζ c hk hζ0 hyk hminT hc hcA' (fun ⟨e, _⟩ => by rw [e] at hgt; exact Lt.irrefl _ hgt) (Or.inr hgt)

/-- 全体の帰着（塞がった列の床の型の義務を、`ζ = P` の後者の引数と `ζ > P` の場合に狭めた後の葉） -/
theorem ladderLB_of_leaves56 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7) (hDF : DeadFloorRest)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest9) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest) : LadderLB :=
  ladderLB_of_leaves55 hI hD hS (deadFloor_of hDF) hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
