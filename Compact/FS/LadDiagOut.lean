import Compact.FS.LadDispGen

/-! 最後の加数が正則項 `σ`（目標）そのものの対角化（`X = pre ⊕ σ`、`σ ≥ π`、種・調整なし）の列の区間の下界。

`t = Ψ^0_π(X)` の列は `t[n] = Ψ^0_π(pre ⊕ x_n)`、`x_0 = base σ`、`x_{k+1} = γ_{k+1}`、
`γ_{k+1} = Ψ^0_σ(pre ⊕ x_k)`（仮想的な `Ψ^0_σ(X)` の、目標そのものへの対角化の塔）。
* 塔の区間の下界（`tower_self_lbi`）：`lbi_coll`（目標 `σ`）と帰納法。正則項の下界は塔の隙間（`gap_point`）と
  目標の不変量。`σ = π` なら列そのものが塔（目標そのものへの対角化）。
* `σ > π` の主列（`lbi_diag_out_reg`）：`lbi_coll`（目標 `π`）。前線の条件は、`γ_{n+1} < π` なら同じ引数の崩壊の
  比較（`psi_lt_psi_tgt`）で `γ_{n+1} < t[n]`、そうでなければ `γ_{n+1}` の前線は `X` の前線か `t[n]` の引数の前線。 -/

namespace RTKA.Fund

open Tm W

/-- 列の隣り合う項が同じ目標の崩壊なら、引数の区間の下界から（`lbi_coll` と正則項の下界） -/
theorem lbi_seq_coll {t π A A' : Tm} (ht : WNF t) (hd : dom t = .omega) (n : Nat)
    (hy : (info t).seq.nat n = .Psi .zero π A) (hy' : (info t).seq.nat (n + 1) = .Psi .zero π A')
    (hAA' : Lt A A') (hfr : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A)) (hL : LBI A A') :
    LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hI := seqI_dom_nat ht hd
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hR : RegLB ((info t).seq.nat n) ((info t).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy, hy'] at hR ⊢
  rw [hy] at hyF
  rw [hy'] at hy'F
  exact lbi_coll hyF hy'F hAA' hfr hR hL

/-- 同じ引数の、大きい目標 `σ` への崩壊が `π` 未満なら、`π` への崩壊未満 -/
theorem psi_lt_psi_tgt {σ π A : Tm} (hγ : WNF (.Psi .zero σ A)) (ht : WNF (.Psi .zero π A))
    (hπσ : Lt π σ) (hγπ : Lt (.Psi .zero σ A) π) : Lt (.Psi .zero σ A) (.Psi .zero π A) := by
  have hπF := ht.psi.piF
  have htπ : Lt (.Psi .zero π A) π := lt_psi_targetY ht
  rcases Nat.lt_trichotomy (lev σ) (lev π) with hl | hl | hl
  · exact lt_of_lev_lt' hl
  · have hne : Tm.Psi .zero σ A ≠ .Psi .zero π A := fun e => by
      cases e
      exact Lt.irrefl _ hπσ
    rw [lt_psi_psiY hl hne]
    refine Or.inr ⟨lt_transY ht hπF hγ.psi.piF htπ hπσ, hγπ, Or.inr (Or.inl ⟨by simp [cmp_self], ?_⟩)⟩
    rintro ⟨-, -, hC⟩
    exact Lt.asymmY hγ hπF hγπ (coll_psiY hγ π hπF hC hπσ)
  · exact absurd (lt_of_lev_lt' (a := π) (b := .Psi .zero σ A) hl) (Lt.asymmY hγ hπF hγπ)

/-- 節点 `p < R` の前線は自分自身だけ -/
theorem eq_of_mem_fr_node {R p f : Tm} (hn : (∃ m a, p = .Xi m a) ∨ ∃ s q a, p = .Psi s q a)
    (hpR : Lt p R) (hf : f ∈ fr R p) : f = p := by
  rw [← frB_eq_fr] at hf
  have hlt : ltB p R = true := ltB_iff.mpr hpR
  rcases hn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩
  · simp only [frB, hlt, ↓reduceIte, List.mem_singleton] at hf
    exact hf
  · simp only [frB, hlt, ↓reduceIte, List.mem_singleton] at hf
    exact hf

/-- 引数が目標 `π` を加数に持つ崩壊は、`π` の底より大きい -/
theorem base_lt_psi_of_mem {π V : Tm} (hq : WNF (.Psi .zero π V)) (hπm : π ∈ summands V) :
    Lt (base π) (.Psi .zero π V) := by
  have hπF := hq.psi.piF
  have hπt := hq.psi.tgt
  obtain ⟨B, hbe, hbF, hfl⟩ := base_psi_form hπF hπt
  rw [hbe]
  rcases hfl V hq with e | h
  · exfalso
    injection e with _ _ hBV
    have hsz := size_le_of_mem_summands V π hπm
    rcases hπt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
    · simp only [base] at hbe
      injection hbe with _ _ h0
      rw [← hBV, ← h0] at hπm
      simp [summands] at hπm
    · simp only [base] at hbe
      injection hbe with _ _ h0
      rw [← hBV, ← h0] at hπm hsz
      have hm := hπm
      unfold sc at hm
      rw [summands_succT, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · have := size_le_of_mem_summands q _ hm
        simp only [Tm.size] at this
        omega
      · cases hm
    · simp only [base] at hbe
      injection hbe with _ _ h0
      rw [← hBV, ← h0] at hπm hsz
      have hm := hπm
      unfold sc at hm
      rw [summands_succT, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · have := size_le_of_mem_summands b _ hm
        simp only [Tm.size] at this
        omega
      · cases hm
  · exact h

section Tower

variable {σ X : Tm} {pre rest : List Tm}

/-- 目標 `σ` そのものへの対角化の塔（種・調整なし、最後の加数は `σ`）の形 -/
theorem tower_self_shape (H : DiagHyp .zero σ X .zero .zero pre rest σ (info σ).seq) (hσt : IsTgt σ) :
    xT .zero σ pre (info σ).seq .zero .zero 0 = base σ ∧
    (∀ k, gamT .zero σ pre (info σ).seq .zero .zero (k + 1) =
      .Psi .zero σ (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero k))) ∧
    (∀ k, xT .zero σ pre (info σ).seq .zero .zero (k + 1) = gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) ∧
    (∀ k, Lt (base σ) (gamT .zero σ pre (info σ).seq .zero .zero (k + 1))) := by
  have hσF := H.hσF
  have hXF := H.hX
  have hr := info_tgt_reg hσt
  have hN : NFL (pre ++ σ :: rest) := H.hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hγF : ∀ k, WNF (gamT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).1
  have hxF : ∀ k, WNF (xT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
  have hT : ∀ k, gamT .zero σ pre (info σ).seq .zero .zero (k + 1) =
      .Psi .zero σ (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero k)) := by
    intro k
    rw [gamT_succ]
    show Tm.Psi .zero σ (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF k)]
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hσF hσt
  have hbp : isPrincipal (base σ) = true := by rw [hbe]; rfl
  have hbF' : WNF (base σ) := by rw [hbe]; exact hbF
  have hbσ : Lt (base σ) σ := by rw [hbe]; exact lt_psi_targetY hbF
  have hpreσ : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u σ → Le u s := fun s hs u huF hu => by
    have hsF := (hpreN.1 s hs).1
    have h1 : Le σ s := le_of_ne_gtY hσF hsF (le_of_nfl_append hN s hs)
    exact Or.inr (lt_of_lt_of_leY huF hσF hsF hu h1)
  have hx0 : xT .zero σ pre (info σ).seq .zero .zero 0 = base σ := by
    show nsum ((info σ).seq.big .zero) .zero = base σ
    rw [hr]
    show nsum (oadd (base σ) .zero) .zero = base σ
    rw [oadd_zero, nsum_zero _ hbF']
  have hb1 : Lt (base σ) (gamT .zero σ pre (info σ).seq .zero .zero (0 + 1)) := by
    have hy := hγF (0 + 1)
    rw [hT 0, hx0] at hy ⊢
    refine FWOrder.k2 hy (base σ) ((mem_fr_iff (wnf_oadd (wnf_ofSummands hpreN) hbF')).mpr ⟨base σ, ?_, ?_⟩)
    · rw [summands_oadd_le hpreN hbF' fun s hs u hu => by
        rw [summands_principal hbp, List.mem_singleton] at hu
        rw [hu]
        exact hpreσ s hs _ hbF' hbσ]
      simp [summands_principal hbp]
    · exact mem_fr_self (by rw [hbe]; exact Or.inr ⟨_, _, _, rfl⟩) hbσ
  have hbγ : ∀ k, Lt (base σ) (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact hb1
    | succ k ih => exact lt_transY hbF' (hγF (k + 1)) (hγF (k + 1 + 1)) ih (H.gamT_mono (k + 1))
  have hγp : ∀ k, isPrincipal (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) = true := fun k => by
    rw [hT k]
    rfl
  have hbig : ∀ ξ, (info σ).seq.big ξ = oadd (base σ) ξ := fun ξ => by rw [hr]; rfl
  refine ⟨hx0, hT, fun k => ?_, hbγ⟩
  show (info σ).seq.big (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) = _
  rw [hbig]
  exact oadd_absorb hbp hbF' (hγF (k + 1)) (hγp k) (hbγ k)

/-- 極限の引数への崩壊は目標の底より大きい -/
theorem base_lt_psi_lim {σ X : Tm} (ht : WNF (.Psi .zero σ X)) (hσt : IsTgt σ) (hX0 : X ≠ .zero)
    (hs : ¬ isSucc X = true) : Lt (base σ) (.Psi .zero σ X) := by
  have hσF := ht.psi.piF
  obtain ⟨B, hbe, -, hfl⟩ := base_psi_form hσF hσt
  have hB : B = .zero ∨ ∃ q, B = sc q := by
    rcases hσt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
    · left
      simp only [base] at hbe
      injection hbe with _ _ h
      exact h.symm
    · right
      refine ⟨q, ?_⟩
      simp only [base] at hbe
      injection hbe with _ _ h
      exact h.symm
    · right
      refine ⟨b, ?_⟩
      simp only [base] at hbe
      injection hbe with _ _ h
      exact h.symm
  rw [hbe]
  rcases hfl X ht with e | h
  · exfalso
    injection e with _ _ hBX
    rcases hB with h0 | ⟨q, hq⟩
    · exact hX0 (hBX ▸ h0)
    · exact hs (by rw [← hBX, hq]; exact isSucc_succT q)
  · exact h

/-- 最後の加数が `σ` の `X` は `0` でなく後者でない -/
theorem lim_of_last {X σ : Tm} {pre : List Tm} (hsum : summands X = pre ++ [σ]) (hσ1 : σ ≠ .one) :
    X ≠ .zero ∧ ¬ isSucc X = true := by
  refine ⟨fun e => ?_, fun h => ?_⟩
  · rw [e] at hsum
    simp [summands] at hsum
  · apply hσ1
    have h' : ((summands X).getLast? == some one) = true := h
    rw [hsum] at h'
    simpa using h'

/-- 塔の元は仮想的な `Ψ^0_σ(X)` 未満 -/
theorem tower_self_lt (H : DiagHyp .zero σ X .zero .zero pre rest σ (info σ).seq) (hσt : IsTgt σ) :
    ∀ k, Lt (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) (.Psi .zero σ X) := by
  obtain ⟨hx0, -, hxs, -⟩ := tower_self_shape H hσt
  have hXF := H.hX
  have hN : NFL (pre ++ σ :: rest) := H.hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  intro k
  induction k with
  | zero =>
    have Ha := (H.tower 0).2.2
    rw [gamT_succ]
    refine psi_lt_psi_of_arg Ha.hnf H.ht Ha.hAlt fun w hw => ?_
    rcases Ha.mem_fr_approx hw with h | h | h
    · obtain ⟨s, hs, hws⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      exact FWOrder.k2 H.ht w ((mem_fr_iff hXF).mpr ⟨s, by rw [H.hsum]; exact List.mem_append_left _ hs, hws⟩)
    · rw [hx0] at h
      obtain ⟨B, hbe, hbF, -⟩ := base_psi_form H.hσF hσt
      have hbσ : Lt (base σ) σ := by rw [hbe]; exact lt_psi_targetY hbF
      rw [eq_of_mem_fr_node (by rw [hbe]; exact Or.inr ⟨_, _, _, rfl⟩) hbσ h]
      exact base_lt_psi_of_mem H.ht (by rw [H.hsum]; exact List.mem_append_right _ List.mem_cons_self)
    · rw [← frB_eq_fr] at h
      simp [frB] at h
  | succ k ih =>
    have Ha := (H.tower (k + 1)).2.2
    rw [gamT_succ]
    refine psi_lt_psi_of_arg Ha.hnf H.ht Ha.hAlt fun w hw => ?_
    rcases Ha.mem_fr_approx hw with h | h | h
    · obtain ⟨s, hs, hws⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      exact FWOrder.k2 H.ht w ((mem_fr_iff hXF).mpr ⟨s, by rw [H.hsum]; exact List.mem_append_left _ hs, hws⟩)
    · rw [hxs k] at h
      have hγσ := (H.tower (k + 1)).2.1
      have hn : (∃ m a, gamT .zero σ pre (info σ).seq .zero .zero (k + 1) = .Xi m a) ∨
          ∃ s q a, gamT .zero σ pre (info σ).seq .zero .zero (k + 1) = .Psi s q a := by
        rw [gamT_succ]
        exact Or.inr ⟨_, _, _, rfl⟩
      rw [eq_of_mem_fr_node hn hγσ h]
      exact ih
    · rw [← frB_eq_fr] at h
      simp [frB] at h

/-- 塔の隙間：仮想的な `Ψ^0_σ(X)` の真の部分項で `Ψ^0_σ(X)` 未満のものは塔の元未満 -/
theorem tower_self_gap (H : DiagHyp .zero σ X .zero .zero pre rest σ (info σ).seq) (hσt : IsTgt σ)
    (hrest : ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base σ)) (k : Nat) :
    ∀ v, v ∈ subs (.Psi .zero σ X) → v ≠ .Psi .zero σ X → Lt v (.Psi .zero σ X) →
      Lt v (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) := by
  have hXF := H.hX
  have hN : NFL (pre ++ σ :: rest) := H.hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have Ha := (H.tower k).2.2
  obtain ⟨-, -, -, hbγ⟩ := tower_self_shape H hσt
  have hbF : WNF (base σ) := by
    obtain ⟨B, hbe, hbF, -⟩ := base_psi_form H.hσF hσt
    rw [hbe]
    exact hbF
  have hγe : gamT .zero σ pre (info σ).seq .zero .zero (k + 1) =
      .Psi .zero σ (approx pre .zero (xT .zero σ pre (info σ).seq .zero .zero k)) := gamT_succ _ _ _ _ _ _ _
  have hbγ' : Lt (base σ) (.Psi .zero σ (approx pre .zero (xT .zero σ pre (info σ).seq .zero .zero k))) := by
    rw [← hγe]
    exact hbγ k
  have hrestF : ∀ s, s ∈ rest → WNF s := fun s hs =>
    (hN.1 s (List.mem_append_right _ (List.mem_cons_of_mem _ hs))).1
  have hF : ∀ f, f ∈ fr σ X →
      Lt f (.Psi .zero σ (approx pre .zero (xT .zero σ pre (info σ).seq .zero .zero k))) := by
    intro f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hXF).mp hf
    rw [H.hsum] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact FWOrder.k2 Ha.hnf f (Ha.fr_approx_of_pre ((mem_fr_iff (wnf_ofSummands hpreN)).mpr
        ⟨s, by rw [summands_ofSummands _ (nfl_principal hpreN)]; exact hs, hfs⟩))
    · rcases List.mem_cons.mp hs with hs | hs
      · subst hs
        exact FWOrder.k2t Ha.hnf f hfs
      · exact lt_transY ((hrestF s hs).of_mem_subs (fr_spec hfs).1) hbF Ha.hnf
          (hrest s hs f (fr_spec hfs).1) hbγ'
  intro v hv hne hlt
  rw [gamT_succ]
  exact gap_point Ha (H.x_zero k) (H.x_gap k) hF (fun s hs w hw _ =>
    lt_transY ((hrestF s hs).of_mem_subs hw) hbF Ha.hnf (hrest s hs w hw) hbγ') hv hne hlt

/-- 目標 `σ` そのものへの対角化の塔の区間の下界：`LBI γ_{k+1} γ_{k+2}` -/
theorem tower_self_lbi (H : DiagHyp .zero σ X .zero .zero pre rest σ (info σ).seq) (hσt : IsTgt σ)
    (hrest : ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base σ)) :
    ∀ k, LBI (gamT .zero σ pre (info σ).seq .zero .zero (k + 1))
      (gamT .zero σ pre (info σ).seq .zero .zero (k + 1 + 1)) := by
  obtain ⟨hx0, hT, hxs, hbγ⟩ := tower_self_shape H hσt
  have hσF := H.hσF
  have hXF := H.hX
  have hN : NFL (pre ++ σ :: rest) := H.hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hγF : ∀ k, WNF (gamT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ pre (info σ).seq .zero .zero k) σ := fun k => (H.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
  have hγp : ∀ k, isPrincipal (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) = true := fun k => by
    rw [hT k]
    rfl
  have hpreσ : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u σ → Le u s := fun s hs u huF hu => by
    have hsF := (hpreN.1 s hs).1
    have h1 : Le σ s := le_of_ne_gtY hσF hsF (le_of_nfl_append hN s hs)
    exact Or.inr (lt_of_lt_of_leY huF hσF hsF hu h1)
  -- 塔の元の目標は仮想的な `Ψ^0_σ(X)` の部分項
  have hσs : σ ∈ subs (.Psi .zero σ X) := subs_psi_p (self_mem_subs σ)
  have hS0 := tgtOK_self (.Psi .zero σ X)
  have hσt' : TgtOK (· ∈ subs (.Psi .zero σ X)) σ := hS0.sub hσs
  have hpre' : TgtOK (· ∈ subs (.Psi .zero σ X)) (ofSummands pre) := tgtOK_ofSummands fun s hs =>
    hS0.sub (subs_psi_a (mem_subs_of_mem_summands (by rw [H.hsum]; exact List.mem_append_left _ hs)))
  have htg : ∀ k, TgtOK (· ∈ subs (.Psi .zero σ X)) (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rw [hT 0, hx0]
      exact tgtOK_psi (Or.inl hσs) (tgtOK_zero _) hσt' (tgtOK_oadd hpre' (tgtOK_base hσs hσt'))
    | succ k ih =>
      rw [hT (k + 1), hxs k]
      exact tgtOK_psi (Or.inl hσs) (tgtOK_zero _) hσt' (tgtOK_oadd hpre' ih)
  -- 塔の区間の正則項の下界
  have hreg : ∀ k, RegLB (gamT .zero σ pre (info σ).seq .zero .zero (k + 1))
      (gamT .zero σ pre (info σ).seq .zero .zero (k + 1 + 1)) := by
    intro k
    refine regLB_of_tgt (hγF (k + 1)) (hγF (k + 1 + 1)) _ (htg k) fun ρ hρ hρF hregρ h1 h2 => ?_
    have hlt' : Lt ρ (.Psi .zero σ X) :=
      lt_of_le_of_ltY hρF (hγF (k + 1 + 1)) H.ht h2 (tower_self_lt H hσt (k + 1))
    have hne : ρ ≠ .Psi .zero σ X := by
      rcases hregρ with ⟨m, q, rfl⟩ | ⟨s, κ, a, rfl, hs⟩
      · intro e
        cases e
      · intro e
        cases e
        exact hs rfl
    exact Lt.asymmY (hγF (k + 1)) hρF h1 (tower_self_gap H hσt hrest k ρ hρ hne hlt')
  -- 一段：引数の区間の下界から崩壊の区間の下界へ
  have step : ∀ k, LBI (xT .zero σ pre (info σ).seq .zero .zero k) (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) →
      Lt (xT .zero σ pre (info σ).seq .zero .zero k) (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) →
      LBI (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) (gamT .zero σ pre (info σ).seq .zero .zero (k + 1 + 1)) := by
    intro k hL hxlt
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) → Le u s := by
      intro s hs u hu
      rw [hxs k, summands_principal (hγp k), List.mem_singleton] at hu
      rw [hu]
      exact hpreσ s hs _ (hγF (k + 1)) (hγσ (k + 1))
    have hL' := lbi_oadd_pre hpreN (hxF k) (hxF (k + 1)) (Or.inr hxlt) hge hL
    have hAA' := oadd_lt_oadd (wnf_ofSummands hpreN) (hxF k) (hxF (k + 1)) hxlt
    have hyF := hγF (k + 1)
    have hy'F := hγF (k + 1 + 1)
    rw [hT k] at hyF
    rw [hT (k + 1)] at hy'F
    have hR := hreg k
    rw [hT k, hT (k + 1)] at hR
    have hfr' : ∀ f, f ∈ fr σ (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero (k + 1))) →
        Le f (.Psi .zero σ (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero k))) := by
      intro f hf
      rw [← hT k]
      rcases mem_fr_oadd (wnf_ofSummands hpreN) (hxF (k + 1)) hf with h | h
      · have Ha := (H.tower k).2.2
        refine Or.inr ?_
        rw [gamT_succ]
        exact FWOrder.k2 Ha.hnf f (Ha.fr_approx_of_pre h)
      · rw [hxs k] at h
        have hn : (∃ m a, gamT .zero σ pre (info σ).seq .zero .zero (k + 1) = .Xi m a) ∨
            ∃ s q a, gamT .zero σ pre (info σ).seq .zero .zero (k + 1) = .Psi s q a := by
          rw [gamT_succ]
          exact Or.inr ⟨_, _, _, rfl⟩
        rw [eq_of_mem_fr_node hn (hγσ (k + 1)) h]
        exact Or.inl rfl
    rw [hT k, hT (k + 1)]
    exact lbi_coll hyF hy'F hAA' hfr' hR hL'
  intro k
  induction k with
  | zero =>
    refine step 0 ?_ ?_
    · rw [hx0, hxs 0]
      exact lbi_base hσF hσt (hγF (0 + 1)) (hγσ (0 + 1))
    · rw [hx0, hxs 0]
      exact hbγ 0
  | succ k ih =>
    refine step (k + 1) ?_ ?_
    · rw [hxs k, hxs (k + 1)]
      exact ih
    · rw [hxs k, hxs (k + 1)]
      exact H.gamT_mono (k + 1)

end Tower

/-! ### ずらし -/

theorem shiftN_big : ∀ (j : Nat) (s : SeqD) (ξ : Tm), (shiftN j s).big ξ = s.big ξ
  | 0, _, _ => rfl
  | j + 1, s, ξ => shiftN_big j s ξ

theorem argOf_big_congr {τ σ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r r' : SeqD} {c P γ : Tm}
    (h : ∀ ξ, r'.big ξ = r.big ξ) : argOf τ σ g pre R r' c P γ = argOf τ σ g pre R r c P γ := by
  simp only [argOf, h]

theorem gam_big_congr {τ σ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r r' : SeqD} {c P : Tm}
    (h : ∀ ξ, r'.big ξ = r.big ξ) : ∀ n, gam τ σ g pre R r' c P n = gam τ σ g pre R r c P n
  | 0 => rfl
  | n + 1 => by
    simp only [gam, argOf, h, gam_big_congr h n]
    rfl

/-- big 型の `r` のずらしは `app` の列を変えない -/
theorem app_shiftN_nat {τ σ P c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} (j n : Nat)
    (hd : r.dom = .big σ) (hlt : ltB σ τ = false) :
    (SeqD.app τ g pre R (shiftN j r) P c).nat n = (SeqD.app τ g pre R r P c).nat n := by
  have hd' : (shiftN j r).dom = .big σ := by rw [shiftN_dom]; exact hd
  have hb : ∀ ξ, (shiftN j r).big ξ = r.big ξ := shiftN_big j r
  have hsc : startCut τ σ g pre R (shiftN j r) c P = startCut τ σ g pre R r c P := rfl
  cases hcut : startCut τ σ g pre R r c P
  · rw [app_nat_big hd' hlt n (Or.inl (hsc.trans hcut)), app_nat_big hd hlt n (Or.inl hcut),
      gam_big_congr hb, argOf_big_congr hb]
  · cases n with
    | zero => rw [app_nat_cut hd' hlt (hsc.trans hcut), app_nat_cut hd hlt hcut, hb]
    | succ k =>
      have hsd : seedN τ σ g pre R (shiftN j r) c P = seedN τ σ g pre R r c P := rfl
      rw [app_nat_bigS hd' hlt _ (Or.inr (Nat.succ_ne_zero k)), app_nat_bigS hd hlt _ (Or.inr (Nat.succ_ne_zero k)),
        gam_big_congr hb, argOf_big_congr hb, hsd]

/-! ### 本体 -/

/-- 最後の加数が正則な目標 `σ` そのもので調整のない対角化（`σ = π` なら目標そのもの、`σ > π` なら外の塔）の
    列の区間の下界。列のずらし `i`・`R` の列のずらし `j` は任意 -/
theorem lbi_diag_reg {π X σ : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [σ]) (hσt : IsTgt σ) (hlt : ltB σ π = false) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre σ (shiftN j (info σ).seq) .zero .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hN : NFL (pre ++ [σ]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hσF : WNF σ := (hN.1 σ (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hr := info_tgt_reg hσt
  have hdσ : (info σ).seq.dom = .big σ := by rw [hr]; rfl
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      (SeqD.app π (.psi0 π) pre σ (info σ).seq .zero .zero).nat (n + i) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j _ hdσ hlt]
  obtain ⟨hRU, -⟩ := seqI_dom_big hσF hdσ
  have hRG : BigGap σ σ (info σ).seq := by
    have h := seqI_all σ hσF
    unfold SeqI at h
    rw [hdσ] at h
    exact h.2.1 hσt.principal
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  by_cases hσπ : σ = π
  · -- 目標そのものへの対角化：列は塔そのもの
    subst hσπ
    have H : DiagHyp .zero σ X .zero .zero pre [] σ (info σ).seq :=
      { ht := ht, hsum := hsum, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
        hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := hσ0, hQσ := hσ0,
        hI := IdxHyp.zero ht, hξ := zero_le _ }
    have e : ∀ m, (info (.Psi .zero σ X)).seq.nat m = gamT .zero σ pre (info σ).seq .zero .zero (m + i + 1) := by
      intro m
      rw [hnat m]
      exact app_nat_in (genPsi0 σ) H hdσ hlt (m + i)
    intro n
    rw [e n, e (n + 1), show n + 1 + i + 1 = n + i + 1 + 1 by omega]
    exact tower_self_lbi H hσt (fun s hs => by cases hs) (n + i)
  · -- 外の塔
    have hπσ : Lt π σ := by
      rcases triY hπF hσF with h | h | h
      · exact h
      · exact absurd h.symm hσπ
      · rw [ltB_iff.mpr h] at hlt
        cases hlt
    have hP := ht.psi
    have hRm : σ ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hRC' : inC σ X π = true := inC_of_mem_summands hXF hP.Ca hRm
    have htσ : WNF (.Psi .zero σ X) :=
      wnf_psi0 hσF hσt hXF (inC_mono_d hπF hσF (Or.inr hπσ) hXF hP.Ca)
        (fun q hq => (arg_of_inC hq hRC' (Lt.asymmY hπF hσF hπσ)).2)
    have H : DiagHyp .zero σ X .zero .zero pre [] σ (info σ).seq :=
      { ht := htσ, hsum := hsum, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
        hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := hσ0, hQσ := hσ0,
        hI := IdxHyp.zero htσ, hξ := zero_le _ }
    obtain ⟨hx0, hT, hxs, hbγ⟩ := tower_self_shape H hσt
    have hγF : ∀ k, WNF (gamT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).1
    have hγσ : ∀ k, Lt (gamT .zero σ pre (info σ).seq .zero .zero k) σ := fun k => (H.tower k).2.1
    have hxF : ∀ k, WNF (xT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
    have hγp : ∀ k, isPrincipal (gamT .zero σ pre (info σ).seq .zero .zero (k + 1)) = true := fun k => by
      rw [hT k]
      rfl
    have hG : (Tm.zero) = sStart σ (oadd (ofSummands pre) σ) .zero .zero := rfl
    have hnat' : ∀ m, (info (.Psi .zero π X)).seq.nat m =
        .Psi .zero π (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero (m + i))) := by
      intro m
      rw [hnat m, app_nat_out (genPsi0 π) H hσπ hG hdσ hlt (m + i) (Or.inl rfl)]
      show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
      rw [zero_oadd (hxF _), nsum_zero _ (hxF _)]
    have hLx : ∀ k, LBI (xT .zero σ pre (info σ).seq .zero .zero k)
        (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) := by
      intro k
      cases k with
      | zero =>
        rw [hx0, hxs 0]
        exact lbi_base hσF hσt (hγF (0 + 1)) (hγσ (0 + 1))
      | succ k =>
        rw [hxs k, hxs (k + 1)]
        exact tower_self_lbi H hσt (fun s hs => by cases hs) k
    have hxlt : ∀ k, Lt (xT .zero σ pre (info σ).seq .zero .zero k)
        (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) := by
      intro k
      cases k with
      | zero =>
        rw [hx0, hxs 0]
        exact hbγ 0
      | succ k =>
        rw [hxs k, hxs (k + 1)]
        exact H.gamT_mono (k + 1)
    have hpreσ : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u σ → Le u s := fun s hs u huF hu => by
      have hsF := (hpreN.1 s hs).1
      have h1 : Le σ s := le_of_ne_gtY hσF hsF (le_of_nfl_append (rest := []) hN s hs)
      exact Or.inr (lt_of_lt_of_leY huF hσF hsF hu h1)
    have hI := seqI_dom_nat ht hd
    -- `X` の前線は隙間で `t[n]` 未満
    have hgapX : ∀ n f, f ∈ fr π X → Le f ((info (.Psi .zero π X)).seq.nat n) := by
      intro n f hfX
      have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
      have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
      have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
      exact Or.inr (hI.2 n f hfs' hne hft)
    intro n
    have hy := hnat' n
    have hy2 : (info (.Psi .zero π X)).seq.nat (n + 1) =
        .Psi .zero π (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero (n + i + 1))) := by
      rw [hnat' (n + 1), show n + 1 + i = n + i + 1 by omega]
    have hyF := (hI.1.good n).1
    rw [hy] at hyF
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (xT .zero σ pre (info σ).seq .zero .zero (n + i + 1)) →
        Le u s := by
      intro s hs u hu
      rw [hxs (n + i), summands_principal (hγp (n + i)), List.mem_singleton] at hu
      rw [hu]
      exact hpreσ s hs _ (hγF (n + i + 1)) (hγσ (n + i + 1))
    refine lbi_seq_coll ht hd n hy hy2 (oadd_lt_oadd (wnf_ofSummands hpreN) (hxF _) (hxF _) (hxlt _)) ?_
      (lbi_oadd_pre hpreN (hxF _) (hxF _) (Or.inr (hxlt _)) hge (hLx _))
    intro f hf
    rcases mem_fr_oadd (wnf_ofSummands hpreN) (hxF _) hf with h | h
    · -- `pre` の前線は `X` の前線
      obtain ⟨s, hs, hfs⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩
      rw [← hy]
      exact hgapX n f hfX
    · rw [hxs (n + i)] at h
      have hγe := hT (n + i)
      have hγF' := hγF (n + i + 1)
      rw [hγe] at hγF'
      by_cases hγπ : Lt (gamT .zero σ pre (info σ).seq .zero .zero (n + i + 1)) π
      · -- 前線は塔の元自身：同じ引数の崩壊の比較
        have hn : (∃ m a, gamT .zero σ pre (info σ).seq .zero .zero (n + i + 1) = .Xi m a) ∨
            ∃ s q a, gamT .zero σ pre (info σ).seq .zero .zero (n + i + 1) = .Psi s q a := by
          rw [hγe]
          exact Or.inr ⟨_, _, _, rfl⟩
        rw [eq_of_mem_fr_node hn hγπ h, hγe]
        rw [hγe] at hγπ
        exact Or.inr (psi_lt_psi_tgt hγF' hyF hπσ hγπ)
      · -- 塔の元は `π` 以上：前線は `σ` の前線か引数の前線
        rw [hγe] at h hγπ
        rw [← frB_eq_fr] at h
        have hltB : ltB (.Psi .zero σ (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero (n + i))))
            π = false := by
          cases e : ltB (.Psi .zero σ (oadd (ofSummands pre) (xT .zero σ pre (info σ).seq .zero .zero (n + i))))
              π with
          | false => rfl
          | true => exact absurd (ltB_iff.mp e) hγπ
        simp only [frB, hltB, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.not_mem_nil,
          false_or] at h
        rcases h with h | h
        · rw [frB_eq_fr] at h
          rw [← hy]
          exact hgapX n f ((mem_fr_iff hXF).mpr ⟨σ, hRm, h⟩)
        · rw [frB_eq_fr] at h
          exact Or.inr (FWOrder.k2 hyF f h)

end RTKA.Fund

namespace RTKA.Fund

open Tm W

/-- 対角化の残りの場合の仮定：最後の加数が正則な目標そのもので調整のない場合（`lbi_diag_reg`）を除く -/
def DiagRestGen : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagCaseGen_of (h : DiagRestGen) : DiagCaseGen := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hIH
  by_cases hreg : R = σ ∧ IsTgt σ ∧ c = .zero
  · obtain ⟨rfl, hσt, rfl⟩ := hreg
    exact ladL_of_nat fun hd n => lbi_diag_reg ht hd hsum hσt hl i j he n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hreg hIH

end RTKA.Fund
