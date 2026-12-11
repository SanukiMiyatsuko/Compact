import Compact.FS.LadFloorDisp

/-! 底の列の対角化（種なし）：`Ξ_m(q)`（`q = pre ⊕ R` 極限、`R` の共終数が `Ξ_m(q)` 以上）の底の列。

一般形 `lbi_floor_step`：列が `t[n] = Ξ_m(pre ⊕ (x_n + 1))` で `LBI x_n x_{n+1}` なら `LBI t[n] t[n+1]`
（Ξ の写し `lbi_xi_fb`、床の下界は `floor_bound_shift`）。
`R = K_m`（生成関数 Ξ では塔に種を入れない内側の型）では `t[n] = γ_{n+1}`、`x_{n+1} = γ_{n+1} = t[n]` なので、
`LBI x_n x_{n+1}` は前の段の結論（`n = 0` は `lbi_baseK`）。 -/

namespace RTKA.Fund

open Tm W

/-- 底 `t = Ψ^0_{Ξ_m(q)}(q+1)` の列：`q` の前線は `t[n]` 未満（`t` の閉包と隙間） -/
theorem floor_gap_fr {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) (n : Nat) :
    ∀ f, f ∈ fr (.K m) q → Lt f ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have htρ : Lt (.Psi .zero (.Xi m q) (sc q)) (.Xi m q) := lt_psi_targetY ht
  have hI := seqI_dom_nat ht hd
  intro f hf
  have hfF := hqF.of_mem_subs (fr_spec hf).1
  have hfρ : Lt f (.Xi m q) := FWOrder.k2x hρ f hf
  have hCs : inC (sc q) (sc q) (.Psi .zero (.Xi m q) (sc q)) = true := inC_arg_psi ht
  have hfC : inC f (sc q) (.Psi .zero (.Xi m q) (sc q)) = true := by
    refine fr_of_inC (R := .K m) (sc q) (fun w hw hw1 hw2 =>
      hw1 (lt_transY ((succT_WNF hqF).of_mem_subs hw) ht hKF hw2 (lt_transY ht hρ hKF htρ hρK))) hCs f ?_
    show f ∈ fr (.K m) (succT q)
    rw [fr_succT]
    exact hf
  have hft : Lt f (.Psi .zero (.Xi m q) (sc q)) := coll_psiY ht f hfF hfC hfρ
  have hfs : f ∈ subs (.Psi .zero (.Xi m q) (sc q)) := subs_psi_p (subs_xi (fr_spec hf).1)
  have hne : f ≠ .Psi .zero (.Xi m q) (sc q) := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
  exact hI.2 n f hfs hne hft

/-- 底の列の一般形：`t[n] = Ξ_m(pre ⊕ (x_n + 1))`（`q = pre ⊕ R` 極限、`x_k < R`）で `LBI x_n x_{n+1}`、
    `x_{n+1}` の前線が `t[n]` 以下なら `LBI t[n] t[n+1]` -/
theorem lbi_floor_step {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) (hqs : ¬ isSucc q = true) {pre : List Tm} {R : Tm}
    (hsum : summands q = pre ++ [R]) (x : Nat → Tm) (hxF : ∀ k, WNF (x k)) (hxR : ∀ k, Lt (x k) R)
    (hseq : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k = .Xi m (xA .one pre .zero (x k))) (n : Nat)
    (hLx : LBI (x n) (x (n + 1)))
    (hfrx : ∀ f, f ∈ fr (.K m) (x (n + 1)) → Le f (.Xi m (xA .one pre .zero (x n)))) :
    LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRN := (nfl_summands hqF).1 R hRm
  have hRF := hRN.1
  have hqe : q = oadd (ofSummands pre) R := eq_oadd_of_sum hqF hsum
  have hR1 : R ≠ .one := by
    intro e
    apply hqs
    rw [isSucc, hsum, e]
    simp
  have h1R : Lt .one R := one_lt_of_prin hRF hRN.2 hR1
  have hRs : ∀ s, s ∈ pre → Le R s := fun s hs =>
    le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands (x k) → Le u s := fun k s hs u hu => by
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact Or.inr (lt_of_lt_of_leY huF hRF (hpreN.1 s hs).1
      (lt_of_le_of_ltY huF (hxF k) hRF (summand_le (hxF k) hu) (hxR k)) (hRs s hs))
  have h1s : ∀ s, s ∈ pre → Le .one s := fun s hs => le_transY WNF.one hRF (hpreN.1 s hs).1 (Or.inr h1R) (hRs s hs)
  have hRsc : ∀ k, Lt (succT (x k)) R := fun k => by
    have hRs' : ¬ isSucc R = true := fun h' => by
      rw [isSucc_principal hRN.2] at h'
      exact hR1 (beq_iff_eq.mp h')
    exact succT_lt_of_not_succ (hxF k) hRF hRs' (hxR k)
  have hA : ∀ k, xA .one pre .zero (x k) = oadd (ofSummands pre) (succT (x k)) := by
    intro k
    unfold xA
    rw [zero_nsum _ (hxF k), nsum_one_left (hxF k)]
  have hAF : ∀ k, WNF (xA .one pre .zero (x k)) := fun k => by
    rw [hA k]
    exact wnf_oadd hpreF (succT_WNF (hxF k))
  have hAq : ∀ k, Lt (xA .one pre .zero (x k)) q := fun k => by
    rw [hA k, hqe]
    exact oadd_lt_oadd hpreF (succT_WNF (hxF k)) hRF (hRsc k)
  -- 列の不変量
  have hI := seqI_dom_nat ht hd
  have hyF : WNF (.Xi m (xA .one pre .zero (x n))) := by
    have := (hI.1.good n).1
    rwa [hseq n] at this
  have hzF : WNF (.Xi m (xA .one pre .zero (x (n + 1)))) := by
    have := (hI.1.good (n + 1)).1
    rwa [hseq (n + 1)] at this
  have hgapq : ∀ f, f ∈ fr (.K m) q → Lt f (.Xi m (xA .one pre .zero (x n))) := fun f hf => by
    have := floor_gap_fr ht hd n f hf
    rwa [hseq n] at this
  -- `t[n+1]` の引数の前線
  have hfr' : ∀ f, f ∈ fr (.K m) (xA .one pre .zero (x (n + 1))) → Le f (.Xi m (xA .one pre .zero (x n))) := by
    intro f hf
    rw [hA (n + 1)] at hf
    rcases mem_fr_oadd hpreF (succT_WNF (hxF (n + 1))) hf with h | h
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      exact Or.inr (hgapq f ((mem_fr_iff hqF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩))
    · rw [fr_succT] at h
      exact hfrx f h
  -- 頂点の床の下界
  have hFB : XiFB m (xA .one pre .zero (x n)) (xA .one pre .zero (x (n + 1))) := by
    intro q₀ hq h1 h2 _ _
    have hq0F := hq.xi.2.1
    have haF := wnf_oadd hpreF (hxF n)
    have ha1 : Lt (oadd (ofSummands pre) (x n)) q₀ := by
      have h' : Lt (oadd (ofSummands pre) (x n)) (xA .one pre .zero (x n)) := by
        rw [hA n]
        exact oadd_lt_oadd hpreF (hxF n) (succT_WNF (hxF n)) (lt_succT _)
      exact lt_transY haF (hAF n) hq0F h' h1
    have h2' : Lt q₀ (oadd (ofSummands pre) R) := by
      rw [← hqe]
      exact lt_of_le_of_ltY hq0F (hAF _) hqF h2 (hAq _)
    obtain ⟨c', hc'F, hxc', hc'R, hce, hge⟩ := between_pre hN (hxF n) (hxR n) hq0F (Or.inr ha1) h2'
    have hxc : Lt (x n) c' := by
      rcases hxc' with e | h
      · rw [hce, ← e] at ha1
        exact absurd ha1 (Lt.irrefl _)
      · exact h
    have hc'le : Le c' (succT (x (n + 1))) := by
      rw [hA (n + 1), hce] at h2
      exact le_of_oadd_le hpreF hc'F (succT_WNF (hxF (n + 1))) h2
    have hD : DescT (x n) c' := by
      rcases hc'le with e | hlt
      · have hxle : Le (x n) (x (n + 1)) := by
          rw [e] at hxc
          exact le_of_lt_succT (hxF n) (hxF (n + 1)) hxc
        rw [e]
        refine .step ?_
        have e' : fund (succT (x (n + 1))) .zero = x (n + 1) := by
          rw [fund_eq, (dom_eq_one_iff (succT_WNF (hxF (n + 1)))).mpr (isSucc_succT _)]
          exact pred_succT (hxF (n + 1))
        rw [e']
        exact descT_of_LBI ⟨x (n + 1), hxF (n + 1)⟩ hxle hLx
      · have hc'x : Le c' (x (n + 1)) := le_of_lt_succT hc'F (hxF (n + 1)) hlt
        exact descT_of_LBI ⟨c', hc'F⟩ (Or.inr hxc) (LBI.mono hc'F (hxF (n + 1)) hLx hc'x)
    have hDa : DescT (oadd (ofSummands pre) (x n)) q₀ := by
      rw [hce]
      exact desc_oadd_pre hpreN hD hc'F hge
    have hne : oadd (ofSummands pre) (x n) ≠ q₀ := fun e => by
      rw [e] at ha1
      exact Lt.irrefl _ ha1
    have hD0 := hDa.of_ne hne
    have hBe : xA .one pre .zero (x n) = succT (oadd (ofSummands pre) (x n)) := by
      rw [hA n, oadd_succT hpreN (hxF n) (hgex n) h1s]
    refine floor_bound_shift hyF hq haF (Or.inr hBe) h1 (fun hs => ?_) (fun _ => hD0)
    rwa [fund_eq, (dom_eq_one_iff hq0F).mpr hs] at hD0
  have hR : RegLB (.Xi m (xA .one pre .zero (x n))) (.Xi m (xA .one pre .zero (x (n + 1)))) :=
    fun w hw hreg h1 h2 => by
      have := lt_base_of_interval ht hd n hw hreg (by rw [hseq n]; exact h1) (by rw [hseq (n + 1)]; exact h2)
      rwa [hseq n] at this
  rw [hseq n, hseq (n + 1)]
  exact lbi_xi_fb hyF hzF hfr' hR hFB

/-! ### `R = K_m` の対角化 -/

/-- 生成関数 Ξ の `K_m` への対角化の引数（種なし） -/
theorem argOf_xi_K {τ c γ : Tm} {m : Nat} {pre : List Tm} {R : Tm} {r : SeqD} :
    argOf τ (.K m) (.xi m) pre R r c .zero γ = xA c pre .zero (r.big γ) := by
  unfold argOf
  simp only [canonK, outsideMode, seedOut, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- 生成関数 Ξ の `K_m` への対角化の塔（種なし）：近似の引数が `K_m⁺` 以下なら `γ_{k+1} = Ξ_m(近似)` -/
theorem gam_xi_K {τ c : Tm} {m : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (k : Nat)
    (h0 : xA c pre .zero (r.big (gam τ (.K m) (.xi m) pre R r c .zero k)) ≠ .zero)
    (hle : leB (xA c pre .zero (r.big (gam τ (.K m) (.xi m) pre R r c .zero k))) (succK m) = true) :
    gam τ (.K m) (.xi m) pre R r c .zero (k + 1) =
      .Xi m (xA c pre .zero (r.big (gam τ (.K m) (.xi m) pre R r c .zero k))) := by
  have e1 : gam τ (.K m) (.xi m) pre R r c .zero (k + 1) =
      (let A := argOf τ (.K m) (.xi m) pre R r c .zero (gam τ (.K m) (.xi m) pre R r c .zero k)
       let cl := col (.K m) A k
       if ltB cl (Gen.ap (.xi m) A) && ltB (Gen.ap (.xi m) A) (.K m) then Gen.ap (.xi m) A else cl) := by
    show (if canonK (.K m) (.xi m) pre R then _ else if outsideMode τ (.K m) (.xi m) pre R then _ else _) = _
    simp only [canonK, outsideMode, Bool.false_eq_true, ↓reduceIte]
  rw [e1]
  simp only [argOf_xi_K]
  rw [col_K_le h0 hle]
  show (if ltB (Tm.Xi m _) (Tm.Xi m _) && _ then _ else _) = _
  rw [ltB_self]
  rfl

/-- 底の列（`R = K_m` の対角化、種なし）の区間の下界：`t[n] = γ_{n+1} = Ξ_m(pre ⊕ (K_m[γ_n] + 1))` -/
theorem lbi_floor_diagK {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) (hqs : ¬ isSucc q = true) {pre : List Tm}
    (hsum : summands q = pre ++ [.K m]) {r : SeqD} (hr : ∀ ξ, r.big ξ = (info (.K m)).seq.big ξ)
    (hrd : r.dom = .big (.K m))
    (hseq0 : (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre (.K m) r .zero .one) :
    ∀ n, LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have htρ : Lt (.Psi .zero (.Xi m q) (sc q)) (.Xi m q) := lt_psi_targetY ht
  have htK := lt_transY ht hρ hKF htρ hρK
  have hlt : ltB (.K m) (.Xi m q) = false := by
    cases e : ltB (.K m) (.Xi m q) with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hρ hKF hρK)
  have hI := seqI_dom_nat ht hd
  have hnat : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (xA .one pre .zero (r.big (gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero k))) := by
    intro k
    rw [hseq0, app_nat_big hrd hlt _ (Or.inl (startCut_noseed rfl)), argOf_xi_K]
    rfl
  have htF : ∀ k, WNF ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) := fun k => (hI.1.good k).1
  have htKk : ∀ k, Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) (.K m) := fun k =>
    lt_transY (htF k) ht hKF (hI.1.good k).2.1 htK
  have hγs : ∀ k, gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero (k + 1) =
      (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k := by
    intro k
    have hyk := htF k
    rw [hnat k] at hyk
    rw [gam_xi_K k hyk.xi.2.2.1 (leB_iff.mpr hyk.xi.2.2.2.1), hnat k]
  have hγ0 : gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero 0 = .zero := by
    show (if canonK (.K m) (.xi m) pre (.K m) then _ else if outsideMode (.Xi m q) (.K m) (.xi m) pre (.K m) then _
      else _) = _
    simp only [canonK, outsideMode, Bool.false_eq_true, ↓reduceIte]
  -- 引数の列
  have hx0 : r.big (gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero 0) = base (.K m) := by
    rw [hγ0, hr]
    show oadd (base (.K m)) .zero = base (.K m)
    exact oadd_zero _
  have hxs : ∀ k, r.big (gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero (k + 1)) =
      (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k := by
    intro k
    rw [hγs k, hr]
    show oadd (base (.K m)) _ = _
    have hyk := htF k
    rw [hnat k] at hyk ⊢
    exact oadd_base_xi hyk
  have hxF : ∀ k, WNF (r.big (gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero k)) := by
    intro k
    cases k with
    | zero => rw [hx0]; exact wnf_base_K m
    | succ k => rw [hxs k]; exact htF k
  have hxR : ∀ k, Lt (r.big (gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero k)) (.K m) := by
    intro k
    cases k with
    | zero => rw [hx0]; exact base_K_lt m
    | succ k => rw [hxs k]; exact htKk k
  have hfrx : ∀ k, ∀ f, f ∈ fr (.K m) (r.big (gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero (k + 1))) →
      Le f (.Xi m (xA .one pre .zero (r.big (gam (.Xi m q) (.K m) (.xi m) pre (.K m) r .one .zero k)))) := by
    intro k f hf
    rw [hxs k, hnat k] at hf
    have hk := htKk k
    rw [hnat k] at hk
    exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hk hf)
  intro n
  induction n with
  | zero =>
    refine lbi_floor_step ht hd hqs hsum _ hxF hxR hnat 0 ?_ (hfrx 0)
    rw [hx0, hxs 0]
    exact lbi_baseK hm (htF 0) (htKk 0)
  | succ n ih =>
    refine lbi_floor_step ht hd hqs hsum _ hxF hxR hnat (n + 1) ?_ (hfrx (n + 1))
    rw [hxs n, hxs (n + 1)]
    exact ih

/-! ### `R = K_m⁺` の対角化（外の塔 `g_{k+1} = Ψ^0_{K_m⁺}(ψ₀ ⊕ g_k)`） -/

theorem K_lt_psiKp {m : Nat} {a : Tm} (hm : 1 ≤ m) (hy : WNF (.Psi .zero (succK m) a)) :
    Lt (.K m) (.Psi .zero (succK m) a) :=
  coll_psiY hy _ (WNF.K' hm) (inC_K _ _ _) (WFY.K_lt_succK hm)

theorem fr_succK_nil {m n : Nat} : ∀ f, f ∈ fr (.K m) (succK n) → False := fun f hf => by
  simp [succK, fr] at hf

/-- `K_m⁺` の塔の元とその `ψ₀ ⊕ ·` は `K_m` に関する前線を持たない -/
theorem fr_virt_nil {m : Nat} (hm : 1 ≤ m) : ∀ k, (∀ f, f ∈ fr (.K m) (virtG m k) → False) ∧
    (∀ f, f ∈ fr (.K m) (oadd (.Psi .zero (succK m) .zero) (virtG m k)) → False) := by
  have hψ := wnf_psi0K hm
  have hKF := WNF.K' hm
  have hψfr : ∀ f, f ∈ fr (.K m) (.Psi .zero (succK m) .zero) → False := fun f hf => by
    rcases mem_fr_psi_big hKF hψ (K_lt_psiKp hm hψ) hf with h | h
    · exact fr_succK_nil f h
    · simp [fr] at h
  have hE : ∀ k, (∀ f, f ∈ fr (.K m) (virtG m k) → False) →
      ∀ f, f ∈ fr (.K m) (oadd (.Psi .zero (succK m) .zero) (virtG m k)) → False := fun k hg f hf => by
    rcases mem_fr_oadd hψ (virtG_spec hm k).1 hf with h | h
    · exact hψfr f h
    · exact hg f h
  intro k
  induction k with
  | zero =>
    have hg : ∀ f, f ∈ fr (.K m) (virtG m 0) → False := fun f hf => by simp [virtG, fr] at hf
    exact ⟨hg, hE 0 hg⟩
  | succ k ih =>
    have hy := (virtG_spec hm (k + 1)).1
    have hg : ∀ f, f ∈ fr (.K m) (virtG m (k + 1)) → False := fun f hf => by
      have hy' : WNF (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m k))) := hy
      have hf' : f ∈ fr (.K m) (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m k))) := hf
      rcases mem_fr_psi_big hKF hy' (K_lt_psiKp hm hy') hf' with h | h
      · exact fr_succK_nil f h
      · exact ih.2 f h
    exact ⟨hg, hE (k + 1) hg⟩

/-- `ψ₀ ⊕ g_{k+1} = g_{k+1}` -/
theorem virtE_succ {m : Nat} (hm : 1 ≤ m) (k : Nat) :
    oadd (.Psi .zero (succK m) .zero) (virtG m (k + 1)) = virtG m (k + 1) := by
  have hψ := wnf_psi0K hm
  have hy := (virtG_spec hm (k + 1)).1
  have hy' : WNF (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m k))) := hy
  have hlt : Lt (.Psi .zero (succK m) .zero) (virtG m (k + 1)) := by
    show Lt (.Psi .zero (succK m) .zero) (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m k)))
    refine psi_lt_psi_of_arg hψ hy' (zero_lt ?_) fun w hw => by simp [fr] at hw
    intro e
    have := le_oadd_left hψ (virtG_spec hm k).1
    rw [e] at this
    rcases this with e' | h'
    · cases e'
    · exact not_lt_zero _ h'
  exact oadd_absorb rfl hψ hy rfl hlt

/-- `K_m⁺` の塔の区間の下界：`LBI (ψ₀ ⊕ g_k) (ψ₀ ⊕ g_{k+1})` -/
theorem lbi_virtE {m : Nat} (hm : 1 ≤ m) : ∀ k, LBI (oadd (.Psi .zero (succK m) .zero) (virtG m k))
    (oadd (.Psi .zero (succK m) .zero) (virtG m (k + 1))) := by
  have hS := WNF.succK hm
  intro k
  induction k with
  | zero =>
    rw [virtE_succ hm 0]
    show LBI (oadd (.Psi .zero (succK m) .zero) .zero) _
    rw [oadd_zero]
    exact lbi_base hS (succK_tgt m) (virtG_spec hm 1).1 (virtG_spec hm 1).2
  | succ k ih =>
    rw [virtE_succ hm k, virtE_succ hm (k + 1)]
    have hy := (virtG_spec hm (k + 1)).1
    have hy' := (virtG_spec hm (k + 1 + 1)).1
    have hyF : WNF (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m k))) := hy
    have hy'F : WNF (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m (k + 1)))) := hy'
    show LBI (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m k)))
      (.Psi .zero (succK m) (oadd (.Psi .zero (succK m) .zero) (virtG m (k + 1))))
    refine lbi_coll hyF hy'F (virtE_mono hm k) (fun f hf => ?_)
      (regLB_of_tgt hyF hy'F (fun _ => False) (tgtOK_virtG (fun _ => False) m (k + 1)) fun ρ hρ => hρ.elim) ih
    rw [virtE_succ hm k] at hf
    exact Or.inl (eq_of_mem_fr_node (Or.inr ⟨_, _, _, rfl⟩) (virtG_spec hm (k + 1)).2 hf)

/-- 生成関数 Ξ の `K_m⁺` への外の対角化の塔は `virtG` -/
theorem gam_xi_Kp {τ : Tm} {m : Nat} {r : SeqD} (hm : 1 ≤ m) (hτ : succK m ≠ τ)
    (hr : ∀ ξ, r.big ξ = oadd (.Psi .zero (succK m) .zero) ξ) :
    ∀ k, gam τ (succK m) (.xi m) [] (succK m) r .one .zero k = virtG m k := by
  have hout : outsideMode τ (succK m) (.xi m) [] (succK m) = true := by
    show (if succK m = (Gen.xi m).tgt?.getD τ then false else true) = true
    simp only [Gen.tgt?, Option.getD, hτ, ↓reduceIte]
  have hcan : canonK (succK m) (.xi m) [] (succK m) = false := rfl
  intro k
  induction k with
  | zero =>
    show (if canonK (succK m) (.xi m) [] (succK m) then _ else if outsideMode τ (succK m) (.xi m) [] (succK m) then _
      else _) = _
    rw [hcan, hout]
    rfl
  | succ k ih =>
    show (if canonK (succK m) (.xi m) [] (succK m) then _ else if outsideMode τ (succK m) (.xi m) [] (succK m) then _
      else _) = _
    rw [hcan, hout]
    simp only [Bool.false_eq_true, ↓reduceIte]
    show col (succK m) (oadd (ofSummands []) (r.big (gam τ (succK m) (.xi m) [] (succK m) r .one .zero k))) k = _
    rw [ih, hr]
    show (if validR (succK m) _ then Tm.Psi .zero (succK m) _ else base (succK m)) = _
    have hv : ∀ δ, validR (succK m) δ = true := fun δ => rfl
    rw [hv, ite_eq_left rfl, show ofSummands [] = Tm.zero from rfl, zero_oadd (virtE_F hm k)]
    rfl

/-- 底の列（`R = K_m⁺` の外の対角化、種なし）の区間の下界：`q = K_m⁺`、`t[n] = Ξ_m((ψ₀ ⊕ g_n) + 1)` -/
theorem lbi_floor_diagKp {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) (hqs : ¬ isSucc q = true) {pre : List Tm}
    (hsum : summands q = pre ++ [succK m]) {r : SeqD}
    (hr : ∀ ξ, r.big ξ = (info (succK m)).seq.big ξ) (hrd : r.dom = .big (succK m))
    (hseq0 : (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre (succK m) r .zero .one) :
    ∀ n, LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hS := WNF.succK hm
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have hρS : Lt (.Xi m q) (succK m) := lt_transY hρ hKF hS hρK (WFY.K_lt_succK hm)
  -- `pre = []`
  have hpre : pre = [] := by
    refine Classical.byContradiction fun hne => ?_
    have hN : NFL (pre ++ [succK m]) := hsum ▸ nfl_summands hqF
    have hqe : q = oadd (ofSummands pre) (succK m) := eq_oadd_of_sum hqF hsum
    have hpreF := wnf_ofSummands (nfl_append_left hN)
    have h1 : Le (succK m) q := by rw [hqe]; exact le_oadd_right hpreF hS
    have h2 : q ≠ succK m := fun e => by
      have := congrArg List.length hsum
      rw [e] at this
      simp [succK, summands] at this
      cases pre with
      | nil => exact hne rfl
      | cons a l => simp at this
    have h3 : Lt (succK m) q := by
      rcases h1 with e | h
      · exact absurd e.symm h2
      · exact h
    exact not_lt_of_leY hqF hS (le_of_ne_gtY hqF hS hρ.xi.2.2.2.1) h3
  subst hpre
  have hlt : ltB (succK m) (.Xi m q) = false := by
    cases e : ltB (succK m) (.Xi m q) with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hρ hS hρS)
  have hne : succK m ≠ .Xi m q := fun e => by cases e
  have hr' : ∀ ξ, r.big ξ = oadd (.Psi .zero (succK m) .zero) ξ := fun ξ => by rw [hr]; rfl
  have hγ := gam_xi_Kp (τ := .Xi m q) hm hne hr'
  have hnat : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (xA .one [] .zero (oadd (.Psi .zero (succK m) .zero) (virtG m k))) := by
    intro k
    rw [hseq0, app_nat_big hrd hlt _ (Or.inl (startCut_noseed rfl)), ← hr', ← hγ k]
    have hcan : canonK (succK m) (.xi m) [] (succK m) = false := rfl
    have hout : outsideMode (.Xi m q) (succK m) (.xi m) [] (succK m) = true := by
      show (if succK m = (Gen.xi m).tgt?.getD (.Xi m q) then false else true) = true
      simp only [Gen.tgt?, Option.getD, hne, ↓reduceIte]
    show Tm.Xi m (if canonK (succK m) (.xi m) [] (succK m) then _ else
      if outsideMode (.Xi m q) (succK m) (.xi m) [] (succK m) then _ else _) = _
    rw [hcan, hout]
    rfl
  have hfr0 := fr_virt_nil hm
  refine fun n => lbi_floor_step ht hd hqs hsum (fun k => oadd (.Psi .zero (succK m) .zero) (virtG m k))
    (virtE_F hm) (virtE_lt hm) hnat n (lbi_virtE hm n) fun f hf => absurd hf (fun h => (hfr0 (n + 1)).2 f h)

/-- 底の場合（`Ξ_m(q)`、`q` 極限）の残り（`R = K_m`・`R = K_m⁺` の対角化を除く） -/
def FloorXiLimRest3 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) →
    ((∃ σ, dom R = .big σ ∧ ltB σ (.Xi m q) = false ∧ R ≠ .K m ∧ R ≠ succK m ∧
      ((info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq .zero .one ∨
       (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (.shift (info R).seq) .zero .one)) ∨
     (∃ p, maxL (frB (.Xi m q) (.Xi m q)) = some p ∧ Lt (s0X (.Xi m q) m q).first p ∧
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p)) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest2_of (h : FloorXiLimRest3) : FloorXiLimRest2 := by
  intro m q pre R ht hq hsum hIH hc
  rcases hc with ⟨σ, hdR, hl, he⟩ | hins
  · by_cases hRK : R = .K m
    · subst hRK
      refine ladL_of_nat fun hd n => ?_
      rcases he with he | he
      · exact lbi_floor_diagK ht hd hq hsum (fun _ => rfl) rfl he n
      · exact lbi_floor_diagK (r := .shift (info (.K m)).seq) ht hd hq hsum (fun _ => rfl) rfl he n
    · by_cases hRS : R = succK m
      · subst hRS
        refine ladL_of_nat fun hd n => ?_
        rcases he with he | he
        · exact lbi_floor_diagKp ht hd hq hsum (fun _ => rfl) rfl he n
        · exact lbi_floor_diagKp (r := .shift (info (succK m)).seq) ht hd hq hsum (fun _ => rfl) rfl he n
      · exact h m q pre R ht hq hsum hIH (Or.inl ⟨σ, hdR, hl, hRK, hRS, he⟩)
  · exact h m q pre R ht hq hsum hIH (Or.inr hins)

/-- 全体の帰着（2026-11-22 時点の葉） -/
theorem ladderLB_of_leaves4 (hA : AdjCaseGen) (hD : DiagRestGen2) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp) (hFL : FloorXiLimRest3) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves3 hA hD hS hSA hSD hSI hSX hSM hFS (floorXiLimRest2_of hFL) hFM

end RTKA.Fund
