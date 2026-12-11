import Compact.FS.LadFloorDiag

/-! Ξ の種の厳密な戻り：`LBI Ξ_m(V) Ξ_m(V+1)`。

区間 `(Ξ_m(V), Ξ_m(V+1)]` の極小な元は、`Ξ_m(V+1)` 自身（底は `Ξ_m(V)` より大）か、鎖の頂点が
`Ξ_m(V+1)` の崩壊・Mahlo 型の項（押し込みで頂点は `V+1` 以下、`Ξ_m(V)` より大きいので `V+1`）で、0 番目は
`base(Ξ_m(V+1))[0] ≥ xcanon(V+1) = Ξ_m(V)` 以上。
種つきの列（種 `P = Ξ_m(V)`）の最初の区間はこれに含まれる。 -/

namespace RTKA.Fund

open Tm W

/-- Ξ の写しの一般形（正則項は極小なものだけ） -/
theorem lbi_xi_fbm {m : Nat} {B B' : Tm} (hy : WNF (.Xi m B)) (hy' : WNF (.Xi m B'))
    (hfr' : ∀ f, f ∈ fr (.K m) B' → Le f (.Xi m B))
    (hR : ∀ w, WNF w → ((∃ n q, w = .Xi n q) ∨ ∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero) →
      Lt (.Xi m B) w → Le w (.Xi m B') → MinOver (.Xi m B) w → Lt (.Xi m B) (base w))
    (hFB : XiFB m B B') : LBI (.Xi m B) (.Xi m B') := by
  have hm := hy.xi.1
  have hBF := hy.xi.2.1
  have hB'F := hy'.xi.2.1
  have hKF := WNF.K' hm
  have hy'K : Lt (.Xi m B') (.K m) := (lt_K_iffY hy' hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hy' hKF h2 hy'K
  rcases min_shape_xi hy hw hwp h1 hwK hmin with ⟨n, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl, -⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨n, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨n, q, rfl⟩) h1 h2 hmin)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2 hmin)
  · have hρF := hw.psi.piF
    have hyρ : Lt (.Xi m B) ρ := lt_transY hy hw hρF h1 (lt_psi_targetY hw)
    have hρK : Lt ρ (.K m) := by
      have a2 := (lt_K_iffY hw hm).mp hwK
      simp only [lev] at a2
      exact (lt_K_iffY hρF hm).mpr a2
    obtain ⟨q₀, hch⟩ := chain_of_min_xi hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρK (MinOver.tgt hw hmin)
    obtain ⟨hBq, hfrq, hb⟩ := chain_ineq_xi hch
    obtain ⟨hqF, hle⟩ := hb a hw
    obtain ⟨hq0F, r, hr, hqr⟩ := chain_arg_xi hch hρF
    obtain ⟨-, hρt⟩ := chain_le_top_xi hch hρF
    have hra : Lt r a := arg_lt_of_psi hw hr
    have hq0a : Lt q₀ a := lt_of_le_of_ltY hq0F (wnf_of_argR hρF hr) hw.psi.aF hqr hra
    have hyq : Lt (.Xi m B) (.Xi m q₀) := lt_of_lt_of_leY hy hρF hqF hyρ hρt
    have hq0B' : Le q₀ B' := by
      refine le_of_not_ltY hB'F hq0F fun hlt => ?_
      have hy'ρ := chain_push_xi hy hy' hfr' hch hρF hyρ hρK hlt
      have hB'a : Lt B' a := lt_transY hB'F hq0F hw.psi.aF hlt hq0a
      have hC : inC (.Xi m B') a (.Psi .zero ρ a) = true := by
        rw [inC_xi]
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
        refine Or.inr ⟨inC_of_fr_lt hB'F hKF hw hB'F hw.psi.aF hy'.xi.2.2.2.2 (Or.inr hwK) (Or.inr hB'a)
          (fun f hf => lt_of_le_of_ltY (hB'F.of_mem_subs (fr_spec hf).1) hy hw (hfr' f hf) h1), hB'a⟩
      exact not_lt_of_leY hw hy' h2 (coll_psiY hw _ hy' hC hy'ρ)
    have hBq' : Lt B q₀ := by
      rcases hBq with e | h
      · exfalso
        subst e
        exact not_lt_of_leY hρF hy hρt hyρ
      · exact h
    exact le_transY hy (fund_wnf (wnf_base_xi hqF) WNF.zero) (fund_wnf hw WNF.zero)
      (hFB q₀ hqF hBq' hq0B' hyq hfrq) hle

/-- `Ξ_m(V+1)` の底の 0 番目は `Ξ_m(V)` 以上 -/
theorem xi_le_floor_succ {m : Nat} {V : Tm} (hy : WNF (.Xi m V)) (hz : WNF (.Xi m (succT V))) :
    Le (.Xi m V) (fund (base (.Xi m (succT V))) .zero) := by
  have hVF := hy.xi.2.1
  have hV0 := hy.xi.2.2.1
  have h := xcanon_le_floor0 hz
  have hs : isSucc (succT V) = true := isSucc_succT V
  have h1 : succT V ≠ .one := fun e => by
    have := pred_succT hVF
    rw [e] at this
    exact hV0 this.symm
  have hc : xcanon (.Xi m (succT V)) m (succT V) = .Xi m V := by
    unfold xcanon
    rw [ite_eq_right h1, ite_eq_left hs, pred_succT hVF]
  rw [hc] at h
  exact h

/-- 種の厳密な戻り（Ξ の種）：`LBI Ξ_m(V) Ξ_m(V+1)` -/
theorem lbi_xi_succ {m : Nat} {V : Tm} (hy : WNF (.Xi m V)) (hz : WNF (.Xi m (succT V))) :
    LBI (.Xi m V) (.Xi m (succT V)) := by
  have hm := hy.xi.1
  have hVF := hy.xi.2.1
  have hKF := WNF.K' hm
  have hzK : Lt (.Xi m (succT V)) (.K m) := (lt_K_iffY hz hm).mpr (Nat.le_refl _)
  have hsF := succT_WNF hVF
  have hfl := xi_le_floor_succ hy hz
  have hb0F : WNF (fund (base (.Xi m (succT V))) .zero) := fund_wnf (wnf_base_xi hz) WNF.zero
  have hfrz : ∀ f, f ∈ fr (.K m) (succT V) → Le f (.Xi m V) := fun f hf => by
    rw [fr_succT] at hf
    exact Or.inr (FWOrder.k2x hy f hf)
  -- 頂点は `V + 1` だけ
  have hFB : XiFB m V (succT V) := by
    intro q₀ hq h1 h2 _ _
    have hq0F := hq.xi.2.1
    have e : q₀ = succT V := by
      rcases h2 with e | h2
      · exact e
      · exact absurd h2 (not_lt_of_leY hsF hq0F (succT_le_of_lt hVF hq0F h1))
    subst e
    exact hfl
  refine lbi_xi_fbm hy hz hfrz (fun w hw hreg h1 h2 hmin => ?_) hFB
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hz hKF h2 hzK
  rcases hreg with ⟨n, b, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩
  · -- `Ξ_n(b)`：`b < V` なら `b` に `Ξ_m(V)` 以上の前線（極小性に反する）、`b > V` なら `w = Ξ_m(V+1)`
    have hl : n = m := by
      have a1 := lev_le_of_lt_gen h1
      have a2 := (lt_K_iffY hw hm).mp hwK
      simp only [lev] at a1 a2
      omega
    subst hl
    have hbF := hw.xi.2.1
    have hne : V ≠ b := fun e => by rw [e] at h1; exact Lt.irrefl _ h1
    rcases (ff_xiY hy hw hne).mp h1 with ⟨hVb, hfV⟩ | ⟨-, f, hf, hnf⟩
    · rcases succT_le_of_lt hVF hbF hVb with e | hlt
      · rw [← e]
        exact lt_of_le_of_ltY hy hb0F (wnf_base_xi hz) hfl (fund_zero_lt (wnf_base_xi hz) (by intro e; cases e))
      · exfalso
        have hne' : succT V ≠ b := fun e => by rw [e] at hlt; exact Lt.irrefl _ hlt
        have hzw : Lt (.Xi n (succT V)) (.Xi n b) := (ff_xiY hz hw hne').mpr (Or.inl ⟨hlt, fun f hf => by
          rw [fr_succT] at hf
          exact hfV f hf⟩)
        exact not_lt_of_leY hw hz h2 hzw
    · exfalso
      have hfs : f ∈ subs (.Xi n b) := subs_xi (fr_spec hf).1
      have hfne : f ≠ .Xi n b := ne_of_size_lt (by
        have := size_le_of_mem_subs (fr_spec hf).1
        simp only [Tm.size]
        omega)
      exact hnf (hmin f hfs hfne (FWOrder.k2x hw f hf))
  · -- Mahlo 型：鎖の頂点は `V + 1`
    have hwt : IsTgt (.Psi s ρ a) := Or.inr (Or.inr ⟨s, ρ, a, rfl, hs⟩)
    obtain ⟨q₀, hch⟩ := chain_of_min_xi hy _ (.Psi s ρ a) (Nat.le_refl _) hw hwt h1 hwK hmin
    obtain ⟨hVq, -, hb⟩ := chain_ineq_xi hch
    have hbw := wnf_base_psi hw hs
    obtain ⟨hqF, hle⟩ := hb (sc a) hbw
    obtain ⟨-, hwt'⟩ := chain_le_top_xi hch hw
    have hq0F := hqF.xi.2.1
    have hVq' : Lt V q₀ := by
      rcases hVq with e | h
      · exfalso
        subst e
        exact not_lt_of_leY hw hy hwt' h1
      · exact h
    have hq0z : Le q₀ (succT V) := by
      refine le_of_not_ltY hsF hq0F fun hlt => ?_
      exact not_lt_of_leY hw hz h2 (chain_push_xi hy hz hfrz hch hw h1 hwK hlt)
    have e : q₀ = succT V := by
      rcases hq0z with e | h'
      · exact e
      · exact absurd h' (not_lt_of_leY hsF hq0F (succT_le_of_lt hVF hq0F hVq'))
    subst e
    have h0 := le_transY hy hb0F (fund_wnf hbw WNF.zero) hfl hle
    exact lt_of_le_of_ltY hy (fund_wnf hbw WNF.zero) hbw h0 (fund_zero_lt hbw (by intro e; cases e))

/-! ### 塔の始点が種の `K_m` への対角化（生成関数 Ξ、内側の型） -/

theorem argOf_xi_KP {τ c P γ : Tm} {m : Nat} {pre : List Tm} {R : Tm} {r : SeqD} :
    argOf τ (.K m) (.xi m) pre R r c P γ = xA c pre .zero (r.big γ) := by
  unfold argOf
  simp only [canonK, outsideMode, seedOut, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem gam_xi_KP0 {τ c P : Tm} {m : Nat} {pre : List Tm} {R : Tm} {r : SeqD} :
    gam τ (.K m) (.xi m) pre R r c P 0 = P := by
  show (if canonK (.K m) (.xi m) pre R then _ else if outsideMode τ (.K m) (.xi m) pre R then _ else _) = _
  simp only [canonK, outsideMode, Bool.false_eq_true, ↓reduceIte]

theorem gam_xi_KP {τ c P : Tm} {m : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (k : Nat)
    (h0 : xA c pre .zero (r.big (gam τ (.K m) (.xi m) pre R r c P k)) ≠ .zero)
    (hle : leB (xA c pre .zero (r.big (gam τ (.K m) (.xi m) pre R r c P k))) (succK m) = true) :
    gam τ (.K m) (.xi m) pre R r c P (k + 1) =
      .Xi m (xA c pre .zero (r.big (gam τ (.K m) (.xi m) pre R r c P k))) := by
  have e1 : gam τ (.K m) (.xi m) pre R r c P (k + 1) =
      (let A := argOf τ (.K m) (.xi m) pre R r c P (gam τ (.K m) (.xi m) pre R r c P k)
       let cl := col (.K m) A k
       if ltB cl (Gen.ap (.xi m) A) && ltB (Gen.ap (.xi m) A) (.K m) then Gen.ap (.xi m) A else cl) := by
    show (if canonK (.K m) (.xi m) pre R then _ else if outsideMode τ (.K m) (.xi m) pre R then _ else _) = _
    simp only [canonK, outsideMode, Bool.false_eq_true, ↓reduceIte]
  rw [e1]
  simp only [argOf_xi_KP]
  rw [col_K_le h0 hle]
  show (if ltB (Tm.Xi m _) (Tm.Xi m _) && _ then _ else _) = _
  rw [ltB_self]
  rfl

/-- 塔の始点が種 `P = Ξ_m(·)` の `K_m` への対角化（生成関数 Ξ、調整なし）：`t[0] = Ξ_m(pre ⊕ P)`、
    `t[k+1] = Ξ_m(pre ⊕ t[k])`。最初の段の `LBI P t[0]` を仮定すれば、Ξ の写しの帰納法で全ての段 -/
theorem lbi_xi_seedK {t π P : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (ht : WNF t) (hd : dom t = .omega)
    (hseq0 : (info t).seq = .app π (.xi m) pre (.K m) r P .zero)
    (hr : ∀ ξ, r.big ξ = (info (.K m)).seq.big ξ) (hrd : r.dom = .big (.K m)) (hlt : ltB (.K m) π = false)
    (hpreN : NFL pre) (hpreK : ∀ s, s ∈ pre → Le (.K m) s) {b : Tm} (hPe : P = .Xi m b) (hPF : WNF P)
    (hgap : ∀ n f, f ∈ fr (.K m) (ofSummands pre) → Lt f ((info t).seq.nat n))
    (hL0 : LBI P ((info t).seq.nat 0)) :
    ∀ n, LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hm : 1 ≤ m := by rw [hPe] at hPF; exact hPF.xi.1
  have hKF := WNF.K' hm
  have hpreF := wnf_ofSummands hpreN
  have hI := seqI_dom_nat ht hd
  have htF : ∀ k, WNF ((info t).seq.nat k) := fun k => (hI.1.good k).1
  have hnat : ∀ k, (info t).seq.nat k =
      .Xi m (xA .zero pre .zero (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k))) := by
    intro k
    rw [hseq0, app_nat_big hrd hlt _ (Or.inl (startCut_noseed rfl)), argOf_xi_KP]
    rfl
  have htK : ∀ k, Lt ((info t).seq.nat k) (.K m) := fun k => by
    have hyk := htF k
    rw [hnat k] at hyk ⊢
    exact (lt_K_iffY hyk hm).mpr (Nat.le_refl _)
  have hγs : ∀ k, gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1) = (info t).seq.nat k := by
    intro k
    have hyk := htF k
    rw [hnat k] at hyk
    rw [gam_xi_KP k hyk.xi.2.2.1 (leB_iff.mpr hyk.xi.2.2.2.1), hnat k]
  -- 引数の列 `x_k = K_m[γ_k]`
  have hx0 : r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P 0) = P := by
    rw [gam_xi_KP0, hr]
    show oadd (base (.K m)) P = P
    rw [hPe] at hPF ⊢
    exact oadd_base_xi hPF
  have hxs : ∀ k, r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1)) = (info t).seq.nat k := by
    intro k
    rw [hγs k, hr]
    show oadd (base (.K m)) _ = _
    have hyk := htF k
    rw [hnat k] at hyk ⊢
    exact oadd_base_xi hyk
  have hxF : ∀ k, WNF (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k)) := by
    intro k
    cases k with
    | zero => rw [hx0]; exact hPF
    | succ k => rw [hxs k]; exact htF k
  have hA : ∀ k, xA .zero pre .zero (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k)) =
      oadd (ofSummands pre) (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k)) := by
    intro k
    unfold xA
    rw [zero_nsum _ (hxF k), zero_nsum _ (hxF k)]
  have hnat' : ∀ k, (info t).seq.nat k =
      .Xi m (oadd (ofSummands pre) (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k))) := by
    intro k
    rw [hnat k, hA k]
  -- `pre` の加数は `x_{k+1}` 以上
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1))) →
      Le u s := by
    intro k s hs u hu
    rw [hxs k] at hu
    have hyk := htF k
    rw [hnat' k] at hu hyk
    rw [summands_principal rfl, List.mem_singleton] at hu
    rw [hu]
    have hsF := (hpreN.1 s hs).1
    have hyK : Lt (.Xi m _) (.K m) := (lt_K_iffY hyk hm).mpr (Nat.le_refl _)
    exact Or.inr (lt_of_lt_of_leY hyk hKF hsF hyK (hpreK s hs))
  -- 引数の列は単調
  have hPK : Lt P (.K m) := by
    have := hPF
    rw [hPe] at this ⊢
    exact (lt_K_iffY this hm).mpr (Nat.le_refl _)
  have hxle : ∀ k, Le (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k))
      (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1))) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      have hy0 := htF 0
      rw [hnat' 0, hx0] at hy0
      rw [hnat' 0, hx0]
      have hPfr : P ∈ fr (.K m) P := by
        rw [hPe]
        exact mem_fr_self (Or.inl ⟨m, b, rfl⟩) (by rw [← hPe]; exact hPK)
      exact Or.inr (FWOrder.k2x hy0 P (fr_oadd_of_right hpreF hPF hPfr))
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact Or.inr (hI.1.good k).2.2
  -- 引数の段の区間の下界
  have hLx : ∀ k, LBI (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k))
      (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1))) := by
    intro k
    induction k with
    | zero =>
      rw [hx0, hxs 0]
      exact hL0
    | succ k ih =>
      rw [hxs k, hxs (k + 1)]
      have hy := htF k
      have hy' := htF (k + 1)
      rw [hnat' k] at hy
      rw [hnat' (k + 1)] at hy'
      have hL := lbi_oadd_pre hpreN (hxF _) (hxF _) (hxle k) (hge k) ih
      have hfr' : ∀ f, f ∈ fr (.K m) (oadd (ofSummands pre)
          (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1)))) →
          Le f (.Xi m (oadd (ofSummands pre) (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k)))) := by
        intro f hf
        rcases mem_fr_oadd hpreF (hxF _) hf with h | h
        · have := hgap k f h
          rw [hnat' k] at this
          exact Or.inr this
        · rw [hxs k, hnat' k] at h
          have hk := htK k
          rw [hnat' k] at hk
          exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, _, rfl⟩) hk h)
      have hR : RegLB (.Xi m (oadd (ofSummands pre) (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k))))
          (.Xi m (oadd (ofSummands pre) (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1))))) :=
        fun w hw hreg h1 h2 => by
          have := lt_base_of_interval ht hd k hw hreg (by rw [hnat' k]; exact h1) (by rw [hnat' (k + 1)]; exact h2)
          rwa [hnat' k] at this
      rw [hnat' k, hnat' (k + 1)]
      exact lbi_xi_coll floorXi_holds hy hy' hfr' hR hL
  intro n
  rw [← hxs n, ← hxs (n + 1)]
  exact hLx (n + 1)

/-- 底の場合（`q` 後者）で Ξ の生成の近似の場合の残り（`R = K_m` を除く） -/
def FloorXiSuccApp2 : Prop :=
  ∀ (m : Nat) q (pre : List Tm) R r s, WNF (.Psi .zero (.Xi m q) (sc q)) → q ≠ .one → isSucc q = true →
    splitPosD (.Xi m q) (info q).sums.dropLast = some (pre, R, r) → R ≠ .K m →
    mkApp (.Xi m q) (.xi m) pre R r (.Xi m (pred q)) .zero = some s →
    (info (.Psi .zero (.Xi m q) (sc q))).seq = s → SubLad (.Psi .zero (.Xi m q) (sc q)) → LadL s

theorem floorXiSuccApp_of (h : FloorXiSuccApp2) : FloorXiSuccApp := by
  intro m q pre R r s ht h1 hq hsp hm he hIH
  by_cases hRK : R = .K m
  · subst hRK
    have hρ := ht.psi.piF
    have hmm := hρ.xi.1
    have hqF := hρ.xi.2.1
    have hKF := WNF.K' hmm
    have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hmm).mpr (Nat.le_refl _)
    obtain ⟨⟨rest, hsum⟩, hr, -⟩ := split_pos hq hsp
    subst hr
    have hy₁ := wnf_xi_pred_of hρ hq h1
    have hPK : Lt (.Xi m (pred q)) (.K m) := (lt_K_iffY hy₁ hmm).mpr (Nat.le_refl _)
    rw [mkApp_xi (Or.inr (ltB_iff.mpr hPK))] at hm
    cases hm
    have hN : NFL (pre ++ .K m :: rest) := hsum ▸ nfl_summands hqF
    have hpreN := nfl_append_left hN
    have hpreF := wnf_ofSummands hpreN
    have hpreK : ∀ s, s ∈ pre → Le (.K m) s := fun s hs =>
      le_of_ne_gtY hKF (hpreN.1 s hs).1 (le_of_nfl_append hN s hs)
    have hlt : ltB (.K m) (.Xi m q) = false := by
      cases e : ltB (.K m) (.Xi m q) with
      | false => rfl
      | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hρ hKF hρK)
    rw [← he]
    refine ladL_of_nat fun hd => ?_
    have hgap : ∀ n f, f ∈ fr (.K m) (ofSummands pre) →
        Lt f ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) := fun n f hf => by
      obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp hf
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      exact floor_gap_fr ht hd n f ((mem_fr_iff hqF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    have hI := seqI_dom_nat ht hd
    have hz : WNF (.Xi m (succT (pred q))) := by rw [succT_pred hqF hq]; exact hρ
    have hL1 := lbi_xi_succ hy₁ hz
    rw [succT_pred hqF hq] at hL1
    have ht0 := (hI.1.good 0).1
    have ht0ρ : Le ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat 0) (.Xi m q) :=
      Or.inr (lt_transY ht0 ht hρ (hI.1.good 0).2.1 (lt_psi_targetY ht))
    have hL0 := LBI.mono ht0 hρ hL1 ht0ρ
    exact lbi_xi_seedK (t := .Psi .zero (.Xi m q) (sc q)) ht hd he (fun _ => rfl) rfl hlt hpreN hpreK rfl hy₁
      hgap hL0
  · exact h m q pre R r s ht h1 hq hsp hRK hm he hIH

/-- 底の場合（`q` 後者）の Ξ の生成の近似の残り：`R` が ω 型（種つきの素の近似）か、共終数が `Ξ_m(q)` 以上で
    `R ≠ K_m`（内側の対角化） -/
def FloorXiSuccApp3 : Prop :=
  ∀ (m : Nat) q (pre : List Tm) R, WNF (.Psi .zero (.Xi m q) (sc q)) → q ≠ .one → isSucc q = true →
    splitPosD (.Xi m q) (info q).sums.dropLast = some (pre, R, (info R).seq) → R ≠ .K m →
    (dom R = .omega ∨ ∃ σ, dom R = .big σ ∧ ltB σ (.Xi m q) = false) →
    (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq (.Xi m (pred q)) .zero →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiSuccApp2_of (h : FloorXiSuccApp3) : FloorXiSuccApp2 := by
  intro m q pre R r s ht h1 hq hsp hRK hm he hIH
  have hρ := ht.psi.piF
  have hmm := hρ.xi.1
  have hqF := hρ.xi.2.1
  obtain ⟨⟨rest, hsum⟩, hr, hπR⟩ := split_pos hq hsp
  subst hr
  have hy₁ := wnf_xi_pred_of hρ hq h1
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRN := (nfl_summands hqF).1 R hRm
  have hπRle : Le (.Xi m q) R := le_of_ne_gtY hρ hRN.1 (leB_iff.mp hπR)
  have hPR : Lt (.Xi m (pred q)) R := by
    refine lt_of_lt_of_leY hy₁ hρ hRN.1 ?_ hπRle
    have hpq := pred_lt hqF hq
    exact (ff_xiY hy₁ hρ (fun e => by rw [e] at hpq; exact Lt.irrefl _ hpq)).mpr (Or.inl ⟨hpq, fun f hf =>
      FWOrder.k2x hρ f (by
        have := fr_succT (.K m) (pred q)
        rw [succT_pred hqF hq] at this
        rw [this]
        exact hf)⟩)
  rw [mkApp_xi (Or.inr (ltB_iff.mpr hPR))] at hm
  cases hm
  have hR1 : R ≠ .one := fun e => by
    rw [e] at hPR
    exact absurd (lt_oneY hy₁ hPR) (by intro e'; cases e')
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  rw [← he]
  cases hdR : dom R with
  | zero => exact absurd hdR hd0
  | one => exact absurd hdR hd1
  | omega => exact h m q pre R ht h1 hq hsp hRK (Or.inl hdR) he hIH
  | big σ =>
    cases hl : ltB σ (.Xi m q) with
    | true =>
      refine ladL_of_not_omega ?_
      rw [he]
      have hd' : (info R).seq.dom = .big σ := hdR
      rw [app_dom_big_lt hd' hl]
      intro e
      cases e
    | false => exact h m q pre R ht h1 hq hsp hRK (Or.inr ⟨σ, hdR, hl⟩) he hIH

/-- `Ξ_m(K_m⁺)` の上の `K_m` 未満の区間には極小な元がない：`LBI Ξ_m(K_m⁺) y'`（`y' < K_m`） -/
theorem lbi_xi_top_K {m : Nat} {y' : Tm} (hm : 1 ≤ m) (hy'F : WNF y') (hy'K : Lt y' (.K m)) :
    LBI (.Xi m (succK m)) y' := by
  have hy := wnf_xiS hm
  have hKF := WNF.K' hm
  have hS := WNF.succK hm
  have hq0le : ∀ q₀, WNF (.Xi m q₀) → Le .zero q₀ → Le (succK m) q₀ → q₀ = succK m := fun q₀ hq _ h => by
    rcases h with e | h
    · exact e.symm
    · exact absurd h (not_lt_of_leY hq.xi.2.1 hS (le_of_ne_gtY hq.xi.2.1 hS hq.xi.2.2.2.1))
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  exfalso
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hy'F hKF h2 hy'K
  rcases min_shape_xi hy hw hwp h1 hwK hmin with ⟨n, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl, -⟩
  · have hl : n = m := by
      have a1 := lev_le_of_lt_gen h1
      have a2 := (lt_K_iffY hw hm).mp hwK
      simp only [lev] at a1 a2
      omega
    subst hl
    have hqF := hw.xi.2.1
    have hne : succK n ≠ q := fun e => by rw [e] at h1; exact Lt.irrefl _ h1
    rcases (ff_xiY hy hw hne).mp h1 with ⟨hlt, -⟩ | ⟨-, f, hf, hnf⟩
    · exact not_lt_of_leY hqF hS (le_of_ne_gtY hqF hS hw.xi.2.2.2.1) hlt
    · have hfs : f ∈ subs (.Xi n q) := subs_xi (fr_spec hf).1
      have hfne : f ≠ .Xi n q := ne_of_size_lt (by
        have := size_le_of_mem_subs (fr_spec hf).1
        simp only [Tm.size]
        omega)
      exact hnf (hmin f hfs hfne (FWOrder.k2x hw f hf))
  · have hwt : IsTgt (.Psi s ρ a) := Or.inr (Or.inr ⟨s, ρ, a, rfl, hs⟩)
    obtain ⟨q₀, hch⟩ := chain_of_min_xi hy _ (.Psi s ρ a) (Nat.le_refl _) hw hwt h1 hwK hmin
    obtain ⟨hVq, -, -⟩ := chain_ineq_xi hch
    obtain ⟨hqF, hwt'⟩ := chain_le_top_xi hch hw
    have e := hq0le q₀ hqF (zero_le _) hVq
    subst e
    exact not_lt_of_leY hw hy hwt' h1
  · have hρF := hw.psi.piF
    have hyρ : Lt (.Xi m (succK m)) ρ := lt_transY hy hw hρF h1 (lt_psi_targetY hw)
    have hρK : Lt ρ (.K m) := by
      have a2 := (lt_K_iffY hw hm).mp hwK
      simp only [lev] at a2
      exact (lt_K_iffY hρF hm).mpr a2
    obtain ⟨q₀, hch⟩ := chain_of_min_xi hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρK (MinOver.tgt hw hmin)
    obtain ⟨hVq, -, -⟩ := chain_ineq_xi hch
    obtain ⟨hqF, hρt⟩ := chain_le_top_xi hch hρF
    have e := hq0le q₀ hqF (zero_le _) hVq
    subst e
    exact not_lt_of_leY hρF hy hρt hyρ

/-- 全体の帰着（2026-11-22 時点の葉） -/
theorem ladderLB_of_leaves5 (hA : AdjCaseGen) (hD : DiagRestGen2) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp3) (hFL : FloorXiLimRest3) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves4 hA hD hS hSA hSD hSI hSX hSM (floorXiSuccApp_of (floorXiSuccApp2_of hFS)) hFL hFM

end RTKA.Fund
