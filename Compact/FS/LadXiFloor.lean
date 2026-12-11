import Compact.FS.LadDiagK

/-! Ξ の写しの一般形：引数の区間の下界の代わりに、鎖の頂点 `Ξ_m(q₀)`（`B < q₀ ≤ B'`）の床の下界を仮定する。

`Ξ_m(B)` の上の `K_m` 未満の極小な元は、正則項（`RegLB`）か、目標の鎖が `Ξ_m(q₀)` に着く崩壊で、0 番目は
`base(Ξ_m(q₀))[0]` 以上。種つきの列や底の列（引数が `q[n] + 1`）では引数の段の区間の下界が成り立たないが、
床の下界は最初の近似 `xcanon` から直接示せる（`floor_bound_shift`：`B` が `a` か `a + 1` で、`a` が
`q₀ - 1`・`q₀[0]` の降下列に乗る場合）。 -/

namespace RTKA.Fund

open Tm W

/-- 床の下界の仮定：区間 `(B, B']` の頂点 `q₀`（前線は `Ξ_m(B)` 未満、`Ξ_m(B) < Ξ_m(q₀)`）の底の 0 番目は
    `Ξ_m(B)` 以上 -/
def XiFB (m : Nat) (B B' : Tm) : Prop :=
  ∀ q₀, WNF (.Xi m q₀) → Lt B q₀ → Le q₀ B' → Lt (.Xi m B) (.Xi m q₀) →
    (∀ f, f ∈ fr (.K m) q₀ → Lt f (.Xi m B)) → Le (.Xi m B) (fund (base (.Xi m q₀)) .zero)

/-- Ξ の写しの一般形：床の下界の仮定 `XiFB` から `LBI Ξ_m(B) Ξ_m(B')` -/
theorem lbi_xi_fb {m : Nat} {B B' : Tm} (hy : WNF (.Xi m B)) (hy' : WNF (.Xi m B'))
    (hfr' : ∀ f, f ∈ fr (.K m) B' → Le f (.Xi m B)) (hR : RegLB (.Xi m B) (.Xi m B')) (hFB : XiFB m B B') :
    LBI (.Xi m B) (.Xi m B') := by
  have hm := hy.xi.1
  have hBF := hy.xi.2.1
  have hB'F := hy'.xi.2.1
  have hKF := WNF.K' hm
  have hy'K : Lt (.Xi m B') (.K m) := (lt_K_iffY hy' hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hy' hKF h2 hy'K
  rcases min_shape_xi hy hw hwp h1 hwK hmin with ⟨n, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl, -⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨n, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨n, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2)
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
    -- `q₀ ≤ B'`（押し込み）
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
    -- `B < q₀`
    have hBq' : Lt B q₀ := by
      rcases hBq with e | h
      · exfalso
        subst e
        exact not_lt_of_leY hρF hy hρt hyρ
      · exact h
    exact le_transY hy (fund_wnf (wnf_base_xi hqF) WNF.zero) (fund_wnf hw WNF.zero)
      (hFB q₀ hqF hBq' hq0B' hyq hfrq) hle

/-- 引数の区間の下界からの床の下界（`FloorXi`） -/
theorem xiFB_of_LBI {m : Nat} {B B' : Tm} (hy : WNF (.Xi m B)) (hB'F : WNF B') (hL : LBI B B') : XiFB m B B' :=
  fun q₀ hqF hBq hqB' _ hfrq =>
    floorXi_holds m B q₀ hy hqF hBq
      (descT_of_LBI ⟨q₀, hqF.xi.2.1⟩ (Or.inr hBq) (LBI.mono hqF.xi.2.1 hB'F hL hqB')) hfrq

/-- `Ξ_m(1)` は全ての `Ξ_m(p)` 以下 -/
theorem xi_one_le {m : Nat} {p : Tm} (hp : WNF (.Xi m p)) : Le (.Xi m .one) (.Xi m p) := by
  have hpF := hp.xi.2.1
  have hp0 := hp.xi.2.2.1
  by_cases h1 : p = .one
  · rw [h1]
    exact Or.inl rfl
  · have h1p : Lt .one p := by
      rcases succT_le_of_lt WNF.zero hpF (zero_lt hp0) with e | h
      · exact absurd e.symm h1
      · exact h
    exact Or.inr ((ff_xiY (wnf_xi_one hp.xi.1) hp (Ne.symm h1)).mpr
      (Or.inl ⟨h1p, fun f hf => by simp [fr] at hf⟩))

/-- 降下列からの Ξ の比較：`a ∈ D(V)` で、`B = a` か（`B = a + 1` かつ `a < V`）なら `Ξ_m(B) ≤ Ξ_m(V)` -/
theorem le_xi_shift {m : Nat} {a B V : Tm} (hy : WNF (.Xi m B)) (hV : WNF (.Xi m V)) (haF : WNF a)
    (hDV : DescT a V) (hB : B = a ∨ (B = succT a ∧ Lt a V)) : Le (.Xi m B) (.Xi m V) := by
  have hm := hy.xi.1
  have hBF := hy.xi.2.1
  have hB0 := hy.xi.2.2.1
  have hVF := hV.xi.2.1
  rcases hB with rfl | ⟨rfl, haV⟩
  · exact le_xi_of_descT hy ⟨V, hVF⟩ hV hDV
  · by_cases ha0 : a = .zero
    · subst ha0
      exact xi_one_le hV
    have hya : WNF (.Xi m a) := by
      have hs : isSucc (succT a) = true := isSucc_succT a
      have hC := inC_pred_self hBF hs hy.xi.2.2.2.2
      rw [pred_succT haF] at hC
      refine wnf_xi_mk hm haF ha0 ?_ hC
      exact ne_gt_of_le (le_transY haF hBF (WNF.succK hm) (Or.inr (lt_succT a))
        (le_of_ne_gtY hBF (WNF.succK hm) hy.xi.2.2.2.1))
    have h1 := le_xi_of_descT hya ⟨V, hVF⟩ hV hDV
    rcases succT_le_of_lt haF hVF haV with e | hlt
    · rw [e]
      exact Or.inl rfl
    · have hne : succT a ≠ V := fun e => by rw [e] at hlt; exact Lt.irrefl _ hlt
      refine Or.inr ((ff_xiY hy hV hne).mpr (Or.inl ⟨hlt, fun f hf => ?_⟩))
      rw [fr_succT] at hf
      exact lt_of_lt_of_leY (haF.of_mem_subs (fr_spec hf).1) hya hV (FWOrder.k2x hya f hf) h1

/-- 床の下界（ずれた降下列）：`B` が `a` か `a + 1` で、`a` が `q₀ - 1`（後者）・`q₀[0]`（極限）の降下列に乗り、
    `B < q₀` なら `Ξ_m(B) ≤ base(Ξ_m(q₀))[0]` -/
theorem floor_bound_shift {m : Nat} {a B q₀ : Tm} (hy : WNF (.Xi m B)) (hq : WNF (.Xi m q₀))
    (haF : WNF a) (hBa : B = a ∨ B = succT a) (hBq : Lt B q₀)
    (hDs : isSucc q₀ = true → DescT a (pred q₀)) (hDl : ¬ isSucc q₀ = true → DescT a (fund q₀ .zero)) :
    Le (.Xi m B) (fund (base (.Xi m q₀)) .zero) := by
  have hm := hq.xi.1
  have hqF := hq.xi.2.1
  have hq0 := hq.xi.2.2.1
  have hBF := hy.xi.2.1
  have hB0 := hy.xi.2.2.1
  have h := xcanon_le_floor0 hq
  have hbF : WNF (fund (base (.Xi m q₀)) .zero) := fund_wnf (wnf_base_xi hq) WNF.zero
  by_cases h1 : q₀ = .one
  · exfalso
    subst h1
    exact hB0 (lt_oneY hBF hBq)
  by_cases hs : isSucc q₀ = true
  · have hc' : xcanon (.Xi m q₀) m q₀ = .Xi m (pred q₀) := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_left hs]
    rw [hc'] at h
    have hy₁ := wnf_xi_pred_of hq hs h1
    have hpF := wnf_pred hqF
    have hD := hDs hs
    refine le_transY hy hy₁ hbF (le_xi_shift hy hy₁ haF hD ?_) h
    rcases hBa with e | e
    · exact Or.inl e
    · refine Or.inr ⟨e, ?_⟩
      rcases DescT.le haF hpF hD with e' | hlt
      · exfalso
        rw [e', succT_pred hqF hs] at e
        rw [e] at hBq
        exact Lt.irrefl _ hBq
      · exact hlt
  · -- 極限
    have ht := wnf_base_xi hq
    have hc : Chain (.Xi m q₀) (.Xi m q₀) := .refl _
    have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi m q₀) (sc q₀)) → u ≠ .Psi .zero (.Xi m q₀) (sc q₀) →
        SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
    obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
    obtain ⟨pre, R, hsum, hR1, -, -, hs0, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
    obtain ⟨-, -, -, -, hfF, -⟩ := o0.form _ o0.mem
    have hc' : xcanon (.Xi m q₀) m q₀ = (s0X (.Xi m q₀) m q₀).first := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_right hs]
    have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
    have hRm : R ∈ summands q₀ := by
      rw [hsum]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hRN := (nfl_summands hqF).1 R hRm
    have hRF := hRN.1
    have hR0 : R ≠ .zero := by
      intro e'
      have := hRN.2
      rw [e'] at this
      cases this
    have hRs : ¬ isSucc R = true := fun h' => by
      rw [isSucc_principal hRN.2] at h'
      exact hR1 (beq_iff_eq.mp h')
    have hdR : dom R = .omega ∨ ∃ σ, dom R = .big σ := by
      cases hd : dom R with
      | zero => exact absurd ((dom_eq_zero_iff hRF).mp hd) hR0
      | one => exact absurd ((dom_eq_one_iff hRF).mp hd) hRs
      | omega => exact Or.inl rfl
      | big σ => exact Or.inr ⟨σ, rfl⟩
    rw [hs0, app_xi_first hdR] at hfF
    rw [hc', hs0, app_xi_first hdR] at h
    have hx0F := fund_wnf hRF WNF.zero
    have hV : xA .one pre .zero (fund R .zero) = oadd (ofSummands pre) (succT (fund R .zero)) := by
      unfold xA
      rw [zero_nsum _ hx0F, nsum_one_left hx0F]
    have hfq : fund q₀ .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hqF hsum
    have hpreN : NFL pre := nfl_append_left hN
    have h1R : Lt .one R := one_lt_of_prin hRF hRN.2 hR1
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (succT (fund R .zero)) → Le u s := by
      intro s hs' u hu
      rw [summands_succT] at hu
      have hsF := (hpreN.1 s hs').1
      have hRs' : Le R s := le_of_ne_gtY hRF hsF (le_of_nfl_append (rest := []) hN s hs')
      rcases List.mem_append.mp hu with hu | hu
      · have huF := ((nfl_summands hx0F).1 u hu).1
        exact le_transY huF hRF hsF (le_transY huF hx0F hRF (summand_le hx0F hu) (fund_zero_le hRF)) hRs'
      · rw [List.mem_singleton] at hu
        subst hu
        exact le_transY WNF.one hRF hsF (Or.inr h1R) hRs'
    have hDV : DescT (fund q₀ .zero) (xA .one pre .zero (fund R .zero)) := by
      rw [hV, hfq]
      refine desc_oadd_pre hpreN ?_ (succT_WNF hx0F) hge
      refine .step ?_
      have e : fund (succT (fund R .zero)) .zero = fund R .zero := by
        rw [fund_eq, (dom_eq_one_iff (succT_WNF hx0F)).mpr (isSucc_succT _)]
        exact pred_succT hx0F
      rw [e]
      exact .refl
    have hVF := hfF.xi.2.1
    have hfqF := fund_wnf hqF WNF.zero
    have hD := hDl hs
    have hfqV : Lt (fund q₀ .zero) (xA .one pre .zero (fund R .zero)) := by
      rw [hV, hfq]
      exact oadd_lt_oadd (wnf_ofSummands hpreN) hx0F (succT_WNF hx0F) (lt_succT _)
    refine le_transY hy hfF hbF (le_xi_shift hy hfF haF (hD.trans hDV) ?_) h
    rcases hBa with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e, lt_of_le_of_ltY haF hfqF hVF (DescT.le haF hfqF hD) hfqV⟩

/-- 閉包による前線の評価（Ξ 版）：`x ∈ C(V, Ξ_m(V))` なら `x` の前線は `Ξ_m(V)` 未満 -/
theorem fr_lt_of_inC_xi {m : Nat} {V x : Tm} (hq : WNF (.Xi m V)) (hx : WNF x)
    (h : inC x V (.Xi m V) = true) : ∀ f, f ∈ fr (.K m) x → Lt f (.Xi m V) := by
  intro f hf
  have hm := hq.xi.1
  have hKF := WNF.K' hm
  have hqK : Lt (.Xi m V) (.K m) := (lt_K_iffY hq hm).mpr (Nat.le_refl _)
  have hfC := fr_of_inC (R := .K m) x
    (fun w hw hn hlt => hn (lt_transY (hx.of_mem_subs hw) hq hKF hlt hqK)) h f hf
  exact coll_xi0 hq f (hx.of_mem_subs (fr_spec hf).1) hfC (fr_spec hf).2

/-- `R ∈ C(V, Ξ_m(V))` なら、`R` の列（ω 型）の全ての項の前線は `Ξ_m(V)` 未満 -/
theorem seq_fr_lt_xi {m : Nat} {V R : Tm} (hq : WNF (.Xi m V)) (hR : WNF R) (hd : dom R = .omega)
    (hRC : inC R V (.Xi m V) = true) (n : Nat) :
    ∀ f, f ∈ fr (.K m) ((info R).seq.nat n) → Lt f (.Xi m V) :=
  fr_lt_of_inC_xi hq ((seqI_dom_nat hR hd).1.good n).1 ((seqI_dom_nat hR hd).1.ub _ _ n hq.xi.2.1 hq hRC)

/-! ### 上端による押し込み -/

/-- Ξ の押し込み（上端 `Q` 版）：`z` が `Q` 以上の頂点 `Ξ_m(q₀)` 未満で、引数が `Q` を越える崩壊の閉包に入るなら、
    `z` は鎖の全ての目標の下 -/
theorem chain_push_top {m : Nat} {A y z Q : Tm} (hyF : WNF y) (hzF : WNF z) (hQF : WNF Q)
    (hP1 : ∀ q₀, WNF (.Xi m q₀) → Le Q q₀ → Lt y (.Xi m q₀) → (∀ f, f ∈ fr (.K m) q₀ → Lt f y) →
      Lt z (.Xi m q₀))
    (hP2 : ∀ s κ g, WNF (.Psi s κ g) → Lt Q g → Lt y (.Psi s κ g) → Lt (.Psi s κ g) (.K m) →
      inC z g (.Psi s κ g) = true)
    {τ q₀ : Tm} (h : MChainXi m A y τ q₀) :
    WNF τ → Lt y τ → Lt τ (.K m) → Le Q q₀ → Lt z τ := by
  induction h with
  | @top q _ hfr =>
    intro hτ hyτ _ hQq
    exact hP1 q hτ hQq hyτ hfr
  | @step ζ κ c q₀ _ hκK hch ih =>
    intro hτ hyτ hτK hQq
    have hκF : WNF κ := hτ.psi.piF
    have hyκ : Lt y κ := lt_transY hyF hτ hκF hyτ (lt_psi_targetY hτ)
    have hzκ := ih hκF hyκ hκK hQq
    obtain ⟨hq0F, r, hr, hqr⟩ := chain_arg_xi hch hκF
    have hrF := wnf_of_argR hκF hr
    have hrc : Lt r c := arg_lt_of_psi hτ hr
    have hQc : Lt Q c := lt_of_le_of_ltY hQF hrF hτ.psi.aF (le_transY hQF hq0F hrF hQq hqr) hrc
    exact coll_psiY hτ z hzF (hP2 ζ κ c hτ hQc hyτ hτK) hzκ

/-- Ξ の写し（上端版）：`y = Ξ_m(B)` と `z`（`z < K_m`）の区間。上端 `Q` で押し込み、`(B, Q)` の頂点の床の下界を仮定 -/
theorem lbi_xi_top {m : Nat} {B z Q : Tm} (hy : WNF (.Xi m B)) (hzF : WNF z) (hQF : WNF Q) (hzK : Lt z (.K m))
    (hR : RegLB (.Xi m B) z)
    (hP1 : ∀ q₀, WNF (.Xi m q₀) → Le Q q₀ → Lt (.Xi m B) (.Xi m q₀) →
      (∀ f, f ∈ fr (.K m) q₀ → Lt f (.Xi m B)) → Lt z (.Xi m q₀))
    (hP2 : ∀ s κ g, WNF (.Psi s κ g) → Lt Q g → Lt (.Xi m B) (.Psi s κ g) → Lt (.Psi s κ g) (.K m) →
      inC z g (.Psi s κ g) = true)
    (hFB : ∀ q₀, WNF (.Xi m q₀) → Lt B q₀ → Lt q₀ Q → Lt (.Xi m B) (.Xi m q₀) →
      (∀ f, f ∈ fr (.K m) q₀ → Lt f (.Xi m B)) → Le (.Xi m B) (fund (base (.Xi m q₀)) .zero)) :
    LBI (.Xi m B) z := by
  have hm := hy.xi.1
  have hBF := hy.xi.2.1
  have hKF := WNF.K' hm
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwK : Lt w (.K m) := lt_of_le_of_ltY hw hzF hKF h2 hzK
  rcases min_shape_xi hy hw hwp h1 hwK hmin with ⟨n, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl, -⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨n, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨n, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2)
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
    -- `q₀ < Q`（押し込み）
    have hq0Q : Lt q₀ Q := by
      refine Classical.byContradiction fun hn => ?_
      have hQq : Le Q q₀ := le_of_not_ltY hq0F hQF hn
      have hzρ := chain_push_top hy hzF hQF (fun q₁ h₁ h₂ h₃ h₄ => hP1 q₁ h₁ h₂ h₃ h₄) hP2 hch hρF hyρ hρK hQq
      have hQa : Lt Q a := lt_of_le_of_ltY hQF hq0F hw.psi.aF hQq hq0a
      exact not_lt_of_leY hw hzF h2 (coll_psiY hw z hzF (hP2 .zero ρ a hw hQa h1 hwK) hzρ)
    -- `B < q₀`
    have hBq' : Lt B q₀ := by
      rcases hBq with e | h
      · exfalso
        subst e
        exact not_lt_of_leY hρF hy hρt hyρ
      · exact h
    exact le_transY hy (fund_wnf (wnf_base_xi hqF) WNF.zero) (fund_wnf hw WNF.zero)
      (hFB q₀ hqF hBq' hq0Q hyq hfrq) hle

end RTKA.Fund
