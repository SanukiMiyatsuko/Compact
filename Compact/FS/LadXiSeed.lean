import Compact.FS.LadXiSucc

/-! 種つきの Ξ の列の床の下界（種 `P = Ξ_m(V)`）。

列の引数が `A = H ⊕ (r ⊕ P)`、`A' = H ⊕ (r' ⊕ P)`（`r`・`r'` の加数は `K_m` 以上で前線は `P` 未満、`LBI r r'`）のとき、
鎖の頂点 `q₀ ∈ (A, A']`（`Ξ_m(A) < Ξ_m(q₀)`、`q₀` の前線は `Ξ_m(A)` 未満）の底 `base(Ξ_m(q₀))` の 0 番目は
`Ξ_m(A)` 以上（`xiFB_seed`）。
* `q₀` には `P` 以上の前線がある（`q₀ < V`）。
* `q₀` が後者なら `xcanon = Ξ_m(q₀ - 1)`。
* 極限なら底の列の定義の分岐で：最初の近似（`Ξ_m(q₀[0] + 1)` が種より大きいので `q₀[0]` に `P` 以上の前線があり、
  `LBI r r'` から `A ≤ q₀[0]`）、一つずらし（同じ議論で矛盾）、種の挿入（最後の加数の近似に種を足したものは
  自然な和の単調性で `A` 以上）。 -/

namespace RTKA.Fund

open Tm W

theorem nfl_snoc_lt {l : List Tm} {P : Tm} (hl : NFL l) (hPF : WNF P) (hPp : isPrincipal P = true)
    (hlP : ∀ u, u ∈ l → Lt P u) : NFL (l ++ [P]) :=
  nfl_append hl (nfl_of_wnf_principal hPF hPp) fun a b ha hb => by
    have hb' : b = P := by simpa using hb.symm
    subst hb'
    exact ne_gt_of_le (Or.inr (hlP a (List.mem_of_getLast? ha)))

/-- `r < w` で `w` の最後の加数が `P` 以上（`r` の加数は `P` より大）なら `r ⊕ P ≤ w` -/
theorem oadd_le_of_last {r w P : Tm} (hrF : WNF r) (hwF : WNF w) (hPF : WNF P) (hPp : isPrincipal P = true)
    (hrP : ∀ u, u ∈ summands r → Lt P u) (hrw : Lt r w)
    (hlast : ∀ u, (summands w).getLast? = some u → Le P u) : Le (oadd r P) w := by
  refine le_of_not_ltY hwF (wnf_oadd hrF hPF) fun hlt => ?_
  have hrN := nfl_summands hrF
  have hN := nfl_snoc_lt hrN hPF hPp hrP
  have hre : ofSummands (summands r) = r := ofSummands_summands r hrF
  have hP0 : P ≠ .zero := fun e => by rw [e] at hPp; cases hPp
  obtain ⟨W', hW'F, -, hW'P, hwe, hge⟩ := between_pre hN WNF.zero (zero_lt hP0) hwF
    (by rw [hre, oadd_zero]; exact Or.inr hrw) (by rw [hre]; exact hlt)
  have hsw : summands w = summands r ++ summands W' := by
    rw [hwe]
    exact summands_oadd_le hrN hW'F hge
  have hW'0 : W' ≠ .zero := fun e => by
    rw [e, hre, oadd_zero] at hwe
    rw [hwe] at hrw
    exact Lt.irrefl _ hrw
  obtain ⟨a, l, hsW'⟩ : ∃ a l, summands W' = a :: l := by
    cases h : summands W' with
    | nil => exact absurd (eq_zero_of_summands_nil h) hW'0
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, (a :: l).getLast? = some u := by
    cases h : (a :: l).getLast? with
    | none => simp at h
    | some u => exact ⟨u, rfl⟩
  have hu' : (summands w).getLast? = some u := by
    rw [hsw, hsW', List.getLast?_append, hu]
    rfl
  have huW : u ∈ summands W' := by rw [hsW']; exact List.mem_of_getLast? hu
  have huF := ((nfl_summands hW'F).1 u huW).1
  exact not_lt_of_leY hPF huF (hlast u hu')
    (lt_of_le_of_ltY huF hW'F hPF (summand_le hW'F huW) hW'P)

/-- 種 `Ξ_m(V)` の上の `Ω`：`Ξ_m(V) < Ω_e < K_m` なら `Ξ_m(V) ≤ e`（`e < Ξ_m(V)` なら `Ω_e ∈ C(V, Ξ_m(V))`） -/
theorem xi_hΩ {m : Nat} {V : Tm} (hP : WNF (.Xi m V)) :
    ∀ e, WNF (.Om e) → Lt (.Xi m V) (.Om e) → Lt (.Om e) (.K m) → Le (.Xi m V) e := by
  intro e hO h1 h2
  refine le_of_not_ltY hO.om.1 hP fun h => ?_
  have hC : inC (.Om e) V (.Xi m V) = true := by
    rw [inC_om]
    exact WFY.inC_of_ltY _ hO.om.1 hP h
  exact Lt.asymmY hP hO h1 (coll_xi0 hP _ hO hC h2)

/-- `K_m` 未満の `K_n` は `Ξ_m(V)` 以下 -/
theorem xi_hK {m : Nat} {V : Tm} (hP : WNF (.Xi m V)) :
    ∀ n, WNF (.K n) → Lt (.K n) (.K m) → Le (.K n) (.Xi m V) := fun n hK h => by
  have hm := hP.xi.1
  have := (lt_K_iffY hK hm).mp h
  simp only [lev] at this
  exact Or.inr (K_lt_xi hP this)

/-- `Ξ_m(V) ≤ x < K_m` なら `x` に `Ξ_m(V)` 以上の前線がある -/
theorem front_ge_xi {m : Nat} {V x : Tm} (hP : WNF (.Xi m V)) (hx : WNF x) (h1 : Le (.Xi m V) x)
    (h2 : Lt x (.K m)) : ∃ f, f ∈ fr (.K m) x ∧ Le (.Xi m V) f := by
  have hm := hP.xi.1
  have hKF := WNF.K' hm
  have hPK : Lt (.Xi m V) (.K m) := (lt_K_iffY hP hm).mpr (Nat.le_refl _)
  have hPn : (∃ m' a, Tm.Xi m V = .Xi m' a) ∨ ∃ s q a, Tm.Xi m V = .Psi s q a := Or.inl ⟨m, V, rfl⟩
  rcases h1 with e | hlt
  · subst e
    exact ⟨_, mem_fr_self hPn hPK, Or.inl rfl⟩
  · have hx0 : x ≠ .zero := fun e => by rw [e] at hlt; exact not_lt_zero _ hlt
    obtain ⟨u, rest, hs⟩ : ∃ u rest, summands x = u :: rest := by
      cases h : summands x with
      | nil => exact absurd (eq_zero_of_summands_nil h) hx0
      | cons u rest => exact ⟨u, rest, rfl⟩
    have hum : u ∈ summands x := by rw [hs]; exact List.mem_cons_self
    have huN := (nfl_summands hx).1 u hum
    have hPu : Le (.Xi m V) u := le_head_of_prin_lt hP rfl hx hs hlt
    have huK : Lt u (.K m) := lt_of_le_of_ltY huN.1 hx hKF (summand_le hx hum) h2
    have hsub : ∀ f, f ∈ fr (.K m) u → f ∈ fr (.K m) x := fun f hf => (mem_fr_iff hx).mpr ⟨u, hum, hf⟩
    rcases hPu with e | hPu
    · rw [← e] at hsub
      exact ⟨_, hsub _ (mem_fr_self hPn hPK), Or.inl rfl⟩
    · obtain ⟨f, hf, hPf⟩ := front_ge_of_between hKF hP hPn hPK (xi_hΩ hP) (xi_hK hP) u huN.1 huN.2 hPu huK
      exact ⟨f, hsub f hf, hPf⟩

/-- `x < K_m` の前線が全て `Ξ_m(B)` 未満なら `x < Ξ_m(B)` -/
theorem lt_xi_of_frK {m : Nat} {B x : Tm} (hy : WNF (.Xi m B)) (hx : WNF x) (hxK : Lt x (.K m))
    (hfr : ∀ f, f ∈ fr (.K m) x → Lt f (.Xi m B)) : Lt x (.Xi m B) := by
  have hm := hy.xi.1
  have hKF := WNF.K' hm
  have hBF := hy.xi.2.1
  have hyK : Lt (.Xi m B) (.K m) := (lt_K_iffY hy hm).mpr (Nat.le_refl _)
  have hC : inC x B (.Xi m B) = true :=
    inC_of_fr_lt hx hKF hy hBF hBF (WFY.inC_of_ltY B hx hKF hxK) (Or.inr hyK) (Or.inl rfl) hfr
  exact coll_xi0 hy x hx hC hxK

/-- 崩壊 `Ψ^0_π(X)` の big 型の列の項は主要項 -/
theorem prin_big_psi0 {π X σ ξ : Tm} (hd : dom (.Psi .zero π X) = .big σ) :
    isPrincipal ((info (.Psi .zero π X)).seq.big ξ) = true := by
  have hdom : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [info_seq_psi0] at hdom ⊢
  have hC : (cs π X).isC2 = true := cseq_isC2 π (info π).fam X (info X).sums
  generalize cs π X = s at hdom hC ⊢
  cases s with
  | app τ g pre R r P c => exact gen_ap_principal _ _
  | shift s =>
    cases s with
    | app τ g pre R r P c => exact gen_ap_principal _ _
    | _ => simp [SeqD.isC2] at hC
  | none => simp [SeqD.dom] at hdom
  | tower G => simp [SeqD.dom] at hdom
  | mul B k => simp [SeqD.dom] at hdom
  | _ => simp [SeqD.isC2] at hC

/-- 主要項 `R`（`K_m < R < K_m⁺`）は `K_m⁺` への崩壊で、`K_m` を真の部分項に持つ -/
theorem between_K_succK {m : Nat} {R : Tm} (hm : 1 ≤ m) (hR : WNF R) (hRp : isPrincipal R = true)
    (h1 : Lt (.K m) R) (h2 : Lt R (succK m)) :
    (∃ Y, R = .Psi .zero (succK m) Y) ∧ Tm.K m ∈ subs R ∧ Tm.K m ≠ R := by
  have hKF := WNF.K' hm
  have hne : Tm.K m ≠ R := fun e => by rw [e] at h1; exact Lt.irrefl _ h1
  have hex : ∃ Y, R = .Psi .zero (succK m) Y := by
    cases R with
    | zero => cases hRp
    | plus a b => cases hRp
    | one => exact absurd (lt_oneY hKF h1) (by intro e; cases e)
    | K n =>
      exfalso
      have a1 := (lt_K_iffY hKF (by have := lev_le_of_lt_gen h1; simp [lev] at this; omega)).mp h1
      have a2 := WFY.K_le_succK (Or.inr h2)
      simp only [lev] at a1
      have a3 : m < n := by
        rcases Nat.lt_or_ge m n with h | h
        · exact h
        · exfalso
          have : lev (Tm.K m) ≤ lev (Tm.K n) := lev_le_of_lt_gen h1
          simp only [lev] at this
          have e : n = m := by omega
          subst e
          exact Lt.irrefl _ h1
      omega
    | Om c => exact absurd h1 (Lt.asymmY hR hKF (WFY.om_lt_succK hm hR h2))
    | Xi n q => exact absurd h1 (Lt.asymmY hR hKF (WFY.xi_le_succK hm hR (Or.inr h2)))
    | Psi s κ Y =>
      obtain ⟨e1, e2⟩ := WFY.psi_lt_succK hm hR h2 (Lt.asymmY hKF hR h1)
      subst e1 e2
      exact ⟨Y, rfl⟩
  obtain ⟨Y, rfl⟩ := hex
  refine ⟨⟨Y, rfl⟩, ?_, hne⟩
  show Tm.K m ∈ subs (.Psi .zero (.Om (.plus (.K m) .one)) Y)
  simp [subs]

/-! ### 加数の並びの比較 -/

/-- `G < x < G ⊕ P`（`G` の加数は `P` より大）なら `x` には `P` 未満の加数がある -/
theorem small_summand_of_between {G x P : Tm} (hGF : WNF G) (hxF : WNF x) (hPF : WNF P)
    (hPp : isPrincipal P = true) (hGP : ∀ u, u ∈ summands G → Lt P u) (h1 : Lt G x) (h2 : Lt x (oadd G P)) :
    ∃ a, a ∈ summands x ∧ Lt a P := by
  have hGN := nfl_summands hGF
  have hN := nfl_snoc_lt hGN hPF hPp hGP
  have hGe : ofSummands (summands G) = G := ofSummands_summands G hGF
  have hP0 : P ≠ .zero := fun e => by rw [e] at hPp; cases hPp
  obtain ⟨W', hW'F, -, hW'P, hwe, hge⟩ := between_pre hN WNF.zero (zero_lt hP0) hxF
    (by rw [hGe, oadd_zero]; exact Or.inr h1) (by rw [hGe]; exact h2)
  have hW'0 : W' ≠ .zero := fun e => by
    rw [e, hGe, oadd_zero] at hwe
    rw [hwe] at h1
    exact Lt.irrefl _ h1
  obtain ⟨a, l, hsW'⟩ : ∃ a l, summands W' = a :: l := by
    cases hc : summands W' with
    | nil => exact absurd (eq_zero_of_summands_nil hc) hW'0
    | cons a l => exact ⟨a, l, rfl⟩
  have haW : a ∈ summands W' := by rw [hsW']; exact List.mem_cons_self
  have hsx : summands x = summands G ++ summands W' := by rw [hwe]; exact summands_oadd_le hGN hW'F hge
  have haF := ((nfl_summands hW'F).1 a haW).1
  exact ⟨a, by rw [hsx]; exact List.mem_append_right _ haW,
    lt_of_le_of_ltY haF hW'F hPF (summand_le hW'F haW) hW'P⟩

/-- `G < G'`（加数は `P` より大）なら `G ⊕ P < G'` -/
theorem oadd_lt_of_lt {G G' P : Tm} (hGF : WNF G) (hG'F : WNF G') (hPF : WNF P) (hPp : isPrincipal P = true)
    (hGP : ∀ u, u ∈ summands G → Lt P u) (hG'P : ∀ u, u ∈ summands G' → Lt P u) (h : Lt G G') :
    Lt (oadd G P) G' := by
  rcases triY (wnf_oadd hGF hPF) hG'F with hlt | e | hlt
  · exact hlt
  · exfalso
    have hs := summands_oadd_le (nfl_summands hGF) hPF (fun s hs u hu => by
      rw [summands_principal hPp, List.mem_singleton] at hu
      rw [hu]
      exact Or.inr (hGP s hs))
    rw [ofSummands_summands G hGF, summands_principal hPp] at hs
    have hPm : P ∈ summands G' := by
      rw [← e, hs]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    exact Lt.irrefl _ (hG'P P hPm)
  · exfalso
    obtain ⟨a, ha, haP⟩ := small_summand_of_between hGF hG'F hPF hPp hGP h hlt
    exact Lt.asymmY hPF ((nfl_summands hG'F).1 a ha).1 (hG'P a ha) haP

/-- `x < G' ⊕ P` で `x` の加数が全て `P` より大なら `x ≤ G'` -/
theorem le_of_lt_oadd_big {G' x P : Tm} (hG'F : WNF G') (hxF : WNF x) (hPF : WNF P) (hPp : isPrincipal P = true)
    (hG'P : ∀ u, u ∈ summands G' → Lt P u) (hxP : ∀ u, u ∈ summands x → Lt P u) (h : Lt x (oadd G' P)) :
    Le x G' := by
  refine le_of_not_ltY hG'F hxF fun hlt => ?_
  obtain ⟨a, ha, haP⟩ := small_summand_of_between hG'F hxF hPF hPp hG'P hlt h
  exact Lt.asymmY hPF ((nfl_summands hxF).1 a ha).1 (hxP a ha) haP

/-- 和 `G ⊕ W` の 0 番目は `G` 以上 -/
theorem le_fund_oadd {G W : Tm} (hGF : WNF G) (hWF : WNF W) (hW0 : W ≠ .zero)
    (hge : ∀ s, s ∈ summands G → ∀ u, u ∈ summands W → Le u s) : Le G (fund (oadd G W) .zero) := by
  have e := fund_oadd_pre (nfl_summands hGF) hWF hW0 hge
  rw [ofSummands_summands G hGF] at e
  rw [e]
  exact le_oadd_left hGF (fund_wnf hWF WNF.zero)

/-- 主要項を足した和の最後の加数はその主要項 -/
theorem getLast_oadd_prin {b ξ : Tm} (hb : WNF b) (hξ : WNF ξ) (hξp : isPrincipal ξ = true) :
    (summands (oadd b ξ)).getLast? = some ξ := by
  have hs : summands ξ = [ξ] := summands_principal hξp
  rw [summands_oadd hs (nfl_principal (nfl_summands hb)) (nfl_principal (nfl_summands hξ)), hs]
  simp

/-- 閾値より大きい加数の並び `ys` の後に、閾値以下で始まる並び `zs` が続くなら、`splitGtD` は `ys` の最後で分ける -/
theorem splitGtD_append {th : Tm} {ys zs : DL} (hne : ys ≠ []) (hys : ∀ q, q ∈ ys → ltB th q.1 = true)
    (hzs : ∀ q tl, zs = q :: tl → ltB th q.1 = false) :
    splitGtD th (ys ++ zs) = some (ys.dropLast.map Prod.fst, (ys.getLast hne).1, (ys.getLast hne).2) := by
  have hT : (ys ++ zs).takeWhile (fun s => ltB th s.1) = ys := by
    rw [List.takeWhile_append_of_pos (p := fun s => ltB th s.1) (fun a ha => hys a ha)]
    cases zs with
    | nil => simp
    | cons q tl =>
      rw [List.takeWhile_cons_of_neg (by simp [hzs q tl rfl]), List.append_nil]
  unfold splitGtD
  rw [hT, List.getLast?_eq_some_getLast hne]

/-- Ξ の生成で `outsideMode` が偽なら、共終数は `K` か目標そのもの -/
theorem outsideMode_xi {τ σ : Tm} {m : Nat} {pre : List Tm} {R : Tm}
    (h : outsideMode τ σ (.xi m) pre R = false) : (∃ n, σ = .K n) ∨ σ = τ := by
  by_cases hK : ∃ n, σ = .K n
  · exact Or.inl hK
  · right
    have e : outsideMode τ σ (.xi m) pre R = if σ = τ then false else true := by
      cases σ with
      | K n => exact absurd ⟨n, rfl⟩ hK
      | _ => rfl
    rw [e] at h
    rcases Classical.em (σ = τ) with e' | e'
    · exact e'
    · rw [ite_eq_right e'] at h
      cases h

/-- 底の列の種の挿入（`vTail`）の 0 番目：`Ξ_m(pre ⊕ (p # R[0]))` か、内側の対角化の `Ξ_m(pre ⊕ R[p])` -/
theorem vtail_form {m : Nat} {q₀ p₀ : Tm} {pre₂ : List Tm} {R₂ : Tm}
    (hsp : splitGtD p₀ (info q₀).sums = some (pre₂, R₂, (info R₂).seq)) (hpR : ltB p₀ R₂ = true)
    (hdR : dom R₂ = .omega ∨ ∃ σ, dom R₂ = .big σ) :
    (vTail (.Xi m q₀) m q₀ p₀).first = .Xi m (xA .zero pre₂ p₀ (fund R₂ .zero)) ∨
    ∃ σ, dom R₂ = .big σ ∧ ltB σ (.Xi m q₀) = false ∧ ((∃ n, σ = .K n) ∨ σ = .Xi m q₀) ∧
      (vTail (.Xi m q₀) m q₀ p₀).first = .Xi m (xA .zero pre₂ .zero ((info R₂).seq.big p₀)) := by
  have hv : vTail (.Xi m q₀) m q₀ p₀ = .app (.Xi m q₀) (.xi m) pre₂ R₂ (info R₂).seq p₀ .zero := by
    unfold vTail
    rw [hsp]
    dsimp only
    rw [mkApp_xi (Or.inr hpR)]
  rw [hv]
  rcases hdR with hd | ⟨σ, hd⟩
  · left
    have hd' : (info R₂).seq.dom = .omega := hd
    have hf : fund R₂ .zero = (info R₂).seq.nat 0 := by
      unfold fund
      simp only [hd']
      rfl
    have hdA : (SeqD.app (.Xi m q₀) (.xi m) pre₂ R₂ (info R₂).seq p₀ .zero).dom = .omega := by
      simp only [SeqD.dom, hd']
    rw [first_of_nat hdA, hf]
    simp only [SeqD.nat, hd']
    rfl
  · have hd' : (info R₂).seq.dom = .big σ := hd
    have hf : fund R₂ .zero = (info R₂).seq.big .zero := by
      unfold fund
      simp only [hd']
      split <;> rfl
    by_cases hlt : ltB σ (.Xi m q₀) = true
    · left
      have hdA : (SeqD.app (.Xi m q₀) (.xi m) pre₂ R₂ (info R₂).seq p₀ .zero).dom = .big σ := by
        simp only [SeqD.dom, hd', hlt, ↓reduceIte]
      rw [first_of_big hdA, hf]
      rfl
    · have hlt' : ltB σ (.Xi m q₀) = false := by simpa using hlt
      have hdA : (SeqD.app (.Xi m q₀) (.xi m) pre₂ R₂ (info R₂).seq p₀ .zero).dom = .omega := by
        simp only [SeqD.dom, hd', hlt', Bool.false_eq_true, ↓reduceIte]
      rw [first_of_nat hdA]
      have hcan : canonK σ (.xi m) pre₂ R₂ = false := by
        unfold canonK
        split <;> first | rfl | (rename_i h; cases h)
      have hsc : startCut (.Xi m q₀) σ (.xi m) pre₂ R₂ (info R₂).seq .zero p₀ = false := startCut_noseed rfl
      by_cases hout : outsideMode (.Xi m q₀) σ (.xi m) pre₂ R₂ = true
      · left
        have hg0 : gam (.Xi m q₀) σ (.xi m) pre₂ R₂ (info R₂).seq .zero p₀ 0 = .zero := by
          simp only [gam, hcan, hout, Bool.false_eq_true, ↓reduceIte, seedOut]
          split <;> rfl
        simp only [SeqD.nat, hd', hlt', Bool.false_eq_true, ↓reduceIte, hg0, argOf, hcan, hout, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
        rw [hf]
        rfl
      · right
        have hout' : outsideMode (.Xi m q₀) σ (.xi m) pre₂ R₂ = false := by simpa using hout
        have hg0 : gam (.Xi m q₀) σ (.xi m) pre₂ R₂ (info R₂).seq .zero p₀ 0 = p₀ := by
          simp only [gam, hcan, hout', Bool.false_eq_true, ↓reduceIte, seedOut]
          split <;> rfl
        refine ⟨σ, hd, hlt', outsideMode_xi hout', ?_⟩
        simp only [SeqD.nat, hd', hlt', Bool.false_eq_true, ↓reduceIte, hg0, argOf, hcan, hout', seedOut, hsc, seedN_of_cut hsc, and_false,
          Bool.false_and]
        rfl

/-! ### 種つきの Ξ の床の下界 -/

/-- 種つきの Ξ の床の下界（一般の種 `P`）：`B = G ⊕ P`、`B' = G' ⊕ P`。種の仮定は「`V` 未満で前線が `P` 未満の引数の `Ξ_m` は `P` 未満」・「`P` 以上の項は `P` 以上の前線を持つ」。`G`・`G'` の加数は `K_m` 以上、`G` の前線は
    `P` 未満、`LBI G G'`、`G ≤ G'`、`B' < V`、種の厳密な戻り `LBI P Ξ_m(B)` -/
theorem xiFB_seed_gen {m : Nat} {G G' V P : Tm} (hP : WNF P) (hPp : isPrincipal P = true)
    (hPn : (∃ m' a, P = .Xi m' a) ∨ ∃ s q a, P = .Psi s q a) (hPK : Lt P (.K m)) (hm : 1 ≤ m) (hVF : WNF V) (hVS : Le V (succK m))
    (hprot : ∀ x, WNF (.Xi m x) → Lt x V → (∀ f, f ∈ fr (.K m) x → Lt f P) → Lt (.Xi m x) P)
    (hfge : ∀ x, WNF x → Le P x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le P f)
    (hy : WNF (.Xi m (oadd G P))) (hy' : WNF (.Xi m (oadd G' P)))
    (hGF : WNF G) (hG'F : WNF G')
    (hGK : ∀ u, u ∈ summands G → Le (.K m) u) (hG'K : ∀ u, u ∈ summands G' → Le (.K m) u)
    (hGfr : ∀ f, f ∈ fr (.K m) G → Lt f P)
    (hL : LBI G G') (hGG : Le G G') (hV : Lt (oadd G' P) V)
    (hSR : LBI P (.Xi m (oadd G P))) :
    XiFB m (oadd G P) (oadd G' P) := by
  intro q₀ hq hBq hqB' hyq hfrq
  have hKF := WNF.K' hm
  have hq0F := hq.xi.2.1
  have hq0 := hq.xi.2.2.1
  have hBF := hy.xi.2.1
  have hB'F := hy'.xi.2.1
  have hP0 : P ≠ .zero := fun e => by rw [e] at hPp; cases hPp
  have hGP : ∀ u, u ∈ summands G → Lt P u := fun u hu =>
    lt_of_lt_of_leY hP hKF ((nfl_summands hGF).1 u hu).1 hPK (hGK u hu)
  have hG'P : ∀ u, u ∈ summands G' → Lt P u := fun u hu =>
    lt_of_lt_of_leY hP hKF ((nfl_summands hG'F).1 u hu).1 hPK (hG'K u hu)
  have hGN := nfl_summands hGF
  have hGe : ofSummands (summands G) = G := ofSummands_summands G hGF
  have hNG := nfl_snoc_lt hGN hP hPp hGP
  have hPfrP : P ∈ fr (.K m) P := mem_fr_self hPn hPK
  have hfrB : ∀ f, f ∈ fr (.K m) (oadd G P) → Le f P := fun f hf => by
    rcases mem_fr_oadd hGF hP hf with h | h
    · exact Or.inr (hGfr f h)
    · exact Or.inl (eq_of_mem_fr_node hPn hPK h)
  have hfrBy : ∀ {d : Tm}, WNF d → Lt P d → ∀ f, f ∈ fr (.K m) (oadd G P) → Lt f d :=
    fun hd hPd f hf => lt_of_le_of_ltY (hBF.of_mem_subs (fr_spec hf).1) hP hd (hfrB f hf) hPd
  have hPy : Lt P (.Xi m (oadd G P)) := FWOrder.k2x hy _ (fr_oadd_of_right hGF hP hPfrP)
  have hPq : Lt P (.Xi m q₀) := lt_transY hP hy hq hPy hyq
  have hq0V : Lt q₀ V := lt_of_le_of_ltY hq0F hB'F hVF hqB' hV
  -- `q₀` には `P` 以上の前線がある
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr (.K m) q₀ ∧ Le P f := by
    refine Classical.byContradiction fun hn => ?_
    have hall : ∀ f, f ∈ fr (.K m) q₀ → Lt f P := fun f hf => by
      have hfF := hq0F.of_mem_subs (fr_spec hf).1
      rcases triY hfF hP with h' | e | h'
      · exact h'
      · exact absurd ⟨f, hf, Or.inl e.symm⟩ hn
      · exact absurd ⟨f, hf, Or.inr h'⟩ hn
    exact Lt.asymmY hP hq hPq (hprot q₀ hq hq0V hall)
  have hf₀F : WNF f₀ := hq0F.of_mem_subs (fr_spec hf₀).1
  have hbF : WNF (fund (base (.Xi m q₀)) .zero) := fund_wnf (wnf_base_xi hq) WNF.zero
  have h1 : q₀ ≠ .one := fun e => by
    subst e
    exact hy.xi.2.2.1 (lt_oneY hBF hBq)
  by_cases hs : isSucc q₀ = true
  · -- 後者：`xcanon = Ξ_m(q₀ - 1)`
    have hc' : xcanon (.Xi m q₀) m q₀ = .Xi m (pred q₀) := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_left hs]
    have h := xcanon_le_floor0 hq
    rw [hc'] at h
    have hy₁ := wnf_xi_pred_of hq hs h1
    have hpF := wnf_pred hq0F
    have hBp : Le (oadd G P) (pred q₀) :=
      le_of_lt_succT hBF hpF (by rw [succT_pred hq0F hs]; exact hBq)
    have hfp : f₀ ∈ fr (.K m) (pred q₀) := by
      have e := fr_succT (.K m) (pred q₀)
      rw [succT_pred hq0F hs] at e
      rw [← e]
      exact hf₀
    have hPp1 : Lt P (.Xi m (pred q₀)) :=
      lt_of_le_of_ltY hP hf₀F hy₁ hPf₀ (FWOrder.k2x hy₁ f₀ hfp)
    exact le_transY hy hy₁ hbF (le_xi_of_fr hy hy₁ hBp (hfrBy hy₁ hPp1)) h
  · -- 極限
    have ht := wnf_base_xi hq
    have hc : Chain (.Xi m q₀) (.Xi m q₀) := .refl _
    have hIS : ∀ u, u ∈ subs (.Psi .zero (.Xi m q₀) (sc q₀)) → u ≠ .Psi .zero (.Xi m q₀) (sc q₀) →
        SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
    obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIS hc
    obtain ⟨pre, R, hsum, hR1, -, -, hs0, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
    obtain ⟨-, -, -, -, hsF1, -⟩ := o0.form _ o0.mem
    have hc' : xcanon (.Xi m q₀) m q₀ = (s0X (.Xi m q₀) m q₀).first := by
      unfold xcanon
      rw [ite_eq_right h1, ite_eq_right hs]
    have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hq0F
    have hRm : R ∈ summands q₀ := by
      rw [hsum]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hRN := (nfl_summands hq0F).1 R hRm
    have hRF := hRN.1
    have hR0 : R ≠ .zero := fun e' => by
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
    have hx0F := fund_wnf hRF WNF.zero
    have hpreN : NFL pre := nfl_append_left hN
    have hfq : fund q₀ .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hq0F hsum
    have hz0F : WNF (fund q₀ .zero) := fund_wnf hq0F WNF.zero
    have hRle : ∀ s, s ∈ pre → Le R s := fun s hs' =>
      le_of_ne_gtY hRF (hpreN.1 s hs').1 (le_of_nfl_append (rest := []) hN s hs')
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (fund R .zero) → Le u s := by
      intro s hs' u hu
      have hsF := (hpreN.1 s hs').1
      have huF := ((nfl_summands hx0F).1 u hu).1
      exact le_transY huF hRF hsF (le_transY huF hx0F hRF (summand_le hx0F hu) (fund_zero_le hRF)) (hRle s hs')
    have h1R : Lt .one R := one_lt_of_prin hRF hRN.2 hR1
    have h1pre : ∀ s, s ∈ pre → Le .one s := fun s hs' =>
      le_transY WNF.one hRF (hpreN.1 s hs').1 (Or.inr h1R) (hRle s hs')
    have hV₀ : xA .one pre .zero (fund R .zero) = succT (fund q₀ .zero) := by
      unfold xA
      rw [zero_nsum _ hx0F, nsum_one_left hx0F, hfq]
      exact oadd_succT hpreN hx0F hge h1pre
    have hfirst : (s0X (.Xi m q₀) m q₀).first = .Xi m (succT (fund q₀ .zero)) := by
      rw [hs0, app_xi_first hdR, hV₀]
    rw [hfirst] at hsF1
    have hxc := xcanon_le_floor0 hq
    rw [hc', hfirst] at hxc
    -- `q₀[0]` の加数と前線
    have hsz : summands (fund q₀ .zero) = pre ++ summands (fund R .zero) := by
      rw [hfq]
      exact summands_oadd_le hpreN hx0F hge
    have hfrz_pre : ∀ s f, s ∈ pre → f ∈ fr (.K m) s → f ∈ fr (.K m) (fund q₀ .zero) := fun s f hs' hf =>
      (mem_fr_iff hz0F).mpr ⟨s, by rw [hsz]; exact List.mem_append_left _ hs', hf⟩
    have hfrz_R : ∀ f, f ∈ fr (.K m) (fund R .zero) → f ∈ fr (.K m) (fund q₀ .zero) := fun f hf => by
      obtain ⟨u, hu, hfu⟩ := (mem_fr_iff hx0F).mp hf
      exact (mem_fr_iff hz0F).mpr ⟨u, by rw [hsz]; exact List.mem_append_right _ hu, hfu⟩
    by_cases hz : ∃ f, f ∈ fr (.K m) (fund q₀ .zero) ∧ Le P f
    · -- `q₀[0]` に種以上の前線があれば `B ≤ q₀[0]`
      obtain ⟨f, hf, hPf⟩ := hz
      have hf1 : WNF f := hz0F.of_mem_subs (fr_spec hf).1
      have hBz : Le (oadd G P) (fund q₀ .zero) := by
        refine le_of_not_ltY hz0F hBF fun hlt => ?_
        by_cases hqG : Le q₀ G'
        · have hGq : Lt G q₀ := lt_of_le_of_ltY hGF hBF hq0F (le_oadd_left hGF hP) hBq
          have hGz : Le G (fund q₀ .zero) := hL q₀ hq0F hGq hqG
          obtain ⟨W', hW'F, -, hW'P, hze, -⟩ := between_pre hNG WNF.zero (zero_lt hP0) hz0F
            (by rw [hGe, oadd_zero]; exact hGz) (by rw [hGe]; exact hlt)
          rw [hze, hGe] at hf
          rcases mem_fr_oadd hGF hW'F hf with hf' | hf'
          · exact not_lt_of_leY hP hf1 hPf (hGfr f hf')
          · exact not_lt_of_leY hP hf1 hPf
              (lt_of_le_of_ltY hf1 hW'F hP (fr_leY hKF hW'F hf') hW'P)
        · have hG'q : Lt G' q₀ := by
            rcases triY hq0F hG'F with h' | e | h'
            · exact absurd (Or.inr h') hqG
            · exact absurd (Or.inl e) hqG
            · exact h'
          rcases hGG with e | hGG'
          · subst e
            exact not_lt_of_leY hq0F hBF hqB' hBq
          · have hGPG' : Lt (oadd G P) G' := oadd_lt_of_lt hGF hG'F hP hPp hGP hG'P hGG'
            have hG'z : Le G' (fund q₀ .zero) := by
              rcases hqB' with e | hlt'
              · rw [e]
                exact le_fund_oadd hG'F hP hP0 (fun s hs u hu => by
                  rw [summands_principal hPp, List.mem_singleton] at hu
                  rw [hu]
                  exact Or.inr (hG'P s hs))
              · have hNG' := nfl_snoc_lt (nfl_summands hG'F) hP hPp hG'P
                have hG'e : ofSummands (summands G') = G' := ofSummands_summands G' hG'F
                obtain ⟨W', hW'F, -, -, hqe, hge'⟩ := between_pre hNG' WNF.zero (zero_lt hP0) hq0F
                  (by rw [hG'e, oadd_zero]; exact Or.inr hG'q) (by rw [hG'e]; exact hlt')
                have hW'0 : W' ≠ .zero := fun e => by
                  rw [e, hG'e, oadd_zero] at hqe
                  rw [hqe] at hG'q
                  exact Lt.irrefl _ hG'q
                rw [hG'e] at hqe
                rw [hqe]
                exact le_fund_oadd hG'F hW'F hW'0 hge'
            exact not_lt_of_leY hG'F hz0F hG'z (lt_transY hz0F hBF hG'F hlt hGPG')
      have hfs : f ∈ fr (.K m) (succT (fund q₀ .zero)) := by rw [fr_succT]; exact hf
      have hPs : Lt P (.Xi m (succT (fund q₀ .zero))) :=
        lt_of_le_of_ltY hP hf1 hsF1 hPf (FWOrder.k2x hsF1 f hfs)
      have hBs : Le (oadd G P) (succT (fund q₀ .zero)) :=
        le_transY hBF hz0F (succT_WNF hz0F) hBz (Or.inr (lt_succT _))
      exact le_transY hy hsF1 hbF (le_xi_of_fr hy hsF1 hBs (hfrBy hsF1 hPs)) hxc
    · -- 種の挿入の分岐
      have hzP : ∀ f, f ∈ fr (.K m) (fund q₀ .zero) → Lt f P := fun f hf => by
        have hf1 : WNF f := hz0F.of_mem_subs (fr_spec hf).1
        rcases triY hf1 hP with h' | e | h'
        · exact h'
        · exact absurd ⟨f, hf, Or.inl e.symm⟩ hz
        · exact absurd ⟨f, hf, Or.inr h'⟩ hz
      -- 最後の加数 `R` は `P` か `K_m` 以上
      have hf₀R : f₀ ∈ fr (.K m) R := by
        obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hq0F).mp hf₀
        rw [hsum] at hs'
        rcases List.mem_append.mp hs' with hs' | hs'
        · exact absurd (hzP f₀ (hfrz_pre s f₀ hs' hfs)) (not_lt_of_leY hP hf₀F hPf₀)
        · rw [List.mem_singleton] at hs'
          rw [hs'] at hfs
          exact hfs
      have hRcls : R = P ∨ Le (.K m) R := by
        by_cases hRK : Le (.K m) R
        · exact Or.inr hRK
        · left
          have hRK' : Lt R (.K m) := by
            rcases triY hRF hKF with h' | e | h'
            · exact h'
            · exact absurd (Or.inl e.symm) hRK
            · exact absurd (Or.inr h') hRK
          have hPR : Le P R := le_transY hP hf₀F hRF hPf₀ (fr_leY hKF hRF hf₀R)
          rcases hPR with e | hPR
          · exact e.symm
          · exfalso
            have hRy : Lt R (.Xi m (oadd G P)) := lt_xi_of_frK hy hRF hRK' fun f hf =>
              hfrq f ((mem_fr_iff hq0F).mpr ⟨R, hRm, hf⟩)
            have hP0' := hSR R hRF hPR (Or.inr hRy)
            have hx0K : Lt (fund R .zero) (.K m) := lt_of_le_of_ltY hx0F hRF hKF (fund_zero_le hRF) hRK'
            obtain ⟨f, hf, hPf⟩ := hfge _ hx0F hP0' hx0K
            exact absurd (hzP f (hfrz_R f hf)) (not_lt_of_leY hP (hx0F.of_mem_subs (fr_spec hf).1) hPf)
      -- 種より上の部分 `Q`（加数は `K_m` 以上）と `Q ∈ (G, G']`
      obtain ⟨Q, T, hQF, hQ0, hsumQ, hTd, hQK, hGQ⟩ : ∃ Q T, WNF Q ∧ Q ≠ .zero ∧
          summands q₀ = summands Q ++ T ∧ (T = [] ∨ T = [P]) ∧
          (∀ u, u ∈ summands Q → Le (.K m) u) ∧ Le G (fund Q .zero) := by
        rcases hRcls with hRP | hRK
        · -- 最後の加数が種
          have hpreF := wnf_ofSummands hpreN
          have hpreK : ∀ u, u ∈ pre → Le (.K m) u := by
            intro u hu
            have huF := (hpreN.1 u hu).1
            refine le_of_not_ltY huF hKF fun huK => ?_
            have hPu : Le P u := by rw [← hRP]; exact hRle u hu
            obtain ⟨f, hf, hPf⟩ := hfge _ huF hPu huK
            exact absurd (hzP f (hfrz_pre u f hu hf)) (not_lt_of_leY hP (huF.of_mem_subs (fr_spec hf).1) hPf)
          have hspre : summands (ofSummands pre) = pre := summands_ofSummands _ (nfl_principal hpreN)
          have hQP : ∀ u, u ∈ summands (ofSummands pre) → Lt P u := fun u hu => by
            rw [hspre] at hu
            exact lt_of_lt_of_leY hP hKF (hpreN.1 u hu).1 hPK (hpreK u hu)
          have hqe : q₀ = oadd (ofSummands pre) P := by rw [← hRP]; exact eq_oadd_last hq0F hsum
          have hGQ' : Lt G (ofSummands pre) := by
            rcases triY hGF hpreF with h' | e | h'
            · exact h'
            · exfalso
              rw [← e] at hqe
              rw [hqe] at hBq
              exact Lt.irrefl _ hBq
            · exfalso
              have h2 := oadd_lt_of_lt hpreF hGF hP hPp hQP hGP h'
              rw [← hqe] at h2
              exact Lt.asymmY hq0F hBF (lt_of_lt_of_leY hq0F hGF hBF h2 (le_oadd_left hGF hP)) hBq
          have hQG' : Le (ofSummands pre) G' := by
            refine le_of_not_ltY hG'F hpreF fun hlt => ?_
            have h2 := oadd_lt_of_lt hG'F hpreF hP hPp hG'P hQP hlt
            have h3 : Le (ofSummands pre) q₀ := by rw [hqe]; exact le_oadd_left hpreF hP
            exact not_lt_of_leY hq0F hB'F hqB' (lt_of_lt_of_leY hB'F hpreF hq0F h2 h3)
          refine ⟨ofSummands pre, [P], hpreF, ?_, ?_, Or.inr rfl, ?_, hL _ hpreF hGQ' hQG'⟩
          · intro e
            rw [e] at hGQ'
            exact not_lt_zero _ hGQ'
          · rw [hspre, hsum, hRP]
          · intro u hu
            rw [hspre] at hu
            exact hpreK u hu
        · -- 加数が全て `K_m` 以上
          have hqK : ∀ u, u ∈ summands q₀ → Le (.K m) u := by
            intro u hu
            rw [hsum] at hu
            rcases List.mem_append.mp hu with hu | hu
            · exact le_transY hKF hRF (hpreN.1 u hu).1 hRK (hRle u hu)
            · rw [List.mem_singleton] at hu
              rw [hu]
              exact hRK
          have hqP : ∀ u, u ∈ summands q₀ → Lt P u := fun u hu =>
            lt_of_lt_of_leY hP hKF ((nfl_summands hq0F).1 u hu).1 hPK (hqK u hu)
          have hqB'' : Lt q₀ (oadd G' P) := by
            rcases hqB' with e | h'
            · exfalso
              have hs' := summands_oadd_le (nfl_summands hG'F) hP (fun s hs u hu => by
                rw [summands_principal hPp, List.mem_singleton] at hu
                rw [hu]
                exact Or.inr (hG'P s hs))
              rw [ofSummands_summands G' hG'F, summands_principal hPp] at hs'
              have hPm : P ∈ summands q₀ := by
                rw [e, hs']
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              exact Lt.irrefl _ (hqP _ hPm)
            · exact h'
          have hqG' := le_of_lt_oadd_big hG'F hq0F hP hPp hG'P hqP hqB''
          have hGq : Lt G q₀ := lt_of_le_of_ltY hGF hBF hq0F (le_oadd_left hGF hP) hBq
          exact ⟨q₀, [], hq0F, hq0, (List.append_nil _).symm, Or.inl rfl, hqK, hL q₀ hq0F hGq hqG'⟩
      -- 最大の前線 `p₀`（種以上）
      obtain ⟨p₀, hp₀⟩ : ∃ p, maxL (frB (.Xi m q₀) (.Xi m q₀)) = some p := by
        cases hmx : maxL (frB (.Xi m q₀) (.Xi m q₀)) with
        | none =>
          exfalso
          have e := maxL_none hmx
          rw [frB_eq_fr] at e
          have := xi_fr_self hq hf₀
          rw [e] at this
          cases this
        | some p => exact ⟨p, rfl⟩
      obtain ⟨Sp, hpm, hpmax⟩ := maxL_frt ht hp₀
      have hp₀F := Sp.hF
      have hp₀p : isPrincipal p₀ = true := by
        rcases Sp.hn with ⟨m', a, e⟩ | ⟨s, q, a, e⟩ <;> rw [e] <;> rfl
      have hp₀0 : p₀ ≠ .zero := fun e => by rw [e] at hp₀p; cases hp₀p
      have hPp₀ : Le P p₀ := le_transY hP hf₀F hp₀F hPf₀ (hpmax f₀ (xi_fr_self hq hf₀))
      have hp₀q : p₀ ∈ fr (.K m) q₀ := fr_cover_xi hq hpm
      have hp₀K : Lt p₀ (.K m) := (fr_spec hp₀q).2
      have hp₀ρ : Lt p₀ (.Xi m q₀) := (fr_spec hpm).2
      -- 底の列は種の挿入 `vTail`
      have hsF0 : WNF (s0X (.Xi m q₀) m q₀).first := by rw [hfirst]; exact hsF1
      have hlt0 : Lt (s0X (.Xi m q₀) m q₀).first p₀ := by
        rw [hfirst]
        refine lt_of_lt_of_leY hsF1 hP hp₀F ?_ hPp₀
        have hz1V : Lt (succT (fund q₀ .zero)) V :=
          lt_of_le_of_ltY (succT_WNF hz0F) hq0F hVF (succT_le_of_lt hz0F hq0F (fund_zero_lt hq0F hq0)) hq0V
        exact hprot _ hsF1 hz1V (fun f hf => by rw [fr_succT] at hf; exact hzP f hf)
      have hseq := info_base_xi hq
      unfold mahloVK at hseq
      rw [ite_eq_right h1, ite_eq_right hs, hp₀] at hseq
      simp only at hseq
      have hn1 : ¬ ltB p₀ (SeqD.app (.Xi m q₀) (.xi m) (preT (info q₀).sums) (lastT (info q₀).sums)
          (lastS (info q₀).sums) .zero .one).first = true := fun h' =>
        Lt.asymmY hp₀F hsF0 (ltB_iff.mp h') hlt0
      have hn2 : ¬ (SeqD.app (.Xi m q₀) (.xi m) (preT (info q₀).sums) (lastT (info q₀).sums)
          (lastS (info q₀).sums) .zero .one).first = p₀ := fun e => by
        have e' : (s0X (.Xi m q₀) m q₀).first = p₀ := e
        rw [e'] at hlt0
        exact Lt.irrefl _ hlt0
      rw [ite_eq_right hn1, ite_eq_right hn2] at hseq
      have hseqV : (info (.Psi .zero (.Xi m q₀) (sc q₀))).seq = vTail (.Xi m q₀) m q₀ p₀ := hseq
      -- `splitGtD` は `Q` の最後の加数で分ける
      have hsums := info_sums_fst q₀
      rw [hsumQ] at hsums
      obtain ⟨ys, zs, hyz, hys, hzs⟩ := List.map_eq_append_iff.mp hsums
      have hysne : ys ≠ [] := fun e => by
        rw [e] at hys
        have : summands Q = [] := by simpa using hys.symm
        exact hQ0 (eq_zero_of_summands_nil this)
      have hQN := nfl_summands hQF
      have hQp₀ : ∀ u, u ∈ summands Q → Lt p₀ u := fun u hu =>
        lt_of_lt_of_leY hp₀F hKF (hQN.1 u hu).1 hp₀K (hQK u hu)
      have hysgt : ∀ q, q ∈ ys → ltB p₀ q.1 = true := fun q hq' => ltB_iff.mpr (hQp₀ q.1 (by
        rw [← hys]
        exact List.mem_map_of_mem hq'))
      have hzsle : ∀ q tl, zs = q :: tl → ltB p₀ q.1 = false := by
        intro q tl e
        rw [e] at hzs
        rcases hTd with hT | hT <;> rw [hT] at hzs
        · simp at hzs
        · simp only [List.map_cons, List.cons.injEq] at hzs
          rw [hzs.1]
          cases eb : ltB p₀ P with
          | false => rfl
          | true => exact absurd (ltB_iff.mp eb) (not_lt_of_leY hP hp₀F hPp₀)
      have hsp := splitGtD_append hysne hysgt hzsle
      rw [← hyz] at hsp
      obtain ⟨⟨R₂, r₂⟩, hlast⟩ : ∃ q, ys.getLast hysne = q := ⟨_, rfl⟩
      rw [hlast] at hsp
      dsimp only at hsp
      have hr₂ : r₂ = (info R₂).seq := by
        have hm' : (R₂, r₂) ∈ (info q₀).sums := by
          rw [hyz, ← hlast]
          exact List.mem_append_left _ (List.getLast_mem hysne)
        exact coh_sums q₀ (R₂, r₂) hm'
      subst hr₂
      have hpR : ltB p₀ R₂ = true := by
        have := hysgt _ (List.getLast_mem hysne)
        rw [hlast] at this
        exact this
      have hsumQ2 : summands Q = ys.dropLast.map Prod.fst ++ [R₂] :=
        calc summands Q = ys.map Prod.fst := hys.symm
          _ = (ys.dropLast ++ [ys.getLast hysne]).map Prod.fst := by rw [List.dropLast_concat_getLast hysne]
          _ = ys.dropLast.map Prod.fst ++ [R₂] := by simp [hlast]
      generalize ys.dropLast.map Prod.fst = pre₂ at hsp hsumQ2
      have hN2 : NFL (pre₂ ++ [R₂]) := hsumQ2 ▸ hQN
      have hpre₂N : NFL pre₂ := nfl_append_left hN2
      have hR₂m : R₂ ∈ summands Q := by rw [hsumQ2]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      have hR₂N := hQN.1 R₂ hR₂m
      have hR₂F := hR₂N.1
      have hR₂K := hQK R₂ hR₂m
      have hp₀R₂ : Lt p₀ R₂ := hQp₀ R₂ hR₂m
      have hR₂1 : R₂ ≠ .one := fun e => by
        rw [e] at hp₀R₂
        exact hp₀0 (lt_oneY hp₀F hp₀R₂)
      have hdR₂ : dom R₂ = .omega ∨ ∃ σ, dom R₂ = .big σ := by
        obtain ⟨hd0', hd1'⟩ := dom_ne_of_principal hR₂F hR₂N.2 hR₂1
        cases hd : dom R₂ with
        | zero => exact absurd hd hd0'
        | one => exact absurd hd hd1'
        | omega => exact Or.inl rfl
        | big σ => exact Or.inr ⟨σ, rfl⟩
      have hx2F := fund_wnf hR₂F WNF.zero
      have hR₂le : ∀ s, s ∈ pre₂ → Le R₂ s := fun s hs' =>
        le_of_ne_gtY hR₂F (hpre₂N.1 s hs').1 (le_of_nfl_append (rest := []) hN2 s hs')
      have hge₂ : ∀ s, s ∈ pre₂ → ∀ u, u ∈ summands (fund R₂ .zero) → Le u s := by
        intro s hs' u hu
        have hsF := (hpre₂N.1 s hs').1
        have huF := ((nfl_summands hx2F).1 u hu).1
        exact le_transY huF hR₂F hsF (le_transY huF hx2F hR₂F (summand_le hx2F hu) (fund_zero_le hR₂F))
          (hR₂le s hs')
      have hfQ : fund Q .zero = oadd (ofSummands pre₂) (fund R₂ .zero) := fund_of_summands_last pre₂ hQF hsumQ2
      have hpre₂F := wnf_ofSummands hpre₂N
      have hpre₂p : ∀ s, s ∈ pre₂ → Lt p₀ s := fun s hs' =>
        hQp₀ s (by rw [hsumQ2]; exact List.mem_append_left _ hs')
      -- 底の 0 番目は `vTail` の 0 番目
      have hd0 : dom (.Psi .zero (.Xi m q₀) (sc q₀)) ≠ .zero := fun h => by
        have := (dom_eq_zero_iff ht).mp h
        cases this
      have hd1 : dom (.Psi .zero (.Xi m q₀) (sc q₀)) ≠ .one := fun h => by
        have := (dom_eq_one_iff ht).mp h
        simp [isSucc, summands] at this
      have hfl : fund (base (.Xi m q₀)) .zero = (vTail (.Xi m q₀) m q₀ p₀).first := by
        show fund (.Psi .zero (.Xi m q₀) (sc q₀)) .zero = _
        rw [fund0_eq_first hd0 hd1, hseqV]
      obtain ⟨hDF, hpD⟩ := vtail_below ht hc hS hqs hqσ Sp _ (by
        have := inSeq_first ht hd0 hd1
        rw [hseqV] at this
        exact this)
      rw [hfl]
      rcases vtail_form hsp hpR hdR₂ with hform | ⟨σ, hdσ, hlσ, hσK, hform⟩
      · -- `Ξ_m(pre₂ ⊕ (p₀ # R₂[0]))`
        rw [hform] at hDF hpD ⊢
        have hDe : xA .zero pre₂ p₀ (fund R₂ .zero) = nsum (fund Q .zero) p₀ := by
          unfold xA
          rw [zero_nsum _ (wnf_nsum hp₀F hx2F), nsum_comm hp₀F hx2F, hfQ]
          exact (nsum_oadd_pre hpre₂N hx2F hp₀F hp₀p hge₂ (fun s hs' => Or.inr (hpre₂p s hs'))).symm
        have hGPe : nsum G P = oadd G P := by
          have e := nsum_oadd_pre hGN WNF.zero hP hPp (fun s _ u hu => by simp [summands] at hu)
            (fun s hs' => Or.inr (hGP s hs'))
          rw [hGe, oadd_zero, zero_nsum _ hP] at e
          exact e
        have hBD : Le (oadd G P) (xA .zero pre₂ p₀ (fund R₂ .zero)) := by
          rw [hDe, ← hGPe]
          exact nsum_mono hGF (fund_wnf hQF WNF.zero) hP hp₀F hGQ hPp₀
        exact le_xi_of_fr hy hDF hBD (hfrBy hDF (lt_of_le_of_ltY hP hp₀F hDF hPp₀ hpD))
      · -- 内側の対角化 `Ξ_m(pre₂ ⊕ R₂[p₀])`
        rw [hform] at hDF hpD ⊢
        obtain ⟨hU, -⟩ := seqI_dom_big hR₂F hdσ
        have hσF := hU.hσF
        have hp₀σ : Lt p₀ σ := by
          have hρσ : Le (.Xi m q₀) σ := le_of_not_ltY hσF hq fun h' => by
            rw [ltB_iff.mpr h'] at hlσ
            cases hlσ
          exact lt_of_lt_of_leY hp₀F hq hσF hp₀ρ hρσ
        obtain ⟨hyF, hyR⟩ := hU.good.1 p₀ hp₀F hp₀σ
        have hymono := hU.good.2 .zero p₀ WNF.zero hp₀F (zero_lt hp₀0) hp₀σ
        have hf2 : fund R₂ .zero = (info R₂).seq.big .zero := by
          have hd' : (info R₂).seq.dom = .big σ := hdσ
          unfold fund
          simp only [hd']
          split <;> rfl
        have hDe : xA .zero pre₂ .zero ((info R₂).seq.big p₀) = oadd (ofSummands pre₂) ((info R₂).seq.big p₀) := by
          unfold xA
          rw [zero_nsum _ hyF, zero_nsum _ hyF]
        rw [hDe] at hDF hpD ⊢
        have hD'F := hDF.xi.2.1
        have hGD : Lt G (oadd (ofSummands pre₂) ((info R₂).seq.big p₀)) := by
          refine lt_of_le_of_ltY hGF (fund_wnf hQF WNF.zero) hD'F hGQ ?_
          rw [hfQ, hf2]
          exact oadd_lt_oadd hpre₂F (hU.good.1 .zero WNF.zero (zero_lt (hU.good.1 p₀ hp₀F hp₀σ |>.1 |> fun _ =>
            (by intro e; rw [e] at hp₀σ; exact not_lt_zero _ hp₀σ)))).1 hyF hymono
        have hy0 : (info R₂).seq.big p₀ ≠ .zero := fun e => by
          rw [e] at hymono
          exact not_lt_zero _ hymono
        have hgey : ∀ s, s ∈ pre₂ → ∀ u, u ∈ summands ((info R₂).seq.big p₀) → Le u s := by
          intro s hs' u hu
          have huF := ((nfl_summands hyF).1 u hu).1
          exact le_transY huF hR₂F (hpre₂N.1 s hs').1
            (le_transY huF hyF hR₂F (summand_le hyF hu) (Or.inr hyR)) (hR₂le s hs')
        have hsD : summands (oadd (ofSummands pre₂) ((info R₂).seq.big p₀)) =
            pre₂ ++ summands ((info R₂).seq.big p₀) := summands_oadd_le hpre₂N hyF hgey
        -- 最後の加数は種以上
        have hlastP : ∀ u, (summands ((info R₂).seq.big p₀)).getLast? = some u → Le P u := by
          intro u hu
          have hR₂KS : Lt R₂ (succK m) := by
            have hR₂q : Le R₂ q₀ := summand_le hq0F (by rw [hsumQ]; exact List.mem_append_left _ hR₂m)
            exact lt_of_lt_of_leY hR₂F hVF (WNF.succK hm) (lt_of_le_of_ltY hR₂F hq0F hVF hR₂q hq0V) hVS
          rcases hR₂K with e | hKR
          · -- `R₂ = K_m`
            subst e
            have e2 : (info (.K m)).seq.big p₀ = oadd (base (.K m)) p₀ := rfl
            rw [e2, getLast_oadd_prin (wnf_base_K m) hp₀F hp₀p] at hu
            cases hu
            exact hPp₀
          · -- `K_m < R₂ < K_m⁺`：`R₂[p₀]` は主要項で `K_m` より大
            obtain ⟨⟨Y, rfl⟩, hKs, hKne⟩ := between_K_succK hm hR₂F hR₂N.2 hKR hR₂KS
            have hyp : isPrincipal ((info (.Psi .zero (succK m) Y)).seq.big p₀) = true := prin_big_psi0 hdσ
            rw [summands_principal hyp] at hu
            simp only [List.getLast?_singleton, Option.some.injEq] at hu
            subst hu
            have hI := seqI_all _ hR₂F
            unfold SeqI at hI
            rw [show (info (.Psi .zero (succK m) Y)).seq.dom = dom (.Psi .zero (succK m) Y) from rfl, hdσ] at hI
            have hKy := hI.2.1 hR₂N.2 p₀ hp₀F hp₀σ (.K m) hKs hKne hKR
            exact Or.inr (lt_of_lt_of_leY hP hKF hyF hPK (Or.inr hKy))
        have hlastD : ∀ u, (summands (oadd (ofSummands pre₂) ((info R₂).seq.big p₀))).getLast? = some u →
            Le P u := by
          intro u hu
          obtain ⟨v, hv⟩ : ∃ v, (summands ((info R₂).seq.big p₀)).getLast? = some v := by
            cases hc : (summands ((info R₂).seq.big p₀)).getLast? with
            | none =>
              exfalso
              rw [List.getLast?_eq_none_iff] at hc
              exact hy0 (eq_zero_of_summands_nil hc)
            | some v => exact ⟨v, rfl⟩
          rw [hsD, List.getLast?_append, hv] at hu
          simp at hu
          subst hu
          exact hlastP v hv
        have hBD := oadd_le_of_last hGF hD'F hP hPp hGP hGD hlastD
        exact le_xi_of_fr hy hDF hBD (hfrBy hDF (lt_of_le_of_ltY hP hp₀F hDF hPp₀ hpD))


/-- 種つきの Ξ の床の下界：`B = G ⊕ P`、`B' = G' ⊕ P`（`P = Ξ_m(V)`）。`G`・`G'` の加数は `K_m` 以上、`G` の前線は
    `P` 未満、`LBI G G'`、`G ≤ G'`、`B' < V`、種の厳密な戻り `LBI P Ξ_m(B)` -/
theorem xiFB_seed {m : Nat} {G G' V : Tm} (hP : WNF (.Xi m V))
    (hy : WNF (.Xi m (oadd G (.Xi m V)))) (hy' : WNF (.Xi m (oadd G' (.Xi m V))))
    (hGF : WNF G) (hG'F : WNF G')
    (hGK : ∀ u, u ∈ summands G → Le (.K m) u) (hG'K : ∀ u, u ∈ summands G' → Le (.K m) u)
    (hGfr : ∀ f, f ∈ fr (.K m) G → Lt f (.Xi m V))
    (hL : LBI G G') (hGG : Le G G') (hV : Lt (oadd G' (.Xi m V)) V)
    (hSR : LBI (.Xi m V) (.Xi m (oadd G (.Xi m V)))) :
    XiFB m (oadd G (.Xi m V)) (oadd G' (.Xi m V)) := by
  have hm := hP.xi.1
  refine xiFB_seed_gen hP rfl (Or.inl ⟨m, V, rfl⟩) ((lt_K_iffY hP hm).mpr (Nat.le_refl _)) hm hP.xi.2.1
    (le_of_ne_gtY hP.xi.2.1 (WNF.succK hm) hP.xi.2.2.2.1) (fun x hx hxV hfr => ?_) (fun x hx h1 h2 => front_ge_xi hP hx h1 h2)
    hy hy' hGF hG'F hGK hG'K hGfr hL hGG hV hSR
  rcases le_xi_of_fr hx hP (Or.inr hxV) hfr with e | h
  · exfalso
    have e2 := (Tm.Xi.inj e).2
    rw [e2] at hxV
    exact Lt.irrefl _ hxV
  · exact h

/-! ### 底の列（`q` 後者、種 `Ξ_m(q-1)`）で最後の加数が ω 型 -/

/-- `pre ⊕ (P # x) = (pre ⊕ x) ⊕ P`（`x`・`pre` の加数は `P` より大、`pre` の加数は `x` の加数以上） -/
theorem xA_seed_eq {pre : List Tm} {x P : Tm} (hpreN : NFL pre) (hx : WNF x) (hP : WNF P)
    (hPp : isPrincipal P = true) (hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands x → Le u s)
    (hxP : ∀ u, u ∈ summands x → Lt P u) (hpP : ∀ s, s ∈ pre → Lt P s) :
    xA .zero pre P x = oadd (oadd (ofSummands pre) x) P := by
  have hpreF := wnf_ofSummands hpreN
  have hGF := wnf_oadd hpreF hx
  have e1 : nsum P x = oadd x P := by
    have e := nsum_oadd_pre (nfl_summands hx) WNF.zero hP hPp (fun s _ u hu => by simp [summands] at hu)
      (fun s hs => Or.inr (hxP s hs))
    rw [ofSummands_summands x hx, oadd_zero, zero_nsum _ hP] at e
    rw [nsum_comm hP hx]
    exact e
  unfold xA
  rw [zero_nsum _ (wnf_nsum hP hx), e1]
  refine nf_eq_of_perm (wnf_oadd hpreF (wnf_oadd hx hP)) (wnf_oadd hGF hP) ?_
  have hsx : summands (oadd x P) = summands x ++ [P] := by
    have := summands_oadd_le (nfl_summands hx) hP (fun s hs u hu => by
      rw [summands_principal hPp, List.mem_singleton] at hu
      rw [hu]
      exact Or.inr (hxP s hs))
    rwa [ofSummands_summands x hx, summands_principal hPp] at this
  have hsG : summands (oadd (ofSummands pre) x) = pre ++ summands x := summands_oadd_le hpreN hx hge
  have hs1 : summands (oadd (ofSummands pre) (oadd x P)) = pre ++ (summands x ++ [P]) := by
    rw [summands_oadd_le hpreN (wnf_oadd hx hP) (fun s hs u hu => by
      rw [hsx] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hge s hs u hu
      · rw [List.mem_singleton] at hu
        rw [hu]
        exact Or.inr (hpP s hs)), hsx]
  have hs2 : summands (oadd (oadd (ofSummands pre) x) P) = (pre ++ summands x) ++ [P] := by
    have := summands_oadd_le (nfl_summands hGF) hP (fun s hs u hu => by
      rw [summands_principal hPp, List.mem_singleton] at hu
      rw [hu]
      rw [hsG] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact Or.inr (hpP s hs)
      · exact Or.inr (hxP s hs))
    rwa [ofSummands_summands _ hGF, hsG, summands_principal hPp] at this
  rw [hs1, hs2, List.append_assoc]

/-- 底の列（`Ξ_m(q)`、`q` 後者、種 `P = Ξ_m(q-1)`）で最後の加数 `R` が ω 型：`t[n] = Ξ_m(pre ⊕ (P # R[n]))` -/
theorem lbi_floor_seed_nat {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) (hq : isSucc q = true) (h1 : q ≠ .one)
    {pre : List Tm} {R : Tm} {rest : List Tm} (hsum : summands q = pre ++ R :: rest)
    (hRK : R ≠ .K m) (hπR : Le (.Xi m q) R) (hdR : dom R = .omega) (hR1 : R ≠ .one)
    (hLR : ∀ k, LBI ((info R).seq.nat k) ((info R).seq.nat (k + 1)))
    (hseq : ∀ n, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat n =
      .Xi m (xA .zero pre (.Xi m (pred q)) ((info R).seq.nat n))) (n : Nat) :
    LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  have hy₁ := wnf_xi_pred_of hρ hq h1
  have hpF := hy₁.xi.2.1
  have hPK : Lt (.Xi m (pred q)) (.K m) := (lt_K_iffY hy₁ hm).mpr (Nat.le_refl _)
  have hPp : isPrincipal (Tm.Xi m (pred q)) = true := rfl
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRN := (nfl_summands hqF).1 R hRm
  have hRF := hRN.1
  have hRle : ∀ s, s ∈ pre → Le R s := fun s hs =>
    le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append hN s hs)
  -- `q` の前線は `P` 未満
  have hfrq : ∀ f, f ∈ fr (.K m) q → Lt f (.Xi m (pred q)) := fun f hf => by
    have e := fr_succT (.K m) (pred q)
    rw [succT_pred hqF hq] at e
    rw [e] at hf
    exact FWOrder.k2x hy₁ f hf
  -- `K_m < R < K_m⁺`
  have hKR : Lt (.K m) R := by
    have hKR' : Le (.K m) R := by
      refine le_of_not_ltY hRF hKF fun hRK' => ?_
      obtain ⟨f, hf, hPf⟩ := front_ge_xi hρ hRF hπR hRK'
      have hfq : f ∈ fr (.K m) q := (mem_fr_iff hqF).mpr ⟨R, hRm, hf⟩
      exact not_lt_of_leY hρ (hqF.of_mem_subs (fr_spec hfq).1) hPf (FWOrder.k2x hρ f hfq)
    rcases hKR' with e | h
    · exact absurd e.symm hRK
    · exact h
  have hrest : rest ≠ [] := fun e => by
    rw [e] at hsum
    have h2 : (summands q).getLast? = some .one := by simpa [isSucc] using hq
    rw [hsum] at h2
    simp at h2
    exact hR1 h2
  have hsp : summands (pred q) = pre ++ R :: rest.dropLast := by
    unfold pred
    rw [summands_ofSummands _ (fun s hs => nfl_principal (nfl_summands hqF) s (List.dropLast_subset _ hs)), hsum,
      List.dropLast_append_cons, List.dropLast_cons_of_ne_nil hrest]
  have hNp : NFL (pre ++ R :: rest.dropLast) := hsp ▸ nfl_summands hpF
  have hMN : NFL (R :: rest.dropLast) := nfl_append_right hNp
  have hpe : pred q = oadd (ofSummands pre) (ofSummands (R :: rest.dropLast)) := by
    have e := oadd_assoc_pre (pre := pre) (M := R :: rest.dropLast) hNp WNF.zero
      (fun s _ u hu => by simp [summands] at hu)
    rw [oadd_zero, oadd_zero] at e
    rw [e, ← hsp, ofSummands_summands _ hpF]
  have hRM : Le R (ofSummands (R :: rest.dropLast)) := le_ofSummands_of_mem hMN List.mem_cons_self
  have hMF := wnf_ofSummands hMN
  have hRS : Lt R (succK m) := by
    have hqS : Le q (succK m) := le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1
    have hRp : Le R (pred q) := by
      rw [hpe]
      exact le_transY hRF hMF (wnf_oadd hpreF hMF) hRM (le_oadd_right hpreF hMF)
    exact lt_of_le_of_ltY hRF hpF (WNF.succK hm) hRp
      (lt_of_lt_of_leY hpF hqF (WNF.succK hm) (pred_lt hqF hq) hqS)
  obtain ⟨-, hKs, hKne⟩ := between_K_succK hm hRF hRN.2 hKR hRS
  -- `R` の列の項の加数は `K_m` 以上
  have hI := seqI_dom_nat hRF hdR
  have hxF : ∀ k, WNF ((info R).seq.nat k) := fun k => (hI.1.good k).1
  have hxR : ∀ k, Lt ((info R).seq.nat k) R := fun k => (hI.1.good k).2.1
  have hKx : ∀ k, Lt (.K m) ((info R).seq.nat k) := fun k => hI.2 k (.K m) hKs hKne hKR
  have hxK : ∀ k, ∀ u, u ∈ summands ((info R).seq.nat k) → Le (.K m) u := by
    intro k u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    obtain ⟨B, j, hBp, hBe⟩ := homog_nat hRF hRN.2 hdR k
    have hall : ∀ v, v ∈ summands ((info R).seq.nat k) → v = u := by
      intro v hv
      have hv' := hv
      have hu' := hu
      rw [hBe, summands_mulNat hBp] at hv' hu'
      exact (List.eq_of_mem_replicate hv').trans (List.eq_of_mem_replicate hu').symm
    refine le_of_not_ltY huF hKF fun huK => ?_
    have hlt := lt_of_summands_lt (hxF k) hKF rfl (fun v hv => by rw [hall v hv]; exact huK)
    exact Lt.asymmY hKF (hxF k) (hKx k) hlt
  have hxP : ∀ k, ∀ u, u ∈ summands ((info R).seq.nat k) → Lt (.Xi m (pred q)) u := fun k u hu =>
    lt_of_lt_of_leY hy₁ hKF ((nfl_summands (hxF k)).1 u hu).1 hPK (hxK k u hu)
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat k) → Le u s := by
    intro k s hs u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact le_transY huF hRF (hpreN.1 s hs).1
      (le_transY huF (hxF k) hRF (summand_le (hxF k) hu) (Or.inr (hxR k))) (hRle s hs)
  have hpP : ∀ s, s ∈ pre → Lt (.Xi m (pred q)) s := fun s hs =>
    lt_of_lt_of_leY hy₁ hRF (hpreN.1 s hs).1 (lt_transY hy₁ hKF hRF hPK hKR) (hRle s hs)
  -- 列の項は `Ξ_m(G_k ⊕ P)`、`G_k = pre ⊕ R[k]`
  have hform : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) (.Xi m (pred q))) := fun k => by
    rw [hseq k, xA_seed_eq hpreN (hxF k) hy₁ hPp (hge k) (hxP k) hpP]
  have htF : ∀ k, WNF ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat k) := fun k =>
    ((seqI_dom_nat ht hd).1.good k).1
  have hyk : ∀ k, WNF (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) (.Xi m (pred q)))) := fun k => by
    rw [← hform k]
    exact htF k
  have hGF : ∀ k, WNF (oadd (ofSummands pre) ((info R).seq.nat k)) := fun k => wnf_oadd hpreF (hxF k)
  have hsG : ∀ k, summands (oadd (ofSummands pre) ((info R).seq.nat k)) = pre ++ summands ((info R).seq.nat k) :=
    fun k => summands_oadd_le hpreN (hxF k) (hge k)
  have hGK : ∀ k, ∀ u, u ∈ summands (oadd (ofSummands pre) ((info R).seq.nat k)) → Le (.K m) u := by
    intro k u hu
    rw [hsG k] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact le_transY hKF hRF (hpreN.1 u hu).1 (Or.inr hKR) (hRle u hu)
    · exact hxK k u hu
  have hRC : inC R (pred q) (.Xi m (pred q)) = true := by
    have hC : inC (pred q) (pred q) (.Xi m (pred q)) = true :=
      inC_of_fr_lt hpF hKF hy₁ hpF hpF hy₁.xi.2.2.2.2 (Or.inr hPK) (Or.inl rfl) fun w hw => FWOrder.k2x hy₁ w hw
    have hC' : inC (ofSummands (summands (pred q))) (pred q) (.Xi m (pred q)) = true := by
      rw [ofSummands_summands _ hpF]
      exact hC
    exact (inC_ofSummands _).mp hC' R (by rw [hsp]; exact List.mem_append_right _ List.mem_cons_self)
  have hGfr : ∀ k, ∀ f, f ∈ fr (.K m) (oadd (ofSummands pre) ((info R).seq.nat k)) → Lt f (.Xi m (pred q)) := by
    intro k f hf
    rcases mem_fr_oadd hpreF (hxF k) hf with h | h
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hpreF).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
      exact hfrq f ((mem_fr_iff hqF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    · exact seq_fr_lt_xi hy₁ hRF hdR hRC k f h
  -- 種つきの床の下界
  have hxle : Le ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := Or.inr (hI.1.good n).2.2
  have hL := lbi_oadd_pre hpreN (hxF n) (hxF (n + 1)) hxle (hge (n + 1)) (hLR n)
  have hGG := oadd_le_oadd hpreF (hxF n) (hxF (n + 1)) hxle
  have hV : Lt (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) (.Xi m (pred q))) (pred q) := by
    rw [← xA_seed_eq hpreN (hxF (n + 1)) hy₁ hPp (hge (n + 1)) (hxP (n + 1)) hpP]
    unfold xA
    rw [zero_nsum _ (wnf_nsum hy₁ (hxF (n + 1)))]
    have h2 : Lt (nsum (.Xi m (pred q)) ((info R).seq.nat (n + 1))) R := by
      rw [nsum_comm hy₁ (hxF (n + 1))]
      have e := nsum_oadd_pre (nfl_summands (hxF (n + 1))) WNF.zero hy₁ hPp (fun s _ u hu => by simp [summands] at hu)
        (fun s hs => Or.inr (hxP (n + 1) s hs))
      rw [ofSummands_summands _ (hxF (n + 1)), oadd_zero, zero_nsum _ hy₁] at e
      rw [e]
      exact oadd_lt_prin (hxF (n + 1)) hy₁ hRN.2 (hxR (n + 1)) (lt_transY hy₁ hKF hRF hPK hKR)
    have h3 := oadd_lt_oadd hpreF (wnf_nsum hy₁ (hxF (n + 1))) hMF
      (lt_of_lt_of_leY (wnf_nsum hy₁ (hxF (n + 1))) hRF hMF h2 hRM)
    rw [← hpe] at h3
    exact h3
  have hz : WNF (.Xi m (succT (pred q))) := by rw [succT_pred hqF hq]; exact hρ
  have hSR0 := lbi_xi_succ hy₁ hz
  rw [succT_pred hqF hq] at hSR0
  have hBq : Le (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m (pred q)))) (.Xi m q) := by
    rw [← hform n]
    exact Or.inr (lt_transY (htF n) ht hρ ((seqI_dom_nat ht hd).1.good n).2.1 (lt_psi_targetY ht))
  have hSR := LBI.mono (hyk n) hρ hSR0 hBq
  have hFB := xiFB_seed hy₁ (hyk n) (hyk (n + 1)) (hGF n) (hGF (n + 1)) (hGK n) (hGK (n + 1)) (hGfr n)
    hL hGG hV hSR
  -- Ξ の写し
  have hPfrP : Tm.Xi m (pred q) ∈ fr (.K m) (.Xi m (pred q)) := mem_fr_self (Or.inl ⟨m, pred q, rfl⟩) hPK
  have hPy : Lt (.Xi m (pred q)) (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m (pred q)))) :=
    FWOrder.k2x (hyk n) _ (fr_oadd_of_right (hGF n) hy₁ hPfrP)
  have hfr' : ∀ f, f ∈ fr (.K m) (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) (.Xi m (pred q))) →
      Le f (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m (pred q)))) := by
    intro f hf
    rcases mem_fr_oadd (hGF (n + 1)) hy₁ hf with h | h
    · exact Or.inr (lt_transY ((hGF (n + 1)).of_mem_subs (fr_spec h).1) hy₁ (hyk n) (hGfr (n + 1) f h) hPy)
    · rw [eq_of_mem_fr_node (Or.inl ⟨m, pred q, rfl⟩) hPK h]
      exact Or.inr hPy
  have hR : RegLB (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m (pred q))))
      (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) (.Xi m (pred q)))) := fun w hw hreg h1 h2 => by
    have := lt_base_of_interval ht hd n hw hreg (by rw [hform n]; exact h1) (by rw [hform (n + 1)]; exact h2)
    rwa [hform n] at this
  rw [hform n, hform (n + 1)]
  exact lbi_xi_fb (hyk n) (hyk (n + 1)) hfr' hR hFB

/-- 底の場合（`q` 後者）の Ξ の生成の近似の残り：`R` の共終数が `Ξ_m(q)` 以上（対角化）で `R ≠ K_m` -/
def FloorXiSuccApp4 : Prop :=
  ∀ (m : Nat) q (pre : List Tm) R σ, WNF (.Psi .zero (.Xi m q) (sc q)) → q ≠ .one → isSucc q = true →
    splitPosD (.Xi m q) (info q).sums.dropLast = some (pre, R, (info R).seq) → R ≠ .K m →
    dom R = .big σ → ltB σ (.Xi m q) = false →
    (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq (.Xi m (pred q)) .zero →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiSuccApp3_of (h : FloorXiSuccApp4) : FloorXiSuccApp3 := by
  intro m q pre R ht h1 hq hsp hRK hdR he hIH
  rcases hdR with hdR | ⟨σ, hdR, hl⟩
  · obtain ⟨⟨rest, hsum⟩, -, hπR⟩ := split_pos hq hsp
    have hρ := ht.psi.piF
    have hqF := hρ.xi.2.1
    have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hRN := (nfl_summands hqF).1 R hRm
    have hπRle : Le (.Xi m q) R := le_of_ne_gtY hρ hRN.1 (leB_iff.mp hπR)
    have hR1 : R ≠ .one := fun e => by
      rw [e] at hπRle
      rcases hπRle with e' | h'
      · cases e'
      · exact absurd (lt_oneY hρ h') (by intro e''; cases e'')
    have hRs : R ∈ subs (.Psi .zero (.Xi m q) (sc q)) := subs_psi_p (subs_xi (mem_subs_of_mem_summands hRm))
    have hRne : R ≠ .Psi .zero (.Xi m q) (sc q) := ne_of_size_lt (by
      have := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
      simp only [Tm.size]
      omega)
    have hLR := (hIH R hRs hRne).nat hdR
    have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
      rw [show (info R).seq.dom = dom R from rfl, hdR] at e
      cases e
    have hseq : ∀ n, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat n =
        .Xi m (xA .zero pre (.Xi m (pred q)) ((info R).seq.nat n)) := fun n => by
      rw [he, app_nat_of_not_big hnb n]
      rfl
    exact ladL_of_nat fun hd n => lbi_floor_seed_nat ht hd hq h1 hsum hRK hπRle hdR hR1 hLR hseq n
  · exact h m q pre R σ ht h1 hq hsp hRK hdR hl he hIH

end RTKA.Fund

namespace RTKA.Fund

/-- 全体の帰着（`FloorXiSuccApp3` の ω 型の分岐を証明した後の葉） -/
theorem ladderLB_of_leaves6 (hA : AdjCaseGen) (hD : DiagRestGen2) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest3) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves5 hA hD hS hSA hSD hSI hSX hSM (floorXiSuccApp3_of hFS) hFL hFM

end RTKA.Fund
