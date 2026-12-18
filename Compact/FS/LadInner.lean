import Compact.FS.LadDiagNonreg
import Compact.FS.LadAdjG

/-! 内側の梯子（内側の型の非正則な対角化の `LBI R[γ_k] R[γ_{k+1}]`）のうち、`R` の列が素の `Ψ^0` の段と `Ω` の段（添字は
和でもよい）を重ねたもの（背骨 `PSpine`）の場合。

* `inC_diff`：閉包の差の証人（`z ∈ C(g', d')`、`z ∉ C(g, d)` なら、`z` の部分項で `[d, d')` か `[g, g')` に入るもの）。
* `gap_psi0`：`Ψ^0` の段の隙間。部分項で閉じた集合 `S` の元が引数の区間 `[A, A']` に入らず、閉包の移し替えが成り立てば、
  `S` の元は `[Ψ^0_τ(A), Ψ^0_τ(A')]` にも入らない（同じ階の `Ψ`・`Ξ`・`Ω` の比較の規則による場合分け）。
* `spine_gap`：背骨に沿って、底の隙間（`t` の部分項は `[γ_k, γ_{k+1}]` に入らない、外側の隙間から）を各段に持ち上げる。
* `spine_fr`：各段の `lbi_coll` の前線の条件。`η` は閉じた点なので列 `R'[η]` は上の段の目標をまたがない（`SeqC`）。
* `gap_om_core`・`nofix_*`・`no_prin_between`・`spine_nofix`：`Ω` の段（`Ω_c` が標準形なら `c` は不動点でなく、
  添字が和なら区間に主要項がないので、段の区間に不動点はなく `lbi_om` が使える）。
* `spine_lbi`：背骨に沿った `lbi_coll`・`lbi_om` の繰り返し。正則項の性質は `k ≥ 1` では段の隙間、`k = 0` では `BigGap`。
* `inner_plain`・`InnerLadRest`・`ladderLB_of_leaves13`：内側の梯子は背骨が素でない場合に帰着。 -/

namespace RTKA.Fund

open Tm W

/-- 閉包の差の証人：`z ∈ C(g', d')` で `z ∉ C(g, d)` なら、`z` の部分項 `u` で `d ≤ u < d'` か `g ≤ u < g'` のものがある -/
theorem inC_diff {z g d g' d' : Tm} (hz : WNF z) (hd : WNF d) (hg : WNF g)
    (h' : inC z g' d' = true) (h : inC z g d = false) :
    ∃ u, u ∈ subs z ∧ ((Le d u ∧ Lt u d') ∨ (Le g u ∧ Lt u g')) := by
  by_cases hA : ∀ v, v ∈ subs z → Lt v d' → Lt v d
  · by_cases hB : ∀ v, v ∈ subs z → Lt v g' → Lt v g
    · have := inC_mono z g' d' g d h' hA hB
      rw [h] at this
      cases this
    · obtain ⟨u, hu, hn⟩ := exists_of_not_forall_mem (P := fun v => Lt v g' → Lt v g) (subs z)
        fun hall => hB fun v hv => hall v hv
      have hu' : Lt u g' := Classical.byContradiction fun e => hn fun h1 => absurd h1 e
      have hug : ¬ Lt u g := fun e => hn fun _ => e
      exact ⟨u, hu, Or.inr ⟨le_of_not_ltY (hz.of_mem_subs hu) hg hug, hu'⟩⟩
  · obtain ⟨u, hu, hn⟩ := exists_of_not_forall_mem (P := fun v => Lt v d' → Lt v d) (subs z)
      fun hall => hA fun v hv => hall v hv
    have hu' : Lt u d' := Classical.byContradiction fun e => hn fun h1 => absurd h1 e
    have hud : ¬ Lt u d := fun e => hn fun _ => e
    exact ⟨u, hu, Or.inl ⟨le_of_not_ltY (hz.of_mem_subs hu) hd hud, hu'⟩⟩

/-! ### 和の部分項と挟み込み -/

/-- `Ξ` か Mahlo 型の崩壊（正則項の性質 `RegLB` の対象） -/
def IsXM (u : Tm) : Prop := (∃ m q, u = .Xi m q) ∨ ∃ s ρ a, u = .Psi s ρ a ∧ s ≠ .zero

theorem isXM_ne_plus {u : Tm} (h : IsXM u) : ∀ a b, u ≠ .plus a b := by
  rcases h with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, -⟩ <;> intro a b e <;> cases e

/-- 和 `ofSummands L` の `Ξ`・Mahlo 型の部分項は `L` の元の部分項 -/
theorem xm_subs_ofSummands : ∀ (L : List Tm) {u : Tm}, u ∈ subs (ofSummands L) → IsXM u →
    ∃ x, x ∈ L ∧ u ∈ subs x
  | [], u, h, hX => by
    simp only [ofSummands, subs, List.mem_singleton] at h
    subst h
    rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  | [a], u, h, _ => ⟨a, List.mem_cons_self, h⟩
  | a :: b :: rest, u, h, hX => by
    have e : ofSummands (a :: b :: rest) = .plus a (ofSummands (b :: rest)) := rfl
    rw [e] at h
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact absurd h (isXM_ne_plus hX _ _)
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, hu⟩ := xm_subs_ofSummands (b :: rest) h hX
      exact ⟨x, List.mem_cons_of_mem _ hx, hu⟩

/-- `x ⊕ y` の `Ξ`・Mahlo 型の部分項は `x` か `y` の部分項 -/
theorem xm_subs_oadd {x y u : Tm} (h : u ∈ subs (oadd x y)) (hX : IsXM u) : u ∈ subs x ∨ u ∈ subs y := by
  unfold oadd at h
  split at h
  · exact Or.inl h
  · rename_i hd r hs
    obtain ⟨z, hz, hu⟩ := xm_subs_ofSummands _ h hX
    rcases List.mem_append.mp hz with hz | hz
    · exact Or.inl (subs_trans (mem_subs_of_mem_summands (List.takeWhile_subset _ hz)) hu)
    · exact Or.inr (subs_trans (mem_subs_of_mem_summands hz) hu)

theorem mem_subs_plus_iff {a b u : Tm} : u ∈ subs (.plus a b) ↔ u = .plus a b ∨ u ∈ subs a ∨ u ∈ subs b := by
  show u ∈ (Tm.plus a b :: (subs a ++ subs b)) ↔ _
  simp only [List.mem_cons, List.mem_append]

theorem mem_subs_psi_iff {s p a u : Tm} :
    u ∈ subs (.Psi s p a) ↔ u = .Psi s p a ∨ u ∈ subs s ∨ u ∈ subs p ∨ u ∈ subs a := by
  show u ∈ (Tm.Psi s p a :: (subs s ++ subs p ++ subs a)) ↔ _
  simp only [List.mem_cons, List.mem_append, or_assoc]

theorem not_xm_zero : ¬ IsXM .zero := by
  rintro (⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩) <;> cases e

theorem not_xm_one : ¬ IsXM .one := by
  rintro (⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩) <;> cases e

theorem not_xm_plus {a b : Tm} : ¬ IsXM (.plus a b) := by
  rintro (⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩) <;> cases e

theorem not_xm_psi0 {p a : Tm} : ¬ IsXM (.Psi .zero p a) := by
  rintro (⟨m, q, e⟩ | ⟨s, ρ, a, e, hs⟩)
  · cases e
  · cases e
    exact hs rfl

theorem subs_zero_eq {u : Tm} (h : u ∈ subs .zero) : u = .zero := by
  simpa [subs] using h

theorem subs_one_eq {u : Tm} (h : u ∈ subs .one) : u = .one := by
  simpa [subs] using h

/-- `z + 1` の `Ξ`・Mahlo 型の部分項は `z` の部分項 -/
theorem xm_subs_succT : ∀ {z u : Tm}, u ∈ subs (succT z) → IsXM u → u ∈ subs z
  | .zero, u, h, hX => by
    have e := subs_one_eq h
    subst e
    exact absurd hX not_xm_one
  | .plus a b, u, h, hX => by
    rcases mem_subs_plus_iff.mp h with e | h | h
    · subst e
      exact absurd hX not_xm_plus
    · exact subs_plus_l h
    · exact subs_plus_r (xm_subs_succT h hX)
  | .one, u, h, hX | .K _, u, h, hX | .Om _, u, h, hX | .Xi _ _, u, h, hX | .Psi _ _ _, u, h, hX => by
    rcases mem_subs_plus_iff.mp h with e | h | h
    · subst e
      exact absurd hX not_xm_plus
    · exact h
    · have e := subs_one_eq h
      subst e
      exact absurd hX not_xm_one

/-- 目標の底の `Ξ`・Mahlo 型の部分項は目標の部分項 -/
theorem xm_subs_base {π u : Tm} (hπt : IsTgt π) (h : u ∈ subs (base π)) (hX : IsXM u) : u ∈ subs π := by
  rcases hπt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
  · rcases mem_subs_psi_iff.mp h with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact h
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
  · rcases mem_subs_psi_iff.mp h with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact h
    · exact subs_xi (xm_subs_succT h hX)
  · rcases mem_subs_psi_iff.mp h with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact h
    · exact subs_psi_a (xm_subs_succT h hX)

/-- 主要項どうしの `cmpP` が等しければ同じ項 -/
theorem eq_of_cmpP_eq {x y : Tm} (hx : WNF x) (hy : WNF y) (hxp : isPrincipal x = true)
    (hyp : isPrincipal y = true) (h : cmpP x y = .eq) : x = y := by
  refine FWOrder.eq hx hy ?_
  rw [cmp_eq, summands_principal hxp, summands_principal hyp, cmpList_cons_cons_eq _ _ h, cmpList_nil_nil]

/-- 挟み込み：`Q ⊕ x ≤ u ≤ Q ⊕ x'`（`x`・`x'` は主要項）なら、`u` の加数に `[x, x']` の元がある -/
theorem sandwich_summand {Q T T' : List Tm} {x x' A A' u : Tm} (hQ : ∀ s, s ∈ Q → WNF s ∧ isPrincipal s = true)
    (hxF : WNF x) (hxp : isPrincipal x = true) (hx'F : WNF x') (hx'p : isPrincipal x' = true)
    (hxx' : Le x x') (huF : WNF u) (hS1 : summands A = Q ++ x :: T) (hS2 : summands A' = Q ++ x' :: T')
    (h1 : Le A u) (h2 : Le u A') :
    ∃ h, h ∈ summands u ∧ Le x h ∧ Le h x' := by
  rcases h1 with e1 | h1
  · refine ⟨x, ?_, Or.inl rfl, hxx'⟩
    rw [← e1, hS1]
    exact List.mem_append_right _ List.mem_cons_self
  rcases h2 with e2 | h2
  · refine ⟨x', ?_, hxx', Or.inl rfl⟩
    rw [e2, hS2]
    exact List.mem_append_right _ List.mem_cons_self
  unfold Lt at h1 h2
  rw [cmp_eq, hS1] at h1
  rw [cmp_eq, hS2] at h2
  have hall : ∀ s, s ∈ Q ++ summands u → WNF s ∧ isPrincipal s = true := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hQ s hs
    · exact ⟨huF.of_mem_subs (mem_subs_of_mem_summands hs), (nfl_summands huF).1 s hs |>.2⟩
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := cmpList_sandwich Q hall h1 h2
  cases Z with
  | nil => rw [cmpList_cons_nil] at hZ1; cases hZ1
  | cons h rest =>
    have hmem : h ∈ summands u := by rw [hZ]; exact List.mem_append_right _ List.mem_cons_self
    have hhF : WNF h := huF.of_mem_subs (mem_subs_of_mem_summands hmem)
    have hhp : isPrincipal h = true := ((nfl_summands huF).1 h hmem).2
    refine ⟨h, hmem, ?_, ?_⟩
    · cases e : cmpP x h with
      | lt => exact Or.inr ((lt_principal_iff hxp hhp).mpr e)
      | eq => exact Or.inl (eq_of_cmpP_eq hxF hhF hxp hhp e)
      | gt => rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at hZ1; cases hZ1
    · cases e : cmpP h x' with
      | lt => exact Or.inr ((lt_principal_iff hhp hx'p).mpr e)
      | eq => exact Or.inl (eq_of_cmpP_eq hhF hx'F hhp hx'p e)
      | gt => rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at hZ2; cases hZ2

/-- `Ψ^0` の段の隙間：部分項で閉じた集合 `S` の元が `[A, A']` に入らず、区間の `Ψ` の元で閉包の移し替え
    `A ∈ C(a, v) → A' ∈ C(a, v)` が成り立てば、`S` の元は `[Ψ^0_τ(A), Ψ^0_τ(A')]` にも入らない -/
theorem gap_psi0 {τ A A' : Tm} (S : Tm → Prop) (hSF : ∀ v, S v → WNF v)
    (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hy : WNF (.Psi .zero τ A)) (hy' : WNF (.Psi .zero τ A')) (hAA' : Lt A A')
    (hAG : ∀ u, S u → Le A u → Le u A' → False)
    (hCT : ∀ s κ a, S (.Psi s κ a) → Lt (.Psi .zero τ A) (.Psi s κ a) → Lt (.Psi s κ a) (.Psi .zero τ A') →
      inC A a (.Psi s κ a) = true → inC A' a (.Psi s κ a) = true) :
    ∀ v, S v → Le (.Psi .zero τ A) v → Le v (.Psi .zero τ A') → False := by
  have hτF := hy.psi.piF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hy'τ : Lt (.Psi .zero τ A') τ := lt_psi_targetY hy'
  have hτ0 : τ ≠ .zero := hy.psi.tgt.ne_zero
  have hlevτ : 1 ≤ lev τ := lev_posY hτF hτ0
  suffices H : ∀ n, ∀ v, v.size ≤ n → S v → Le (.Psi .zero τ A) v → Le v (.Psi .zero τ A') → False from
    fun v => H v.size v (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro v h
    have := Tm.size_pos v
    omega
  | succ n ih =>
    intro v hsz hv h1 h2
    have hvF := hSF v hv
    -- 階は等しい
    have hlv : lev v = lev τ := by
      rcases Nat.lt_trichotomy (lev v) (lev τ) with hl | hl | hl
      · exact absurd (lt_of_lev_lt' (b := .Psi .zero τ A) hl) (not_lt_of_leY hy hvF h1)
      · exact hl
      · exact absurd (lt_of_lev_lt' (a := .Psi .zero τ A') hl) (not_lt_of_leY hvF hy' h2)
    -- 真の区間
    have hne1 : ∀ v', v' ≠ .Psi .zero τ A → Le (.Psi .zero τ A) v' → Lt (.Psi .zero τ A) v' := fun v' hn h =>
      h.resolve_left fun e => hn e.symm
    have hne2 : ∀ v', v' ≠ .Psi .zero τ A' → Le v' (.Psi .zero τ A') → Lt v' (.Psi .zero τ A') := fun v' hn h =>
      h.resolve_left hn
    -- 部分項の閉包の差からの矛盾
    have hdiff : ∀ z, WNF z → z.size ≤ n → (∀ u, u ∈ subs z → S u) →
        inC z A' (.Psi .zero τ A') = true → inC z A (.Psi .zero τ A) = false → False := by
      intro z hzF hzs hzS h' h0
      obtain ⟨u, hu, h | h⟩ := inC_diff hzF hy hAF h' h0
      · exact ih u (Nat.le_trans (size_le_of_mem_subs hu) hzs) (hzS u hu) h.1 (Or.inr h.2)
      · exact hAG u (hzS u hu) h.1 (Or.inr h.2)
    cases v with
    | zero => exact absurd (zero_lt (t := .Psi .zero τ A) (by intro e; cases e)) (not_lt_of_leY hy WNF.zero h1)
    | one =>
      exact absurd (one_lt_of_prin hy rfl (by intro e; cases e)) (not_lt_of_leY hy WNF.one h1)
    | K m =>
      have hm := hvF.k
      have hlt : Lt (.K m) (.Psi .zero τ A) := by
        rcases triY hvF hy with h | h | h
        · exact h
        · cases h
        · have := (lt_K_iffY hy hm).mp h
          simp only [lev] at this hlv
          omega
      exact absurd hlt (not_lt_of_leY hy hvF h1)
    | plus a b =>
      obtain ⟨ha, -, hap, -⟩ := hvF.plus
      have h1' : Le (.Psi .zero τ A) a := (lt_prin_plus_iffY hy rfl hvF).mp (hne1 _ (by intro e; cases e) h1)
      have hav : Lt a (.plus a b) := (lt_prin_plus_iffY ha hap hvF).mpr (Or.inl rfl)
      have h2' : Le a (.Psi .zero τ A') :=
        Or.inr (lt_transY ha hvF hy' hav (hne2 _ (by intro e; cases e) h2))
      exact ih a (by simp only [Tm.size] at hsz; omega) (hSsub _ a hv (by simp [subs, self_mem_subs])) h1' h2'
    | Om e =>
      have heF := hvF.om.1
      have heS : S e := hSsub _ e hv (mem_subs_om e)
      have hes : e.size ≤ n := by simp only [Tm.size] at hsz; omega
      have h1s := hne1 _ (by intro e'; cases e') h1
      have h2s := hne2 _ (by intro e'; cases e') h2
      rcases hy.shape with ⟨c, rfl, -⟩ | hsh
      · have := (lt_psi_omY hy heF).mp h1s
        exact not_lt_of_leY hy.psiOm.1 heF this ((lt_om_psiY hy').mp h2s)
      · have hOF : IsOF (.Psi .zero τ A) := IsOF.psi hy (notOm_of_shape hsh)
        have hOF' : IsOF (.Psi .zero τ A') := IsOF.psi hy' (notOm_of_shape hsh)
        exact ih e hes heS (Or.inr ((lt_OF_omG hOF hy heF).mp h1s)) (Or.inr ((lt_om_OFG hOF').mp h2s))
    | Xi m q =>
      have hqF := hvF.xi.2.1
      have hqS : ∀ u, u ∈ subs q → S u := fun u hu => hSsub _ u hv (subs_xi hu)
      have hqs : q.size ≤ n := by simp only [Tm.size] at hsz; omega
      have hl : lev τ = m := by simp only [lev] at hlv; omega
      have h1s := (lt_psi_xiY hl).mp (hne1 _ (by intro e'; cases e') h1)
      have h2s := (lt_xi_psiY hl).mp (hne2 _ (by intro e'; cases e') h2)
      rw [lt_psi_xiY hl] at h2s
      have h2a : ¬ (cmp τ (.Xi m q) ≠ .gt) := fun h => h2s (Or.inl h)
      have h2b : ¬ (Lt q A' ∧ inC q A' (.Psi .zero τ A') = false) := fun h => h2s (Or.inr h)
      rcases h1s with h | ⟨hqA, hC0⟩
      · exact h2a h
      · have hC1 : inC q A' (.Psi .zero τ A') = true := by
          cases hc : inC q A' (.Psi .zero τ A') with
          | true => rfl
          | false => exact absurd ⟨lt_transY hqF hAF hA'F hqA hAA', hc⟩ h2b
        exact hdiff q hqF hqs hqS hC1 hC0
    | Psi s κ a =>
      have hP := hvF.psi
      have hsF := hP.xiF
      have hκF := hP.piF
      have haF := hP.aF
      have hκS : S κ := hSsub _ κ hv (subs_psi_p (self_mem_subs κ))
      have haS : S a := hSsub _ a hv (subs_psi_a (self_mem_subs a))
      have hsS' : ∀ u, u ∈ subs s → S u := fun u hu => hSsub _ u hv (subs_psi_s hu)
      have hκS' : ∀ u, u ∈ subs κ → S u := fun u hu => hSsub _ u hv (subs_psi_p hu)
      have haS' : ∀ u, u ∈ subs a → S u := fun u hu => hSsub _ u hv (subs_psi_a hu)
      have hss : s.size ≤ n := by simp only [Tm.size] at hsz; omega
      have hκs : κ.size ≤ n := by simp only [Tm.size] at hsz; omega
      have has : a.size ≤ n := by simp only [Tm.size] at hsz; omega
      have hl : lev τ = lev κ := by simp only [lev] at hlv; omega
      -- 端点
      by_cases e1 : Tm.Psi s κ a = .Psi .zero τ A
      · injection e1 with _ _ e
        subst e
        exact hAG a haS (Or.inl rfl) (Or.inr hAA')
      by_cases e2 : Tm.Psi s κ a = .Psi .zero τ A'
      · injection e2 with _ _ e
        subst e
        exact hAG a haS (Or.inr hAA') (Or.inl rfl)
      have h1s := hne1 _ e1 h1
      have h2s := hne2 _ e2 h2
      have hvτ : Lt (.Psi s κ a) τ := lt_transY hvF hy' hτF h2s hy'τ
      have H1 := (lt_psi_psiY hl (fun e => e1 e.symm)).mp h1s
      have H2 := (lt_psi_psiY hl.symm e2).mp h2s
      rcases H1 with H1 | ⟨-, hyκ, H1⟩
      · exact H1 hvτ
      rcases H2 with H2 | ⟨-, -, H2⟩
      · -- `κ ≤ y'`
        exact ih κ hκs hκS (Or.inr hyκ) (le_of_not_ltY hy' hκF H2)
      rcases H1 with c1 | c2 | c3 | c4
      · rcases H2 with d1 | d2 | d3 | d4
        · exact hAG a haS (Or.inr c1.1) (Or.inr d1.1)
        · exact d2.2 ⟨hCT s κ a hv h1s h2s c1.2.1, c1.2.2.1, c1.2.2.2⟩
        · exact not_lt_zero _ d3.2.2.1
        · rw [inC_zero] at d4
          cases d4.2
      · rcases H2 with d1 | d2 | d3 | d4
        · -- 成分の閉包の差
          by_cases ea : inC a A (.Psi .zero τ A) = true
          · by_cases es : inC s A (.Psi .zero τ A) = true
            · have eκ : inC κ A (.Psi .zero τ A) = false := by
                cases h : inC κ A (.Psi .zero τ A) with
                | false => rfl
                | true => exact absurd ⟨ea, es, h⟩ c2.2
              exact hdiff κ hκF hκs hκS' d1.2.2.2 eκ
            · exact hdiff s hsF hss hsS' d1.2.2.1 (by simpa using es)
          · exact hdiff a haF has haS' d1.2.1 (by simpa using ea)
        · have haA : Le a A := le_of_ne_gtY haF hAF c2.1
          have hA'a : Le A' a := le_of_ne_gtY hA'F haF d2.1
          exact not_lt_of_leY hA'F hAF (le_transY hA'F haF hAF hA'a haA) hAA'
        · exact not_lt_zero _ d3.2.2.1
        · rw [inC_zero] at d4
          cases d4.2
      · have e : A = a := FWOrder.eq hAF haF c3.1
        subst e
        exact hAG A haS (Or.inl rfl) (Or.inr hAA')
      · exact not_lt_zero _ c4.1

/-! ### 素の `Ψ^0` の背骨 -/

/-- 素の背骨：`R` の big 型の列は、目標 `π` の列から、調整・種のない `Ψ^0` の段と `Ω` の段（添字は和でもよい）を
    重ねたもの -/
inductive PSpine (π : Tm) : Tm → Prop
  | base : PSpine π π
  | psi {τ Y R' : Tm} {Q : List Tm} : summands Y = Q ++ [R'] → Lt π τ → dom (.Psi .zero τ Y) = .big π →
      (∀ ζ, WNF ζ → (info (.Psi .zero τ Y)).seq.big ζ = .Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big ζ))) →
      PSpine π R' → PSpine π (.Psi .zero τ Y)
  | om {c c' : Tm} {Q : List Tm} : summands c = Q ++ [c'] → dom (.Om c) = .big π →
      (∀ ζ, (info (.Om c)).seq.big ζ = .Om (sc (oadd (ofSummands Q) ((info c').seq.big ζ)))) →
      PSpine π c' → PSpine π (.Om c)
  /-- 有効性の調整 `c` つきの `Ψ^0` の段（`c` は目標の引数の下限 `Q ⊕ T` の `T` の接頭辞か `T + 1`） -/
  | psiA {τ Y R' c r : Tm} {Q T : List Tm} : summands Y = Q ++ [R'] → Lt π τ → dom (.Psi .zero τ Y) = .big π →
      argR? τ = some r → summands r = Q ++ T → ((∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T)) →
      (∀ ζ, (info (.Psi .zero τ Y)).seq.big ζ =
        .Psi .zero τ (oadd (ofSummands Q) (oadd c ((info R').seq.big ζ)))) →
      PSpine π R' → PSpine π (.Psi .zero τ Y)

theorem PSpine.domBig {π R : Tm} (hπt : IsTgt π) (h : PSpine π R) : dom R = .big π := by
  cases h with
  | base =>
    show (info π).seq.dom = _
    rw [info_tgt_reg hπt]
    rfl
  | psi _ _ hd _ _ => exact hd
  | om _ hd _ _ => exact hd
  | psiA _ _ hd _ _ _ _ _ => exact hd

theorem PSpine.prin {π R ζ : Tm} (h : PSpine π R) (h0 : isPrincipal ((info π).seq.big ζ) = true)
    (hζ : WNF ζ := by assumption) :
    isPrincipal ((info R).seq.big ζ) = true := by
  cases h with
  | base => exact h0
  | psi _ _ _ hb _ => rw [hb _ hζ]; rfl
  | om _ _ hb _ => rw [hb]; rfl
  | psiA _ _ _ _ _ _ hb _ => rw [hb]; rfl

/-- 背骨の項の列の項は `1` でない（底の列の項が `1` でなければ） -/
theorem PSpine.big_ne_one {π R ζ : Tm} (h : PSpine π R) (h0 : (info π).seq.big ζ ≠ .one)
    (hζ : WNF ζ := by assumption) :
    (info R).seq.big ζ ≠ .one := by
  cases h with
  | base => exact h0
  | psi _ _ _ hb _ => rw [hb _ hζ]; intro e; cases e
  | om _ _ hb _ => rw [hb]; intro e; cases e
  | psiA _ _ _ _ _ _ hb _ => rw [hb]; intro e; cases e

/-! ### 調整つきの段の道具 -/

theorem argR_mem_subs {τ r : Tm} (hr : argR? τ = some r) : r ∈ subs τ := by
  cases τ with
  | Xi m q =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    exact subs_xi (self_mem_subs _)
  | Psi s p γ =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    exact subs_psi_a (self_mem_subs _)
  | _ => simp [argR?] at hr

/-- 目標の引数の下限の前線は目標の前線 -/
theorem fr_argR_sub {τ r ρ : Tm} (hr : argR? τ = some r) (hτρ : ¬ Lt τ ρ) :
    ∀ f, f ∈ fr ρ r → f ∈ fr ρ τ := by
  intro f hf
  cases τ with
  | Xi m q =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    simp only [fr, hτρ, ↓reduceIte]
    exact hf
  | Psi s p γ =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    simp only [fr, hτρ, ↓reduceIte, List.mem_append]
    exact Or.inr hf
  | _ => simp [argR?] at hr

/-- 調整 `c` の基本的な事実：加数は目標の引数の下限の加数か `1` で、`Q` の各加数以下 -/
theorem adjc_facts {τ r c : Tm} {Q T : List Tm} (hτF : WNF τ) (hr : argR? τ = some r)
    (hrT : summands r = Q ++ T) (hc : (∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T)) :
    WNF c ∧ (∀ s, s ∈ summands c → s ∈ summands r ∨ s = .one) ∧
      (∀ s, s ∈ Q → ∀ u, u ∈ summands c → Le u s) := by
  have hrF := wnf_of_argR hτF hr
  have hrN : NFL (Q ++ T) := hrT ▸ nfl_summands hrF
  have hQN := nfl_append_left hrN
  have hTN := nfl_append_right hrN
  rcases hc with ⟨k, rfl⟩ | rfl
  · have hkN := (ofSummands_take_le hTN k).1
    have hsc : summands (ofSummands (T.take k)) = T.take k := summands_ofSummands _ (nfl_principal hkN)
    refine ⟨wnf_ofSummands hkN, fun s hs => ?_, fun s hs u hu => ?_⟩
    · rw [hsc] at hs
      exact Or.inl (by rw [hrT]; exact List.mem_append_right _ (List.mem_of_mem_take hs))
    · rw [hsc] at hu
      exact nfl_split_ge hrN s hs u (List.mem_of_mem_take hu)
  · have hTF := wnf_ofSummands hTN
    have hsc : summands (succT (ofSummands T)) = T ++ [.one] := by
      rw [summands_succT, summands_ofSummands _ (nfl_principal hTN)]
    refine ⟨succT_WNF hTF, fun s hs => ?_, fun s hs u hu => ?_⟩
    · rw [hsc] at hs
      rcases List.mem_append.mp hs with hs | hs
      · exact Or.inl (by rw [hrT]; exact List.mem_append_right _ hs)
      · exact Or.inr (List.mem_singleton.mp hs)
    · rw [hsc] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact nfl_split_ge hrN s hs u hu
      · rw [List.mem_singleton.mp hu]
        by_cases e : s = .one
        · exact Or.inl e.symm
        · exact Or.inr (one_lt_of_prin (hQN.1 s hs).1 (hQN.1 s hs).2 e)

/-- 調整 `c` の前線は目標の引数の下限の前線 -/
theorem fr_adjc {r c ρ : Tm} {Q T : List Tm} (hrF : WNF r) (hrT : summands r = Q ++ T)
    (hc : (∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T)) :
    ∀ f, f ∈ fr ρ c → f ∈ fr ρ r := by
  have hrN : NFL (Q ++ T) := hrT ▸ nfl_summands hrF
  have hTN := nfl_append_right hrN
  intro f hf
  rcases hc with ⟨k, rfl⟩ | rfl
  · have hkN := (ofSummands_take_le hTN k).1
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff (wnf_ofSummands hkN)).mp hf
    rw [summands_ofSummands _ (nfl_principal hkN)] at hs
    exact (mem_fr_iff hrF).mpr ⟨s, by rw [hrT]; exact List.mem_append_right _ (List.mem_of_mem_take hs), hfs⟩
  · rw [fr_succT] at hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff (wnf_ofSummands hTN)).mp hf
    rw [summands_ofSummands _ (nfl_principal hTN)] at hs
    exact (mem_fr_iff hrF).mpr ⟨s, by rw [hrT]; exact List.mem_append_right _ hs, hfs⟩

/-- 調整 `c` の `Ξ`・Mahlo 型の部分項は目標の引数の下限の部分項 -/
theorem xm_subs_adjc {r c : Tm} {Q T : List Tm} (hrT : summands r = Q ++ T)
    (hc : (∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T)) :
    ∀ u, u ∈ subs c → IsXM u → u ∈ subs r := by
  intro u hu hX
  rcases hc with ⟨k, rfl⟩ | rfl
  · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands (T.take k) hu hX
    exact subs_trans (mem_subs_of_mem_summands (by rw [hrT]; exact List.mem_append_right _ (List.mem_of_mem_take hx))) hux
  · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands T (xm_subs_succT hu hX) hX
    exact subs_trans (mem_subs_of_mem_summands (by rw [hrT]; exact List.mem_append_right _ hx)) hux

theorem takeWhile_congr_mem {p q : Tm → Bool} : ∀ {l : List Tm}, (∀ s, s ∈ l → p s = q s) →
    l.takeWhile p = l.takeWhile q
  | [], _ => rfl
  | a :: l, h => by
    have ih := takeWhile_congr_mem (p := p) (q := q) (l := l) (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [List.takeWhile, h a List.mem_cons_self, ih]

/-- 調整 `c` の加数が区間 `[x, x']` に入らなければ、`c ⊕ x` と `c ⊕ x'` の `c` の残る部分 `cc` は同じ -/
theorem adj_fixed {c x x' : Tm} (hcF : WNF c) (hxF : WNF x) (hxp : isPrincipal x = true)
    (hx'F : WNF x') (hx'p : isPrincipal x' = true) (hxx' : Lt x x')
    (hno : ∀ s, s ∈ summands c → Le x s → Le s x' → False) :
    ∃ cc, summands (oadd c x) = cc ++ [x] ∧ summands (oadd c x') = cc ++ [x'] ∧
      (∀ s, s ∈ cc → s ∈ summands c ∧ Lt x' s) := by
  have hcN := nfl_summands hcF
  have hsx := summands_oadd (summands_principal hxp) (nfl_principal hcN) (fun s hs => by
    rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp)
  have hsx' := summands_oadd (summands_principal hx'p) (nfl_principal hcN) (fun s hs => by
    rw [summands_principal hx'p, List.mem_singleton] at hs; rw [hs]; exact hx'p)
  have hiff : ∀ s, s ∈ summands c → leB x s = leB x' s := by
    intro s hs
    have hsF := (hcN.1 s hs).1
    cases e' : leB x' s with
    | true =>
      have h1 : Le x' s := le_of_ne_gtY hx'F hsF (leB_iff.mp e')
      exact leB_iff.mpr (ne_gt_of_le (le_transY hxF hx'F hsF (Or.inr hxx') h1))
    | false =>
      cases e : leB x s with
      | false => rfl
      | true =>
        exfalso
        have h1 : Le x s := le_of_ne_gtY hxF hsF (leB_iff.mp e)
        have h2 : Lt s x' := Classical.byContradiction fun hn => by
          have := le_of_not_ltY hsF hx'F hn
          rw [leB_iff.mpr (ne_gt_of_le this)] at e'
          cases e'
        exact hno s hs h1 (Or.inr h2)
  have heq := takeWhile_congr_mem hiff
  refine ⟨(summands c).takeWhile (fun s => leB x' s), ?_, ?_, fun s hs => ?_⟩
  · rw [hsx, heq, summands_principal hxp]
  · rw [hsx', summands_principal hx'p]
  · have hsc := (List.takeWhile_sublist _).subset hs
    have hsF := (hcN.1 s hsc).1
    have h1 : Le x' s := le_of_ne_gtY hx'F hsF (leB_iff.mp (mem_takeWhile_imp hs))
    rcases h1 with e | h1
    · exact absurd (hno s hsc (Or.inr (e ▸ hxx')) (Or.inl e.symm)) id
    · exact ⟨hsc, h1⟩

/-- 調整つきの段の引数の加数：`Q ⊕ (c ⊕ x)` の加数は `Q`、`c` の一部、`x`（`x` は主要項） -/
theorem adj_summands {Q : List Tm} {c x : Tm} (hQN : NFL Q) (hcF : WNF c) (hxF : WNF x)
    (hxp : isPrincipal x = true)
    (hcQ : ∀ s, s ∈ Q → ∀ u, u ∈ summands c → Le u s) (hxQ : ∀ s, s ∈ Q → Le x s) :
    ∃ cc, summands (oadd (ofSummands Q) (oadd c x)) = Q ++ (cc ++ [x]) ∧ (∀ s, s ∈ cc → s ∈ summands c) := by
  have hcN := nfl_summands hcF
  have hsx := summands_oadd (summands_principal hxp) (nfl_principal hcN) (fun s hs => by
    rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp)
  rw [summands_principal hxp] at hsx
  refine ⟨(summands c).takeWhile (fun s => leB x s), ?_, fun s hs => (List.takeWhile_sublist _).subset hs⟩
  rw [summands_oadd_le hQN (wnf_oadd hcF hxF) (fun s hs u hu => by
      rw [hsx] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hcQ s hs u ((List.takeWhile_sublist _).subset hu)
      · rw [List.mem_singleton.mp hu]; exact hxQ s hs), hsx]

/-- 目標の列の項は `1` でない（底は `1` より大きい） -/
theorem big_tgt_ne_one' {π ξ : Tm} (hπF : WNF π) (hπt : IsTgt π) (hξF : WNF ξ) : (info π).seq.big ξ ≠ .one := by
  intro e
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
  have hle : Le (base π) ((info π).seq.big ξ) := by
    rw [info_tgt_reg hπt]
    exact le_oadd_left (by rw [hbe]; exact hbF) hξF
  rw [e, hbe] at hle
  exact not_lt_of_leY hbF WNF.one hle (one_lt_of_prin hbF rfl (by intro h; cases h))

/-- 隙間のある段：調整 `c` の加数（目標の部分項か `1`）は `[x, x']` に入らないので、`c ⊕ x` と `c ⊕ x'` の
    `c` の残る部分は同じ -/
theorem adj_level_fixed {τ Y r c x x' : Tm} (S : Tm → Prop) (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hS : S (.Psi .zero τ Y)) (hr : argR? τ = some r) (hcF : WNF c)
    (hcs : ∀ s, s ∈ summands c → s ∈ summands r ∨ s = .one)
    (hxF : WNF x) (hxp : isPrincipal x = true) (hx'F : WNF x') (hx'p : isPrincipal x' = true) (hxx' : Lt x x')
    (hx1 : Lt .one x) (hG' : ∀ v, S v → Le x v → Le v x' → False) :
    ∃ cc, summands (oadd c x) = cc ++ [x] ∧ summands (oadd c x') = cc ++ [x'] ∧
      (∀ s, s ∈ cc → s ∈ summands c ∧ Lt x' s) := by
  refine adj_fixed hcF hxF hxp hx'F hx'p hxx' fun s hs h1 h2 => ?_
  rcases hcs s hs with hs' | e
  · exact hG' s (hSsub _ _ hS (subs_psi_p (subs_trans (argR_mem_subs hr) (mem_subs_of_mem_summands hs')))) h1 h2
  · rw [e] at h1
    exact not_lt_of_leY hxF WNF.one h1 hx1

/-- 隙間のある段の引数の加数：`Q ⊕ (c ⊕ x)` と `Q ⊕ (c ⊕ x')` の加数は `Q ++ cc` に `x`・`x'` を足したもの -/
theorem adj_level_summands {Q cc : List Tm} {c x x' : Tm} (hQN : NFL Q) (hcF : WNF c)
    (hcQ : ∀ s, s ∈ Q → ∀ u, u ∈ summands c → Le u s) (hxF : WNF x) (hx'F : WNF x') (hxx' : Lt x x')
    (hgex' : ∀ s, s ∈ Q → Le x' s)
    (hsx : summands (oadd c x) = cc ++ [x]) (hsx' : summands (oadd c x') = cc ++ [x'])
    (hcc : ∀ s, s ∈ cc → s ∈ summands c ∧ Lt x' s) :
    (∀ s, s ∈ Q ++ cc → WNF s ∧ isPrincipal s = true) ∧
      summands (oadd (ofSummands Q) (oadd c x)) = (Q ++ cc) ++ [x] ∧
      summands (oadd (ofSummands Q) (oadd c x')) = (Q ++ cc) ++ [x'] := by
  have hcN := nfl_summands hcF
  have hcxF := wnf_oadd hcF hxF
  have hcx'F := wnf_oadd hcF hx'F
  have hge1 : ∀ s, s ∈ Q → ∀ u, u ∈ summands (oadd c x) → Le u s := by
    intro s hs u hu
    rw [hsx] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hcQ s hs u (hcc u hu).1
    · rw [List.mem_singleton.mp hu]
      exact le_transY hxF hx'F (hQN.1 s hs).1 (Or.inr hxx') (hgex' s hs)
  have hge2 : ∀ s, s ∈ Q → ∀ u, u ∈ summands (oadd c x') → Le u s := by
    intro s hs u hu
    rw [hsx'] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hcQ s hs u (hcc u hu).1
    · rw [List.mem_singleton.mp hu]
      exact hgex' s hs
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact hQN.1 s hs
    · exact hcN.1 s (hcc s hs).1
  · rw [summands_oadd_le hQN hcxF hge1, hsx, List.append_assoc]
  · rw [summands_oadd_le hQN hcx'F hge2, hsx', List.append_assoc]

/-- 背骨の段の基本的な事実（`Y` は段の引数か `Ω` の添字、`R'` はその最後の加数） -/
theorem level_facts {π Y R' : Tm} {Q : List Tm} (hπt : IsTgt π) (hYF : WNF Y)
    (hsum : summands Y = Q ++ [R']) (hR' : PSpine π R') :
    NFL (Q ++ [R']) ∧ WNF R' ∧ R' ∈ summands Y ∧
      ∀ ζ, WNF ζ → Lt ζ π → isPrincipal ((info R').seq.big ζ) = true →
        WNF ((info R').seq.big ζ) ∧ Lt ((info R').seq.big ζ) R' ∧
        summands (oadd (ofSummands Q) ((info R').seq.big ζ)) = Q ++ [(info R').seq.big ζ] ∧
        ∀ s, s ∈ Q → Le ((info R').seq.big ζ) s := by
  have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
  have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
  have hQN := nfl_append_left hN
  refine ⟨hN, hR'F, hR'm, fun ζ hζF hζπ hxp => ?_⟩
  have hxF := (hR'U.good.1 ζ hζF hζπ).1
  have hxR := (hR'U.good.1 ζ hζF hζπ).2
  refine ⟨hxF, hxR, ?_, fun s hs => ?_⟩
  · rw [summands_oadd_pre hQN hxF (head_le_pre (rest := []) hN hxF hxR), summands_principal hxp]
  · have hsF := (hQN.1 s hs).1
    exact le_of_ne_gtY hxF hsF (leB_iff.mp (head_le_pre (rest := []) hN hxF hxR s _ [] hs
      (summands_principal hxp)))

/-! ### `Ω` の段の道具 -/

theorem summands_sc_of {A : Tm} {Q : List Tm} {x : Tm} (h : summands A = Q ++ [x]) :
    summands (sc A) = Q ++ [x, .one] := by
  show summands (succT A) = _
  rw [summands_succT, h, List.append_assoc]
  rfl

theorem mem_subs_om_iff {a u : Tm} : u ∈ subs (.Om a) ↔ u = .Om a ∨ u ∈ subs a := by
  show u ∈ (Tm.Om a :: subs a) ↔ _
  simp only [List.mem_cons]

theorem not_xm_om {a : Tm} : ¬ IsXM (.Om a) := by
  rintro (⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩) <;> cases e

/-- `Ω` の不動点になる主要項は `K_m` か `IsOF` -/
theorem om_fixed_cases : ∀ {z : Tm}, WNF z → isPrincipal z = true → omegaFixed z = true →
    (∃ m, z = .K m) ∨ IsOF z
  | .K m, _, _, _ => Or.inl ⟨m, rfl⟩
  | .Xi m q, _, _, _ => Or.inr (Or.inl ⟨m, q, rfl⟩)
  | .Psi s p a, hz, _, hf => by
    refine Or.inr (IsOF.psi hz fun c e => ?_)
    subst e
    have h0 := (WNF.psiOm hz).2.2.2.2.2
    subst h0
    simp [omegaFixed, isInacc] at hf
  | .zero, _, hp, _ => by cases hp
  | .one, _, _, hf => by simp [omegaFixed] at hf
  | .plus _ _, _, hp, _ => by cases hp
  | .Om _, _, _, hf => by simp [omegaFixed] at hf

theorem omHat_eq_of {z : Tm} (h0 : z ≠ .zero) (h : ¬ (isPrincipal z = true ∧ omegaFixed z = true)) :
    omHat z = .Om z := by
  unfold omHat
  simp only [h0, ↓reduceIte]
  cases e1 : isPrincipal z <;> cases e2 : omegaFixed z <;> simp_all

/-- `Ω_c` が標準形なら `c` は `Ω` の不動点でない -/
theorem not_OF_of_om {c : Tm} (h : WNF (.Om c)) : ¬ IsOF c := fun hOF =>
  Lt.irrefl c ((lt_OF_omG hOF h.om.1 h.om.1).mp h.om.2.2)

/-- 目標 `Ω_d` の底と `Ω_d` の間に不動点はない -/
theorem nofix_base {d z : Tm} (hπF : WNF (.Om d)) (hd : isSucc d = true) (hz : WNF z)
    (h1 : Lt (base (.Om d)) z) (h2 : Lt z (.Om d)) : omHat z = .Om z := by
  have hb : WNF (.Psi .zero (.Om d) .zero) := wnf_base_om hπF hd
  have hdF := hπF.om.1
  refine omHat_eq_of (fun e => by rw [e] at h1; exact not_lt_zero _ h1) fun ⟨hp, hf⟩ => ?_
  rcases om_fixed_cases hz hp hf with ⟨m, rfl⟩ | hOF
  · exact Lt.asymmY hb hz h1 (coll_psiY hb _ hz (inC_K m _ _) h2)
  · exact Lt.asymmY hb hz h1 ((lt_OF_psiOm hOF hz hb).mpr ((lt_OF_omG hOF hz hdF).mp h2))

/-- 目標 `Ω_e` の二つの崩壊の間に不動点はない -/
theorem nofix_psiOm {e A A' z : Tm} (hy : WNF (.Psi .zero (.Om e) A)) (hy' : WNF (.Psi .zero (.Om e) A'))
    (hz : WNF z) (h1 : Lt (.Psi .zero (.Om e) A) z) (h2 : Le z (.Psi .zero (.Om e) A')) : omHat z = .Om z := by
  refine omHat_eq_of (fun e => by rw [e] at h1; exact not_lt_zero _ h1) fun ⟨hp, hf⟩ => ?_
  have hOm : Lt z (.Om e) := lt_of_le_of_ltY hz hy' hy'.psi.piF h2 (lt_psi_targetY hy')
  rcases om_fixed_cases hz hp hf with ⟨m, rfl⟩ | hOF
  · exact Lt.asymmY hy hz h1 (coll_psiY hy _ hz (inC_K m _ _) hOm)
  · have hne : z ≠ .Psi .zero (.Om e) A' := by
      rintro rfl
      rcases hOF with ⟨n, a, e'⟩ | ⟨ξ, π, a, e', -, hπ⟩
      · cases e'
      · cases e'
        exact hπ e rfl
    have h2' : Lt z (.Psi .zero (.Om e) A') := h2.resolve_left hne
    exact Lt.asymmY hy hz h1 ((lt_OF_psiOm hOF hz hy).mpr ((lt_OF_psiOm hOF hz hy').mp h2'))

/-- 接頭辞が空でない和の区間 `(Q ⊕ x, Q ⊕ x']` に主要項はない -/
theorem no_prin_between {Q : List Tm} {x x' A A' z : Tm} (hQ0 : Q ≠ [])
    (hQ : ∀ s, s ∈ Q → WNF s ∧ isPrincipal s = true) (hzF : WNF z) (hzp : isPrincipal z = true)
    (hS1 : summands A = Q ++ [x]) (hS2 : summands A' = Q ++ [x']) (h1 : Lt A z) (h2 : Le z A') : False := by
  obtain ⟨q, qs, rfl⟩ : ∃ q qs, Q = q :: qs := by
    cases Q with
    | nil => exact absurd rfl hQ0
    | cons q qs => exact ⟨q, qs, rfl⟩
  rcases h2 with rfl | h2
  · rw [summands_principal hzp] at hS2
    have hlen := congrArg List.length hS2
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    omega
  · unfold Lt at h1 h2
    rw [cmp_eq, hS1, summands_principal hzp] at h1
    rw [cmp_eq, hS2, summands_principal hzp] at h2
    have hall : ∀ s, s ∈ (q :: qs) ++ [z] → WNF s ∧ isPrincipal s = true := by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hQ s hs
      · rw [List.mem_singleton.mp hs]; exact ⟨hzF, hzp⟩
    obtain ⟨Z, hZ, hZ1, -⟩ := cmpList_sandwich (q :: qs) hall h1 h2
    have hlen := congrArg List.length hZ
    simp only [List.length_cons, List.length_nil, List.length_append] at hlen
    have hZ0 : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hZ0, cmpList_cons_nil] at hZ1
    cases hZ1

/-- `Ω` の段：添字の区間 `(Q ⊕ x, Q ⊕ x']` に不動点がなければ（`Q ≠ []` なら主要項がない）、`(Ω_{A+1}, Ω_{A'+1}]` にもない -/
theorem nofix_om {Q : List Tm} {x x' A A' z : Tm} (hQ : ∀ s, s ∈ Q → WNF s ∧ isPrincipal s = true)
    (hAF : WNF A) (hA'F : WNF A') (hS1 : summands A = Q ++ [x]) (hS2 : summands A' = Q ++ [x'])
    (hfix : Q = [] → ∀ z, WNF z → Lt x z → Le z x' → omHat z = .Om z) (hz : WNF z)
    (h1 : Lt (.Om (sc A)) z) (h2 : Le z (.Om (sc A'))) : omHat z = .Om z := by
  have hsA : WNF (sc A) := succT_WNF hAF
  have hsA' : WNF (sc A') := succT_WNF hA'F
  refine Classical.byContradiction fun hn => ?_
  have hpf : isPrincipal z = true ∧ omegaFixed z = true := Classical.byContradiction fun h =>
    hn (omHat_eq_of (fun e => by rw [e] at h1; exact not_lt_zero _ h1) h)
  -- `A < z ≤ A'`
  have hAz : Lt A z ∧ Le z A' := by
    rcases om_fixed_cases hz hpf.1 hpf.2 with ⟨m, rfl⟩ | hOF
    · have hm := hz.k
      have h1' : ¬ Lt (.K m) (.Om (sc A)) := Lt.asymmY (WNF.om_succT hAF) hz h1
      rw [lt_K_omY hm hsA] at h1'
      have hsK : Le (sc A) (.K m) := le_of_not_ltY hz hsA h1'
      have h2' : Lt (.K m) (.Om (sc A')) := h2.resolve_left (by intro e; cases e)
      rw [lt_K_omY hm hsA'] at h2'
      exact ⟨lt_of_lt_of_leY hAF hsA hz (lt_succT A) hsK, le_of_lt_succT hz hA'F h2'⟩
    · have h1' := (lt_om_OFG hOF).mp h1
      have hne : z ≠ .Om (sc A') := by
        rintro rfl
        rcases hOF with ⟨n, a, e'⟩ | ⟨ξ, π, a, e', -, -⟩ <;> cases e'
      have h2' := (lt_OF_omG hOF hz hsA').mp (h2.resolve_left hne)
      exact ⟨lt_transY hAF hsA hz (lt_succT A) h1', le_of_lt_succT hz hA'F h2'⟩
  cases Q with
  | cons q qs => exact no_prin_between (by simp) hQ hz hpf.1 hS1 hS2 hAz.1 hAz.2
  | nil =>
    have eA : A = x := by
      have e := ofSummands_summands A hAF
      rw [hS1] at e
      exact e.symm
    have eA' : A' = x' := by
      have e := ofSummands_summands A' hA'F
      rw [hS2] at e
      exact e.symm
    subst eA eA'
    exact hn (hfix rfl z hz hAz.1 hAz.2)

/-- `Ω` の段の隙間の核：`S` の元が添字の区間 `[B, B']` に入らなければ `[Ω_B, Ω_{B'}]` にも入らない -/
theorem gap_om_core {B B' : Tm} (S : Tm → Prop) (hSF : ∀ v, S v → WNF v)
    (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hO : WNF (.Om B)) (hO' : WNF (.Om B')) (hBB' : Le B B')
    (hsc : ∀ e, S e → Le B e → Le e B' → False) :
    ∀ v, S v → Le (.Om B) v → Le v (.Om B') → False := by
  have hsx := hO.om.1
  have hsx' := hO'.om.1
  suffices H : ∀ n, ∀ v, v.size ≤ n → S v → Le (.Om B) v → Le v (.Om B') → False from
    fun v => H v.size v (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro v h
    have := Tm.size_pos v
    omega
  | succ n ih =>
    intro v hsz hv h1 h2
    have hvF := hSF v hv
    cases v with
    | zero => exact not_lt_zero _ (h1.resolve_left (by intro e; cases e))
    | one =>
      exact absurd (one_lt_om hO) (not_lt_of_leY hO WNF.one h1)
    | K m =>
      have hm := hvF.k
      have h1' : ¬ Lt (.K m) (.Om B) := Lt.asymmY hO hvF (h1.resolve_left (by intro e; cases e))
      rw [lt_K_omY hm hsx] at h1'
      have h2' : Lt (.K m) (.Om B') := h2.resolve_left (by intro e; cases e)
      rw [lt_K_omY hm hsx'] at h2'
      exact hsc _ hv (le_of_not_ltY hvF hsx h1') (Or.inr h2')
    | plus a b =>
      obtain ⟨ha, -, hap, -⟩ := hvF.plus
      have h1' : Le (.Om B) a :=
        (lt_prin_plus_iffY hO rfl hvF).mp (h1.resolve_left (by intro e; cases e))
      have hav : Lt a (.plus a b) := (lt_prin_plus_iffY ha hap hvF).mpr (Or.inl rfl)
      have h2' : Le a (.Om B') :=
        Or.inr (lt_transY ha hvF hO' hav (h2.resolve_left (by intro e; cases e)))
      exact ih a (by simp only [Tm.size] at hsz; omega) (hSsub _ a hv (by simp [subs, self_mem_subs])) h1' h2'
    | Om e =>
      have heF := hvF.om.1
      have heS : S e := hSsub _ e hv (mem_subs_om e)
      rcases h1 with h1 | h1
      · cases h1
        exact hsc _ heS (Or.inl rfl) hBB'
      · rcases h2 with h2 | h2
        · cases h2
          exact hsc _ heS hBB' (Or.inl rfl)
        · exact hsc e heS (Or.inr ((lt_om_iffY hsx heF).mp h1)) (Or.inr ((lt_om_iffY heF hsx').mp h2))
    | Xi m q =>
      have hOF : IsOF (.Xi m q) := Or.inl ⟨m, q, rfl⟩
      have h1' := (lt_om_OFG hOF).mp (h1.resolve_left (by intro e; cases e))
      have h2' := (lt_OF_omG hOF hvF hsx').mp (h2.resolve_left (by intro e; cases e))
      exact hsc _ hv (Or.inr h1') (Or.inr h2')
    | Psi s κ a =>
      have h1s : Lt (.Om B) (.Psi s κ a) := h1.resolve_left (by intro e; cases e)
      have h2s : Lt (.Psi s κ a) (.Om B') := h2.resolve_left (by intro e; cases e)
      by_cases hκ : ∃ d, κ = .Om d
      · obtain ⟨d, rfl⟩ := hκ
        have hs0 : s = .zero := (WNF.psiOm hvF).2.2.2.2.2
        subst hs0
        have hdS : S d := hSsub _ d hv (mem_subs_psi_c _ _ _)
        have h1' := (lt_om_psiY hvF).mp h1s
        have h2' := (lt_psi_omY hvF hsx').mp h2s
        exact hsc d hdS (Or.inr h1') h2'
      · have hOF : IsOF (.Psi s κ a) := IsOF.psi hvF fun d e => hκ ⟨d, e⟩
        exact hsc _ hv (Or.inr ((lt_om_OFG hOF).mp h1s)) (Or.inr ((lt_OF_omG hOF hvF hsx').mp h2s))

/-- 背骨の `Ψ^0` の段の基本的な事実 -/
theorem psi_level {π τ Y R' : Tm} {Q : List Tm} (hπt : IsTgt π) (hRF : WNF (.Psi .zero τ Y))
    (hsum : summands Y = Q ++ [R']) (hR' : PSpine π R') :
    NFL (Q ++ [R']) ∧ WNF R' ∧ R' ∈ subs (.Psi .zero τ Y) ∧ R' ∈ summands Y ∧
      ∀ ζ, WNF ζ → Lt ζ π → isPrincipal ((info R').seq.big ζ) = true →
        WNF ((info R').seq.big ζ) ∧ Lt ((info R').seq.big ζ) R' ∧
        summands (oadd (ofSummands Q) ((info R').seq.big ζ)) = Q ++ [(info R').seq.big ζ] ∧
        ∀ s, s ∈ Q → Le ((info R').seq.big ζ) s := by
  have hYF := hRF.psi.aF
  have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
  have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
  have hQN := nfl_append_left hN
  refine ⟨hN, hR'F, subs_psi_a (mem_subs_of_mem_summands hR'm), hR'm, fun ζ hζF hζπ hxp => ?_⟩
  have hxF := (hR'U.good.1 ζ hζF hζπ).1
  have hxR := (hR'U.good.1 ζ hζF hζπ).2
  refine ⟨hxF, hxR, ?_, fun s hs => ?_⟩
  · rw [summands_oadd_pre hQN hxF (head_le_pre (rest := []) hN hxF hxR), summands_principal hxp]
  · have hsF := (hQN.1 s hs).1
    exact le_of_ne_gtY hxF hsF (leB_iff.mp (head_le_pre (rest := []) hN hxF hxR s _ [] hs
      (summands_principal hxp)))

/-- 背骨の段 `R ≠ π` について `π < R[ζ]`、`R[ζ] < R` -/
theorem psi_level_lo {π τ Y : Tm} (hπt : IsTgt π) (hRF : WNF (.Psi .zero τ Y))
    (hdom : dom (.Psi .zero τ Y) = .big π) {ζ : Tm} (hζF : WNF ζ) (hζπ : Lt ζ π) :
    Lt π (.Psi .zero τ Y) ∧ π ∈ subs (.Psi .zero τ Y) ∧
      Lt π ((info (.Psi .zero τ Y)).seq.big ζ) ∧ WNF ((info (.Psi .zero τ Y)).seq.big ζ) ∧
      Lt ((info (.Psi .zero τ Y)).seq.big ζ) (.Psi .zero τ Y) ∧
      BigGap (.Psi .zero τ Y) π (info (.Psi .zero τ Y)).seq := by
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdom
  have hRG : BigGap (.Psi .zero τ Y) π (info (.Psi .zero τ Y)).seq := by
    have h := seqI_all _ hRF
    unfold SeqI at h
    rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big π from hdom] at h
    exact h.2.1 rfl
  have hπR : Lt π (.Psi .zero τ Y) := by
    rcases hRU.hσle with e | h
    · rw [e] at hπt
      exact (not_tgt_psi0 hπt).elim
    · exact h
  exact ⟨hπR, hRU.hσs, hRG ζ hζF hζπ π hRU.hσs hπR.ne hπR, (hRU.good.1 ζ hζF hζπ).1,
    (hRU.good.1 ζ hζF hζπ).2, hRG⟩

/-- 背骨に沿った段の隙間と閉包の移し替え：底の隙間（`S` の元は `[ξ, η]` に入らない）から、各段の列の項の区間
    `[R[ξ], R[η]]` にも `S` の元は入らず、`R[ξ] ∈ C(g, d)` なら `R[η] ∈ C(g, d)`（`g, d ∈ S`、`η < d`） -/
theorem spine_gap {π ξ η : Tm} (S : Tm → Prop) (hSF : ∀ v, S v → WNF v)
    (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hπF : WNF π) (hπt : IsTgt π) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η) (hηπ : Lt η π)
    (hξb : (info π).seq.big ξ = ξ) (hηb : (info π).seq.big η = η)
    (hξp : isPrincipal ξ = true) (hηp : isPrincipal η = true)
    (hG0 : ∀ v, S v → Le ξ v → Le v η → False) :
    ∀ R, PSpine π R → S R → WNF R →
      (∀ v, S v → Le ((info R).seq.big ξ) v → Le v ((info R).seq.big η) → False) ∧
      (∀ g d, S g → S d → WNF g → WNF d → Lt η d → inC ((info R).seq.big ξ) g d = true →
        inC ((info R).seq.big η) g d = true) := by
  have hξπ : Lt ξ π := lt_transY hξF hηF hπF hξη hηπ
  have hξp' : isPrincipal ((info π).seq.big ξ) = true := by rw [hξb]; exact hξp
  have hηp' : isPrincipal ((info π).seq.big η) = true := by rw [hηb]; exact hηp
  have hξ1 := big_tgt_ne_one' hπF hπt hξF
  intro R hR
  induction hR with
  | base =>
    intro _ _
    rw [hξb, hηb]
    exact ⟨hG0, fun g d _ _ _ hd hηd _ => WFY.inC_of_ltY g hηF hd hηd⟩
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hS hRF
    obtain ⟨hN, hR'F, hR's, -, hlev⟩ := psi_level hπt hRF hsum hR'
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hR's) hR'F
    have hxp := hR'.prin hξp'
    have hx'p := hR'.prin hηp'
    obtain ⟨hxF, -, hsA, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    obtain ⟨-, -, hπy, hyF, -, -⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    rw [hbig ξ (by assumption)] at hπy hyF
    rw [hbig η (by assumption)] at hy'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) ((info R').seq.big ξ)) u →
        Le u (oadd (ofSummands Q) ((info R').seq.big η)) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hxF hxp hx'F hx'p
        (Or.inr hxx') (hSF u hu) hsA hsA' h1 h2
      exact hG' h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, S g → S d → WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) ((info R').seq.big ξ)) g d = true →
        inC (oadd (ofSummands Q) ((info R').seq.big η)) g d = true := by
      intro g d hg hd hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rw [List.mem_singleton.mp hz]
        exact hCT' g d hg hd hgF hdF hηd (hA _ (List.mem_append_right _ List.mem_cons_self))
    have hG := gap_psi0 S hSF hSsub hyF hy'F hAA' hAG fun s κ a hv h1 _ hA => by
      have hvF := hSF _ hv
      exact hCTA a _ (hSsub _ a hv (subs_psi_a (self_mem_subs a))) hv hvF.psi.aF hvF
        (lt_transY hηF hπF hvF hηπ (lt_transY hπF hyF hvF hπy h1)) hA
    rw [hbig ξ (by assumption), hbig η (by assumption)]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_psi_iff.mp hC with h | ⟨hτC, -, hAC, hAg⟩
    · by_cases h' : Lt (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big η))) d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · have hA'g : Lt (oadd (ofSummands Q) ((info R').seq.big η)) g :=
        Classical.byContradiction fun hn => hAG g hg (Or.inr hAg) (le_of_not_ltY hA'F hgF hn)
      exact inC_psi_iff.mpr (Or.inr ⟨hτC, inC_zero _ _, hCTA g d hg hd hgF hdF hηd hAC, hA'g⟩)
  | @psiA τ Y R' c r Q T hsum hπτ hdom hr hrT hc hbig hR' ih =>
    intro hS hRF
    obtain ⟨hN, hR'F, hR's, -, hlev⟩ := psi_level hπt hRF hsum hR'
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hR's) hR'F
    have hxp := hR'.prin hξp'
    have hx'p := hR'.prin hηp'
    obtain ⟨hxF, -, -, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, -, hgex'⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    obtain ⟨hcF, hcs, hcQ⟩ := adjc_facts hRF.psi.piF hr hrT hc
    obtain ⟨cc, hsx, hsx', hcc⟩ := adj_level_fixed S hSsub hS hr hcF hcs hxF hxp hx'F hx'p hxx'
      (one_lt_of_prin hxF hxp (hR'.big_ne_one hξ1)) hG'
    obtain ⟨hQ', hsA, hsA'⟩ := adj_level_summands hQN hcF hcQ hxF hx'F hxx' hgex' hsx hsx' hcc
    have hcxF := wnf_oadd hcF hxF
    have hcx'F := wnf_oadd hcF hx'F
    have hAF := wnf_oadd hQF hcxF
    have hA'F := wnf_oadd hQF hcx'F
    obtain ⟨-, -, hπy, hyF, -, -⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    rw [hbig ξ] at hπy hyF
    rw [hbig η] at hy'F
    have hAA' := oadd_lt_oadd hQF hcxF hcx'F (oadd_lt_oadd hcF hxF hx'F hxx')
    have hAG : ∀ u, S u → Le (oadd (ofSummands Q) (oadd c ((info R').seq.big ξ))) u →
        Le u (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) → False := by
      intro u hu h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand hQ' hxF hxp hx'F hx'p
        (Or.inr hxx') (hSF u hu) hsA hsA' h1 h2
      exact hG' h (hSsub u h hu (mem_subs_of_mem_summands hm)) hh1 hh2
    have hCTA : ∀ g d, S g → S d → WNF g → WNF d → Lt η d →
        inC (oadd (ofSummands Q) (oadd c ((info R').seq.big ξ))) g d = true →
        inC (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) g d = true := by
      intro g d hg hd hgF hdF hηd hA
      rw [inC_iff_summands hAF, hsA] at hA
      rw [inC_iff_summands hA'F, hsA']
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hA z (List.mem_append_left _ hz)
      · rw [List.mem_singleton.mp hz]
        exact hCT' g d hg hd hgF hdF hηd (hA _ (List.mem_append_right _ List.mem_cons_self))
    have hG := gap_psi0 S hSF hSsub hyF hy'F hAA' hAG fun s κ a hv h1 _ hA => by
      have hvF := hSF _ hv
      exact hCTA a _ (hSsub _ a hv (subs_psi_a (self_mem_subs a))) hv hvF.psi.aF hvF
        (lt_transY hηF hπF hvF hηπ (lt_transY hπF hyF hvF hπy h1)) hA
    rw [hbig ξ, hbig η]
    refine ⟨hG, fun g d hg hd hgF hdF hηd hC => ?_⟩
    rcases inC_psi_iff.mp hC with h | ⟨hτC, -, hAC, hAg⟩
    · by_cases h' : Lt (.Psi .zero τ (oadd (ofSummands Q) (oadd c ((info R').seq.big η)))) d
      · exact WFY.inC_of_ltY g hy'F hdF h'
      · exact (hG d hd (Or.inr h) (le_of_not_ltY hy'F hdF h')).elim
    · have hA'g : Lt (oadd (ofSummands Q) (oadd c ((info R').seq.big η))) g :=
        Classical.byContradiction fun hn => hAG g hg (Or.inr hAg) (le_of_not_ltY hA'F hgF hn)
      exact inC_psi_iff.mpr (Or.inr ⟨hτC, inC_zero _ _, hCTA g d hg hd hgF hdF hηd hAC, hA'g⟩)
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hS hRF
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, hc'm, hlev⟩ := level_facts hπt hcF hsum hc
    have hc's : c' ∈ subs (.Om c) := subs_om (mem_subs_of_mem_summands hc'm)
    obtain ⟨hG', hCT'⟩ := ih (hSsub _ _ hS hc's) hc'F
    have hxp := hc.prin hξp'
    have hx'p := hc.prin hηp'
    obtain ⟨hxF, -, hsA, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F (hc.domBig hπt)
    have hxx' := hcU.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    have hsS := summands_sc_of hsA
    have hsS' := summands_sc_of hsA'
    have hsc : ∀ e, S e → Le (sc (oadd (ofSummands Qc) ((info c').seq.big ξ))) e →
        Le e (sc (oadd (ofSummands Qc) ((info c').seq.big η))) → False := by
      intro e he h1 h2
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs)
        hxF hxp hx'F hx'p (Or.inr hxx') (hSF e he) hsS hsS' h1 h2
      exact hG' h (hSsub e h he (mem_subs_of_mem_summands hm)) hh1 hh2
    rw [hbig ξ, hbig η]
    refine ⟨gap_om_core S hSF hSsub (WNF.om_succT hAF) (WNF.om_succT hA'F)
      (Or.inr (succT_lt_succT hAF hA'F hAA')) hsc, fun g d hg hd hgF hdF hηd hC => ?_⟩
    have hsAF : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big ξ))) := succT_WNF hAF
    have hsA'F : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := succT_WNF hA'F
    rw [inC_om, inC_iff_summands hsAF, hsS] at hC
    rw [inC_om, inC_iff_summands hsA'F, hsS']
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hC z (List.mem_append_left _ hz)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hCT' g d hg hd hgF hdF hηd (hC _ (by simp))
      · exact inC_one _ _

/-- 背骨の列の項の前線：上の段の目標 `τ'`（`π < τ'`、`π` についての前線は `η` 未満）について、`R` の `τ'` についての
    前線が `y` 未満で `η < y` なら、`R[η]` の `τ'` についての前線も `y` 未満（`η` は閉じた点なので、列は `τ'` をまたがない） -/
theorem spine_fr {π η : Tm} (hπF : WNF π) (hπt : IsTgt π) (hηF : WNF η) (hηπ : Lt η π)
    (hηb : (info π).seq.big η = η) (hηcl : Cl π η) (hηsh : ∃ s p a, η = .Psi s p a)
    (hηp : isPrincipal ((info π).seq.big η) = true) :
    ∀ R, PSpine π R → WNF R → ∀ τ' y, WNF τ' → IsTgt τ' → Lt π τ' → WNF y → Lt η y →
      (∀ f, f ∈ fr π τ' → Lt f η) → (∀ f, f ∈ fr τ' R → Lt f y) →
      ∀ f, f ∈ fr τ' ((info R).seq.big η) → Lt f y := by
  intro R hR
  induction hR with
  | base =>
    intro _ τ' y hτ'F _ hπτ' _ hηy _ _ f hf
    rw [hηb] at hf
    obtain ⟨s, p, a, e⟩ := hηsh
    have hητ' : Lt η τ' := lt_transY hηF hπF hτ'F hηπ hπτ'
    rw [e] at hf hητ'
    simp only [fr, hητ', ↓reduceIte, List.mem_singleton] at hf
    rw [hf, ← e]
    exact hηy
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hπt hRF hsum hR'
    have hx'p := hR'.prin hηp
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    rw [hbig η (by assumption)] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big η))) τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero τ Y) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big π from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηπ hηcl hfrτ'
          rw [hbig η (by assumption)] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero τ Y ∈ fr τ' (.Psi .zero τ Y) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hfrY : ∀ f, f ∈ fr τ' Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrR f (by
          simp only [fr, hnR, ↓reduceIte, List.mem_append]
          exact Or.inl (Or.inr hf))
      · rcases mem_fr_oadd hQF hx'F hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · exact ih hR'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
            (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    obtain ⟨hN, hR'F, -, hR'm, hlev⟩ := psi_level hπt hRF hsum hR'
    have hx'p := hR'.prin hηp
    obtain ⟨hx'F, -, -, -⟩ := hlev η hηF hηπ hx'p
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    rw [hbig η] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) (oadd ca ((info R').seq.big η)))) τ'
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRτ' : Lt (.Psi .zero τ Y) τ' := by
        rcases triY hRF hτ'F with h | h | h
        · exact h
        · rw [← h] at hτ't
          exact (not_tgt_psi0 hτ't).elim
        · have hC := seqC_all _ hRF
          unfold SeqC at hC
          rw [show (info (Tm.Psi .zero τ Y)).seq.dom = .big π from hdom] at hC
          have h2 := hC τ' η hτ'F h hηF hηπ hηcl hfrτ'
          rw [hbig η] at h2
          exact absurd hlt (Lt.asymmY hτ'F hRηF h2)
      have hfR : Tm.Psi .zero τ Y ∈ fr τ' (.Psi .zero τ Y) := by
        simp only [fr, hRτ', ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) τ' := fun h => hlt (lt_transY hRηF hRF hτ'F hRηR h)
      have hfrY : ∀ f, f ∈ fr τ' Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      have hfrτ : ∀ f, f ∈ fr τ' τ → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inr hf'))
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrτ f hf
      · rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · rcases mem_fr_oadd hcF hx'F hf with hf | hf
          · have hτnτ' : ¬ Lt τ τ' := fun h => hlt (lt_transY hRηF hτF hτ'F (lt_psi_targetY hRηF) h)
            exact hfrτ f (fr_argR_sub hr hτnτ' f (fr_adjc hrF hrT hca f hf))
          · exact ih hR'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
              (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF τ' y hτ'F hτ't hπτ' hyF hηy hfrτ' hfrR f hf
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, hc'm, hlev⟩ := level_facts hπt hcF hsum hc
    have hx'p := hc.prin hηp
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hηπ hx'p
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hA'F := wnf_oadd hQF hx'F
    have hsA'F : WNF (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := succT_WNF hA'F
    rw [hbig η] at hf
    have hf1 : f ∈ fr τ' (sc (oadd (ofSummands Qc) ((info c').seq.big η))) := by simpa [fr] using hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hsA'F).mp hf1
    rw [summands_sc_of hsA'] at hs
    have hfrc : ∀ f, f ∈ fr τ' c → Lt f y := fun f hf' => hfrR f (by simpa [fr] using hf')
    rcases List.mem_append.mp hs with hs | hs
    · exact hfrc f ((mem_fr_iff hcF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ih hc'F τ' y hτ'F hτ't hπτ' hyF hηy hfrτ'
          (fun f hf' => hfrc f ((mem_fr_iff hcF).mpr ⟨_, hc'm, hf'⟩)) f hfs
      · simp [fr] at hfs

/-- `Ω` の段の添字の列の区間に不動点はない（`Ω_c` が標準形なので `c` は不動点でなく、背骨の目標は `Ω` 型） -/
theorem spine_nofix {π ξ η : Tm} (hπF : WNF π) (hπt : IsTgt π) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η)
    (hηπ : Lt η π) (hξp : isPrincipal ((info π).seq.big ξ) = true)
    (hηp : isPrincipal ((info π).seq.big η) = true) :
    ∀ c, PSpine π c → WNF (.Om c) → ∀ z, WNF z → Lt ((info c).seq.big ξ) z → Le z ((info c).seq.big η) →
      omHat z = .Om z := by
  have hξπ : Lt ξ π := lt_transY hξF hηF hπF hξη hηπ
  intro c hc
  induction hc with
  | base =>
    intro hO z hz h1 h2
    obtain ⟨hπU, -⟩ := seqI_dom_big hπF (PSpine.base.domBig hπt)
    have hxF := (hπU.good.1 ξ hξF hξπ).1
    have hx'F := (hπU.good.1 η hηF hηπ).1
    have hx'π := (hπU.good.1 η hηF hηπ).2
    have hbx : Le (base π) ((info π).seq.big ξ) := by
      rw [info_tgt_reg hπt]
      obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
      exact le_oadd_left (by rw [hbe]; exact hbF) hξF
    have hbF : WNF (base π) := by
      obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
      rw [hbe]
      exact hbF
    have h1' : Lt (base π) z := lt_of_le_of_ltY hbF hxF hz hbx h1
    have h2' : Lt z π := lt_of_le_of_ltY hz hx'F hπF h2 hx'π
    rcases hπt with ⟨d, rfl, hd⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
    · exact nofix_base hπF hd hz h1' h2'
    · exact absurd (Or.inl ⟨m, q, rfl⟩) (not_OF_of_om hO)
    · refine absurd (IsOF.psi hπF fun e h => ?_) (not_OF_of_om hO)
      subst h
      exact hζ (WNF.psiOm hπF).2.2.2.2.2
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hO z hz h1 h2
    have hcF := hO.om.1
    by_cases hτ : ∃ e, τ = .Om e
    · obtain ⟨e, rfl⟩ := hτ
      obtain ⟨hcU, -⟩ := seqI_dom_big hcF hdom
      have hyF := (hcU.good.1 ξ hξF hξπ).1
      have hy'F := (hcU.good.1 η hηF hηπ).1
      simp only [hbig ξ hξF, hbig η hηF] at hyF hy'F h1 h2
      exact nofix_psiOm hyF hy'F hz h1 h2
    · exact absurd (IsOF.psi hcF fun e h => hτ ⟨e, h⟩) (not_OF_of_om hO)
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hO z hz h1 h2
    have hcF := hO.om.1
    by_cases hτ : ∃ e, τ = .Om e
    · obtain ⟨e, rfl⟩ := hτ
      obtain ⟨hcU, -⟩ := seqI_dom_big hcF hdom
      have hyF := (hcU.good.1 ξ hξF hξπ).1
      have hy'F := (hcU.good.1 η hηF hηπ).1
      rw [hbig] at hyF hy'F h1 h2
      exact nofix_psiOm hyF hy'F hz h1 h2
    · exact absurd (IsOF.psi hcF fun e h => hτ ⟨e, h⟩) (not_OF_of_om hO)
  | @om c₂ c₂' Qc hsum hdom hbig hc ih =>
    intro hO z hz h1 h2
    have hcF := hO.om.1
    have hc2F := hcF.om.1
    obtain ⟨hN, hc'F, -, hlev⟩ := level_facts hπt hc2F hsum hc
    have hxp := hc.prin hξp
    have hx'p := hc.prin hηp
    obtain ⟨hxF, -, hsA, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, hsA', -⟩ := hlev η hηF hηπ hx'p
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    rw [hbig] at h1 h2
    refine nofix_om (fun s hs => hQN.1 s hs) (wnf_oadd hQF hxF) (wnf_oadd hQF hx'F) hsA hsA'
      (fun hQ0 => ih ?_) hz h1 h2
    subst hQ0
    have e : c₂ = c₂' := by
      have e := ofSummands_summands c₂ hc2F
      rw [hsum] at e
      exact e.symm
    rw [← e]
    exact hcF

/-- 背骨に沿った梯子：底の `LBI π[ξ] π[η]` と、各段の正則項の性質から、`LBI R[ξ] R[η]` -/
theorem spine_lbi {π ξ η : Tm} (S : Tm → Prop) (hSsub : ∀ v u, S v → u ∈ subs v → S u) (hπF : WNF π) (hπt : IsTgt π) (hξF : WNF ξ) (hηF : WNF η) (hξη : Lt ξ η)
    (hηπ : Lt η π) (hηb : (info π).seq.big η = η) (hηcl : Cl π η) (hηsh : ∃ s p a, η = .Psi s p a)
    (hξp : isPrincipal ((info π).seq.big ξ) = true) (hηp : isPrincipal ((info π).seq.big η) = true)
    (hL0 : LBI ((info π).seq.big ξ) ((info π).seq.big η))
    (hReg : ∀ τ Y, PSpine π (.Psi .zero τ Y) → S (.Psi .zero τ Y) → WNF (.Psi .zero τ Y) →
      (∀ f, f ∈ fr π (.Psi .zero τ Y) → Lt f η) →
      RegLB ((info (.Psi .zero τ Y)).seq.big ξ) ((info (.Psi .zero τ Y)).seq.big η)) :
    ∀ R, PSpine π R → S R → WNF R → (∀ f, f ∈ fr π R → Lt f η) →
      LBI ((info R).seq.big ξ) ((info R).seq.big η) := by
  have hξπ : Lt ξ π := lt_transY hξF hηF hπF hξη hηπ
  have hξ1 := big_tgt_ne_one' hπF hπt hξF
  have hη1 := big_tgt_ne_one' hπF hπt hηF
  intro R hR
  induction hR with
  | base => intro _ _ _; exact hL0
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hS hRF hfrR
    have hRsp : PSpine π (.Psi .zero τ Y) := PSpine.psi hsum hπτ hdom hbig hR'
    obtain ⟨hN, hR'F, hR's, hR'm, hlev⟩ := psi_level hπt hRF hsum hR'
    have hxp := hR'.prin hξp
    have hx'p := hR'.prin hηp
    obtain ⟨hxF, -, -, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, -, hge⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    obtain ⟨hπR, -, hπy, hyF, -, hRG⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hReg' := hReg τ Y hRsp hS hRF hfrR
    -- `π` についての前線
    have hnRπ : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF hπR
    have hfrY : ∀ f, f ∈ fr π Y → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inr hf)
    have hfrτ : ∀ f, f ∈ fr π τ → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    have hL := ih (hSsub _ _ hS hR's) hR'F (fun f hf => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf⟩))
    have hL' := lbi_oadd_pre hQN hxF hx'F (Or.inr hxx')
      (fun s hs u hu => by
        rw [summands_principal hx'p, List.mem_singleton] at hu
        rw [hu]
        exact hge s hs) hL
    have hAA' := oadd_lt_oadd hQF hxF hx'F hxx'
    -- 前線の条件
    have hfrQY : ∀ f, f ∈ fr τ Y → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2 hRF f hf
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_a (fr_spec hf).1
      exact hRG ξ hξF hξπ f hfs hfR.ne hfR
    rw [hbig ξ (by assumption)] at hπy hyF hReg' hfrQY ⊢
    rw [hbig η (by assumption)] at hy'F hReg' ⊢
    have hηy : Lt η (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big ξ))) :=
      lt_transY hηF hπF hyF hηπ hπy
    refine lbi_coll hyF hy'F hAA' (fun f hf => Or.inr ?_) hReg' hL'
    rcases mem_fr_oadd hQF hx'F hf with hf | hf
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
      rw [summands_ofSummands Q (nfl_principal hQN)] at hs
      exact hfrQY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    · exact spine_fr hπF hπt hηF hηπ hηb hηcl hηsh hηp R' hR' hR'F τ _ hRF.psi.piF hRF.psi.tgt hπτ hyF hηy
        hfrτ (fun f hf' => hfrQY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hS hRF hfrR
    have hRsp : PSpine π (.Psi .zero τ Y) := PSpine.psiA hsum hπτ hdom hr hrT hca hbig hR'
    obtain ⟨hN, hR'F, hR's, hR'm, hlev⟩ := psi_level hπt hRF hsum hR'
    have hxp := hR'.prin hξp
    have hx'p := hR'.prin hηp
    obtain ⟨hxF, -, -, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, -, hge⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F (hR'.domBig hπt)
    have hxx' := hR'U.good.2 ξ η hξF hηF hξη hηπ
    have hYF := hRF.psi.aF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hτF := hRF.psi.piF
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    obtain ⟨hπR, -, hπy, hyF, -, hRG⟩ := psi_level_lo hπt hRF hdom hξF hξπ
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF hdom hηF hηπ
    have hReg' := hReg τ Y hRsp hS hRF hfrR
    -- `π` についての前線
    have hnRπ : ¬ Lt (.Psi .zero τ Y) π := Lt.asymmY hπF hRF hπR
    have hfrY : ∀ f, f ∈ fr π Y → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inr hf)
    have hfrτ : ∀ f, f ∈ fr π τ → Lt f η := fun f hf => hfrR f (by
      simp only [fr, hnRπ, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hf))
    have hL := ih (hSsub _ _ hS hR's) hR'F (fun f hf => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf⟩))
    -- 前線の条件
    have hfrQY : ∀ f, f ∈ fr τ Y → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2 hRF f hf
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_a (fr_spec hf).1
      exact hRG ξ hξF hξπ f hfs hfR.ne hfR
    have hfrτc : ∀ f, f ∈ fr τ ca → Lt f ((info (.Psi .zero τ Y)).seq.big ξ) := by
      intro f hf
      have hfτ : f ∈ fr τ τ := fr_argR_sub hr (Lt.irrefl τ) f (fr_adjc hrF hrT hca f hf)
      have hfR : Lt f (.Psi .zero τ Y) := FWOrder.k2t hRF f hfτ
      have hfs : f ∈ subs (.Psi .zero τ Y) := subs_psi_p (fr_spec hfτ).1
      exact hRG ξ hξF hξπ f hfs hfR.ne hfR
    rw [hbig ξ] at hπy hyF hReg' hfrQY hfrτc ⊢
    rw [hbig η] at hy'F hReg' ⊢
    have hηy : Lt η (.Psi .zero τ (oadd (ofSummands Q) (oadd ca ((info R').seq.big ξ)))) :=
      lt_transY hηF hπF hyF hηπ hπy
    refine lbi_level_adj hyF hy'F ?_ (one_lt_of_prin hx'F hx'p (hR'.big_ne_one hη1)) hr hrT hca hxF
      (Or.inr ⟨hxp, one_lt_of_prin hxF hxp (hR'.big_ne_one hξ1)⟩) hxx'
      (fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv hx'F hL h2)) (fun f hf => ?_) hReg'
    · exact nfl_append hQN (nfl_of_wnf_principal hx'F hx'p) fun a b ha hb => by
        have hb' : b = (info R').seq.big η := by simpa using hb.symm
        subst hb'
        exact ne_gt_of_le (hge a (List.mem_of_getLast? ha))
    · refine Or.inr ?_
      rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
      · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
        rw [summands_ofSummands Q (nfl_principal hQN)] at hs
        exact hfrQY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
      · rcases mem_fr_oadd hcF hx'F hf with hf | hf
        · exact hfrτc f hf
        · exact spine_fr hπF hπt hηF hηπ hηb hηcl hηsh hηp R' hR' hR'F τ _ hτF hRF.psi.tgt hπτ hyF hηy
            hfrτ (fun f hf' => hfrQY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hS hRF hfrR
    have hcF := hRF.om.1
    obtain ⟨hN, hc'F, hc'm, hlev⟩ := level_facts hπt hcF hsum hc
    have hxp := hc.prin hξp
    have hx'p := hc.prin hηp
    obtain ⟨hxF, -, hsA, -⟩ := hlev ξ hξF hξπ hxp
    obtain ⟨hx'F, -, hsA', hge⟩ := hlev η hηF hηπ hx'p
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F (hc.domBig hπt)
    have hxx' := hcU.good.2 ξ η hξF hηF hξη hηπ
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hAF := wnf_oadd hQF hxF
    have hA'F := wnf_oadd hQF hx'F
    have hc's : c' ∈ subs (.Om c) := subs_om (mem_subs_of_mem_summands hc'm)
    have hfrc : ∀ f, f ∈ fr π c' → Lt f η := fun f hf => hfrR f (by
      have h' : f ∈ fr π c := (mem_fr_iff hcF).mpr ⟨c', hc'm, hf⟩
      simpa [fr] using h')
    have hL := ih (hSsub _ _ hS hc's) hc'F hfrc
    have hL' := lbi_oadd_pre hQN hxF hx'F (Or.inr hxx')
      (fun s hs u hu => by
        rw [summands_principal hx'p, List.mem_singleton] at hu
        rw [hu]
        exact hge s hs) hL
    rw [hbig ξ, hbig η]
    refine lbi_om hAF hA'F (oadd_lt_oadd hQF hxF hx'F hxx') hL' fun z hz h1 h2 => ?_
    cases Qc with
    | cons q qs =>
      refine omHat_eq_of (fun e => by rw [e] at h1; exact not_lt_zero _ h1) fun hpf => ?_
      exact no_prin_between (by simp) (fun s hs => hQN.1 s hs) hz hpf.1 hsA hsA' h1 h2
    | nil =>
      have e : c = c' := by
        have e := ofSummands_summands c hcF
        rw [hsum] at e
        exact e.symm
      subst e
      have eA : oadd (ofSummands []) ((info c).seq.big ξ) = (info c).seq.big ξ := zero_oadd hxF
      have eA' : oadd (ofSummands []) ((info c).seq.big η) = (info c).seq.big η := zero_oadd hx'F
      rw [eA] at h1
      rw [eA'] at h2
      exact spine_nofix hπF hπt hξF hηF hξη hηπ hξp hηp c hc hRF z hz h1 h2

/-- 背骨の列の項の `Ξ`・Mahlo 型の部分項は、背骨の項か添字の部分項 -/
theorem spine_xm_subs {π : Tm} (hπt : IsTgt π) : ∀ R, PSpine π R → ∀ ζ u, WNF ζ → u ∈ subs ((info R).seq.big ζ) →
    IsXM u → u ∈ subs R ∨ u ∈ subs ζ := by
  intro R hR
  induction hR with
  | base =>
    intro ζ u hζW hu hX
    rw [info_tgt_reg hπt] at hu
    rcases xm_subs_oadd hu hX with h | h
    · exact Or.inl (xm_subs_base hπt h hX)
    · exact Or.inr h
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro ζ u hζW hu hX
    rw [hbig ζ (by assumption)] at hu
    rcases mem_subs_psi_iff.mp hu with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact Or.inl (subs_psi_p h)
    · rcases xm_subs_oadd h hX with h | h
      · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands Q h hX
        have hxY : x ∈ summands Y := by rw [hsum]; exact List.mem_append_left _ hx
        exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hxY) hux))
      · rcases ih ζ u hζW h hX with h | h
        · have hR'Y : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
          exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hR'Y) h))
        · exact Or.inr h
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro ζ u hζW hu hX
    rw [hbig ζ] at hu
    rcases mem_subs_psi_iff.mp hu with e | h | h | h
    · subst e
      exact absurd hX not_xm_psi0
    · rw [subs_zero_eq h] at hX
      exact absurd hX not_xm_zero
    · exact Or.inl (subs_psi_p h)
    · rcases xm_subs_oadd h hX with h | h
      · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands Q h hX
        have hxY : x ∈ summands Y := by rw [hsum]; exact List.mem_append_left _ hx
        exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hxY) hux))
      · rcases xm_subs_oadd h hX with h | h
        · exact Or.inl (subs_psi_p (subs_trans (argR_mem_subs hr) (xm_subs_adjc hrT hca u h hX)))
        · rcases ih ζ u hζW h hX with h | h
          · have hR'Y : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
            exact Or.inl (subs_psi_a (subs_trans (mem_subs_of_mem_summands hR'Y) h))
          · exact Or.inr h
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro ζ u hζW hu hX
    rw [hbig ζ] at hu
    rcases mem_subs_om_iff.mp hu with e | h
    · subst e
      exact absurd hX not_xm_om
    · rcases xm_subs_oadd (xm_subs_succT h hX) hX with h | h
      · obtain ⟨q, hq, huq⟩ := xm_subs_ofSummands Qc h hX
        have hqc : q ∈ summands c := by rw [hsum]; exact List.mem_append_left _ hq
        exact Or.inl (subs_om (subs_trans (mem_subs_of_mem_summands hqc) huq))
      · rcases ih ζ u hζW h hX with h | h
        · have hc'c : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
          exact Or.inl (subs_om (subs_trans (mem_subs_of_mem_summands hc'c) h))
        · exact Or.inr h

/-- 内側の型の対角化（`R` は正則項でない、調整なし）の塔の事実 -/
theorem tower_in_facts {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π) (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero) :
    (∀ m, (info (.Psi .zero π X)).seq.nat m = gamT .zero π pre (info R).seq .zero .zero (m + 1)) ∧
      (∀ k, WNF (gamT .zero π pre (info R).seq .zero .zero k)) ∧
      (∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k) π) ∧
      (∀ k, gamT .zero π pre (info R).seq .zero .zero (k + 1) =
        .Psi .zero π (oadd (ofSummands pre) ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k)))) ∧
      (∀ k, (info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)) =
        gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hπt := ht.psi.tgt
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hdR' : (info R).seq.dom = .big π := hdR
  have hlt : ltB π π = false := by
    cases e : ltB π π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.irrefl _)
  obtain ⟨hRU, -⟩ := seqI_dom_big hRN.1 hdR
  have hRG : BigGap R π (info R).seq := by
    have h := seqI_all R hRN.1
    unfold SeqI at h
    rw [hdR'] at h
    exact h.2.1 hRN.2
  have hπ0 : Lt .zero π := zero_lt hπt.ne_zero
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have H : DiagHyp .zero π X .zero .zero pre [] R (info R).seq :=
    { ht := ht, hsum := hsum, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := zero_lt hR0, hQσ := hπ0,
      hI := IdxHyp.zero ht, hξ := zero_le _ }
  have hnat : ∀ m, (info (.Psi .zero π X)).seq.nat m = gamT .zero π pre (info R).seq .zero .zero (m + 1) := by
    intro m
    rw [he, app_shiftN_nat j _ hdR' hlt]
    exact app_nat_in (genPsi0 π) H hdR' hlt m
  have hγF : ∀ k, WNF (gamT .zero π pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγπ : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k) π := fun k => (H.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero π pre (info R).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
  have hxR : ∀ k, Lt (xT .zero π pre (info R).seq .zero .zero k) R := fun k => (H.tower k).2.2.hxR
  have hxe : ∀ k, xT .zero π pre (info R).seq .zero .zero k =
      (info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k) := by
    intro k
    cases k with
    | zero =>
      show nsum ((info R).seq.big .zero) .zero = (info R).seq.big .zero
      exact nsum_zero _ (hRU.good.1 .zero WNF.zero hπ0).1
    | succ k => rfl
  have hT : ∀ k, gamT .zero π pre (info R).seq .zero .zero (k + 1) =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info R).seq .zero .zero k)) := by
    intro k
    rw [gamT_succ]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF k)]
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
  have hbp : isPrincipal (base π) = true := by rw [hbe]; rfl
  have hbF' : WNF (base π) := by rw [hbe]; exact hbF
  have hγp : ∀ k, isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1)) = true := fun k => by
    rw [hT k]
    rfl
  have hxp : ∀ k, isPrincipal (xT .zero π pre (info R).seq .zero .zero k) = true ∧
      xT .zero π pre (info R).seq .zero .zero k ≠ .one := by
    intro k
    have hπR : Lt π R := by
      rcases hRU.hσle with e | h
      · exact absurd e.symm hRπ
      · exact h
    have hlo : Lt π (xT .zero π pre (info R).seq .zero .zero k) := by
      rw [hxe k]
      exact hRG _ (hγF k) (hγπ k) π hRU.hσs (fun e => hRπ e.symm) hπR
    refine ⟨by rw [hxe k]; exact big_prin_of_ne hRN.2 hdR' hRπ _, fun e => ?_⟩
    rw [e] at hlo
    exact hπt.ne_zero (lt_oneY hπF hlo)
  have hbγ : ∀ k, Lt (base π) (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    have hy := hγF (k + 1)
    rw [hT k] at hy ⊢
    have hsA : summands (oadd (ofSummands pre) (xT .zero π pre (info R).seq .zero .zero k)) =
        pre ++ [xT .zero π pre (info R).seq .zero .zero k] := by
      rw [summands_oadd_pre hpreN (hxF k) (head_le_pre (rest := []) hN (hxF k) (hxR k)),
        summands_principal (hxp k).1]
    obtain ⟨h0, hs⟩ := lim_of_last hsA (hxp k).2
    exact base_lt_psi_lim hy hπt h0 hs
  have hbig : ∀ ξ, (info π).seq.big ξ = oadd (base π) ξ := fun ξ => by rw [info_tgt_reg hπt]; rfl
  refine ⟨hnat, hγF, hγπ, fun k => by rw [hT k, hxe k], fun k => ?_⟩
  rw [hbig]
  exact oadd_absorb hbp hbF' (hγF (k + 1)) (hγp k) (hbγ k)

/-- 内側の梯子（背骨が素の `Ψ^0` の段だけの場合） -/
theorem inner_plain {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)
    (hsp : PSpine π R) :
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) := by
  obtain ⟨hnat, hγF, hγπ, hT, habs⟩ := tower_in_facts ht hsum hdR hRπ j he
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  -- 外側の隙間と単調性
  have hI := seqI_all _ ht
  unfold SeqI at hI
  rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
  have hgap := hI.2
  have hgood := hI.1.good
  have hγ0 : gamT .zero π pre (info R).seq .zero .zero 0 = .zero := rfl
  have hγ1 : gamT .zero π pre (info R).seq .zero .zero 1 ≠ .zero := by rw [hT 0]; intro e; cases e
  have hmono : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact zero_lt hγ1
    | succ k =>
      have h := (hgood k).2.2
      rw [hnat k, hnat (k + 1)] at h
      exact h
  have hle1 : ∀ k, Le (gamT .zero π pre (info R).seq .zero .zero 1)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono (k + 1)))
  have hlt_t : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero (k + 1)) (.Psi .zero π X) := by
    intro k
    rw [← hnat k]
    exact (hgood k).2.1
  -- `R` の `π` についての前線は `γ_1` 未満
  have hfrR : ∀ f, f ∈ fr π R → Lt f (gamT .zero π pre (info R).seq .zero .zero 1) := by
    intro f hf
    have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨R, hRm, hf⟩
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have h := hgap 0 f (subs_psi_a (fr_spec hfX).1) hft.ne hft
    rw [hnat 0] at h
    exact h
  have hcl : ∀ k, Cl π (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := fun k => by
    have h := hγF (k + 1)
    rw [hT k] at h ⊢
    exact Cl.of_psi h
  have hsh : ∀ k, ∃ s p a, gamT .zero π pre (info R).seq .zero .zero (k + 1) = .Psi s p a :=
    fun k => ⟨_, _, _, hT k⟩
  have hpr : ∀ k, isPrincipal ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) = true :=
    fun k => by rw [habs k, hT k]; rfl
  intro k hL
  cases k with
  | zero =>
    -- `ξ = 0`：正則項の性質は `BigGap` から
    obtain ⟨B, hbe, -, -⟩ := base_psi_form hπF hπt
    have hb0 : isPrincipal ((info π).seq.big .zero) = true := by
      rw [info_tgt_reg hπt]
      show isPrincipal (oadd (base π) .zero) = true
      rw [oadd_zero, hbe]
      rfl
    refine spine_lbi (fun _ => True) (fun _ _ _ _ => trivial) hπF hπt WNF.zero (hγF 1) (hmono 0) (hγπ 1)
      (habs 0) (hcl 0) (hsh 0) hb0 (hpr 0) hL ?_ R hsp trivial hRF hfrR
    intro τ Y hsp' _ hRF' _
    have hdom' := hsp'.domBig hπt
    obtain ⟨-, -, -, hyF, -, hRG'⟩ := psi_level_lo hπt hRF' hdom' WNF.zero (zero_lt hπt.ne_zero)
    obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_lo hπt hRF' hdom' (hγF 1) (hγπ 1)
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs .zero) (tgtInv_big _ _)
      fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
      exact Lt.asymmY hyF hρF h1 (hRG' .zero WNF.zero (zero_lt hπt.ne_zero) ρ hρ hρR.ne hρR)
    · rw [subs_zero_eq hρ] at hreg
      exact not_xm_zero hreg
  | succ k =>
    -- `ξ = γ_{k+1}`：段の隙間から
    have hξF := hγF (k + 1)
    have hηF := hγF (k + 1 + 1)
    have hξη := hmono (k + 1)
    have hηπ := hγπ (k + 1 + 1)
    have hG0 : ∀ v, v ∈ subs (.Psi .zero π X) → Le (gamT .zero π pre (info R).seq .zero .zero (k + 1)) v →
        Le v (gamT .zero π pre (info R).seq .zero .zero (k + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := ht.of_mem_subs hv
      have hvt : Lt v (.Psi .zero π X) := lt_of_le_of_ltY hvF hηF ht h2 (hlt_t (k + 1))
      have h := hgap 0 v hv hvt.ne hvt
      rw [hnat 0] at h
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) hξF hvF (hle1 k) h1) h
    have hξp : isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1)) = true := by
      rw [hT k]; rfl
    have hηp : isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1 + 1)) = true := by
      rw [hT (k + 1)]; rfl
    have SG := spine_gap (fun v => v ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv)
      (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF hξη hηπ (habs k) (habs (k + 1)) hξp hηp hG0
    -- 塔の元の `Ξ`・Mahlo 型の部分項は `t` の部分項
    have htw : ∀ n u, u ∈ subs (gamT .zero π pre (info R).seq .zero .zero n) → IsXM u →
        u ∈ subs (.Psi .zero π X) := by
      intro n
      induction n with
      | zero =>
        intro u hu hX
        rw [hγ0] at hu
        rw [subs_zero_eq hu] at hX
        exact absurd hX not_xm_zero
      | succ n ih =>
        intro u hu hX
        rw [hT n] at hu
        rcases mem_subs_psi_iff.mp hu with e | h | h | h
        · subst e
          exact absurd hX not_xm_psi0
        · rw [subs_zero_eq h] at hX
          exact absurd hX not_xm_zero
        · exact subs_psi_p h
        · rcases xm_subs_oadd h hX with h | h
          · obtain ⟨x, hx, hux⟩ := xm_subs_ofSummands pre h hX
            have hxX : x ∈ summands X := by rw [hsum]; exact List.mem_append_left _ hx
            exact subs_psi_a (subs_trans (mem_subs_of_mem_summands hxX) hux)
          · rcases spine_xm_subs hπt R hsp _ u (hγF n) h hX with h | h
            · exact subs_trans hRs h
            · exact ih u h hX
    refine spine_lbi (fun v => v ∈ subs (.Psi .zero π X)) (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF
      hξη hηπ (habs (k + 1)) (hcl (k + 1)) (hsh (k + 1)) (hpr k) (hpr (k + 1)) hL ?_ R hsp hRs hRF
      fun f hf => lt_of_lt_of_leY (hRF.of_mem_subs (fr_spec hf).1) (hγF 1) hηF (hfrR f hf) (hle1 (k + 1))
    intro τ Y hsp' hS' hRF' _
    have hG := (SG _ hsp' hS' hRF').1
    have hdom' := hsp'.domBig hπt
    obtain ⟨-, -, -, hyF, -, -⟩ := psi_level_lo hπt hRF' hdom' hξF (hγπ (k + 1))
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF' hdom' hηF hηπ
    refine regLB_of_tgt hyF hy'F
      (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (gamT .zero π pre (info R).seq .zero .zero (k + 1)))
      (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · exact hG ρ (subs_trans hS' hρ) (Or.inr h1) h2
    · exact hG ρ (htw (k + 1) ρ hρ hreg) (Or.inr h1) h2

/-- 内側の梯子の残り（背骨が素の `Ψ^0` の段だけでない場合） -/
def InnerLadRest : Prop :=
  ∀ π X (pre : List Tm) R j, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → summands X = pre ++ [R] →
    dom R = .big π → R ≠ π →
    (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero →
    SubLad (.Psi .zero π X) → ¬ PSpine π R →
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)))

theorem innerLadIn_of (h : InnerLadRest) : InnerLadIn := by
  intro π X pre R j ht hd hsum hdR hRπ he hIH
  rcases Classical.em (PSpine π R) with hsp | hsp
  · exact inner_plain ht hd hsum hdR hRπ j he hsp
  · exact h π X pre R j ht hd hsum hdR hRπ he hIH hsp

/-- 全体の帰着（内側の梯子は背骨が素でない場合に帰着） -/
theorem ladderLB_of_leaves13 (hI : InnerLadRest) (hD : DiagRestGen4) (hS : SeedLimCaseGen)
    (hSA : SuccAppRest4) (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves12 (innerLadIn_of hI) hD hS hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
