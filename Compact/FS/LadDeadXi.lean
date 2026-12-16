import Compact.FS.LadDeadIdx

/-! 挿入が塞がる場合の、天井つきの Ξ の `K_m` の塔（種は Mahlo 型の `P = Ψ^ξ_π(X - 1)`）。

`lbi_xi_seedK`（種が `Ξ_m(b)`）の種の形の仮定を、`base K_m ⊕ P = P`・`P < K_m`・`P` が自身の前線、に置き換える。
最初の段 `LBI(P, t[0])` は `lbi_seed_elem_nat`。 -/

namespace RTKA.Fund

open Tm W

/-- 塔の始点が種 `P = Ξ_m(·)` の `K_m` への対角化（生成関数 Ξ、調整なし）：`t[0] = Ξ_m(pre ⊕ P)`、
    `t[k+1] = Ξ_m(pre ⊕ t[k])`。最初の段の `LBI P t[0]` を仮定すれば、Ξ の写しの帰納法で全ての段 -/
theorem lbi_xi_seedKP {t π P : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (ht : WNF t) (hd : dom t = .omega)
    (hseq0 : (info t).seq = .app π (.xi m) pre (.K m) r P .zero)
    (hr : ∀ ξ, r.big ξ = (info (.K m)).seq.big ξ) (hrd : r.dom = .big (.K m)) (hlt : ltB (.K m) π = false)
    (hpreN : NFL pre) (hpreK : ∀ s, s ∈ pre → Le (.K m) s) (hm : 1 ≤ m) (hPF : WNF P)
    (hab : oadd (base (.K m)) P = P) (hPK : Lt P (.K m)) (hPfr : P ∈ fr (.K m) P)
    (hgap : ∀ n f, f ∈ fr (.K m) (ofSummands pre) → Lt f ((info t).seq.nat n))
    (hL0 : LBI P ((info t).seq.nat 0)) :
    ∀ n, LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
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
    exact hab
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
  have hxle : ∀ k, Le (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P k))
      (r.big (gam π (.K m) (.xi m) pre (.K m) r .zero P (k + 1))) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      have hy0 := htF 0
      rw [hnat' 0, hx0] at hy0
      rw [hnat' 0, hx0]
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

/-- `SuccDeadRest4` のうち、列が天井 `π` の Ξ の `K_m` の塔（種 `P`、`pre` は `K_m` の並び）になる場合を除いたもの -/
def SuccDeadRest5 : Prop :=
  ∀ π X ξ (pre : List Tm) R r, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ → Lt (mi π) π →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = none →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi ξ π (pred X))) →
    SubLad (.Psi .zero π X) → ¬ ((∃ c, π = .Om c) ∨ ∃ m, π = .Xi m .one) →
    ¬ (∃ (κ : Tm) (m : Nat) (A : Tm) (pre' : List Tm), XiCl m κ ∧ (∀ s, s ∈ pre' → s = .K m) ∧
      NFL (pre' ++ [.K m]) ∧ ltB (.K m) π = false ∧ Lt (.Psi ξ π (pred X)) κ ∧
      oadd (base (.K m)) (.Psi ξ π (pred X)) = .Psi ξ π (pred X) ∧
      (info (.Psi .zero π X)).seq = sKGmc π m κ A pre' (.Psi ξ π (pred X))) →
    ¬ (∃ (m : Nat) (pre' : List Tm), 1 ≤ m ∧ (∀ s, s ∈ pre' → s = .K m) ∧ NFL pre' ∧ ltB (.K m) π = false ∧
      Lt (.Psi ξ π (pred X)) (.K m) ∧ oadd (base (.K m)) (.Psi ξ π (pred X)) = .Psi ξ π (pred X) ∧
      (info (.Psi .zero π X)).seq = .app π (.xi m) pre' (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero) →
    LadL (info (.Psi .zero π X)).seq

theorem succDeadRest4_of (h : SuccDeadRest5) : SuccDeadRest4 := by
  intro π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK
  by_cases hX : ∃ (m : Nat) (pre' : List Tm), 1 ≤ m ∧ (∀ s, s ∈ pre' → s = .K m) ∧ NFL pre' ∧
      ltB (.K m) π = false ∧
      Lt (.Psi ξ π (pred X)) (.K m) ∧ oadd (base (.K m)) (.Psi ξ π (pred X)) = .Psi ξ π (pred X) ∧
      (info (.Psi .zero π X)).seq = .app π (.xi m) pre' (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero
  · obtain ⟨m, pre', hm1, hpreK, hpreN, hlt, hPK, hab, he'⟩ := hX
    have hπO : ∀ c, π ≠ .Om c := fun c e => hc (Or.inl ⟨c, e⟩)
    have hPF := (seed_elem_facts ht hs hval hξ hμπ).2.2.2
    have hpreF := wnf_ofSummands hpreN
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    have hL := lbi_seed_elem_nat ht hs hval hξ hμπ hπO hd' 0
    have hgap : ∀ n f, f ∈ fr (.K m) (ofSummands pre') → Lt f ((info (.Psi .zero π X)).seq.nat n) := by
      intro n f hf
      exfalso
      obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      rw [hpreK s hs'] at hfs
      simp [fr] at hfs
    exact lbi_xi_seedKP ht hd' he' (fun _ => rfl) rfl hlt hpreN
      (fun s hs' => Or.inl (hpreK s hs').symm) hm1 hPF hab hPK
      (mem_fr_self (Or.inr ⟨ξ, π, pred X, rfl⟩) hPK) hgap hL n
  · exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX

theorem ladderLB_of_leaves74 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest5) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves73 hI hD hS hSA (succDeadRest4_of hSD) hSI hFS hFL hFM

end RTKA.Fund
