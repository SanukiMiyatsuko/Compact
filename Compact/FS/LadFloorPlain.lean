import Compact.FS.LadXiFloor

/-! 底の列の素の近似：`Ξ_m(q)`（`q = pre ⊕ R` 極限、`R` は ω 型）の底 `t = Ψ^0_{Ξ_m(q)}(q+1)` の列
`t[n] = Ξ_m(pre ⊕ (R[n+j] + 1))`（種なし、`j` 回ずらし）の区間の下界。

Ξ の写し（上端版）`lbi_xi_top` を上端 `q` で使う：押し込みは `t < Ξ_m(q)` と `R` の列の閉包の継承、
`(t[n] の引数, q)` の頂点の床の下界は、`R` の梯子による降下列 `pre ⊕ R[n] ∈ D(q₀)` と `floor_bound_shift`。 -/

namespace RTKA.Fund

open Tm W

/-- `pre ⊕ (x + 1) = (pre ⊕ x) + 1` -/
theorem oadd_succT {pre : List Tm} {x : Tm} (hpreN : NFL pre) (hx : WNF x)
    (hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands x → Le u s) (h1 : ∀ s, s ∈ pre → Le .one s) :
    oadd (ofSummands pre) (succT x) = succT (oadd (ofSummands pre) x) := by
  have hpreF := wnf_ofSummands hpreN
  have hge' : ∀ s, s ∈ pre → ∀ u, u ∈ summands (succT x) → Le u s := by
    intro s hs u hu
    rw [summands_succT] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hge s hs u hu
    · rw [List.mem_singleton] at hu
      rw [hu]
      exact h1 s hs
  refine nf_eq_of_perm (wnf_oadd hpreF (succT_WNF hx)) (succT_WNF (wnf_oadd hpreF hx)) ?_
  rw [summands_oadd_le hpreN (succT_WNF hx) hge', summands_succT, summands_succT, summands_oadd_le hpreN hx hge,
    List.append_assoc]

/-- 底の列の素の近似の区間の下界 -/
theorem lbi_floor_plain {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    (hd : dom (.Psi .zero (.Xi m q) (sc q)) = .omega) {pre : List Tm} {R : Tm}
    (hsum : summands q = pre ++ [R]) (hdR : dom R = .omega)
    (hLR : ∀ k, LBI ((info R).seq.nat k) ((info R).seq.nat (k + 1))) (j : Nat)
    (hseq : ∀ n, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat n =
      .Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) (n : Nat) :
    LBI ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hqC := hρ.xi.2.2.2.2
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  have htρ : Lt (.Psi .zero (.Xi m q) (sc q)) (.Xi m q) := lt_psi_targetY ht
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRN := (nfl_summands hqF).1 R hRm
  have hRF := hRN.1
  have hU := (seqI_dom_nat hRF hdR).1
  have hxF : ∀ k, WNF ((info R).seq.nat k) := fun k => (hU.good k).1
  have hxR : ∀ k, Lt ((info R).seq.nat k) R := fun k => (hU.good k).2.1
  have hR1 : R ≠ .one := by
    intro e
    rw [e] at hdR
    cases hdR
  have h1R : Lt .one R := one_lt_of_prin hRF hRN.2 hR1
  have hRs : ∀ s, s ∈ pre → Le R s := fun s hs =>
    le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)
  have hgex : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat k) → Le u s := fun k s hs u hu => by
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact Or.inr (lt_of_lt_of_leY huF hRF (hpreN.1 s hs).1
      (lt_of_le_of_ltY huF (hxF k) hRF (summand_le (hxF k) hu) (hxR k)) (hRs s hs))
  have h1s : ∀ s, s ∈ pre → Le .one s := fun s hs => le_transY WNF.one hRF (hpreN.1 s hs).1 (Or.inr h1R) (hRs s hs)
  have hA : ∀ k, xA .one pre .zero ((info R).seq.nat k) = succT (oadd (ofSummands pre) ((info R).seq.nat k)) := by
    intro k
    unfold xA
    rw [zero_nsum _ (hxF k), nsum_one_left (hxF k), oadd_succT hpreN (hxF k) (hgex k) h1s]
  have hqe : q = oadd (ofSummands pre) R := eq_oadd_of_sum hqF hsum
  have hqs : ¬ isSucc q = true := by
    intro h
    rw [isSucc, hsum] at h
    simp only [List.getLast?_append, List.getLast?_singleton] at h
    exact hR1 (by simpa using h)
  have hAF : ∀ k, WNF (xA .one pre .zero ((info R).seq.nat k)) := fun k => by
    rw [hA k]
    exact succT_WNF (wnf_oadd hpreF (hxF k))
  have hAq : ∀ k, Lt (xA .one pre .zero ((info R).seq.nat k)) q := by
    intro k
    rw [hA k]
    refine succT_lt_of_not_succ (wnf_oadd hpreF (hxF k)) hqF hqs ?_
    rw [hqe]
    exact oadd_lt_oadd hpreF (hxF k) hRF (hxR k)
  -- 列の不変量
  have hI := seqI_dom_nat ht hd
  have hyF : WNF (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) := by
    have := (hI.1.good n).1
    rwa [hseq n] at this
  have hzF := (hI.1.good (n + 1)).1
  have hzt := (hI.1.good (n + 1)).2.1
  have hzK : Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) (.K m) :=
    lt_transY hzF ht hKF hzt (lt_transY ht hρ hKF htρ hρK)
  -- `q` の前線は `t[n]` 未満（隙間）
  have hgapq : ∀ f, f ∈ fr (.K m) q → Lt f (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) := by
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
    have := hI.2 n f hfs hne hft
    rwa [hseq n] at this
  -- 押し込みの仮定
  have hP1 : ∀ q₀, WNF (.Xi m q₀) → Le q q₀ →
      Lt (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) (.Xi m q₀) →
      (∀ f, f ∈ fr (.K m) q₀ → Lt f (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j))))) →
      Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) (.Xi m q₀) := by
    intro q₀ hq hqq hyq _
    have hle := le_xi_of_fr hρ hq hqq fun f hf =>
      lt_transY (hqF.of_mem_subs (fr_spec hf).1) hyF hq (hgapq f hf) hyq
    exact lt_of_lt_of_leY hzF hρ hq (lt_transY hzF ht hρ hzt htρ) hle
  have hP2 : ∀ s κ g, WNF (.Psi s κ g) → Lt q g →
      Lt (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) (.Psi s κ g) → Lt (.Psi s κ g) (.K m) →
      inC ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) g (.Psi s κ g) = true := by
    intro s κ g hdF hqg hyd hdK
    have hgF := hdF.psi.aF
    have hqC' : inC q g (.Psi s κ g) = true :=
      inC_of_fr_lt hqF hKF hdF hqF hgF hqC (Or.inr hdK) (Or.inr hqg)
        fun f hf => lt_transY (hqF.of_mem_subs (fr_spec hf).1) hyF hdF (hgapq f hf) hyd
    have hpreC : inC (ofSummands pre) g (.Psi s κ g) = true :=
      (inC_iff_summands hpreF).mpr fun u hu => by
        rw [summands_ofSummands _ (nfl_principal hpreN)] at hu
        exact inC_of_mem_summands hqF hqC' (by rw [hsum]; exact List.mem_append_left _ hu)
    have hRC : inC R g (.Psi s κ g) = true := inC_of_mem_summands hqF hqC' hRm
    have hxC := hU.ub g (.Psi s κ g) (n + 1 + j) hgF hdF hRC
    have hAC : inC (xA .one pre .zero ((info R).seq.nat (n + 1 + j))) g (.Psi s κ g) = true := by
      unfold xA
      exact inC_oadd hpreF (wnf_nsum WNF.one (wnf_nsum WNF.zero (hxF _))) hpreC
        (inC_nsum WNF.one (wnf_nsum WNF.zero (hxF _)) (inC_one _ _)
          (inC_nsum WNF.zero (hxF _) (inC_zero _ _) hxC))
    rw [hseq (n + 1), inC_xi]
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
    exact Or.inr ⟨hAC, lt_transY (hAF _) hqF hgF (hAq _) hqg⟩
  -- 頂点の床の下界
  have hFB : ∀ q₀, WNF (.Xi m q₀) → Lt (xA .one pre .zero ((info R).seq.nat (n + j))) q₀ → Lt q₀ q →
      Lt (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) (.Xi m q₀) →
      (∀ f, f ∈ fr (.K m) q₀ → Lt f (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j))))) →
      Le (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j)))) (fund (base (.Xi m q₀)) .zero) := by
    intro q₀ hq h1 h2 _ _
    have hq0F := hq.xi.2.1
    have haF := wnf_oadd hpreF (hxF (n + j))
    have ha1 : Lt (oadd (ofSummands pre) ((info R).seq.nat (n + j))) q₀ := by
      have := lt_succT (oadd (ofSummands pre) ((info R).seq.nat (n + j)))
      rw [← hA (n + j)] at this
      exact lt_transY haF (hAF _) hq0F this h1
    rw [hqe] at h2
    obtain ⟨c', hc'F, hxc', hc'R, hce, hge⟩ := between_pre hN (hxF _) (hxR _) hq0F (Or.inr ha1) h2
    have hxc : Lt ((info R).seq.nat (n + j)) c' := by
      rcases hxc' with e | h
      · rw [hce, ← e] at ha1
        exact absurd ha1 (Lt.irrefl _)
      · exact h
    have hD := desc_of_chain hRF hdR hLR (n + j) c' hc'F hxc hc'R
    have hDa : DescT (oadd (ofSummands pre) ((info R).seq.nat (n + j))) q₀ := by
      rw [hce]
      exact desc_oadd_pre hpreN hD hc'F hge
    have hne : oadd (ofSummands pre) ((info R).seq.nat (n + j)) ≠ q₀ := fun e => by
      rw [e] at ha1
      exact Lt.irrefl _ ha1
    have hD0 := hDa.of_ne hne
    refine floor_bound_shift hyF hq haF (Or.inr (hA _)) h1 (fun hs => ?_) (fun _ => hD0)
    rwa [fund_eq, (dom_eq_one_iff hq0F).mpr hs] at hD0
  have hR : RegLB (.Xi m (xA .one pre .zero ((info R).seq.nat (n + j))))
      ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat (n + 1)) := fun w hw hreg h1 h2 => by
    have := lt_base_of_interval ht hd n hw hreg (by rw [hseq n]; exact h1) h2
    rwa [hseq n] at this
  rw [hseq n]
  exact lbi_xi_top hyF hzF hqF hzK hR hP1 hP2 hFB

end RTKA.Fund
