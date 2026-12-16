import Compact.FS.LadSeedLo

/-! 種から列の元への区間の下界。

`t = Ψ^0_π(X)`（`X` は後者）、種 `P = Ψ^ξ_π(X - 1)`（`mi π = ξ + 1`）のとき、`t` 未満で引数が `X` を越える
崩壊の閉包に入る `z` について `LBI(P, z)`。区間 `(P, z]` の極小な主要項は

* 正則項：`regLB_seed`（底は種より大きい）。
* 同じ目標の `Ψ^0_π(a)`：`a < X - 1` なら `C(X - 1, P)` に入り `P` 未満、`a = X - 1` なら `P` 以下、
  `a ≥ X` なら `t` 以上で、どれも区間に入らない。
* 別の目標の崩壊：目標の鎖の端 `Ψ^{ζ₀}_π(c₀)` は `c₀ < X`（そうでなければ `z` が `w` 未満）、よって
  `c₀ ≤ X - 1`。端の条件（`X - 1 < c₀`、または `c₀ = X - 1` かつ `ξ < ζ₀`）と `ζ₀ < mi π = ξ + 1` が矛盾。 -/

namespace RTKA.Fund

open Tm W

theorem lbi_seed_elem {π X ξ z : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hp0 : WNF (.Psi .zero π (pred X))) (hP : WNF (.Psi ξ π (pred X)))
    (hπ : ∀ c, π ≠ .Om c) (hξπ : Lt ξ π) (hmiξ : mi π = succT ξ)
    (hξs : ∀ u, u ∈ subs ξ → IsXM u → u ∈ subs π)
    (hzF : WNF z) (hzt : Lt z (.Psi .zero π X))
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi ξ π (pred X)) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true) :
    LBI (.Psi ξ π (pred X)) z := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF : WNF (pred X) := hP.psi.aF
  have hξF := hP.psi.xiF
  have htπ := lt_psi_targetY ht
  have hzπ : Lt z π := lt_transY hzF ht hπF hzt htπ
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hle0 : Le (.Psi .zero π (pred X)) (.Psi ξ π (pred X)) := by
    by_cases hξ0 : ξ = .zero
    · rw [hξ0]
      exact Or.inl rfl
    · exact Or.inr (psi0_lt_idx hp0 hP hξ0)
  have hG := gp_succ ht hs hp0 hP rfl hle0
  have hR := regLB_seed ht hs hp0 hP hξs hzF hzt
  have hc4 := idxC4_of_lt hP hξπ
  have hXe : succT (pred X) = X := succT_pred hXF hs
  have hπC : inC π (pred X) (.Psi ξ π (pred X)) = true :=
    inC_of_fr_lt hπF hπF hP hYF hYF hP.psi.Cpi (Or.inr hPπ) (Or.inl rfl) fun w hw => FWOrder.k2t hP w hw
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X) := by
    intro ζ _ hζF
    by_cases hζ : ζ = .zero
    · subst hζ
      exact hzt
    · exact lt_transY hzF ht hζF hzt (psi0_lt_idx ht hζF hζ)
  refine lbi_of_min hP rfl fun w hw hwp h1 h2 hmin => ?_
  have hwt : Lt w (.Psi .zero π X) := lt_of_le_of_ltY hw hzF ht h2 hzt
  have hwπ : Lt w π := lt_transY hw ht hπF hwt htπ
  rcases min_shape_gen hP hw hwp h1 hwπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs'⟩ | ⟨ρ, a, rfl⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨m, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨m, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs'⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs'⟩) h1 h2)
  · exfalso
    have haF := hw.psi.aF
    by_cases hρ : ρ = π
    · subst hρ
      have hfa : ∀ f, f ∈ fr ρ a → Lt f (.Psi ξ ρ (pred X)) := fun f hf =>
        hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
      rcases triY haF hYF with haY | hae | hYa
      · -- `a < X - 1`：`w ∈ C(X - 1, P)` なので `w < P`
        have haC : inC a (pred X) (.Psi ξ ρ (pred X)) = true :=
          inC_of_fr_lt haF hπF hP haF hYF hw.psi.Ca (Or.inr hPπ) (Or.inr haY) hfa
        have hwC : inC (.Psi .zero ρ a) (pred X) (.Psi ξ ρ (pred X)) = true :=
          inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, haC, haY⟩)
        exact Lt.asymmY hP hw h1 (coll_psiY hP _ hw hwC hwπ)
      · -- `a = X - 1`
        rw [hae] at h1
        exact not_lt_of_leY hp0 hP hle0 h1
      · -- `X - 1 < a`：`X ≤ a` なので `t ≤ w`
        have hXa : Le X a := by
          have := succT_le_of_lt hYF haF hYa
          rwa [hXe] at this
        rcases hXa with e | hlt
        · subst e
          exact Lt.irrefl _ hwt
        · have hfX : ∀ f, f ∈ fr ρ X → Lt f (.Psi .zero ρ a) := fun f hf => by
            have hfs : f ∈ subs (.Psi .zero ρ X) := subs_psi_a (fr_spec hf).1
            have hft : Lt f (.Psi .zero ρ X) := FWOrder.k2 ht f hf
            have hne : f ≠ .Psi .zero ρ X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
            exact lt_transY (hXF.of_mem_subs (fr_spec hf).1) hP hw (hG f hfs hne hft) h1
          exact Lt.asymmY hw ht hwt (psi_lt_psi_of_arg ht hw hlt hfX)
    · -- 別の目標：鎖の端が矛盾
      have hρF := hw.psi.piF
      obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt_gen hP hw hρ h1 hwπ hmin
      obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
      obtain ⟨hζ₀, hk, -, hc, -⟩ := hch.top_info
      obtain ⟨hc0F, hc0a⟩ := chain_arg hch.toM _ _ hw
      have hc0X : Lt c₀ X := by
        refine Classical.byContradiction fun hn => ?_
        have hXc : Le X c₀ := le_of_not_ltY hc0F hXF hn
        have hzρ := chain_push hP hXF hzF hzπ hz htop hch.toM hρF hyρ hρπ' hXc
        have hXa : Lt X a := lt_of_le_of_ltY hXF hc0F haF hXc hc0a
        have hzw : Lt z (.Psi .zero ρ a) := coll_psiY hw z hzF (hz .zero ρ a hw hXa h1 hwπ) hzρ
        exact not_lt_of_leY hw hzF h2 hzw
      have hc0Y : Le c₀ (pred X) := le_of_lt_succT hc0F hYF (by rw [hXe]; exact hc0X)
      have hζξ : Le ζ₀ ξ := le_of_lt_succT hk.psi.xiF hξF (by rw [← hmiξ]; exact hk.psi.mlt)
      rcases hc with h | ⟨e, h⟩
      · exact not_lt_of_leY hc0F hYF hc0Y h
      · exact not_lt_of_leY hk.psi.xiF hξF hζξ h

/-- 種の性質（`SeedIdx`、`mi π < π`） -/
theorem seed_elem_facts {π X ξ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π) :
    mi π = succT ξ ∧ Lt ξ π ∧ (∀ u, u ∈ subs ξ → IsXM u → u ∈ subs π) ∧ WNF (.Psi ξ π (pred X)) := by
  have C := mctx_succ ht hs hval
  have hμF := C.hμF
  have hπF := ht.psi.piF
  rcases hξ with ⟨h1, rfl⟩ | ⟨h1, hμs, rfl⟩
  · refine ⟨by rw [h1]; rfl, zero_lt (ne_zero_of_lt hμπ), fun u hu hX => ?_, C.hw0⟩
    simp only [subs, List.mem_singleton] at hu
    subst hu
    rcases hX with ⟨m, q, e⟩ | ⟨s, ρ, a, e, -⟩ <;> cases e
  · refine ⟨(succT_pred hμF hμs).symm, lt_transY (wnf_pred hμF) hμF hπF (pred_lt hμF hμs) hμπ,
      fun u hu hX => xm_subs_mi (xm_subs_pred hu hX) hX, ?_⟩
    exact C.nfI (wnf_pred hμF) (pred_lt hμF hμs) h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)

/-- 種から列の元への区間の下界 -/
theorem lbi_seed_elem_nat {π X ξ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π) (hπ : ∀ c, π ≠ .Om c)
    (hd : dom (.Psi .zero π X) = .omega) (n : Nat) :
    LBI (.Psi ξ π (pred X)) ((info (.Psi .zero π X)).seq.nat n) := by
  obtain ⟨hmiξ, hξπ, hξs, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have C := mctx_succ ht hs hval
  have hp0 := C.hw0
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF : WNF (pred X) := hP.psi.aF
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hle0 : Le (.Psi .zero π (pred X)) (.Psi ξ π (pred X)) := by
    by_cases hξ0 : ξ = .zero
    · rw [hξ0]
      exact Or.inl rfl
    · exact Or.inr (psi0_lt_idx hp0 hP hξ0)
  have hG := gp_succ ht hs hp0 hP rfl hle0
  have hI := seqI_dom_nat ht hd
  obtain ⟨hzF, hzt, -⟩ := hI.1.good n
  refine lbi_seed_elem ht hs hp0 hP hπ hξπ hmiξ hξs hzF hzt ?_
  intro s κ g hdF hXg hPd hdπ
  have hgF := hdF.psi.aF
  have hYg : Lt (pred X) g := lt_transY hYF hXF hgF (pred_lt hXF hs) hXg
  have hπC : inC π g (.Psi s κ g) = true :=
    inC_of_fr_lt hπF hπF hdF hYF hgF hP.psi.Cpi (Or.inr hdπ) (Or.inr hYg)
      fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hP hdF (FWOrder.k2t hP f hf) hPd
  have hXC : inC X g (.Psi s κ g) = true :=
    inC_of_fr_lt hXF hπF hdF hXF hgF ht.psi.Ca (Or.inr hdπ) (Or.inr hXg) fun f hf => by
      have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
      have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
      have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
      exact lt_transY (hXF.of_mem_subs (fr_spec hf).1) hP hdF (hG f hfs hne hft) hPd
  have htC : inC (.Psi .zero π X) g (.Psi s κ g) = true :=
    inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hXC, hXg⟩)
  exact hI.1.ub g (.Psi s κ g) n hgF hdF htC

/-! ### 塞がる挿入の、天井つきの添字の `K_m` の塔の場合 -/

/-- `SuccDeadRest3` のうち、列が天井 `π` の添字の `K_m` の塔（種 `P`）になる場合を除いたもの -/
def SuccDeadRest4 : Prop :=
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
    LadL (info (.Psi .zero π X)).seq

theorem succDeadRest3_of (h : SuccDeadRest4) : SuccDeadRest3 := by
  intro π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc
  by_cases hK : ∃ (κ : Tm) (m : Nat) (A : Tm) (pre' : List Tm), XiCl m κ ∧ (∀ s, s ∈ pre' → s = .K m) ∧
      NFL (pre' ++ [.K m]) ∧ ltB (.K m) π = false ∧ Lt (.Psi ξ π (pred X)) κ ∧
      oadd (base (.K m)) (.Psi ξ π (pred X)) = .Psi ξ π (pred X) ∧
      (info (.Psi .zero π X)).seq = sKGmc π m κ A pre' (.Psi ξ π (pred X))
  · obtain ⟨κ, m, A, pre', hXc, hpreK, hN, hlt, hPκ, hab, he'⟩ := hK
    have hπO : ∀ c, π ≠ .Om c := fun c e => hc (Or.inl ⟨c, e⟩)
    have hPF := (seed_elem_facts ht hs hval hξ hμπ).2.2.2
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    have hL := lbi_seed_elem_nat ht hs hval hξ hμπ hπO hd' 0
    rw [he'] at hL ⊢
    exact lbi_sKGmcG hXc hlt ht hN hpreK hPF hPκ he' hd' (by rw [hab]; exact hL) n
  · exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK

theorem ladderLB_of_leaves73 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest4) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves72 hI hD hS hSA (succDeadRest3_of hSD) hSI hFS hFL hFM

end RTKA.Fund
