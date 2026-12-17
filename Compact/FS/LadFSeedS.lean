import Compact.FS.LadFSeed5

/-! 別の目標 `κ` への ψ0 の、大きい目標 `σ`（`κ < σ`）の塔の列（種を自然な和で足す型）。

`π = Ψ^ζ_κ(γ)`、`γ = pre ⊕ σ ⊕ rest`（`pre` は全て `K`）、列は `Ψ^0_κ(pre ⊕ (x_n # P))`、
塔は `x_0 = base σ`、`x_{k+1} = Ψ^0_σ(pre ⊕ x_k)`。K の塔の場合（`lbi_fseed_K`）と同じ道筋で、
塔の区間の下界は目標そのものへの塔（`tower_self_lbi`）から。鎖の端の底の列の下界は葉 `FSeedFloorS` に残す。 -/

namespace RTKA.Fund

open Tm W

/-- 列の `n` 番目の引数 -/
abbrev fsS (σ : Tm) (pre : List Tm) (P : Tm) (n : Nat) : Tm :=
  oadd (ofSummands pre) (nsum (xT .zero σ pre (info σ).seq .zero .zero n) P)

/-- 種 `P = Ψ^ξ_π(X - 1)`、`π = Ψ^ζ_κ(γ)`、`γ = pre ⊕ σ ⊕ rest` で、列が外の目標 `σ` の塔に種を足す型 -/
def FSeedSCase (π X ξ κ ζπ γ σ : Tm) (pre rest : List Tm) : Prop :=
  π = .Psi ζπ κ γ ∧ summands γ = pre ++ σ :: rest ∧ (∀ s, s ∈ pre → ∃ k, s = .K k) ∧ IsTgt σ ∧ Lt κ σ ∧
    (∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base σ)) ∧
    (info (.Psi .zero π X)).seq = .app π (.psi0 κ) pre σ (info σ).seq (.Psi ξ π (pred X)) .zero ∧
    sStart σ (oadd (ofSummands pre) σ) .zero (.Psi ξ π (pred X)) = .zero ∧
    Lt (.Psi ξ π (pred X)) (base σ) ∧ inC κ (pred X) (.Psi ξ π (pred X)) = true ∧
    inC γ (pred X) (.Psi ξ π (pred X)) = true

theorem lbi_fseed_S {π X ξ κ ζπ γ σ : Tm} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hval : validR π (pred X) = true)
    (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π) (hC : FSeedSCase π X ξ κ ζπ γ σ pre rest)
    (hFL : ∀ n, (∀ f, f ∈ fr κ (fsS σ pre (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) →
      (.Psi ξ π (pred X)) ∈ fr κ (fsS σ pre (.Psi ξ π (pred X)) n) →
      WNF (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsS σ pre (.Psi ξ π (pred X)) n) c →
      Lt c (fsS σ pre (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      Le (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨hπe, hsumγ, hpreK, hσt, hκσ, hrest, he, hS0, hPb, hκC, hγCY⟩ := hC
  obtain ⟨hmiξ, hξπ, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hPF := hP
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hκt := hπW.psi.tgt
  have hγF := hπW.psi.aF
  have hN0 : NFL (pre ++ σ :: rest) := hsumγ ▸ nfl_summands hγF
  have hN : NFL (pre ++ [σ]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [σ]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hσm : σ ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hσF : WNF σ := hγF.of_mem_subs (mem_subs_of_mem_summands hσm)
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hπσ : Lt π σ := lt_transY hπF hκF hσF hπκ hκσ
  have hPσ : Lt (.Psi ξ π (pred X)) σ := lt_transY hP hκF hσF hPκ hκσ
  have hσκ : σ ≠ κ := fun e => by rw [e] at hκσ; exact Lt.irrefl _ hκσ
  have hlt : ltB σ π = false := by
    cases e : ltB σ π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hπF hσF hπσ)
  -- `γ < X - 1`
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hX'F : WNF (oadd (ofSummands pre) σ) := wnf_oadd hpreF hσF
  have hX'le : Le (oadd (ofSummands pre) σ) γ := top_le hγF hsumγ
  -- `κ` より下の基数は種以下
  have hKπ' : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) π := fun n hK h => by
    rw [hπe]; exact seed_hK hπW n hK h
  have hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) (.Psi ξ π (pred X)) := by
    intro n hK h
    rcases hKπ' n hK h with e | h'
    · exact absurd e.symm (IsTgt.ne_K ht.psi.tgt n)
    · exact seed_hK hP n hK h'
  have hΩ : ∀ e, WNF (.Om e) → Lt (.Psi ξ π (pred X)) (.Om e) → Lt (.Om e) κ →
      Le (.Psi ξ π (pred X)) e := by
    intro e hO h1 h2
    rcases triY hO hπF with h | h | h
    · exact seed_hΩ hP e hO h1 h
    · rw [hπe] at h; cases h
    · have h3 : Le (.Psi ζπ κ γ) e := seed_hΩ hπW e hO (by rw [← hπe]; exact h) h2
      rw [← hπe] at h3
      rcases h3 with e3 | h3
      · rw [← e3]; exact Or.inr hPπ
      · exact Or.inr (lt_transY hP hπF hO.om.1 hPπ h3)
  have hfrP0 : fr κ (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, hPκ]
  -- 仮想的な `Ψ^0_σ(γ)` の塔
  have hr := info_tgt_reg hσt
  have hdσ : (info σ).seq.dom = .big σ := by rw [hr]; rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hσF hdσ
  have hRG : BigGap σ σ (info σ).seq := by
    have h := seqI_all σ hσF
    unfold SeqI at h
    rw [hdσ] at h
    exact h.2.1 hσt.principal
  have hσ0 : Lt .zero σ := zero_lt hσt.ne_zero
  have hRC' : inC σ γ κ = true := inC_of_mem_summands hγF hπW.psi.Ca hσm
  have htσ : WNF (.Psi .zero σ γ) :=
    wnf_psi0 hσF hσt hγF (inC_mono_d hκF hσF (Or.inr hκσ) hγF hπW.psi.Ca)
      (fun q hq => (arg_of_inC hq hRC' (Lt.asymmY hκF hσF hκσ)).2)
  have H : DiagHyp .zero σ γ .zero .zero pre rest σ (info σ).seq :=
    { ht := htσ, hsum := hsumγ, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hσ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := hσ0, hQσ := hσ0,
      hI := IdxHyp.zero htσ, hξ := zero_le _ }
  obtain ⟨hx0, hT, hxs, hbγ⟩ := tower_self_shape H hσt
  have hγtF : ∀ k, WNF (gamT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).1
  have hγσ : ∀ k, Lt (gamT .zero σ pre (info σ).seq .zero .zero k) σ := fun k => (H.tower k).2.1
  have hxF : ∀ k, WNF (xT .zero σ pre (info σ).seq .zero .zero k) := fun k => (H.tower k).2.2.hx
  have hxR : ∀ k, Lt (xT .zero σ pre (info σ).seq .zero .zero k) σ := fun k => (H.tower k).2.2.hxR
  have hbF : WNF (base σ) := by rw [← hx0]; exact hxF 0
  have hxp : ∀ k, isPrincipal (xT .zero σ pre (info σ).seq .zero .zero k) = true := by
    intro k
    cases k with
    | zero =>
      obtain ⟨B, hbe, -, -⟩ := base_psi_form hσF hσt
      rw [hx0, hbe]; rfl
    | succ k => rw [hxs k, hT k]; rfl
  have hLx : ∀ k, LBI (xT .zero σ pre (info σ).seq .zero .zero k)
      (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero =>
      rw [hx0, hxs 0]
      exact lbi_base hσF hσt (hγtF (0 + 1)) (hγσ (0 + 1))
    | succ k =>
      rw [hxs k, hxs (k + 1)]
      exact tower_self_lbi H hσt hrest k
  have hxlt : ∀ k, Lt (xT .zero σ pre (info σ).seq .zero .zero k)
      (xT .zero σ pre (info σ).seq .zero .zero (k + 1)) := fun k => H.xT_mono k
  have hPx : ∀ k, Lt (.Psi ξ π (pred X)) (xT .zero σ pre (info σ).seq .zero .zero k) := by
    intro k
    cases k with
    | zero => rw [hx0]; exact hPb
    | succ k =>
      rw [hxs k]
      exact lt_transY hP hbF (hγtF _) hPb (hbγ k)
  -- 列の項
  have hG : (Tm.zero) = sStart σ (oadd (ofSummands pre) σ) .zero (.Psi ξ π (pred X)) := hS0.symm
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n) := by
    intro n
    rw [he, app_nat_out (genPsi0 κ) H hσκ hG hdσ hlt n (Or.inl rfl)]
    show Tm.Psi .zero κ (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` は全て `K`
  have hfrH : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    exfalso
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    obtain ⟨k, hk⟩ := hpreK s hs'
    rw [hk] at hfs
    simp [fr] at hfs
  -- 塔の元は `C(γ, π)` と `C(X - 1, P)` に入る
  have hγCπ : inC γ γ π = true := by
    rw [hπe]
    exact inC_lift hγF hγF hγF hπW.psi.Ca (Or.inl rfl) (fun w hw => FWOrder.k2 hπW w hw)
  have hCγ : ∀ n, inC (xT .zero σ pre (info σ).seq .zero .zero n) γ π = true := fun n =>
    (H.xT_inC_X hγF hπF hγCπ (Or.inl rfl) (inC_zero _ _) (inC_zero _ _) (inC_zero _ _) n).2
  have hCY : ∀ n, inC (xT .zero σ pre (info σ).seq .zero .zero n) (pred X) (.Psi ξ π (pred X)) = true :=
    fun n => (H.xT_inC_X hYF hPF hγCY (Or.inr hγY) (inC_zero _ _) (inC_zero _ _) (inC_zero _ _) n).2
  -- 塔の元の前線は種未満
  have hfrx : ∀ n f, f ∈ fr κ (xT .zero σ pre (info σ).seq .zero .zero n) →
      Lt f (.Psi ξ π (pred X)) := by
    intro n f hf
    obtain ⟨hfs, hfκ⟩ := fr_spec hf
    have hfF := (hxF n).of_mem_subs hfs
    have h1 : inC f γ π = true := fr_of_inC (R := κ) _
      (fun w hw hn hlt => hn (lt_transY ((hxF n).of_mem_subs hw) hπF hκF hlt hπκ)) (hCγ n) f hf
    have h2 : Lt f π := by
      rw [hπe] at h1 ⊢
      exact coll_psiY hπW f hfF h1 hfκ
    have h3 : inC f (pred X) (.Psi ξ π (pred X)) = true := fr_of_inC (R := κ) _
      (fun w hw hn hlt => hn (lt_transY ((hxF n).of_mem_subs hw) hP hκF hlt hPκ)) (hCY n) f hf
    exact coll_psiY hP f hfF h3 h2
  -- 種より下の同じ目標の崩壊
  have hlow : ∀ V, WNF (.Psi .zero κ V) → Lt V (oadd (ofSummands pre) σ) →
      (∀ f, f ∈ fr κ V → Lt f (.Psi ξ π (pred X))) → Lt (.Psi .zero κ V) (.Psi ξ π (pred X)) := by
    intro V hw hV hfV
    have hVF := hw.psi.aF
    have hVγ : Lt V γ := lt_of_lt_of_leY hVF hX'F hγF hV hX'le
    have hVY : Lt V (pred X) := lt_transY hVF hγF hYF hVγ hγY
    have h1 : Lt (.Psi .zero κ V) π := by
      rw [hπe]
      exact psi0_lt_psi_of_arg hw hπW hVγ fun w hw' =>
        lt_transY (hVF.of_mem_subs (fr_spec hw').1) hP hπW (hfV w hw') (by rw [← hπe]; exact hPπ)
    have hVC : inC V (pred X) (.Psi ξ π (pred X)) = true :=
      inC_of_fr_lt hVF hκF hPF hVF hYF hw.psi.Ca (Or.inr hPκ) (Or.inr hVY) hfV
    have hC : inC (.Psi .zero κ V) (pred X) (.Psi ξ π (pred X)) = true :=
      inC_psi_iff.mpr (Or.inr ⟨hκC, inC_zero _ _, hVC, hVY⟩)
    exact coll_psiY hP _ hw hC h1
  have hPne : ∀ V, Tm.Psi ξ π (pred X) ≠ .Psi .zero κ V := by
    intro V e
    injection e with e1 e2 e3
    rw [e2] at hπκ
    exact Lt.irrefl _ hπκ
  -- 加数の均質性
  have hsplit : ∀ n, (∀ u, u ∈ summands (xT .zero σ pre (info σ).seq .zero .zero n) →
      Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands (xT .zero σ pre (info σ).seq .zero .zero n) → Lt u (.Psi ξ π (pred X)) := by
    intro n
    refine Or.inl fun u hu => ?_
    rw [summands_principal (hxp n), List.mem_singleton] at hu
    rw [hu]
    exact hPx n
  have hx0' : ∀ k, xT .zero σ pre (info σ).seq .zero .zero (k + 1) ≠ .zero := by
    intro k
    rw [hxs k, hT k]
    intro e
    cases e
  -- 降下列
  have hD : ∀ n W₁, WNF W₁ → Lt (xT .zero σ pre (info σ).seq .zero .zero n) W₁ →
      Le W₁ (nsum (xT .zero σ pre (info σ).seq .zero .zero (n + 1)) (.Psi ξ π (pred X))) →
      DescT (xT .zero σ pre (info σ).seq .zero .zero n) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hL := lbi_chain_seq hxF hxlt hLx 1 n
    have hlt' : Lt (nsum (xT .zero σ pre (info σ).seq .zero .zero (n + 1)) (.Psi ξ π (pred X)))
        (xT .zero σ pre (info σ).seq .zero .zero (n + 1 + 1)) :=
      nsum_lt_prin (hxF _) hP (hxp _) (H.xT_lt (by omega)) (hPx _)
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1)
      (LBI.mono hW₁F (hxF _) hL (Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF _) hP) (hxF _) h2 hlt')))
  -- 本体
  have hI := seqI_dom_nat ht hd
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy'] at hR
  have hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ξ π (pred X)) u →
      Lt u (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) → Lt (.Psi ξ π (pred X)) (fund u .zero) := by
    intro u hu hup h1 h2
    have h2' := lt_transY hu hyF ht h2 hyt
    rcases hξ with ⟨hmi, hξ0⟩ | ⟨hmi, -, -⟩
    · subst hξ0
      exact seed_return_mi1 ht hs hP hmi u hu hup h1 h2'
    · have hξ0 : ξ ≠ .zero := fun e => hmi (by rw [hmiξ, e]; rfl)
      exact seed_return_M ht hs hP hξ0 hmiξ (fun c e => by rw [hπe] at e; cases e)
        (idxC4_of_lt hP hξπ) u hu hup h1 h2'
  have hxP := fun k => wnf_nsum (hxF k) hP
  have hfrA : ∀ k f, f ∈ fr κ (fsS σ pre (.Psi ξ π (pred X)) k) → Le f (.Psi ξ π (pred X)) := by
    intro k f hf
    rcases mem_fr_oadd hpreF (hxP k) hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF k) hP hf with hf | hf
      · exact Or.inr (hfrx k f hf)
      · rw [hfrP0, List.mem_singleton] at hf
        exact Or.inl hf
  have hPm : (.Psi ξ π (pred X)) ∈ fr κ (fsS σ pre (.Psi ξ π (pred X)) n) :=
    fr_oadd_of_right hpreF (hxP n) (fr_nsum_of_right (hxF n) hP (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPκ))
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) := FWOrder.k2 hyF _ hPm
  have hAA' : Lt (fsS σ pre (.Psi ξ π (pred X)) n) (fsS σ pre (.Psi ξ π (pred X)) (n + 1)) :=
    oadd_lt_oadd hpreF (hxP n) (hxP (n + 1)) (nsum_lt_left (hxF n) (hxF (n + 1)) hP (hxlt n))
  have hO := other_fseed hyF hy'F hAA' hPF (hfrA n) (hfrA (n + 1)) hPy (hFL n (hfrA n) hPm hyF)
  rw [hy, hy']
  exact lbi_fseed_gen hP hκF hκt rfl (Or.inr ⟨_, _, _, rfl⟩) hPκ (by intro e; cases e) hΩ hK hfrP0 hN
    (hxF n) (hxF (n + 1)) (hx0' n) (hxR n) (hxR (n + 1)) hPσ (Or.inr hκσ)
    hlow hPne hfrH (hfrx n) (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F hret hR hO

/-- 葉：大きい目標の塔の列の鎖の端の底の列の 0 番目の下界 -/
def FSeedFloorS : Prop :=
  ∀ π X ξ κ ζπ γ σ (pre rest : List Tm), WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FSeedSCase π X ξ κ ζπ γ σ pre rest →
    ∀ n, (∀ f, f ∈ fr κ (fsS σ pre (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) →
      (.Psi ξ π (pred X)) ∈ fr κ (fsS σ pre (.Psi ξ π (pred X)) n) →
      WNF (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsS σ pre (.Psi ξ π (pred X)) n) c →
      Lt c (fsS σ pre (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      Le (.Psi .zero κ (fsS σ pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)

/-- `SuccDeadRest6` から大きい目標の塔の列を除いたもの -/
def SuccDeadRest7 : Prop :=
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
    ¬ (∃ (κ ζπ γ : Tm) (m : Nat) (pre' rest : List Tm), FSeedCase π X ξ κ ζπ γ m pre' rest) →
    ¬ (∃ (κ ζπ γ σ : Tm) (pre' rest : List Tm), FSeedSCase π X ξ κ ζπ γ σ pre' rest) →
    LadL (info (.Psi .zero π X)).seq

theorem succDeadRest6_of (hF : FSeedFloorS) (h : SuccDeadRest7) : SuccDeadRest6 := by
  intro π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC
  by_cases hS : ∃ (κ ζπ γ σ : Tm) (pre' rest : List Tm), FSeedSCase π X ξ κ ζπ γ σ pre' rest
  · obtain ⟨κ, ζπ, γ, σ, pre', rest, hcase⟩ := hS
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_fseed_S ht hd' hs hval hξ hμπ hcase
      (hF π X ξ κ ζπ γ σ pre' rest ht hd' hs hval hξ hμπ hcase) n
  · exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC hS

theorem ladderLB_of_leaves77 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest7) (hFSF : FSeedFloor2) (hFSS : FSeedFloorS)
    (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) :
    LadderLB :=
  ladderLB_of_leaves76 hI hD hS hSA (succDeadRest6_of hFSS hSD) hFSF hSI hFS hFL hFM

end RTKA.Fund
