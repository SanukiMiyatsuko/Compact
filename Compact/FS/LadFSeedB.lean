import Compact.FS.LadFSeedS

/-! 別の目標 `κ` への ψ0 の、目標そのもの（`σ = κ`）への塔の列（種を内側に入れる型）。

`π = Ψ^ζ_κ(γ)`、`γ = pre ⊕ κ ⊕ rest`（`pre` は全て `K`）、種 `P = Ψ^ξ_π(X - 1)`、`b = base κ < P`。
列は `t[0] = Ψ^0_κ(pre ⊕ (P + b))`、`t[n+1] = Ψ^0_κ(pre ⊕ t[n])`（`app_nat_in`、仮想的な `Ψ^0_κ(γ)` の塔）。
`n = 0` は `lbi_seed_head`（種の厳密な戻り）、`n ≥ 1` は崩壊の写しの帰納法（`lbi_diag_seed_in` と同じ道筋）。 -/

namespace RTKA.Fund

open Tm W

/-- 種 `P = Ψ^ξ_π(X - 1)`、`π = Ψ^ζ_κ(γ)`、`γ = pre ⊕ κ ⊕ rest` で、列が目標 `κ` そのものの塔に種を入れる型 -/
def FSeedBCase (π X ξ κ ζπ γ : Tm) (pre rest : List Tm) : Prop :=
  π = .Psi ζπ κ γ ∧ summands γ = pre ++ κ :: rest ∧ (∀ s, s ∈ pre → ∃ k, s = .K k) ∧
    (info (.Psi .zero π X)).seq = .app π (.psi0 κ) pre κ (info κ).seq (.Psi ξ π (pred X)) .zero ∧
    Lt (base κ) (.Psi ξ π (pred X))

theorem lbi_fseed_B {π X ξ κ ζπ γ : Tm} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hval : validR π (pred X) = true)
    (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π) (hC : FSeedBCase π X ξ κ ζπ γ pre rest) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨hπe, hsumγ, hpreK, he, hbP⟩ := hC
  obtain ⟨hmiξ, hξπ, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hκt := hπW.psi.tgt
  have hγF := hπW.psi.aF
  have hκp : isPrincipal κ = true := hκt.principal
  have hN : NFL (pre ++ κ :: rest) := hsumγ ▸ nfl_summands hγF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hlt : ltB κ π = false := by
    cases e : ltB κ π with
    | false => rfl
    | true => exact absurd (ltB_iff.mp e) (Lt.asymmY hπF hκF hπκ)
  have hr := info_tgt_reg hκt
  have hdκ : (info κ).seq.dom = .big κ := by rw [hr]; rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hκF hdκ
  have hRG : BigGap κ κ (info κ).seq := by
    have h := seqI_all κ hκF
    unfold SeqI at h
    rw [hdκ] at h
    exact h.2.1 hκp
  have hκ0 : Lt .zero κ := zero_lt hκt.ne_zero
  have htκ : WNF (.Psi .zero κ γ) :=
    wnf_psi0 hκF hκt hγF hπW.psi.Ca (fun q hq => (arg_of_inC hq hπW.psi.Cpi (Lt.irrefl _)).2)
  have H : DiagHyp .zero κ γ .zero (.Psi ξ π (pred X)) pre rest κ (info κ).seq :=
    { ht := htκ, hsum := hsumγ, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hκ0,
      hGs := by simp [isSucc, summands], hQF := hP, hQR := hPκ, hQσ := hPκ,
      hI := IdxHyp.zero htκ, hξ := zero_le _ }
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      gamT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) (n + 1) := by
    intro n
    rw [he]
    exact app_nat_in (genPsi0 κ) H hdκ hlt n
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hxF : ∀ n, WNF (xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) n) :=
    fun n => (H.tower n).2.2.hx
  have hT : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero κ (oadd (ofSummands pre) (xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) n)) := by
    intro n
    rw [hnat, gamT_succ]
    show Tm.Psi .zero κ (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF n)]
  have htF : ∀ n, WNF ((info (.Psi .zero π X)).seq.nat n) := fun n => (hG n).1
  have htκ' : ∀ n, Lt ((info (.Psi .zero π X)).seq.nat n) κ := fun n => by
    have h := htF n
    rw [hT n] at h ⊢
    exact lt_psi_targetY h
  have htp : ∀ n, isPrincipal ((info (.Psi .zero π X)).seq.nat n) = true := fun n => by rw [hT n]; rfl
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hκF hκt
  have hbp : isPrincipal (base κ) = true := by rw [hbe]; rfl
  have hbF' : WNF (base κ) := by rw [hbe]; exact hbF
  have hpreκ : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u κ → Le u s := fun s hs' u huF hu => by
    have hsF := (hpreN.1 s hs').1
    have h1 : Le κ s := le_of_ne_gtY hκF hsF (le_of_nfl_append hN s hs')
    exact Or.inr (lt_of_lt_of_leY huF hκF hsF hu h1)
  have hns : nsum (base κ) (.Psi ξ π (pred X)) = oadd (.Psi ξ π (pred X)) (base κ) :=
    nsum_eq_oadd_of_lt hbF' hP rfl fun u hu => by
      rw [summands_principal hbp, List.mem_singleton] at hu
      rw [hu]
      exact hbP
  have hbig : ∀ ξ, (info κ).seq.big ξ = oadd (base κ) ξ := fun ξ => by rw [hr]; rfl
  have hx0 : xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) 0 =
      oadd (.Psi ξ π (pred X)) (base κ) := by
    show nsum ((info κ).seq.big .zero) (.Psi ξ π (pred X)) = _
    rw [hbig, oadd_zero, hns]
  have hPbF := wnf_oadd hP hbF'
  -- `P < t[0]`
  have hPt0 : Lt (.Psi ξ π (pred X)) ((info (.Psi .zero π X)).seq.nat 0) := by
    have hy := htF 0
    rw [hT 0, hx0] at hy ⊢
    refine FWOrder.k2 hy _ (fr_oadd_of_right hpreF hPbF ?_)
    refine (mem_fr_iff hPbF).mpr ⟨_, ?_, mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPκ⟩
    rw [show oadd (Tm.Psi ξ π (pred X)) (base κ) = oadd (ofSummands [.Psi ξ π (pred X)]) (base κ) from rfl,
      summands_oadd_le (nfl_of_wnf_principal hP rfl) hbF' fun s hs' u hu => by
        rw [List.mem_singleton] at hs'
        rw [summands_principal hbp, List.mem_singleton] at hu
        rw [hs', hu]
        exact Or.inr hbP]
    simp
  have hPt : ∀ k, Lt (.Psi ξ π (pred X)) ((info (.Psi .zero π X)).seq.nat k) := by
    intro k
    induction k with
    | zero => exact hPt0
    | succ k ih => exact lt_transY hP (htF k) (htF (k + 1)) ih (hG k).2.2
  have hxs : ∀ k, xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) (k + 1) =
      (info (.Psi .zero π X)).seq.nat k := by
    intro k
    show (info κ).seq.big (gamT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) (k + 1)) = _
    rw [← hnat k, hbig]
    exact oadd_absorb hbp hbF' (htF k) (htp k) (lt_transY hbF' hP (htF k) hbP (hPt k))
  -- 一段
  have step : ∀ k, LBI (xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) k)
      (xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) (k + 1)) →
      Lt (xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) k)
        (xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) (k + 1)) →
      LBI ((info (.Psi .zero π X)).seq.nat k) ((info (.Psi .zero π X)).seq.nat (k + 1)) := by
    intro k hL hxlt
    have hge : ∀ s, s ∈ pre → ∀ u,
        u ∈ summands (xT .zero κ pre (info κ).seq .zero (.Psi ξ π (pred X)) (k + 1)) → Le u s := by
      intro s hs' u hu
      rw [hxs k, summands_principal (htp k), List.mem_singleton] at hu
      rw [hu]
      exact hpreκ s hs' _ (htF k) (htκ' k)
    refine lbi_seq_coll ht hd k (hT k) (hT (k + 1))
      (oadd_lt_oadd hpreF (hxF k) (hxF (k + 1)) hxlt) ?_
      (lbi_oadd_pre hpreN (hxF k) (hxF (k + 1)) (Or.inr hxlt) hge hL)
    intro f hf
    rw [← hT k]
    rcases mem_fr_oadd hpreF (hxF (k + 1)) hf with h | h
    · exfalso
      obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      obtain ⟨j, hj⟩ := hpreK s hs'
      rw [hj] at hfs
      simp [fr] at hfs
    · rw [hxs k] at h
      have hn : (∃ m a, (info (.Psi .zero π X)).seq.nat k = .Xi m a) ∨
          ∃ s q a, (info (.Psi .zero π X)).seq.nat k = .Psi s q a := by
        rw [hT k]
        exact Or.inr ⟨_, _, _, rfl⟩
      rw [eq_of_mem_fr_node hn (htκ' k) h]
      exact Or.inl rfl
  intro n
  induction n with
  | zero =>
    refine step 0 ?_ ?_
    · rw [hx0, hxs 0]
      refine lbi_seed_head hκF hκt hP rfl rfl hbP (htF 0) (htκ' 0) fun u hu hup h1 h2 => ?_
      have h2' : Lt u (.Psi .zero π X) := lt_of_le_of_ltY hu (htF 0) ht h2 (hG 0).2.1
      rcases hξ with ⟨hmi, hξ0⟩ | ⟨hmi, -, -⟩
      · subst hξ0
        exact seed_return_mi1 ht hs hP hmi u hu hup h1 h2'
      · have hξ0 : ξ ≠ .zero := fun e => hmi (by rw [hmiξ, e]; rfl)
        exact seed_return_M ht hs hP hξ0 hmiξ (fun c e => by rw [hπe] at e; cases e)
          (idxC4_of_lt hP hξπ) u hu hup h1 h2'
    · rw [hx0, hxs 0]
      exact oadd_lt_prin hP hbF' (htp 0) hPt0 (lt_transY hbF' hP (htF 0) hbP hPt0)
  | succ n ih =>
    refine step (n + 1) ?_ ?_
    · rw [hxs n, hxs (n + 1)]
      exact ih
    · rw [hxs n, hxs (n + 1)]
      exact (hG n).2.2

/-- `SuccDeadRest7` から目標そのものへの塔の列を除いたもの -/
def SuccDeadRest8 : Prop :=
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
    ¬ (∃ (κ ζπ γ : Tm) (pre' rest : List Tm), FSeedBCase π X ξ κ ζπ γ pre' rest) →
    LadL (info (.Psi .zero π X)).seq

theorem succDeadRest7_of (h : SuccDeadRest8) : SuccDeadRest7 := by
  intro π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC hS
  by_cases hB : ∃ (κ ζπ γ : Tm) (pre' rest : List Tm), FSeedBCase π X ξ κ ζπ γ pre' rest
  · obtain ⟨κ, ζπ, γ, pre', rest, hcase⟩ := hB
    refine ladL_of_nat fun hd n => ?_
    exact lbi_fseed_B ht hd hs hval hξ hμπ hcase n
  · exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC hS hB

theorem ladderLB_of_leaves78 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest8) (hFSF : FSeedFloor2) (hFSS : FSeedFloorS)
    (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) :
    LadderLB :=
  ladderLB_of_leaves77 hI hD hS hSA (succDeadRest7_of hSD) hFSF hFSS hSI hFS hFL hFM

end RTKA.Fund
