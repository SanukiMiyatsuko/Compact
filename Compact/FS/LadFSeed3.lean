import Compact.FS.LadFSeed2

/-! 別の目標の種つきの列の別の目標の崩壊：鎖の端 `T` の標準列の 0 番目か、`T` の底の列の 0 番目で抑える。 -/

namespace RTKA.Fund

open Tm W

/-- 鎖の端の標準列と底の列の 0 番目は、鎖の目標への崩壊の 0 番目以下 -/
theorem chain_floor_top {π A y τ c₀ : Tm} (h : MChain π A y τ c₀) :
    ∃ ζ, ζ ≠ .zero ∧ (WNF τ → WNF (.Psi ζ π c₀) ∧ Le τ (.Psi ζ π c₀)) ∧ ∀ a, WNF (.Psi .zero τ a) →
      WNF (.Psi ζ π c₀) ∧ WNF (mcanon (.Psi ζ π c₀) π c₀ ζ) ∧
        Le (mcanon (.Psi ζ π c₀) π c₀ ζ) (fund (.Psi .zero τ a) .zero) ∧
        Le (fund (base (.Psi ζ π c₀)) .zero) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | @top ζ c hζ hAc hfr =>
    exact ⟨ζ, hζ, fun hτ => ⟨hτ, Or.inl rfl⟩,
      fun a hw => ⟨hw.psi.piF, (mcanon_le_fund0 hw).1, (mcanon_le_fund0 hw).2, base0_le_fund0 hw⟩⟩
  | step hζ _ _ ih =>
    obtain ⟨ζ, hζ', itop, ih⟩ := ih
    refine ⟨ζ, hζ', fun hτ => ?_, fun a hw => ?_⟩
    · have hκF := hτ.psi.piF
      obtain ⟨htF, hle⟩ := itop hκF
      exact ⟨htF, le_transY hτ hκF htF (Or.inr (lt_psi_targetY hτ)) hle⟩
    · obtain ⟨h0, hle⟩ := fund0_ge_floor hw
      obtain ⟨hk, hcanF, hle', hb'⟩ := ih _ h0
      have hf0 := fund_wnf h0 WNF.zero
      have hf := fund_wnf hw WNF.zero
      have hbF := fund_wnf (wnf_base_psi hk hζ') WNF.zero
      have h0f : Le (fund (.Psi .zero _ _) .zero) (fund (.Psi .zero _ a) .zero) :=
        le_transY hf0 h0 hf (fund_zero_le h0) hle
      exact ⟨hk, hcanF, le_transY hcanF hf0 hf hle' h0f, le_transY hbF hf0 hf hb' h0f⟩

/-- `other_lb2_vis` の底版：端の節点 `T` では `y ≤ mcanon(T)` か `y ≤ base(T)[0]` -/
theorem other_lb_floor {π A ρ a X z : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi .zero π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi .zero π A) (.Psi .zero ρ a))
    (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π) (hwz : Le (.Psi .zero ρ a) z)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X))
    (hM : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Lt (.Psi .zero π A) (.Psi ζ π c) →
      Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ) ∨
        Le (.Psi .zero π A) (fund (base (.Psi ζ π c)) .zero)) :
    Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hρF := hw.psi.piF
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt hy hw hρπ h1 h2 hmin
  obtain ⟨c₀, hch⟩ := chain_of_min hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨hAc, hfr, -⟩ := chain_ineq hch
  obtain ⟨ζ, hζ, htopc, hcan⟩ := chain_floor_top hch
  obtain ⟨hk, hcanF, hle, hble⟩ := hcan a hw
  obtain ⟨hc0F, hc0a⟩ := chain_arg hch _ _ hw
  have hf := fund_wnf hw WNF.zero
  have hc0X : Lt c₀ X := by
    refine Classical.byContradiction fun hn => ?_
    have hXc : Le X c₀ := le_of_not_ltY hc0F hXF hn
    have hzρ := chain_push hy hXF hzF hzπ hz htop hch hρF hyρ hρπ' hXc
    have hXa : Lt X a := lt_of_le_of_ltY hXF hc0F hw.psi.aF hXc hc0a
    have hzw : Lt z (.Psi .zero ρ a) := coll_psiY hw z hzF (hz .zero ρ a hw hXa h1 h2) hzρ
    exact not_lt_of_leY hw hzF hwz hzw
  have hvis : Lt (.Psi .zero π A) (.Psi ζ π c₀) :=
    lt_of_lt_of_leY hy hρF hk hyρ (htopc hρF).2
  rcases hM ζ c₀ hk hζ hAc hc0X hfr hvis with h | h
  · exact le_transY hy hcanF hf h hle
  · exact le_transY hy (fund_wnf (wnf_base_psi hk hζ) WNF.zero) hf h hble


/-- 別の目標の種 `P` つきの区間 `(Ψ^0_κ(A), Ψ^0_κ(A')]`（`A`・`A'` の前線は `P` 以下、`P < Ψ^0_κ(A)`）の
    別の目標の極小な崩壊の下界：鎖の端 `T = Ψ^ζ_κ(c)` で `c` に `P` 以上の前線があれば `y ≤ Ψ^0_κ(c) ≤ mcanon`、
    なければ仮定 `hFL`（底の列の 0 番目） -/
theorem other_fseed {κ P A A' : Tm} (hy : WNF (.Psi .zero κ A)) (hy' : WNF (.Psi .zero κ A'))
    (hAA' : Lt A A') (hPF : WNF P) (hfrA : ∀ f, f ∈ fr κ A → Le f P) (hfrA' : ∀ f, f ∈ fr κ A' → Le f P)
    (hPy : Lt P (.Psi .zero κ A))
    (hFL : ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le A c → Lt c A' → (∀ f, f ∈ fr κ c → Lt f P) →
      Lt (.Psi .zero κ A) (.Psi ζ κ c) → Le (.Psi .zero κ A) (fund (base (.Psi ζ κ c)) .zero)) :
    ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ κ → Lt (.Psi .zero κ A) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) (.Psi .zero κ A') →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero κ A)) →
      Le (.Psi .zero κ A) (fund (.Psi .zero ρ a) .zero) := by
  intro ρ a hw hρκ h1 h2 hmin
  have hκF := hy.psi.piF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hy'κ : Lt (.Psi .zero κ A') κ := lt_psi_targetY hy'
  have hfr'y : ∀ f, f ∈ fr κ A' → Le f (.Psi .zero κ A) := fun f hf =>
    Or.inr (lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hPF hy (hfrA' f hf) hPy)
  have hz : ∀ s τ g, WNF (.Psi s τ g) → Lt A' g → Lt (.Psi .zero κ A) (.Psi s τ g) → Lt (.Psi s τ g) κ →
      inC (.Psi .zero κ A') g (.Psi s τ g) = true := by
    intro s τ g hdF hA'g hyd hdκ
    have hgF := hdF.psi.aF
    have hκC : inC κ g (.Psi s τ g) = true :=
      inC_of_fr_lt hκF hκF hdF hAF hgF hy.psi.Cpi (Or.inr hdκ) (Or.inr (lt_transY hAF hA'F hgF hAA' hA'g))
        fun f hf => lt_transY (hκF.of_mem_subs (fr_spec hf).1) hy hdF (FWOrder.k2t hy f hf) hyd
    have hA'C : inC A' g (.Psi s τ g) = true :=
      inC_of_fr_lt hA'F hκF hdF hA'F hgF hy'.psi.Ca (Or.inr hdκ) (Or.inr hA'g)
        fun f hf => lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hy hdF (hfr'y f hf) hyd
    exact inC_psi_iff.mpr (Or.inr ⟨hκC, inC_zero _ _, hA'C, hA'g⟩)
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ κ A') → Lt (.Psi .zero κ A') (.Psi ζ κ A') :=
    fun ζ hζ hζF => psi0_lt_idx hy' hζF hζ
  refine other_lb_floor hy hw hρκ h1 (lt_of_le_of_ltY hw hy' hκF h2 hy'κ) hmin hA'F hy' hy'κ h2 hz htop ?_
  intro ζ c hk hζ hAc hcA' hfrc hyk
  by_cases hex : ∃ f, f ∈ fr κ c ∧ Le P f
  · obtain ⟨f, hf, hPf⟩ := hex
    left
    have hcF := hk.psi.aF
    have hb := wnf_base_psi hk hζ
    obtain ⟨hcanF, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero κ c) := (mctx_chain (X := sc c) hb (.refl _)).hw0
    have hPq : Lt P (.Psi .zero κ c) :=
      lt_of_le_of_ltY hPF (hcF.of_mem_subs (fr_spec hf).1) hq hPf (FWOrder.k2 hq f hf)
    have hyq : Le (.Psi .zero κ A) (.Psi .zero κ c) :=
      le_psi_of_fr hy hq hAc fun g hg =>
        lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hg).1) hPF hq (hfrA g hg) hPq
    exact le_transY hy hq hcanF hyq h0le
  · right
    refine hFL ζ c hk hζ hAc hcA' (fun f hf => ?_) hyk
    have hfF := hk.psi.aF.of_mem_subs (fr_spec hf).1
    exact Classical.byContradiction fun hn => hex ⟨f, hf, le_of_not_ltY hfF hPF hn⟩

/-- K の正準な塔の元は `C(g, d)` に入る（`pre` が入り、`pre ⊕ K_m ≤ g`、`1 < g` なら） -/
theorem ktow_inCg {m : Nat} {pre : List Tm} {g d : Tm}
    (H : KCanon m (oadd (ofSummands pre) (.K m)) pre [] (.K m) (info (.K m)).seq .zero)
    (hg : WNF g) (hle : Le (oadd (ofSummands pre) (.K m)) g) (h1 : Lt .one g)
    (hpre : inC (ofSummands pre) g d = true) :
    ∀ n, inC ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) g d = true := by
  have hKF : WNF (.K m) := H.hKF
  have hm := H.hm
  have hN : NFL (pre ++ [.K m]) := H.hN
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hX'F : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hγF : ∀ k, WNF (kTow m pre (info (.K m)).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hxF : ∀ k, WNF ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) := H.x_F
  have hx0 : (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero 0) = base (.K m) := by
    show oadd (base (.K m)) .zero = base (.K m)
    exact oadd_zero _
  have hxs : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)) =
      kTow m pre (info (.K m)).seq .zero (k + 1) := by
    intro k
    obtain ⟨D, e, hy, -⟩ := H.form k
    show oadd (base (.K m)) (kTow m pre (info (.K m)).seq .zero (k + 1)) = _
    rw [e]
    exact oadd_base_xi hy
  intro n
  induction n with
  | zero =>
    rw [hx0]
    by_cases hm1 : m ≤ 1
    · have e : base (.K m) = .zero := by simp [base, hm1]
      rw [e]; exact inC_zero _ _
    · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
      rw [e]; exact inC_K _ _ _
  | succ n ih =>
    rw [hxs n]
    obtain ⟨D, eD, -, hDc⟩ := H.form n
    rw [eD]
    have hDg : Lt D g := by
      rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact h1
      · exact lt_of_lt_of_leY (wnf_oadd hpreF (hxF n)) hX'F hg
          (oadd_lt_oadd hpreF (hxF n) hKF (H.hxR (hγF n) (hγK n))) hle
    have hDC : inC D g d = true := by
      rcases hDc with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact inC_one _ _
      · exact inC_oadd hpreF (hxF n) hpre ih
    exact inC_xi_iff.mpr (Or.inr ⟨hDC, hDg⟩)

/-- 別の目標の種つきの K の塔の列の引数 -/
abbrev fsA (m : Nat) (pre : List Tm) (P : Tm) (n : Nat) : Tm :=
  oadd (ofSummands pre) (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) P)

/-- 後者の引数の種 `P = Ψ^ξ_π(X - 1)` で、`π = Ψ^ζ_κ(γ)`、`γ = pre ⊕ K_m ⊕ rest`（`pre` は全て `K_m`）の
    K の正準な塔（始点 0）を目標 `κ` で崩壊させる列 `Ψ^0_κ(pre ⊕ (x_n # P))` の区間の下界。
    別の目標の崩壊は、端の底の列の 0 番目の下界 `hFL` に帰着する。 -/
theorem lbi_fseed_K {π X ξ κ ζπ γ : Tm} {m : Nat} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hval : validR π (pred X) = true)
    (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π) (hπe : π = .Psi ζπ κ γ)
    (hsumγ : summands γ = pre ++ .K m :: rest) (hpreK : ∀ s, s ∈ pre → s = .K m)
    (hlt : ltB (.K m) π = false)
    (hcan : canonK (.K m) (.psi0 κ) pre (.K m) = true)
    (hk0 : kStart m (oadd (ofSummands pre) (.K m)) (.psi0 κ) .zero (.Psi ξ π (pred X)) = .zero)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 κ) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero)
    (hgtN : ∃ N, Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N)))
    (hκC : inC κ (pred X) (.Psi ξ π (pred X)) = true)
    (hFL : ∀ n, (∀ f, f ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) →
      (.Psi ξ π (pred X)) ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) →
      WNF (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsA m pre (.Psi ξ π (pred X)) n) c →
      Lt c (fsA m pre (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      Le (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨hmiξ, hξπ, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hPF := hP
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hκt := hπW.psi.tgt
  have hγF := hπW.psi.aF
  have hN0 : NFL (pre ++ .K m :: rest) := hsumγ ▸ nfl_summands hγF
  have hN : NFL (pre ++ [.K m]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [.K m]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K m ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K m) := hγF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF hPπ hπK
  -- `γ < X - 1`
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hX'F : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hX'le : Le (oadd (ofSummands pre) (.K m)) γ := top_le hγF hsumγ
  have hX'Y : Lt (oadd (ofSummands pre) (.K m)) (pred X) := lt_of_le_of_ltY hX'F hγF hYF hX'le hγY
  -- `κ` より下の基数は種以下
  have hKπ' : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) π := fun n hK h => by
    rw [hπe]; exact seed_hK hπW n hK h
  have hκK : Le κ (.K m) := le_of_not_ltY hKF hκF fun h => by
    rcases hKπ' m hKF h with e | h'
    · exact IsTgt.ne_K ht.psi.tgt m e.symm
    · exact Lt.asymmY hKF hπF h' hπK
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
  -- 塔
  have hdK : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hγC : inC γ γ (.K m) = true := inC_mono_d hκF hKF hκK hγF hπW.psi.Ca
  have hT : Lt (oadd (ofSummands pre) (.K m)) (succK m) := by
    have h1 : ¬ leB (succK m) (oadd (ofSummands pre) (.K m)) = true := by
      intro h
      have h2 : kOld m pre (.K m) = true := h
      have h3 : canonK (.K m) (.psi0 κ) pre (.K m) = !kOld m pre (.K m) := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK hm) hX'F ?_
    rw [leB_iff] at h1
    simpa using h1
  have hB : BigInv (.K m) (.K m) (info (.K m)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K m) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hsX : summands (oadd (ofSummands pre) (.K m)) = pre ++ [.K m] := by
    rw [summands_oadd_pre hpreN hKF (fun s h' r hs e => ?_), summands_principal rfl]
    rw [summands_principal rfl] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hXC' := inC_prefix_K hγF hsumγ hγC
  have H : KCanon m (oadd (ofSummands pre) (.K m)) pre [] (.K m) (info (.K m)).seq .zero :=
    ⟨hm, hX'F, hXC', hsX, hB, hT, WNF.zero, zero_lt (by intro e; cases e)⟩
  have hLx := ktow_lbi hX'F hsX hXC' hT
  have hxF : ∀ k, WNF ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero k)) := H.x_F
  have hγtF : ∀ k, WNF (kTow m pre (info (.K m)).seq .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow m pre (info (.K m)).seq .zero k) (.K m) := fun k => (H.tower k).2
  have hx0 : (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero 0) = base (.K m) := by
    show oadd (base (.K m)) .zero = base (.K m)
    exact oadd_zero _
  have hxs : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)) =
      kTow m pre (info (.K m)).seq .zero (k + 1) := by
    intro k
    obtain ⟨D, e, hy, -⟩ := H.form k
    show oadd (base (.K m)) (kTow m pre (info (.K m)).seq .zero (k + 1)) = _
    rw [e]
    exact oadd_base_xi hy
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n) := by
    intro n
    rw [he, app_nat_big hdK hlt _ (Or.inl (startCut_canon0 hcan hk0)), gam_canon hcan, argOf_canon hcan, hk0]
    show Tm.Psi .zero κ (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` は全て `K_m`
  have hpreC : ∀ g d, inC (ofSummands pre) g d = true := fun g d =>
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      rw [hpreK s hs']; exact inC_K _ _ _
  have hfrH : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    exfalso
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    rw [hpreK s hs'] at hfs
    simp [fr] at hfs
  have h1γ : Lt .one γ := lt_of_lt_of_leY WNF.one hKF hγF (lt_of_lev_lt' (by simp only [lev]; omega))
    (summand_le hγF hKm)
  have hCγ := ktow_inCg H hγF hX'le h1γ (hpreC _ _) (d := π)
  have hCY := ktow_inCg H hYF (Or.inr hX'Y) (lt_transY WNF.one hγF hYF h1γ hγY) (hpreC _ _)
    (d := .Psi ξ π (pred X))
  -- 塔の元の前線は種未満
  have hfrx : ∀ n f, f ∈ fr κ ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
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
  have hlow : ∀ V, WNF (.Psi .zero κ V) → Lt V (oadd (ofSummands pre) (.K m)) →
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
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
      Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) →
        Lt u (.Psi ξ π (pred X)) := by
    intro n
    cases n with
    | zero =>
      rw [hx0]
      by_cases hm1 : m ≤ 1
      · have e : base (.K m) = .zero := by simp [base, hm1]
        rw [e]
        exact Or.inl fun u hu => by simp [summands] at hu
      · have e : base (.K m) = .K (m - 1) := by simp [base, hm1]
        rw [e]
        exact split_single (WNF.K' (by omega)) hP (Or.inr rfl) (by intro e'; cases e')
    | succ n =>
      rw [hxs n]
      obtain ⟨D, eD, -, -⟩ := H.form n
      rw [eD]
      exact split_single (by rw [← eD]; exact hγtF _) hP (Or.inr rfl) (by intro e'; cases e')
  -- 降下列
  obtain ⟨N, hPN⟩ := hgtN
  have hxp : ∀ k, isPrincipal ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1))) = true := by
    intro k
    rw [hxs k]
    obtain ⟨D, eD, -, -⟩ := H.form k
    rw [eD]; rfl
  have hx0' : ∀ k, (info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (k + 1)) ≠ .zero := by
    intro k
    rw [hxs k]
    obtain ⟨D, eD, -, -⟩ := H.form k
    rw [eD]
    intro e
    cases e
  have hPx : ∀ j, N ≤ j → Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero j)) :=
    fun j hj => lt_of_lt_of_leY hP (hxF N) (hxF j) hPN (mono_le_seq hxF H.x_mono hj)
  have hD : ∀ n W₁, WNF W₁ → Lt ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ →
      Le W₁ (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi ξ π (pred X))) →
      DescT ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hL := lbi_chain_seq hxF H.x_mono hLx (N + 1) n
    have hlt : Lt (nsum ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1))) (.Psi ξ π (pred X)))
        ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + (N + 1) + 1))) :=
      nsum_lt_prin (hxF _) hP (hxp _) (H.x_lt (by omega)) (hPx _ (by omega))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1)
      (LBI.mono hW₁F (hxF _) hL (Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF _) hP) (hxF _) h2 hlt)))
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
      Lt u (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) → Lt (.Psi ξ π (pred X)) (fund u .zero) := by
    intro u hu hup h1 h2
    have h2' := lt_transY hu hyF ht h2 hyt
    rcases hξ with ⟨hmi, hξ0⟩ | ⟨hmi, -, -⟩
    · subst hξ0
      exact seed_return_mi1 ht hs hP hmi u hu hup h1 h2'
    · have hξ0 : ξ ≠ .zero := fun e => hmi (by rw [hmiξ, e]; rfl)
      exact seed_return_M ht hs hP hξ0 hmiξ (fun c e => by rw [hπe] at e; cases e)
        (idxC4_of_lt hP hξπ) u hu hup h1 h2'
  have hxP := fun k => wnf_nsum (hxF k) hP
  have hfrA : ∀ k f, f ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) k) → Le f (.Psi ξ π (pred X)) := by
    intro k f hf
    rcases mem_fr_oadd hpreF (hxP k) hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF k) hP hf with hf | hf
      · exact Or.inr (hfrx k f hf)
      · rw [hfrP0, List.mem_singleton] at hf
        exact Or.inl hf
  have hPm : (.Psi ξ π (pred X)) ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) :=
    fr_oadd_of_right hpreF (hxP n) (fr_nsum_of_right (hxF n) hP (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPκ))
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) := FWOrder.k2 hyF _ hPm
  have hAA' : Lt (fsA m pre (.Psi ξ π (pred X)) n) (fsA m pre (.Psi ξ π (pred X)) (n + 1)) :=
    oadd_lt_oadd hpreF (hxP n) (hxP (n + 1)) (nsum_lt_left (hxF n) (hxF (n + 1)) hP (H.x_mono n))
  have hO := other_fseed hyF hy'F hAA' hPF (hfrA n) (hfrA (n + 1)) hPy (hFL n (hfrA n) hPm hyF)
  rw [hy, hy']
  exact lbi_fseed_gen hP hκF hκt rfl (Or.inr ⟨_, _, _, rfl⟩) hPκ (by intro e; cases e) hΩ hK hfrP0 hN
    (hxF n) (hxF (n + 1)) (hx0' n) (H.hxR (hγtF n) (hγK n)) (H.hxR (hγtF (n + 1)) (hγK (n + 1))) hPK hκK
    hlow hPne hfrH (hfrx n) (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F hret hR hO

end RTKA.Fund
