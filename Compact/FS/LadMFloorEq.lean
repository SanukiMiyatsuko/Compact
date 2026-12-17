import Compact.FS.LadMFloor

/-! `FMFloorEq`（`FMDeadFloor` の `ζ = P` の場合）。

`DeadFloor` の `ζ = P` の証明（`deadFloor_eqL`・`deadFloor_eqS`）を、種 `P = Ψ^ξ_π(Y)` の目標 `π` が鎖の端の目標
`κ` と異なる場合に一般化する。 -/

namespace RTKA.Fund

open Tm W

/-- `T = Ψ^ζ_κ(c)`（`ζ` は極限）の底の添字の塔の 0 番目は `Ψ^z_κ(c)`（`z < ζ`）で `T` 未満 -/
theorem s0_first_form {ζ κ c : Tm} (hk : WNF (.Psi ζ κ c)) (hζ0 : ζ ≠ .zero) (hs : ¬ isSucc ζ = true) :
    ∃ z, (s0Of (.Psi ζ κ c) κ c ζ).first = .Psi z κ c ∧ WNF (.Psi z κ c) ∧ Lt z ζ ∧
      Lt (.Psi z κ c) (.Psi ζ κ c) := by
  have ht := wnf_base_psi hk hζ0
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ c) (sc c)) → u ≠ .Psi .zero (.Psi ζ κ c) (sc c) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hc : Chain (.Psi ζ κ c) (.Psi ζ κ c) := .refl _
  have C := mctx_chain (X := sc c) ht hc
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, -, -, -, -, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, -, hz₀, hfF, -, -, hz₀μ, -⟩ := o0.form _ o0.mem
  refine ⟨_, hz₀, ?_, hz₀μ, ?_⟩
  · rw [← hz₀]; exact hfF
  · rw [← hz₀]; exact o0.ltπ

/-- 鎖の端 `T = Ψ^P_κ(c)`（`P = Ψ^ξ_π(Y)`、`κ` と `c` の前線は `P` 未満）の前線の最大は `P` -/
theorem fm_frmax {ξ π Y κ c : Tm} (hP : WNF (.Psi ξ π Y)) (hk : WNF (.Psi (.Psi ξ π Y) κ c))
    (hPκ : Lt (.Psi ξ π Y) κ) (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y))
    (hfrc : ∀ f, f ∈ fr κ c → Lt f (.Psi ξ π Y)) :
    maxL (frB (.Psi (.Psi ξ π Y) κ c) (.Psi (.Psi ξ π Y) κ c)) = some (.Psi ξ π Y) := by
  have hκF := hk.psi.piF
  have hcF := hk.psi.aF
  have hPT : Lt (.Psi ξ π Y) (.Psi (.Psi ξ π Y) κ c) := idx_lt_psi hk hPκ
  have hTκ : Lt (.Psi (.Psi ξ π Y) κ c) κ := lt_psi_targetY hk
  have e1 : frB (.Psi (.Psi ξ π Y) κ c) (.Psi (.Psi ξ π Y) κ c) =
      frB (.Psi (.Psi ξ π Y) κ c) (.Psi ξ π Y) ++ frB (.Psi (.Psi ξ π Y) κ c) κ ++
        frB (.Psi (.Psi ξ π Y) κ c) c := by
    show (if ltB (.Psi (.Psi ξ π Y) κ c) (.Psi (.Psi ξ π Y) κ c) then _ else _) = _
    rw [ltB_self]
    rfl
  have e2 : frB (.Psi (.Psi ξ π Y) κ c) (.Psi ξ π Y) = [.Psi ξ π Y] := by
    show (if ltB (.Psi ξ π Y) (.Psi (.Psi ξ π Y) κ c) then _ else _) = _
    rw [ltB_iff.mpr hPT]
    rfl
  have e3 := frB_lower hk hκF hTκ κ hκF fun f hf =>
    lt_transY ((hκF.of_mem_subs (fr_spec (by rw [frB_eq_fr] at hf; exact hf)).1)) hP hk
      (hfrκ f (by rw [frB_eq_fr] at hf; exact hf)) hPT
  have e4 := frB_lower hk hκF hTκ c hcF fun f hf =>
    lt_transY ((hcF.of_mem_subs (fr_spec (by rw [frB_eq_fr] at hf; exact hf)).1)) hP hk
      (hfrc f (by rw [frB_eq_fr] at hf; exact hf)) hPT
  rw [e1, e2, e3, e4, List.singleton_append, List.cons_append]
  refine maxL_head hP fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · rw [frB_eq_fr] at hx
    exact ⟨hκF.of_mem_subs (fr_spec hx).1, hfrκ x hx⟩
  · rw [frB_eq_fr] at hx
    exact ⟨hcF.of_mem_subs (fr_spec hx).1, hfrc x hx⟩

/-- 鎖の端 `T = Ψ^P_κ(c)`（`T < π`、`c < Y`、`c, κ ∈ C(Y, P)`）の底の列は `insertAtM` -/
theorem fm_base_ins {ξ π Y κ c : Tm} (hP : WNF (.Psi ξ π Y)) (hk : WNF (.Psi (.Psi ξ π Y) κ c))
    (hl : lev π = lev κ) (hPκ : Lt (.Psi ξ π Y) κ) (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y))
    (hfrc : ∀ f, f ∈ fr κ c → Lt f (.Psi ξ π Y)) (hTπ : Lt (.Psi (.Psi ξ π Y) κ c) π)
    (hcY : Lt c Y) (hcC : inC c Y (.Psi ξ π Y) = true) (hκC : inC κ Y (.Psi ξ π Y) = true) :
    (info (.Psi .zero (.Psi (.Psi ξ π Y) κ c) (sc c))).seq =
      insertAtM κ (info κ).fam (.Psi (.Psi ξ π Y) κ c) (.Psi ξ π Y) c (info c).sums := by
  obtain ⟨z, hfe, hzF, hzP, hzT⟩ := s0_first_form hk (by intro e; cases e) (by simp [isSucc, summands])
  have hne : Tm.Psi z κ c ≠ .Psi ξ π Y := fun e => by
    have e3 := (Tm.Psi.inj e).2.2
    rw [e3] at hcY
    exact Lt.irrefl _ hcY
  have hMP : Lt (.Psi z κ c) (.Psi ξ π Y) := by
    rw [lt_psi_psiY hl.symm hne]
    exact Or.inr ⟨hPκ, lt_transY hzF hk hP.psi.piF hzT hTπ,
      Or.inl ⟨hcY, hcC, WFY.inC_of_ltY _ hzF.psi.xiF hP hzP, hκC⟩⟩
  rw [info_base_psiM hk (by intro e; cases e), fm_frmax hP hk hPκ hfrκ hfrc]
  refine mahloSeq_ins (by intro e; cases e) (by simp [isSucc, summands]) ?_ ?_ ?_
  · rw [hfe]
    exact fun h => Lt.asymmY hzF hP hMP (ltB_iff.mp h)
  · rw [hfe]
    exact fun e => by
      rw [e] at hMP
      exact Lt.irrefl _ hMP
  · show (match (List.takeWhile (fun s => ltB (Tm.Psi ξ π Y) s.1)
      [(Tm.Psi ξ π Y, (info (.Psi ξ π Y)).seq)]).getLast? with
      | none => none
      | some (R, r) => some ((List.takeWhile (fun s => ltB (Tm.Psi ξ π Y) s.1)
          [(Tm.Psi ξ π Y, (info (.Psi ξ π Y)).seq)]).dropLast.map Prod.fst, R, r)) = none
    simp [ltB_self]

/-- `FMFloorEq` の `c` が極限の場合：底の列は `insertAtM` → `deadSeqM` → Mahlo 型の近似で、
    0 番目は `Ψ^P_κ(c' ⊕ (k ⊕ l[0]))`（`c = c' ⊕ l`）、`A ≤ c[0]` から `y` 以上 -/
theorem fm_floor_eqL {ξ π Y κ a a' c R : Tm} {pre : List Tm}
    (hP : WNF (.Psi ξ π Y)) (hl : lev π = lev κ) (hPκ : Lt (.Psi ξ π Y) κ)
    (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y)) (hκC : inC κ Y (.Psi ξ π Y) = true)
    (hNR : NFL (pre ++ [R])) (hRP : Lt R (.Psi ξ π Y))
    (hhead : ∃ s₀ tl, pre = s₀ :: tl ∧ Le κ s₀)
    (hidx : idxOK κ (.Psi ξ π Y) = true)
    (haF : WNF a) (ha'F : WNF a') (haR : Lt a R) (ha'R : Lt a' R) (hL : LBI a a')
    (hfrH : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π Y))
    (hy : WNF (.Psi (.Psi ξ π Y) κ (oadd (ofSummands pre) a)))
    (hA'Y : Lt (oadd (ofSummands pre) a') Y)
    (hk : WNF (.Psi (.Psi ξ π Y) κ c)) (hAc : Lt (oadd (ofSummands pre) a) c)
    (hcA' : Le c (oadd (ofSummands pre) a')) (hcs : ¬ isSucc c = true)
    (hTπ : Lt (.Psi (.Psi ξ π Y) κ c) π) :
    Le (.Psi (.Psi ξ π Y) κ (oadd (ofSummands pre) a)) (fund (base (.Psi (.Psi ξ π Y) κ c)) .zero) := by
  have hκF := hk.psi.piF
  have hYF := hP.psi.aF
  have hcF := hk.psi.aF
  have hAF := hy.psi.aF
  have hRF : WNF R := (hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hPT : Lt (.Psi ξ π Y) (.Psi (.Psi ξ π Y) κ c) := idx_lt_psi hk hPκ
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hPRF := wnf_oadd hHF hRF
  have hA'F : WNF (oadd (ofSummands pre) a') := wnf_oadd hHF ha'F
  have haP : Lt a (.Psi ξ π Y) := lt_transY haF hRF hP haR hRP
  -- `pre ⊕ x`（`x < P`）の前線は `P` 未満
  have hfrS : ∀ x, WNF x → Lt x (.Psi ξ π Y) → ∀ f, f ∈ fr κ (oadd (ofSummands pre) x) →
      Lt f (.Psi ξ π Y) := by
    intro x hxF hxP f hf
    rcases mem_fr_oadd hHF hxF hf with h | h
    · exact hfrH f h
    · exact lt_of_le_of_ltY (hxF.of_mem_subs (fr_spec h).1) hxF hP (fr_leY hκF hxF h) hxP
  -- `c = pre ⊕ c₁`
  have hA'HR : Lt (oadd (ofSummands pre) a') (oadd (ofSummands pre) R) :=
    oadd_lt_oadd hHF ha'F hRF ha'R
  obtain ⟨c₁, hc₁F, hac₁, hc₁R, hce, hge⟩ :=
    between_pre hNR haF haR hcF (Or.inr hAc) (lt_of_le_of_ltY hcF hA'F hPRF hcA' hA'HR)
  have hc₁P : Lt c₁ (.Psi ξ π Y) := lt_transY hc₁F hRF hP hc₁R hRP
  have hc₁0 : c₁ ≠ .zero := by
    rintro rfl
    rw [hce, oadd_zero] at hAc
    exact not_lt_of_leY hHF hAF (le_oadd_left hHF haF) hAc
  have hfrc : ∀ f, f ∈ fr κ c → Lt f (.Psi ξ π Y) := by
    rw [hce]
    exact hfrS c₁ hc₁F hc₁P
  have hcY : Lt c Y := lt_of_le_of_ltY hcF hA'F hYF hcA' hA'Y
  have hcC : inC c Y (.Psi ξ π Y) = true :=
    inC_of_fr_lt hcF hκF hP hcF hYF hk.psi.Ca (Or.inr hPκ) (Or.inr hcY) hfrc
  -- 底の列
  have hbase := fm_base_ins hP hk hl hPκ hfrκ hfrc hTπ hcY hcC hκC
  -- `c` の加数の分け方
  have hc0 : c ≠ .zero := fun e => by
    rw [e] at hAc
    exact not_lt_zero _ hAc
  have hsumc := summands_pre_last hc0
  have hlast : lastS (info c).sums = (info (lastT (info c).sums)).seq := lastS_coh (coh_sums c)
  have hlm : lastT (info c).sums ∈ summands c := by
    rw [hsumc]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hlN := (nfl_summands hcF).1 _ hlm
  have hl0 : lastT (info c).sums ≠ .zero := fun e => by
    have h2 := hlN.2
    rw [e] at h2
    cases h2
  have hl1 : lastT (info c).sums ≠ .one := by
    intro e
    apply hcs
    show (summands c).getLast? == some Tm.one
    rw [hsumc, e]
    simp
  -- 最後の加数は `P` 未満（`c₁` の加数 `u` 以下）
  have hsc : summands c = pre ++ summands c₁ := by
    rw [hce]
    exact summands_oadd_pre hHN hc₁F fun s h r hs e => leB_iff.mpr (ne_gt_of_le (hge s hs h (by
      rw [e]; exact List.mem_cons_self)))
  have hlP : Lt (lastT (info c).sums) (.Psi ξ π Y) := by
    obtain ⟨u, hu⟩ : ∃ u, u ∈ summands c₁ := by
      cases e : summands c₁ with
      | nil => exact absurd (by rw [← ofSummands_summands c₁ hc₁F, e]; rfl) hc₁0
      | cons u _ => exact ⟨u, List.mem_cons_self⟩
    have huF := ((nfl_summands hc₁F).1 u hu).1
    have huc : u ∈ summands c := by rw [hsc]; exact List.mem_append_right _ hu
    have hlu : Le (lastT (info c).sums) u := by
      rw [hsumc] at huc
      rcases List.mem_append.mp huc with h | h
      · exact le_of_ne_gtY hlN.1 huF (le_of_nfl_append (rest := []) (by rw [← hsumc]; exact nfl_summands hcF) u h)
      · rw [List.mem_singleton.mp h]
        exact Or.inl rfl
    exact lt_of_le_of_ltY hlN.1 huF hP hlu (lt_of_le_of_ltY huF hc₁F hP (summand_le hc₁F hu) hc₁P)
  -- `insertAtM` は `deadSeqM`
  obtain ⟨s₀, tl, hpe, hκs₀⟩ := hhead
  have hs₀F : WNF s₀ := (hHN.1 s₀ (by rw [hpe]; exact List.mem_cons_self)).1
  have hPs₀ : Lt (.Psi ξ π Y) s₀ := lt_of_lt_of_leY hP hκF hs₀F hPκ hκs₀
  have hsp : splitGtD (.Psi ξ π Y) (info c).sums ≠ none := by
    intro h
    obtain ⟨q, tl', hq⟩ : ∃ q tl', (info c).sums = q :: tl' := by
      cases e : (info c).sums with
      | nil =>
        have := info_sums_fst c
        rw [e, hsc, hpe] at this
        simp at this
      | cons q tl' => exact ⟨q, tl', rfl⟩
    rw [hq] at h
    have h1 := splitGtD_none_head h
    have hq1 : q.1 = s₀ := by
      have := info_sums_fst c
      rw [hq, hsc, hpe] at this
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at this
      exact this.1
    rw [hq1, ltB_iff.mpr hPs₀] at h1
    cases h1
  have hlB : ltB (.Psi ξ π Y) (lastT (info c).sums) = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hlN.1 hP hlP (ltB_iff.mp h)
  rw [insertAtM_dead hsp hlB hidx] at hbase
  -- 最後の加数の列は 1 でない
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hlN.1 hlN.2 hl1
  have hd1' : (lastS (info c).sums).dom ≠ .one := by rw [hlast]; exact hd1
  -- `mkApp` は `none` でない
  have hc0F : WNF (.Psi .zero κ c) := WNF.mk_psi {
    tgt := hk.psi.tgt, xiF := WNF.zero, piF := hκF, aF := hcF, le := ne_gt_of_le (zero_le c),
    Ca := hk.psi.Ca, Cxi := inC_zero _ _, Cpi := hk.psi.Cpi,
    mlt := zero_lt (fun e => by
      have := hk.psi.mlt
      rw [e] at this
      exact not_lt_zero _ this),
    mC := inC_zero _ _ }
  have hlT : Lt (lastT (info c).sums) (.Psi (.Psi ξ π Y) κ c) := lt_transY hlN.1 hP hk hlP hPT
  cases hm : mkApp (.Psi (.Psi ξ π Y) κ c) (.mahlo (.Psi ξ π Y) κ) (preT (info c).sums)
      (lastT (info c).sums) (lastS (info c).sums) .zero .zero with
  | none =>
    exfalso
    have h := (mkApp_none (rest := []) rfl hc0F hsumc (zero_lt hl0) hm).2
    exact h rfl
  | some s =>
    rw [deadSeqM_lim hidx hd1' hm] at hbase
    rw [hlast] at hm
    obtain ⟨k, hfirst, hkF, hkl⟩ := app_first_mahloD hc0F hsumc hl1 hlT hk hm
    -- `fund (base T) 0 = s.first`
    have hbF : WNF (base (.Psi (.Psi ξ π Y) κ c)) := wnf_base_psi hk (by intro e; cases e)
    have hb1 : base (.Psi (.Psi ξ π Y) κ c) ≠ .one := by intro e; cases e
    obtain ⟨hbd0, hbd1⟩ := dom_ne_of_principal hbF rfl hb1
    have hfe : fund (base (.Psi (.Psi ξ π Y) κ c)) .zero = s.first := by
      rw [fund_zero_first hbd0 hbd1]
      show (info (.Psi .zero (.Psi (.Psi ξ π Y) κ c) (sc c))).seq.first = _
      rw [hbase]
    rw [hfe, hfirst]
    -- `A ≤ c[0] ≤ pre' ⊕ (k ⊕ l[0])`
    have hpreTN : NFL (preT (info c).sums) := by
      have h := nfl_summands hcF
      rw [hsumc] at h
      exact nfl_append_left h
    have hpreTF := wnf_ofSummands hpreTN
    have hl0F := fund_wnf hlN.1 WNF.zero
    have hBF := wnf_oadd hpreTF (wnf_oadd hkF hl0F)
    have hc0e : fund c .zero = oadd (ofSummands (preT (info c).sums)) (fund (lastT (info c).sums) .zero) := by
      have hcE : c = oadd (ofSummands (preT (info c).sums)) (lastT (info c).sums) := eq_oadd_of_summands hcF hsumc
      conv => lhs; rw [hcE]
      refine fund_oadd_pre hpreTN hlN.1 hl0 fun s hs u hu => ?_
      rw [summands_principal hlN.2, List.mem_singleton] at hu
      rw [hu]
      exact le_of_ne_gtY hlN.1 (hpreTN.1 s hs).1 (le_of_nfl_append (rest := []) (by rw [← hsumc]; exact nfl_summands hcF) s hs)
    have hc₁0e : fund c .zero = oadd (ofSummands pre) (fund c₁ .zero) := by
      rw [hce]
      exact fund_oadd_pre hHN hc₁F hc₁0 hge
    have hac₁' : Lt a c₁ := by
      rcases hac₁ with e | h
      · exfalso
        rw [hce, ← e] at hAc
        exact Lt.irrefl _ hAc
      · exact h
    have hc₁a' : Le c₁ a' := by
      rw [hce] at hcA'
      exact le_of_oadd_le hHF hc₁F ha'F hcA'
    have hD : DescT a c₁ := descT_of_LBI ⟨c₁, hc₁F⟩ (Or.inr hac₁') (LBI.mono hc₁F ha'F hL hc₁a')
    have ha0 : Le a (fund c₁ .zero) := DescT.le haF (fund_wnf hc₁F WNF.zero) (hD.of_ne fun e => by
      rw [e] at hac₁'; exact Lt.irrefl _ hac₁')
    have hAc0 : Le (oadd (ofSummands pre) a) (fund c .zero) := by
      rw [hc₁0e]
      exact oadd_le_oadd hHF haF (fund_wnf hc₁F WNF.zero) ha0
    have hc0B : Le (fund c .zero) (oadd (ofSummands (preT (info c).sums)) (oadd k (fund (lastT (info c).sums) .zero))) := by
      rw [hc0e]
      exact oadd_le_oadd hpreTF hl0F (wnf_oadd hkF hl0F) (le_oadd_right hkF hl0F)
    have hAB := le_transY hAF (fund_wnf hcF WNF.zero) hBF hAc0 hc0B
    have hyB : WNF (.Psi (.Psi ξ π Y) κ
        (oadd (ofSummands (preT (info c).sums)) (oadd k (fund (lastT (info c).sums) .zero)))) := by
      have := fund_wnf hbF WNF.zero
      rw [hfe, hfirst] at this
      exact this
    rcases hAB with e | hlt
    · rw [e]
      exact Or.inl rfl
    · exact Or.inr (psi_lt_psi_of_arg hy hyB hlt fun f hf =>
        lt_transY (hAF.of_mem_subs (fr_spec hf).1) hP hyB (hfrS a haF haP f hf) (idx_lt_psi hyB hPκ))

/-- `FMFloorEq` の `c` が後者の場合：底の列は `insertAtM` → `deadSeqM` の後者の分岐 → 添字の閉包で、
    0 番目は `Ψ^ι_κ(pred c)`（`ι` は種 `P` を見える形で含む）。`ι ∉ C(Y, P)` と `A ≤ pred c` から `y` 以上 -/
theorem fm_floor_eqS {ξ π Y κ a a' c R : Tm} {pre : List Tm}
    (hP : WNF (.Psi ξ π Y)) (hl : lev π = lev κ) (hPκ : Lt (.Psi ξ π Y) κ) (hκm : Le κ (mi κ))
    (hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π Y)) (hκC : inC κ Y (.Psi ξ π Y) = true)
    (hNR : NFL (pre ++ [R])) (hRP : Lt R (.Psi ξ π Y))
    (hhead : ∃ s₀ tl, pre = s₀ :: tl ∧ Le κ s₀)
    (hidx : idxOK κ (.Psi ξ π Y) = true)
    (haF : WNF a) (ha'F : WNF a') (haR : Lt a R) (ha'R : Lt a' R)
    (hfrH : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π Y))
    (hy : WNF (.Psi (.Psi ξ π Y) κ (oadd (ofSummands pre) a)))
    (hA'Y : Lt (oadd (ofSummands pre) a') Y)
    (hk : WNF (.Psi (.Psi ξ π Y) κ c)) (hAc : Lt (oadd (ofSummands pre) a) c)
    (hcA' : Le c (oadd (ofSummands pre) a')) (hcs : isSucc c = true)
    (hTπ : Lt (.Psi (.Psi ξ π Y) κ c) π) :
    Le (.Psi (.Psi ξ π Y) κ (oadd (ofSummands pre) a)) (fund (base (.Psi (.Psi ξ π Y) κ c)) .zero) := by
  have hκF := hk.psi.piF
  have hκt := hk.psi.tgt
  have hYF := hP.psi.aF
  have hcF := hk.psi.aF
  have hAF := hy.psi.aF
  have hRF : WNF R := (hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hPRF := wnf_oadd hHF hRF
  have hA'F : WNF (oadd (ofSummands pre) a') := wnf_oadd hHF ha'F
  have haP : Lt a (.Psi ξ π Y) := lt_transY haF hRF hP haR hRP
  have hfrS : ∀ x, WNF x → Lt x (.Psi ξ π Y) → ∀ f, f ∈ fr κ (oadd (ofSummands pre) x) →
      Lt f (.Psi ξ π Y) := by
    intro x hxF hxP f hf
    rcases mem_fr_oadd hHF hxF hf with h | h
    · exact hfrH f h
    · exact lt_of_le_of_ltY (hxF.of_mem_subs (fr_spec h).1) hxF hP (fr_leY hκF hxF h) hxP
  have hA'HR : Lt (oadd (ofSummands pre) a') (oadd (ofSummands pre) R) :=
    oadd_lt_oadd hHF ha'F hRF ha'R
  obtain ⟨c₁, hc₁F, -, hc₁R, hce, hge⟩ :=
    between_pre hNR haF haR hcF (Or.inr hAc) (lt_of_le_of_ltY hcF hA'F hPRF hcA' hA'HR)
  have hc₁P : Lt c₁ (.Psi ξ π Y) := lt_transY hc₁F hRF hP hc₁R hRP
  have hc₁0 : c₁ ≠ .zero := by
    rintro rfl
    rw [hce, oadd_zero] at hAc
    exact not_lt_of_leY hHF hAF (le_oadd_left hHF haF) hAc
  have hfrc : ∀ f, f ∈ fr κ c → Lt f (.Psi ξ π Y) := by
    rw [hce]
    exact hfrS c₁ hc₁F hc₁P
  have hcY : Lt c Y := lt_of_le_of_ltY hcF hA'F hYF hcA' hA'Y
  have hcC : inC c Y (.Psi ξ π Y) = true :=
    inC_of_fr_lt hcF hκF hP hcF hYF hk.psi.Ca (Or.inr hPκ) (Or.inr hcY) hfrc
  -- `κ ≤ A`
  obtain ⟨s₀, tl, hpe, hκs₀⟩ := hhead
  have hs₀m : s₀ ∈ pre := by rw [hpe]; exact List.mem_cons_self
  have hs₀F : WNF s₀ := (hHN.1 s₀ hs₀m).1
  have hPs₀ : Lt (.Psi ξ π Y) s₀ := lt_of_lt_of_leY hP hκF hs₀F hPκ hκs₀
  have hs₀H : Le s₀ (ofSummands pre) :=
    summand_le hHF (by rw [summands_ofSummands _ (nfl_principal hHN)]; exact hs₀m)
  have hκA : Le κ (oadd (ofSummands pre) a) := le_transY hκF hs₀F hAF hκs₀
    (le_transY hs₀F hHF hAF hs₀H (le_oadd_left hHF haF))
  -- 底の列
  have hbase := fm_base_ins hP hk hl hPκ hfrκ hfrc hTπ hcY hcC hκC
  have hc0 : c ≠ .zero := fun e => by
    rw [e] at hAc
    exact not_lt_zero _ hAc
  have hsumc := summands_pre_last hc0
  have hlm : lastT (info c).sums ∈ summands c := by
    rw [hsumc]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hlN := (nfl_summands hcF).1 _ hlm
  have hsc : summands c = pre ++ summands c₁ := by
    rw [hce]
    exact summands_oadd_pre hHN hc₁F fun s h r hs e => leB_iff.mpr (ne_gt_of_le (hge s hs h (by
      rw [e]; exact List.mem_cons_self)))
  have hlP : Lt (lastT (info c).sums) (.Psi ξ π Y) := by
    obtain ⟨u, hu⟩ : ∃ u, u ∈ summands c₁ := by
      cases e : summands c₁ with
      | nil => exact absurd (by rw [← ofSummands_summands c₁ hc₁F, e]; rfl) hc₁0
      | cons u _ => exact ⟨u, List.mem_cons_self⟩
    have huF := ((nfl_summands hc₁F).1 u hu).1
    have huc : u ∈ summands c := by rw [hsc]; exact List.mem_append_right _ hu
    have hlu : Le (lastT (info c).sums) u := by
      rw [hsumc] at huc
      rcases List.mem_append.mp huc with h | h
      · exact le_of_ne_gtY hlN.1 huF (le_of_nfl_append (rest := []) (by rw [← hsumc]; exact nfl_summands hcF) u h)
      · rw [List.mem_singleton.mp h]
        exact Or.inl rfl
    exact lt_of_le_of_ltY hlN.1 huF hP hlu (lt_of_le_of_ltY huF hc₁F hP (summand_le hc₁F hu) hc₁P)
  have hsp : splitGtD (.Psi ξ π Y) (info c).sums ≠ none := by
    intro h
    obtain ⟨q, tl', hq⟩ : ∃ q tl', (info c).sums = q :: tl' := by
      cases e : (info c).sums with
      | nil =>
        have := info_sums_fst c
        rw [e, hsc, hpe] at this
        simp at this
      | cons q tl' => exact ⟨q, tl', rfl⟩
    rw [hq] at h
    have h1 := splitGtD_none_head h
    have hq1 : q.1 = s₀ := by
      have := info_sums_fst c
      rw [hq, hsc, hpe] at this
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at this
      exact this.1
    rw [hq1, ltB_iff.mpr hPs₀] at h1
    cases h1
  have hlB : ltB (.Psi ξ π Y) (lastT (info c).sums) = false :=
    Bool.eq_false_iff.mpr fun h => Lt.asymmY hlN.1 hP hlP (ltB_iff.mp h)
  rw [insertAtM_dead hsp hlB hidx] at hbase
  -- 後者の分岐の条件
  have hd1 : (lastS (info c).sums).dom = .one := by
    rw [lastS_dom hcF hc0]
    exact (dom_eq_one_iff hcF).mpr hcs
  have hXF : WNF (pred c) := wnf_pred hcF
  have hAX : Le (oadd (ofSummands pre) a) (pred c) := le_pred hcF hcs hAF hAc
  have hκX : Le κ (pred c) := le_transY hκF hAF hXF hκA hAX
  have h1 : leB κ (mOfT κ) = true := by
    rw [mOfT_of_tgt hκt]
    exact leB_iff.mpr (ne_gt_of_le hκm)
  have h2 : leB κ (pred c) = true := leB_iff.mpr (ne_gt_of_le hκX)
  have h3 : validR κ (pred c) = true := validR_of fun q hq =>
    lt_of_lt_of_leY (wnf_argR hκF hq) hAF hXF (lt_argR_gen hy.psi hq) hAX
  obtain ⟨preM, R', rest, hspM, hPR, hsumM⟩ := split_mi hκF hκt hP hPκ hκm
  have hspM' : splitGtD (.Psi ξ π Y) (info κ).fam.mdl = some (preM, R', (info R').seq) := by
    rw [fam_mdl hκt]
    exact hspM
  rw [deadSeqM_succ hidx hd1 h1 h2 h3 hspM'] at hbase
  have hmF : WNF (mi κ) := WFY.WNF.mi hκF
  have hNM : NFL (preM ++ R' :: rest) := hsumM ▸ nfl_summands hmF
  have hRN := hNM.1 R' (List.mem_append_right _ List.mem_cons_self)
  have hpreMF : WNF (ofSummands preM) := wnf_ofSummands (nfl_append_left hNM)
  have hR1 : R' ≠ .one := fun e => by
    rw [e] at hPR
    have := lt_oneY hP hPR
    cases this
  have hPT : Lt (.Psi ξ π Y) (.Psi (.Psi ξ π Y) κ c) := idx_lt_psi hk hPκ
  obtain ⟨ι, hfirst, hιC⟩ := app_idx_first (ceil := .Psi (.Psi ξ π Y) κ c) (π := κ) (X := pred c)
    hpreMF hRN.1 hRN.2 hR1 hP hPT hk
  have hbF : WNF (base (.Psi (.Psi ξ π Y) κ c)) := wnf_base_psi hk (by intro e; cases e)
  have hb1 : base (.Psi (.Psi ξ π Y) κ c) ≠ .one := by intro e; cases e
  obtain ⟨hbd0, hbd1⟩ := dom_ne_of_principal hbF rfl hb1
  have hfe : fund (base (.Psi (.Psi ξ π Y) κ c)) .zero = .Psi ι κ (pred c) := by
    rw [fund_zero_first hbd0 hbd1]
    show (info (.Psi .zero (.Psi (.Psi ξ π Y) κ c) (sc c))).seq.first = _
    rw [hbase, hfirst]
  have hFF : WNF (.Psi ι κ (pred c)) := by
    have := fund_wnf hbF WNF.zero
    rw [hfe] at this
    exact this
  rw [hfe]
  have hιY : ¬ inC ι Y (.Psi ξ π Y) = true := fun h => by
    rcases inC_psi_iff.mp (hιC Y _ hP h) with h' | ⟨-, -, -, h'⟩
    · exact Lt.irrefl _ h'
    · exact Lt.irrefl _ h'
  have hXY : Lt (pred c) Y := lt_transY hXF hcF hYF (pred_lt hcF hcs) hcY
  exact le_yC hP hy (hfrS a haF haP) hfrκ hl hPκ hFF hAX hXY hιY

/-- 目標 `κ` が `d` 未満でなく `C(g, d)` に入るなら、その Mahlo 添字の上限 `mi κ` も入る -/
theorem inC_mi_of {κ g d : Tm} (hκt : IsTgt κ) (hn : ¬ Lt κ d) (h : inC κ g d = true) :
    inC (mi κ) g d = true := by
  rcases hκt with ⟨c, e, -⟩ | ⟨m, q, e⟩ | ⟨a, b, c, e, -⟩ <;> subst e
  · exact inC_one _ _
  · rcases inC_xi_iff.mp h with h' | ⟨hq, -⟩
    · exact absurd h' hn
    · exact hq
  · rcases inC_psi_iff.mp h with h' | ⟨-, hζ, -, -⟩
    · exact absurd h' hn
    · exact hζ

theorem fmFloorEq_holds : FMFloorEq := by
  intro π X ξ κ ζπ γ R pre ht hd hs hval hξ hμπ hC hIH n c hk hyk hminT hAc hcA' hTπ
  have hC0 := hC
  obtain ⟨hπe, hsumγ, hdR, -, -, hRP, hκC, hγCY⟩ := hC
  obtain ⟨-, -, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hγF := hπW.psi.aF
  have hcF := hk.psi.aF
  have hN : NFL (pre ++ [R]) := hsumγ ▸ nfl_summands hγF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hγF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hl : lev π = lev κ := by rw [hπe]; rfl
  have hκCπ : inC κ γ (.Psi ζπ κ γ) = true := inC_tgt_of_k2t hπW fun v hv => FWOrder.k2t hπW v hv
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hfrγ : ∀ f, f ∈ fr κ γ → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    have hfF := hγF.of_mem_subs (fr_spec hf).1
    have h2 : Lt f π := by rw [hπe]; exact FWOrder.k2 hπW f hf
    have h3 : inC f (pred X) (.Psi ξ π (pred X)) = true := fr_of_inC (R := κ) _
      (fun w hw hn hlt => hn (lt_transY (hγF.of_mem_subs hw) hP hκF hlt hPκ)) hγCY f hf
    exact coll_psiY hP f hfF h3 h2
  have hfrκ : ∀ f, f ∈ fr κ κ → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    have hfF := hκF.of_mem_subs (fr_spec hf).1
    have h2 : Lt f π := by rw [hπe]; exact FWOrder.k2t hπW f hf
    have h3 : inC f (pred X) (.Psi ξ π (pred X)) = true := fr_of_inC (R := κ) _
      (fun w hw hn hlt => hn (lt_transY (hκF.of_mem_subs hw) hP hκF hlt hPκ)) hκC f hf
    exact coll_psiY hP f hfF h3 h2
  have hfrpre : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    exact hfrγ f ((mem_fr_iff hγF).mpr ⟨s, by rw [hsumγ]; exact List.mem_append_left _ hs', hfs⟩)
  have hγle : Le (oadd (ofSummands pre) R) γ := top_le hγF (rest := []) hsumγ
  have hpRF := wnf_oadd hpreF hRF
  have hRI := seqI_dom_nat hRF hdR
  obtain ⟨haF, haR⟩ := (hRI.1.good n).1, (hRI.1.good n).2.1
  obtain ⟨ha'F, ha'R⟩ := (hRI.1.good (n + 1)).1, (hRI.1.good (n + 1)).2.1
  have hAF := wnf_oadd hpreF haF
  have hy : WNF (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) := by
    have hI := seqI_dom_nat ht hd
    have h := (hI.1.good n).1
    have hdr : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
      have hdR' : (info R).seq.dom = .omega := hdR
      rw [hdR'] at e
      cases e
    obtain ⟨-, -, -, -, he, -⟩ := hC0
    rw [he, app_nat_of_not_big hdr] at h
    change WNF (Tm.Psi (.Psi ξ π (pred X)) κ (oadd (ofSummands pre) (nsum (oadd .zero _) .zero))) at h
    rwa [zero_oadd haF, nsum_zero _ haF] at h
  have hA'F := wnf_oadd hpreF ha'F
  have hA'pR : Lt (fmA pre R (n + 1)) (oadd (ofSummands pre) R) := oadd_lt_oadd hpreF ha'F hRF ha'R
  have hA'γ : Lt (fmA pre R (n + 1)) γ := lt_of_lt_of_leY hA'F hpRF hγF hA'pR hγle
  have hA'Y : Lt (fmA pre R (n + 1)) (pred X) := lt_transY hA'F hγF hYF hA'γ hγY
  -- 梯子：`R[n]` と `R[n+1]` の間
  have hL : LBI ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := by
    have hRs : R ∈ subs (.Psi .zero π X) := by
      refine subs_psi_p ?_
      rw [hπe]
      exact subs_psi_a (mem_subs_of_mem_summands hRm)
    have hRne : R ≠ .Psi .zero π X := fun e => by
      have h3 : R.size ≤ π.size := by
        have := size_le_of_mem_subs (show R ∈ subs π by
          rw [hπe]; exact subs_psi_a (mem_subs_of_mem_summands hRm))
        exact this
      rw [e] at h3
      simp only [Tm.size] at h3
      omega
    exact (hIH R hRs hRne).nat hdR n
  -- 添字は使える
  have hκt := hk.psi.tgt
  have hidx : idxOK κ (.Psi ξ π (pred X)) = true := by
    unfold idxOK
    rw [mOfT_of_tgt hκt, ltB_iff.mpr hk.psi.mlt, hk.psi.mC]
    rfl
  -- `κ ≤ m(κ)`
  have hκm : Le κ (mi κ) := by
    have hmF : WNF (mi κ) := WFY.WNF.mi hκF
    refine le_of_not_ltY hmF hκF fun hmκ => ?_
    have h1 : inC (mi κ) γ (.Psi ζπ κ γ) = true :=
      inC_mi_of hκt (not_lt_of_leY hπW hκF (Or.inr (lt_psi_targetY hπW))) hκCπ
    have h2 : Lt (mi κ) π := by rw [hπe]; exact coll_psiY hπW _ hmF h1 hmκ
    have h3 : inC (mi κ) (pred X) (.Psi ξ π (pred X)) = true :=
      inC_mi_of hκt (not_lt_of_leY hP hκF (Or.inr hPκ)) hκC
    have h4 := coll_psiY hP _ hmF h3 h2
    exact Lt.asymmY hP hmF hk.psi.mlt h4
  -- `pre` の加数で `κ` 未満のものは種未満
  have hpreP : ∀ s, s ∈ pre → Lt s κ → Lt s (.Psi ξ π (pred X)) := by
    intro s hs hsκ
    have hsm : s ∈ summands γ := by rw [hsumγ]; exact List.mem_append_left _ hs
    have hsF := (hpreN.1 s hs).1
    have hγC : inC γ γ (.Psi ζπ κ γ) = true :=
      inC_of_fr_lt hγF hκF hπW hγF hγF hπW.psi.Ca (Or.inr (lt_psi_targetY hπW)) (Or.inl rfl)
        fun f hf => FWOrder.k2 hπW f hf
    have h2 : Lt s π := by rw [hπe]; exact coll_psiY hπW s hsF (inC_of_mem_summands hγF hγC hsm) hsκ
    exact coll_psiY hP s hsF (inC_of_mem_summands hγF hγCY hsm) h2
  have hPA : Le (.Psi ξ π (pred X)) (fmA pre R n) := le_of_ne_gtY hP hAF hy.psi.le
  have haP : Lt ((info R).seq.nat n) (.Psi ξ π (pred X)) := lt_transY haF hRF hP haR hRP
  have hhead : ∃ s₀ tl, pre = s₀ :: tl ∧ Le κ s₀ := by
    cases hpe : pre with
    | nil =>
      exfalso
      rw [hpe] at hPA
      change Le _ (oadd (ofSummands []) ((info R).seq.nat n)) at hPA
      have e : oadd (ofSummands []) ((info R).seq.nat n) = (info R).seq.nat n := zero_oadd haF
      rw [e] at hPA
      exact not_lt_of_leY hP haF hPA haP
    | cons s₀ tl =>
      refine ⟨s₀, tl, rfl, ?_⟩
      have hs₀F := (hpreN.1 s₀ (by rw [hpe]; exact List.mem_cons_self)).1
      refine le_of_not_ltY hs₀F hκF fun hs₀κ => ?_
      have hall : ∀ u, u ∈ summands (ofSummands pre) → Lt u (.Psi ξ π (pred X)) := by
        intro u hu
        rw [summands_ofSummands _ (nfl_principal hpreN)] at hu
        have huF := (hpreN.1 u hu).1
        have huκ : Lt u κ := by
          rw [hpe] at hu
          rcases List.mem_cons.mp hu with e | hu'
          · rw [e]; exact hs₀κ
          · have hN' : NFL (s₀ :: tl) := hpe ▸ hpreN
            exact lt_of_le_of_ltY huF hs₀F hκF (le_of_ne_gtY huF hs₀F (le_head_of_nfl hN' u hu')) hs₀κ
        exact hpreP u (by rw [hpe] at hu ⊢; exact hu) huκ
      have hpP := lt_of_summands_lt hpreF hP rfl hall
      have hAP : Lt (fmA pre R n) (.Psi ξ π (pred X)) := oadd_lt_prin hpreF haF rfl hpP haP
      exact not_lt_of_leY hP hAF hPA hAP
  by_cases hcs : isSucc c = true
  · exact fm_floor_eqS hP hl hPκ hκm hfrκ hκC hN hRP hhead hidx haF ha'F haR ha'R hfrpre hy hA'Y
      hk hAc hcA' hcs hTπ
  · exact fm_floor_eqL hP hl hPκ hfrκ hκC hN hRP hhead hidx haF ha'F haR ha'R hL hfrpre hy hA'Y
      hk hAc hcA' hcs hTπ

theorem fmDeadFloor_of_big (hBig : FMFloorBig) : FMDeadFloor := fmDeadFloor_of fmFloorEq_holds hBig

theorem ladderLB_of_leaves81 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest9) (hFSF : FSeedFloor2) (hFSS : FSeedFloorS)
    (hFB : FMFloorBig) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves80 hI hD hS hSA hSD hFSF hFSS fmFloorEq_holds hFB hSI hFS hFL hFM

/-- `FMFloorBig` は起きない：`mi π = ζπ < π < κ` から `ζ < κ`、`ζ < T` で `MinOver` から `ζ < y < π`、
    よって `ζ ∈ C(ζπ, π)` -/
theorem fmFloorBig_holds : FMFloorBig := by
  intro π X ξ κ ζπ γ R pre ht hd hs hval hξ hμπ hC n ζ c hk hζ0 hyk hminT hc hcA' hπT hζζπ hζC
  exfalso
  obtain ⟨hπe, hsumγ, hdR, -, he, -, -, -⟩ := hC
  have hπF := ht.psi.piF
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hζπF := hπW.psi.xiF
  have hζF := hk.psi.xiF
  have hζππ : Lt ζπ π := by
    have h := hμπ
    rw [hπe] at h ⊢
    exact h
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hζκ : Lt ζ κ := lt_transY hζF hζπF hκF hζζπ (lt_transY hζπF hπF hκF hζππ hπκ)
  have hζT : Lt ζ (.Psi ζ κ c) := idx_lt_psi hk hζκ
  have hζy := hminT ζ (subs_psi_s (self_mem_subs ζ)) (ne_of_mem_comp (Or.inl (self_mem_subs ζ))) hζT
  -- `y < π`
  have hγF := hπW.psi.aF
  have hN : NFL (pre ++ [R]) := hsumγ ▸ nfl_summands hγF
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hRm : R ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hγF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRI := seqI_dom_nat hRF hdR
  have hdr : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
    have hdR' : (info R).seq.dom = .omega := hdR
    rw [hdR'] at e
    cases e
  have hI := seqI_dom_nat ht hd
  have hyt := (hI.1.good n).2.1
  have hyF := (hI.1.good n).1
  rw [he, app_nat_of_not_big hdr] at hyt hyF
  have hyπ := lt_transY hyF ht hπF hyt (lt_psi_targetY ht)
  have hζπ' : Lt ζ π := lt_transY hζF hyF hπF (by
    change Lt ζ (Tm.Psi (.Psi ξ π (pred X)) κ (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)))
    rw [zero_oadd ((hRI.1.good n).1), nsum_zero _ ((hRI.1.good n).1)]
    exact hζy) hyπ
  rw [WFY.inC_of_ltY _ hζF hπF hζπ'] at hζC
  cases hζC

theorem fmDeadFloor_holds : FMDeadFloor := fmDeadFloor_of fmFloorEq_holds fmFloorBig_holds

theorem ladderLB_of_leaves82 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest9) (hFSF : FSeedFloor2) (hFSS : FSeedFloorS)
    (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves81 hI hD hS hSA hSD hFSF hFSS fmFloorBig_holds hSI hFS hFL hFM

end RTKA.Fund
