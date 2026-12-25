import Compact.FS.LadKeepFr113

/-! 種つきの `Ψ⁰` 型の一般の段の補題。

`SeedCtx κ X₀ P`：種 `P < κ` が `(X₀, P)` で閉じている（`C(X₀, P)` の `κ` 未満の元は `P` 未満）。
`y = Ψ⁰_κ(B # P)`、`y' = Ψ⁰_κ(Z')`（`B` の前線は `P` 未満、`Z'` の前線は `P` 以下、`B # P < Z' < X₀`）について、
引数の側の下界（`hLB1`・`hLB2`）と種の厳密な戻り（`hret`）から `LBI y y'` を出す（`seed_step`）。

* 同じ目標：`seed_same`。別の目標：`seed_other`（鎖の端 `k = Ψ^{ζ₀}_κ(c₀)`）。 -/

namespace RTKA.Fund

open Tm W

/-- 種の文脈 -/
structure SeedCtx (κ X₀ P : Tm) : Prop where
  hκF : WNF κ
  hκt : IsTgt κ
  hPF : WNF P
  hPn : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a
  hPκ : Lt P κ
  hXF : WNF X₀
  hκC : inC κ X₀ P = true
  cl : ∀ z, WNF z → inC z X₀ P = true → Lt z κ → Lt z P

namespace SeedCtx

variable {κ X₀ P : Tm}

theorem hPp (S : SeedCtx κ X₀ P) : isPrincipal P = true := by
  rcases S.hPn with ⟨m, a, e⟩ | ⟨s, q, a, e⟩ <;> subst e <;> rfl
theorem hP0 (S : SeedCtx κ X₀ P) : P ≠ .zero := by
  rcases S.hPn with ⟨m, a, e⟩ | ⟨s, q, a, e⟩ <;> subst e <;> intro e <;> cases e
theorem hP1 (S : SeedCtx κ X₀ P) : P ≠ .one := by
  rcases S.hPn with ⟨m, a, e⟩ | ⟨s, q, a, e⟩ <;> subst e <;> intro e <;> cases e
theorem hfrP (S : SeedCtx κ X₀ P) : fr κ P = [P] := by
  have h := S.hPκ
  rcases S.hPn with ⟨m, a, e⟩ | ⟨s, q, a, e⟩ <;> subst e <;> simp [fr, h]

theorem hΩ (S : SeedCtx κ X₀ P) : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e := by
  intro e he h1 h2
  refine le_of_not_ltY he.om.1 S.hPF fun h => ?_
  exact Lt.asymmY S.hPF he h1 (S.cl _ he (by rw [inC_om]; exact WFY.inC_of_ltY _ he.om.1 S.hPF h) h2)

theorem hK (S : SeedCtx κ X₀ P) : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P :=
  fun _ hn h => Or.inr (S.cl _ hn (inC_K _ _ _) h)

theorem hmi (S : SeedCtx κ X₀ P) (h : Lt (mi κ) κ) : Le (mi κ) P :=
  Or.inr (S.cl _ (WFY.WNF.mi S.hκF) (inC_mi_of S.hκt (Lt.asymmY S.hPF S.hκF S.hPκ) S.hκC) h)

/-- 前線が `P` 未満なら閉包に入る -/
theorem inC_low (S : SeedCtx κ X₀ P) {x g0 : Tm} (hx : WNF x) (hg0 : WNF g0) (h0 : inC x g0 κ = true)
    (hg : Le g0 X₀) (hfr : ∀ f, f ∈ fr κ x → Lt f P) : inC x X₀ P = true :=
  inC_of_fr_lt hx S.hκF S.hPF hg0 S.hXF h0 (Or.inr S.hPκ) hg hfr

/-- 引数が `X₀` 未満で前線が `P` 未満の崩壊は `P` 未満 -/
theorem low (S : SeedCtx κ X₀ P) {z V : Tm} (hv : WNF (.Psi z κ V)) (hVX : Lt V X₀)
    (hz : ∀ f, f ∈ fr κ z → Lt f P) (hV : ∀ f, f ∈ fr κ V → Lt f P) : Lt (.Psi z κ V) P :=
  S.cl _ hv (inC_psi_iff.mpr (Or.inr ⟨S.hκC, S.inC_low hv.psi.xiF hv.psi.aF hv.psi.Cxi (Or.inr hVX) hz,
    S.inC_low hv.psi.aF hv.psi.aF hv.psi.Ca (Or.inr hVX) hV, hVX⟩)) (lt_psi_targetY hv)

theorem low0 (S : SeedCtx κ X₀ P) {V : Tm} (hv : WNF (.Psi .zero κ V)) (hVX : Lt V X₀)
    (hV : ∀ f, f ∈ fr κ V → Lt f P) : Lt (.Psi .zero κ V) P :=
  S.low hv hVX (fun f hf => by simp [fr] at hf) hV

/-- 前線が `P` 未満の項の加数は `P` 未満か `κ` 以上 -/
theorem split (S : SeedCtx κ X₀ P) {B : Tm} (hB : WNF B) (hfr : ∀ f, f ∈ fr κ B → Lt f P) :
    ∀ u, u ∈ summands B → Lt u P ∨ Le κ u := fun _ hu =>
  summand_split_P S.hκF S.hPF hB S.hPn S.hPκ S.hΩ S.hK hfr hu

/-- `P ≤ x < κ` なら `x` に `P` 以上の前線がある -/
theorem front_ge (S : SeedCtx κ X₀ P) {x : Tm} (hx : WNF x) (hxκ : Lt x κ) (h : Le P x) :
    ∃ f, f ∈ fr κ x ∧ Le P f :=
  front_of_ge_genF S.hPF S.hκF S.hκt S.hPp S.hPn S.hPκ S.hP0 S.hΩ S.hK S.hfrP hx hxκ h

end SeedCtx

/-- 大きい順の列を `κ` 以上の部分と `P` 未満の部分に分ける -/
theorem split_list {κ P : Tm} (hP : WNF P) (hκ : WNF κ) (hPκ : Lt P κ) : ∀ {l : List Tm}, NFL l →
    (∀ u, u ∈ l → Lt u P ∨ Le κ u) → ∃ H L, l = H ++ L ∧ (∀ u, u ∈ H → Le κ u) ∧ ∀ u, u ∈ L → Lt u P
  | [], _, _ => ⟨[], [], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | a :: l, hN, h => by
    have haF := (hN.1 a List.mem_cons_self).1
    rcases h a List.mem_cons_self with ha | ha
    · refine ⟨[], a :: l, rfl, (fun _ h => nomatch h), fun u hu => ?_⟩
      exact lt_of_le_of_ltY (hN.1 u hu).1 haF hP (le_head_mem hN hu) ha
    · obtain ⟨H, L, e, hH, hL⟩ := split_list hP hκ hPκ (nfl_tail hN) fun u hu => h u (List.mem_cons_of_mem _ hu)
      refine ⟨a :: H, L, by rw [e]; rfl, fun u hu => ?_, hL⟩
      rcases List.mem_cons.mp hu with e' | h'
      · rw [e']; exact ha
      · exact hH u h'

/-- 種つきの引数 `A = B # P`（`B` の加数は `H ++ L`、`H` は `κ` 以上、`L` は `P` 未満） -/
structure SeedArg (κ X₀ P B : Tm) (H L : List Tm) : Prop where
  S : SeedCtx κ X₀ P
  hBF : WNF B
  hs : summands B = H ++ L
  hH : ∀ u, u ∈ H → Le κ u
  hL : ∀ u, u ∈ L → Lt u P
  hfr : ∀ f, f ∈ fr κ B → Lt f P

namespace SeedArg

variable {κ X₀ P B : Tm} {H L : List Tm}

theorem of (S : SeedCtx κ X₀ P) (hBF : WNF B) (hfr : ∀ f, f ∈ fr κ B → Lt f P) :
    ∃ H L, SeedArg κ X₀ P B H L := by
  obtain ⟨H, L, e, hH, hL⟩ := split_list S.hPF S.hκF S.hPκ (nfl_summands hBF) (S.split hBF hfr)
  exact ⟨H, L, S, hBF, e, hH, hL, hfr⟩

theorem hNB (D : SeedArg κ X₀ P B H L) : NFL (H ++ L) := D.hs ▸ nfl_summands D.hBF
theorem hHN (D : SeedArg κ X₀ P B H L) : NFL H := nfl_append_left D.hNB
theorem hLN (D : SeedArg κ X₀ P B H L) : NFL L := nfl_append_right D.hNB
theorem hHF (D : SeedArg κ X₀ P B H L) : WNF (ofSummands H) := wnf_ofSummands D.hHN
theorem hLF (D : SeedArg κ X₀ P B H L) : WNF (ofSummands L) := wnf_ofSummands D.hLN
theorem hsL (D : SeedArg κ X₀ P B H L) : summands (ofSummands L) = L := summands_ofSummands _ (nfl_principal D.hLN)
theorem hsH (D : SeedArg κ X₀ P B H L) : summands (ofSummands H) = H := summands_ofSummands _ (nfl_principal D.hHN)
theorem hBe (D : SeedArg κ X₀ P B H L) : B = oadd (ofSummands H) (ofSummands L) := eq_oadd_of_summands D.hBF D.hs

theorem hPLN (D : SeedArg κ X₀ P B H L) : NFL (P :: L) := by
  have h : NFL ([P] ++ L) := nfl_append (nfl_of_wnf_principal D.S.hPF D.S.hPp) D.hLN fun a b ha hb => by
    have ha' : a = P := by simpa using ha.symm
    have hb' : b ∈ L := List.mem_of_mem_head? hb
    rw [ha']
    exact ne_gt_of_le (Or.inr (D.hL b hb'))
  exact h

theorem hN (D : SeedArg κ X₀ P B H L) : NFL (H ++ P :: L) := by
  refine nfl_append D.hHN D.hPLN fun a b ha hb => ?_
  have hb' : b = P := by simpa using hb.symm
  have ha' := List.mem_of_getLast? ha
  rw [hb']
  exact ne_gt_of_le (Or.inr (lt_of_lt_of_leY D.S.hPF D.S.hκF (D.hHN.1 a ha').1 D.S.hPκ (D.hH a ha')))

theorem hNκ (D : SeedArg κ X₀ P B H L) : NFL (H ++ [κ]) := by
  refine nfl_append D.hHN (nfl_of_wnf_principal D.S.hκF D.S.hκt.principal) fun a b ha hb => ?_
  have hb' : b = κ := by simpa using hb.symm
  rw [hb']
  exact ne_gt_of_le (D.hH a (List.mem_of_getLast? ha))

theorem hAF (D : SeedArg κ X₀ P B H L) : WNF (nsum B P) := wnf_nsum D.hBF D.S.hPF

/-- `A` の形 -/
theorem hAe (D : SeedArg κ X₀ P B H L) : nsum B P = ofSummands (H ++ P :: L) := by
  have h := nsum_insert D.hN
  rwa [← D.hs, ofSummands_summands _ D.hBF] at h
theorem hAs (D : SeedArg κ X₀ P B H L) : summands (nsum B P) = H ++ P :: L := by
  rw [D.hAe, summands_ofSummands _ (nfl_principal D.hN)]
/-- 末尾 `P ⊕ L` -/
theorem hTe (D : SeedArg κ X₀ P B H L) : ofSummands (P :: L) = oadd P (ofSummands L) :=
  eq_oadd_of_summands (pre := [P]) (wnf_ofSummands D.hPLN) (summands_ofSummands _ (nfl_principal D.hPLN))
theorem hTF (D : SeedArg κ X₀ P B H L) : WNF (oadd P (ofSummands L)) := wnf_oadd D.S.hPF D.hLF
theorem hAe2 (D : SeedArg κ X₀ P B H L) : nsum B P = oadd (ofSummands H) (oadd P (ofSummands L)) := by
  rw [← D.hTe]
  exact eq_oadd_of_summands D.hAF D.hAs
theorem hLP (D : SeedArg κ X₀ P B H L) : Lt (ofSummands L) P :=
  lt_of_summands_lt D.hLF D.S.hPF D.S.hPp fun u hu => by rw [D.hsL] at hu; exact D.hL u hu
theorem hTκ (D : SeedArg κ X₀ P B H L) : Lt (oadd P (ofSummands L)) κ :=
  oadd_lt_prin D.S.hPF D.hLF D.S.hκt.principal D.S.hPκ (lt_transY D.hLF D.S.hPF D.S.hκF D.hLP D.S.hPκ)
theorem hBA (D : SeedArg κ X₀ P B H L) : Lt B (nsum B P) := lt_nsum_left D.hBF D.S.hPF D.S.hP0
theorem hκp (D : SeedArg κ X₀ P B H L) : isPrincipal κ = true := D.S.hκt.principal

/-- `A` の前線 -/
theorem hfrA (D : SeedArg κ X₀ P B H L) : ∀ f, f ∈ fr κ (nsum B P) → Le f P := by
  intro f hf
  rcases mem_fr_nsum D.hBF D.S.hPF hf with h | h
  · exact Or.inr (D.hfr f h)
  · rw [D.S.hfrP, List.mem_singleton] at h
    exact Or.inl h

/-- `κ` 以上の加数だけの項は、`H ⊕ (κ 未満)` 以下なら `H` 以下 -/
theorem big_le (D : SeedArg κ X₀ P B H L) {U T : Tm} (hU : WNF U) (hT : WNF T) (hTκ : Lt T κ)
    (hbig : ∀ u, u ∈ summands U → Le κ u) (h : Le U (oadd (ofSummands H) T)) : Le U (ofSummands H) := by
  have hTb : ∀ u, u ∈ summands T → Lt u κ := fun u hu =>
    lt_of_le_of_ltY ((nfl_summands hT).1 u hu).1 hT D.S.hκF (summand_le hT hu) hTκ
  have hge : ∀ s, s ∈ H → ∀ u, u ∈ summands T → Le u s := fun s hs u hu =>
    Or.inr (lt_of_lt_of_leY ((nfl_summands hT).1 u hu).1 D.S.hκF (D.hHN.1 s hs).1 (hTb u hu) (D.hH s hs))
  have hs := summands_oadd_le D.hHN hT hge
  have hF := wnf_oadd D.hHF hT
  have hN : NFL (H ++ summands T) := hs ▸ nfl_summands hF
  refine big_le_init D.S.hκF hU hbig (summands T) H hN hTb ?_
  rw [← hs, ofSummands_summands _ hF]
  exact h

/-- `V` が `P` を越える崩壊の引数で `B ≤ V`、`A ≤ V` か `L` が空なら `A ≤ V` -/
theorem le_of_lt_psi (D : SeedArg κ X₀ P B H L) {V : Tm} (hv : WNF (.Psi .zero κ V)) (hVX : Lt V X₀)
    (hBV : Le B V) (hor : Le (nsum B P) V ∨ L = []) (hPv : Lt P (.Psi .zero κ V)) : Le (nsum B P) V := by
  rcases hor with h | h
  · exact h
  · subst h
    have hVF := hv.psi.aF
    refine le_of_not_ltY hVF D.hAF fun hlt => ?_
    have hN1 : NFL (H ++ [P]) := D.hN
    have hBe : B = ofSummands H := by rw [D.hBe]; exact oadd_zero _
    have hAe : nsum B P = oadd (ofSummands H) P := by
      rw [D.hAe2, show ofSummands ([] : List Tm) = .zero from rfl, oadd_zero]
    rw [hAe] at hlt
    rcases lt_oadd_cases hN1 hVF hlt with h | ⟨δ, hδF, hδP, -, e⟩
    · rw [← hBe] at h
      exact not_lt_of_leY D.hBF hVF hBV h
    · refine Lt.asymmY D.S.hPF hv hPv (D.S.low0 hv hVX fun f hf => ?_)
      rw [e] at hf
      rcases mem_fr_oadd D.hHF hδF hf with hf | hf
      · rw [← hBe] at hf
        exact D.hfr f hf
      · exact lt_of_le_of_ltY (hδF.of_mem_subs (fr_spec hf).1) hδF D.S.hPF (fr_leY D.S.hκF hδF hf) hδP

/-- `A ≤ V` で `P < Ψ^z_κ(V)` なら `y ≤ Ψ^z_κ(V)` -/
theorem key (D : SeedArg κ X₀ P B H L) (hy : WNF (.Psi .zero κ (nsum B P))) {z V : Tm} (hv : WNF (.Psi z κ V))
    (hAV : Le (nsum B P) V) (hPv : Lt P (.Psi z κ V)) : Le (.Psi .zero κ (nsum B P)) (.Psi z κ V) := by
  have hfr : ∀ f, f ∈ fr κ (nsum B P) → Lt f (.Psi z κ V) := fun f hf =>
    lt_of_le_of_ltY (D.hAF.of_mem_subs (fr_spec hf).1) D.S.hPF hv (D.hfrA f hf) hPv
  rcases hAV with e | h
  · by_cases hz : z = .zero
    · rw [hz, e]
      exact Or.inl rfl
    · rw [← e] at hv ⊢
      exact Or.inr (psi0_lt_idx hy hv hz)
  · exact Or.inr (psi0_lt_psi_of_arg hy hv h hfr)

/-! ### 0 番目が `A` を跳び越さない -/

/-- 尾の場合：`P ⊕ L < T < κ` なら `P ⊕ L ≤ T[0]` -/
theorem tail_ge (D : SeedArg κ X₀ P B H L) {T : Tm} (hTF : WNF T)
    (hlt : Lt (oadd P (ofSummands L)) T)
    (hret : ∀ u, u ∈ summands T → Lt P u → Lt P (fund u .zero))
    (hlo : ∀ U, WNF U → Lt (ofSummands L) U → T = oadd P U → (∀ u, u ∈ summands U → Le u P) →
      Le (ofSummands L) (fund U .zero)) :
    Le (oadd P (ofSummands L)) (fund T .zero) := by
  have hPF := D.S.hPF
  have hPp := D.S.hPp
  have hT0 : T ≠ .zero := ne_zero_of_lt hlt
  obtain ⟨ν, rest, hsT⟩ : ∃ ν rest, summands T = ν :: rest := by
    cases h : summands T with
    | nil => exact absurd (eq_zero_of_summands_nil h) hT0
    | cons a l => exact ⟨a, l, rfl⟩
  have hTN := nfl_summands hTF
  rw [hsT] at hTN
  have hνN := hTN.1 ν List.mem_cons_self
  have hνle : ∀ u, u ∈ summands T → Le u ν := fun u hu => le_head_mem hTN (hsT ▸ hu)
  have hrestN := nfl_tail hTN
  have hUF := wnf_ofSummands hrestN
  have hTe : T = oadd ν (ofSummands rest) :=
    eq_oadd_of_summands hTF (show summands T = [ν] ++ rest from hsT)
  have hgeν : ∀ s, s ∈ [ν] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
    intro s hs u hu
    rw [List.mem_singleton] at hs
    rw [summands_ofSummands _ (nfl_principal hrestN)] at hu
    rw [hs]
    exact hνle u (by rw [hsT]; exact List.mem_cons_of_mem _ hu)
  have hνm : ν ∈ summands T := by rw [hsT]; exact List.mem_cons_self
  rcases triY hνN.1 hPF with hνP | hνP | hνP
  · exfalso
    have h1 := lt_prin_of_summands_le hTF hνN.1 hνN.2 hPF hPp hνP hνle
    exact not_lt_of_leY hPF D.hTF (le_oadd_left hPF D.hLF) (lt_transY D.hTF hTF hPF hlt h1)
  · subst hνP
    have hLU : Lt (ofSummands L) (ofSummands rest) := by
      rw [hTe] at hlt
      exact lt_of_oadd_lt hPF D.hLF hUF hlt
    have hU0 : ofSummands rest ≠ .zero := ne_zero_of_lt hLU
    have h1 := hlo (ofSummands rest) hUF hLU hTe fun u hu => hgeν _ (List.mem_singleton.mpr rfl) u hu
    rw [hTe, show oadd ν (ofSummands rest) = oadd (ofSummands [ν]) (ofSummands rest) from rfl,
      fund_oadd_pre (nfl_of_wnf_principal hPF hPp) hUF hU0 hgeν]
    exact oadd_le_oadd hPF D.hLF (fund_wnf hUF WNF.zero) h1
  · by_cases hrest : rest = []
    · subst hrest
      have hTν : T = ν := by rw [hTe]; exact oadd_zero _
      have h1 := hret ν hνm hνP
      rw [hTν]
      exact Or.inr (homog_gt (homog_first hνN.1 hνN.2) (fund_wnf hνN.1 WNF.zero) hPF hPp D.hLF D.hLP h1)
    · have hU0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hrest (nfl_principal hrestN)
      rw [hTe, show oadd ν (ofSummands rest) = oadd (ofSummands [ν]) (ofSummands rest) from rfl,
        fund_oadd_pre (nfl_of_wnf_principal hνN.1 hνN.2) hUF hU0 hgeν]
      refine Or.inr (lt_of_lt_of_leY D.hTF hνN.1 (wnf_oadd hνN.1 (fund_wnf hUF WNF.zero)) ?_
        (le_oadd_left hνN.1 (fund_wnf hUF WNF.zero)))
      exact oadd_lt_prin hPF D.hLF hνN.2 hνP (lt_transY D.hLF hPF hνN.1 D.hLP hνP)

/-- `U < H ⊕ κ` で `A < U` なら `U = H ⊕ T`、`P ⊕ L < T < κ` -/
theorem tail_form (D : SeedArg κ X₀ P B H L) {U : Tm} (hUF : WNF U) (hAU : Lt (nsum B P) U)
    (hU : Lt U (oadd (ofSummands H) κ)) :
    ∃ T, WNF T ∧ Lt (oadd P (ofSummands L)) T ∧ Lt T κ ∧ U = oadd (ofSummands H) T ∧ summands U = H ++ summands T ∧
      ∀ s, s ∈ H → ∀ u, u ∈ summands T → Le u s := by
  obtain ⟨T, hTF, h1, hTκ, hUe, hge⟩ := between_pre D.hNκ D.hTF D.hTκ hUF (by rw [← D.hAe2]; exact Or.inr hAU) hU
  refine ⟨T, hTF, ?_, hTκ, hUe, by rw [hUe]; exact summands_oadd_le D.hHN hTF hge, hge⟩
  rcases h1 with e | h
  · rw [hUe, ← e, ← D.hAe2] at hAU
    exact absurd hAU (Lt.irrefl _)
  · exact h

/-- `H ⊕ κ ≤ U` の場合：`A ≤ U[0]` か `L` が空 -/
theorem noskip_big (D : SeedArg κ X₀ P B H L) {U : Tm} (hUF : WNF U) (hU : Le (oadd (ofSummands H) κ) U)
    (hBU : Le B (fund U .zero)) (hprot : ∃ f, f ∈ fr κ U ∧ Le P f) :
    Le (nsum B P) (fund U .zero) ∨ L = [] := by
  have hκF := D.S.hκF
  have hPF := D.S.hPF
  have hHκF := wnf_oadd D.hHF hκF
  have hAHκ : Lt (nsum B P) (oadd (ofSummands H) κ) := by
    rw [D.hAe2]
    exact oadd_lt_oadd D.hHF D.hTF hκF D.hTκ
  have hsHκ : summands (oadd (ofSummands H) κ) = H ++ [κ] := by
    have h := summands_ofSummands _ (nfl_principal D.hNκ)
    rwa [eq_oadd_last (wnf_ofSummands D.hNκ) h] at h
  have hbigκ : ∀ u, u ∈ summands (oadd (ofSummands H) κ) → Le κ u := fun u hu => by
    rw [hsHκ] at hu
    rcases List.mem_append.mp hu with h | h
    · exact D.hH u h
    · rw [List.mem_singleton.mp h]
      exact Or.inl rfl
  have hU0 : U ≠ .zero := ne_zero_of_lt (lt_of_lt_of_leY D.hAF hHκF hUF hAHκ hU)
  have hsU := summands_pre_last hU0
  have hNU : NFL (preT (info U).sums ++ [lastT (info U).sums]) := hsU ▸ nfl_summands hUF
  revert hsU hNU
  generalize preT (info U).sums = pre
  generalize lastT (info U).sums = R
  intro hsU hNU
  have hpreN := nfl_append_left hNU
  have hpreF := wnf_ofSummands hpreN
  have hRN := hNU.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hR0F := fund_wnf hRN.1 WNF.zero
  have hUe : U = oadd (ofSummands pre) R := eq_oadd_last hUF hsU
  have hf : fund U .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hUF hsU
  have hUe' : U = ofSummands (pre ++ [R]) := by rw [← hsU, ofSummands_summands _ hUF]
  rw [hf] at hBU ⊢
  by_cases hRκ : Lt R κ
  · -- `R < κ`：`H ⊕ κ ≤ pre`
    left
    have h1 := big_le_init hκF hHκF hbigκ [R] pre hNU (fun u hu => by
      rw [List.mem_singleton.mp hu]; exact hRκ) (by rw [← hUe']; exact hU)
    exact Or.inr (lt_of_lt_of_leY D.hAF hHκF (wnf_oadd hpreF hR0F) hAHκ
      (le_transY hHκF hpreF (wnf_oadd hpreF hR0F) h1 (le_oadd_left hpreF hR0F)))
  · have hκR : Le κ R := le_of_not_ltY hRN.1 hκF hRκ
    have hprebig : ∀ u, u ∈ pre → Le κ u := fun u hu =>
      le_transY hκF hRN.1 (hpreN.1 u hu).1 hκR (le_of_ne_gtY hRN.1 (hpreN.1 u hu).1 (le_of_nfl_append (rest := []) hNU u hu))
    refine Classical.byContradiction fun hn => ?_
    have hnA : ¬ Le (nsum B P) (oadd (ofSummands pre) (fund R .zero)) := fun h => hn (Or.inl h)
    have hL : L ≠ [] := fun h => hn (Or.inr h)
    have hltA : Lt (oadd (ofSummands pre) (fund R .zero)) (nsum B P) :=
      Classical.byContradiction fun h => hnA (le_of_not_ltY (wnf_oadd hpreF hR0F) D.hAF h)
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (fund R .zero) → Le u s :=
      ge_of_last hNU hRN.1 hR0F (fund_zero_lt hRN.1 fun e => by rw [e] at hRN; cases hRN.2)
    have hs0 := summands_oadd_le hpreN hR0F hge
    -- `R[0]` の加数は揃っている
    have hcase : (∀ u, u ∈ summands (fund R .zero) → Le κ u) ∨ ∀ u, u ∈ summands (fund R .zero) → Lt u κ := by
      by_cases h0 : fund R .zero = .zero
      · left
        intro u hu
        rw [h0] at hu
        cases hu
      · obtain ⟨e, heF, hep, hse⟩ := homog_summands hR0F (homog_first hRN.1 hRN.2) h0
        have hall : ∀ u, u ∈ summands (fund R .zero) → u = e := by
          intro u hu
          rcases hse with h | h <;> rw [h] at hu <;> simpa using hu
        by_cases h : Lt e κ
        · exact Or.inr fun u hu => by rw [hall u hu]; exact h
        · exact Or.inl fun u hu => by rw [hall u hu]; exact le_of_not_ltY heF hκF h
    rcases hcase with hbig | hsmall
    · -- `U[0]` の加数は全て `κ` 以上：`U[0] ≤ H ≤ B`
      have h1 : Le (oadd (ofSummands pre) (fund R .zero)) (ofSummands H) := by
        refine D.big_le (wnf_oadd hpreF hR0F) D.hTF D.hTκ (fun u hu => ?_) (by rw [← D.hAe2]; exact Or.inr hltA)
        rw [hs0] at hu
        rcases List.mem_append.mp hu with h | h
        · exact hprebig u h
        · exact hbig u h
      have h2 := le_transY D.hBF (wnf_oadd hpreF hR0F) D.hHF hBU h1
      have hL0 : ofSummands L ≠ .zero := ofSummands_ne_zero hL (nfl_principal D.hLN)
      refine not_lt_of_leY D.hBF D.hHF h2 ?_
      have h3 := oadd_lt_oadd D.hHF WNF.zero D.hLF (zero_lt hL0)
      rwa [oadd_zero, ← D.hBe] at h3
    · -- `U[0] = pre ⊕ (κ 未満)`：`H ≤ pre ≤ H`
      have h1 : Le (ofSummands pre) (ofSummands H) := by
        refine D.big_le hpreF D.hTF D.hTκ (fun u hu => ?_) ?_
        · rw [summands_ofSummands _ (nfl_principal hpreN)] at hu
          exact hprebig u hu
        · rw [← D.hAe2]
          exact le_transY hpreF (wnf_oadd hpreF hR0F) D.hAF (le_oadd_left hpreF hR0F) (Or.inr hltA)
      have h2 : Le (ofSummands H) (ofSummands pre) := by
        refine big_le_init hκF D.hHF (fun u hu => by rw [D.hsH] at hu; exact D.hH u hu) (summands (fund R .zero)) pre
          (hs0 ▸ nfl_summands (wnf_oadd hpreF hR0F)) hsmall ?_
        rw [← hs0, ofSummands_summands _ (wnf_oadd hpreF hR0F)]
        refine le_transY D.hHF D.hBF (wnf_oadd hpreF hR0F) ?_ hBU
        have h3 := le_oadd_left D.hHF D.hLF
        rwa [← D.hBe] at h3
      have he : ofSummands pre = ofSummands H := by
        rcases h1 with e | h
        · exact e
        · exact absurd h (not_lt_of_leY D.hHF hpreF h2)
      obtain ⟨f, hff, hPf⟩ := hprot
      have hfF := hUF.of_mem_subs (fr_spec hff).1
      rw [hUe] at hff
      have hfR : f ∈ fr κ R := by
        rcases mem_fr_oadd hpreF hRN.1 hff with h | h
        · exfalso
          rw [he] at h
          refine not_lt_of_leY hPF hfF hPf (D.hfr f ?_)
          rw [D.hBe]
          refine fr_oadd_of_left D.hHF D.hLF (fun s hd r hs hsd => ?_) h
          rw [D.hsH] at hs
          rw [D.hsL] at hsd
          have hdm : hd ∈ L := by rw [hsd]; exact List.mem_cons_self
          exact leB_iff.mpr (ne_gt_of_le (Or.inr (lt_of_lt_of_leY (D.hLN.1 hd hdm).1 hκF (D.hHN.1 s hs).1
            (lt_transY (D.hLN.1 hd hdm).1 hPF hκF (D.hL hd hdm) D.S.hPκ) (D.hH s hs))))
        · exact h
      have hfκ := (fr_spec hfR).2
      have hfR' : Lt f R := lt_of_lt_of_leY hfF hκF hRN.1 hfκ hκR
      have hR1 : R ≠ .one := fun e => by
        rw [e] at hfR
        simp [fr] at hfR
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
      have hPR0 : Lt P (fund R .zero) := lt_of_le_of_ltY hPF hfF hR0F hPf
        (gap_first hRN.1 hRN.2 hd0 hd1 (fr_spec hfR).1 (fun e => by rw [e] at hfR'; exact Lt.irrefl _ hfR') hfR')
      have h4 := homog_gt (homog_first hRN.1 hRN.2) hR0F hPF D.S.hPp D.hLF D.hLP hPR0
      refine hnA (Or.inr ?_)
      rw [he, D.hAe2]
      exact oadd_lt_oadd D.hHF D.hTF hR0F h4

/-- 種 `P` と `Q ≥ P` の挿入：`B ≤ HW ⊕ R[0]` なら `A ≤ HW ⊕ ((k ⊕ x) # Q)` -/
theorem ins_le (D : SeedArg κ X₀ P B H L) {HW : List Tm} {RW p k x Q : Tm} (hN : NFL (HW ++ [RW])) (hpF : WNF p)
    (hPp : Le P p) (hpR : Lt p RW) (hpp : isPrincipal p = true)
    (hB : Le B (oadd (ofSummands HW) (fund RW .zero)))
    (hQ : Q = p ∨ (Q = .zero ∧ Lt (fund RW .zero) x ∧ ∃ H z, summands (oadd k x) = H ++ [z] ∧ Lt p z))
    (hk : WNF k) (hx : WNF x) (hRx : Le (fund RW .zero) x) (hkxR : Lt (oadd k x) RW) :
    Le (nsum B P) (oadd (ofSummands HW) (nsum (oadd k x) Q)) := by
  have hHWN := nfl_append_left hN
  have hHWF := wnf_ofSummands hHWN
  have hRN := hN.1 RW (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hR0F := fund_wnf hRN.1 WNF.zero
  have hkx := wnf_oadd hk hx
  rcases hQ with rfl | ⟨rfl, hRx0, Hz, z, hsz, hpz⟩
  · have hle1 : Le (oadd (ofSummands HW) (fund RW .zero)) (oadd (ofSummands HW) (oadd k x)) :=
      oadd_le_oadd hHWF hR0F hkx (le_transY hR0F hx hkx hRx (le_oadd_right hk hx))
    have hgeH := ge_of_last hN hRN.1 hkx hkxR
    have hpH : ∀ s, s ∈ HW → Le Q s := fun s hs => by
      have hsN := hHWN.1 s hs
      exact le_transY hpF hRN.1 hsN.1 (Or.inr hpR)
        (le_of_ne_gtY hRN.1 hsN.1 (le_of_nfl_append (rest := []) hN s hs))
    have h1 := nsum_mono D.hBF (wnf_oadd hHWF hkx) D.S.hPF hpF
      (le_transY D.hBF (wnf_oadd hHWF hR0F) (wnf_oadd hHWF hkx) hB hle1) hPp
    rwa [nsum_oadd_pre hHWN hkx hpF hpp hgeH hpH] at h1
  · have h := seed0_ins_le (H := H) (r := ofSummands L) (P := P) (p := p) (k := k) (x := x) (RW := RW) (z := z)
      (by rw [← D.hBe]; exact D.hBF) D.S.hPF D.S.hPp hpF hHWF hk hx hR0F (by rw [← D.hBe]; exact hB) hRx0 hsz hPp hpz
    rwa [← D.hBe] at h

/-! ### 同じ目標 -/

/-- 同じ目標の極小な崩壊 `w = Ψ⁰_κ(W)`（`y < w ≤ y'`）は `y ≤ w[0]` -/
theorem same (D : SeedArg κ X₀ P B H L) {Z' : Tm} (hy : WNF (.Psi .zero κ (nsum B P)))
    (hy' : WNF (.Psi .zero κ Z')) (hZX : Lt Z' X₀)
    (hfrZ : ∀ f, f ∈ fr κ Z' → Le f (.Psi .zero κ (nsum B P)))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt P u → Lt u (.Psi .zero κ (nsum B P)) → Lt P (fund u .zero))
    (hLB1 : ∀ U, WNF U → Lt (nsum B P) U → Le U Z' → Le B (fund U .zero))
    (hLB2 : ∀ U, WNF U → Lt B U → Le (nsum U P) Z' → Le B (fund U .zero))
    {W : Tm} (hw : WNF (.Psi .zero κ W))
    (h1 : Lt (.Psi .zero κ (nsum B P)) (.Psi .zero κ W)) (h2 : Le (.Psi .zero κ W) (.Psi .zero κ Z'))
    (hmin : MinOver (.Psi .zero κ (nsum B P)) (.Psi .zero κ W)) :
    Le (.Psi .zero κ (nsum B P)) (fund (.Psi .zero κ W) .zero) := by
  have hκF := D.S.hκF
  have hκt := D.S.hκt
  have hPF := D.S.hPF
  have hPp := D.S.hPp
  have hPκ := D.S.hPκ
  have hWF := hw.psi.aF
  have hAF := D.hAF
  have hZF := hy'.psi.aF
  have hw0F := fund_wnf hw WNF.zero
  have hfrW : ∀ f, f ∈ fr κ W → Lt f (.Psi .zero κ (nsum B P)) :=
    fun f hf => hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
      (FWOrder.k2 hw f hf)
  have hPA : P ∈ fr κ (nsum B P) := fr_nsum_of_right D.hBF hPF (mem_fr_self D.S.hPn hPκ)
  have hPy : Lt P (.Psi .zero κ (nsum B P)) := FWOrder.k2 hy _ hPA
  have hPw := lt_transY hPF hy hw hPy h1
  have hAW : Lt (nsum B P) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWZ : Le W Z' := by
    refine le_of_not_ltY hZF hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hZF.of_mem_subs (fr_spec hf).1) hy hw (hfrZ f hf) h1
  have hWX : Lt W X₀ := lt_of_le_of_ltY hWF hZF D.S.hXF hWZ hZX
  -- 保護
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr κ W ∧ Le P f := by
    refine Classical.byContradiction fun hn => ?_
    refine Lt.asymmY hPF hw hPw (D.S.low0 hw hWX fun f hf => ?_)
    exact Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  have hW0 : W ≠ .zero := ne_zero_of_lt hAW
  by_cases hs : isSucc W = true
  · -- 後者の引数
    have hpWF := wnf_pred hWF
    have hAp : Le (nsum B P) (pred W) :=
      le_of_lt_succT hAF hpWF (by rw [succT_pred hWF hs]; exact hAW)
    have hv : validR κ (pred W) = true := by
      unfold validR
      cases hra : argR? κ with
      | none => rfl
      | some q0 =>
        simp only
        exact ltB_iff.mpr (lt_of_lt_of_leY (wnf_of_argR hκF hra) hAF hpWF (arg_lt_of_psi hy hra) hAp)
    obtain ⟨hq', hle'⟩ := zside_succ_gen hw hs hv
    have hf₀p : f₀ ∈ fr κ (pred W) := by
      rw [← fr_succT κ (pred W), succT_pred hWF hs]
      exact hf₀
    have hPq' : Lt P (.Psi .zero κ (pred W)) :=
      lt_of_le_of_ltY hPF hf₀F hq' hPf₀ (FWOrder.k2 hq' f₀ hf₀p)
    exact le_transY hy hq' hw0F (D.key hy hq' hAp hPq') hle'
  -- 極限の引数
  obtain ⟨V, hqV, hW0V, hVW, -, hcase⟩ := zcase_gen_lim hw hW0 hs
  have hVF := hqV.psi.aF
  have hVX : Lt V X₀ := lt_transY hVF hWF D.S.hXF hVW hWX
  have hWf0F := fund_wnf hWF WNF.zero
  have hBW0 := hLB1 W hWF hAW hWZ
  have hBV := le_transY D.hBF hWf0F hVF hBW0 hW0V
  -- `W < H ⊕ κ` なら `P < Ψ⁰_κ(V)` で `A ≤ W[0]`
  have htail : Lt W (oadd (ofSummands H) κ) → Le (nsum B P) (fund W .zero) ∧ Lt P (.Psi .zero κ V) := by
    intro hWκ
    obtain ⟨T, hTF, hPT, hTκ, hWe, hsW, hge⟩ := D.tail_form hWF hAW hWκ
    have hT0 : T ≠ .zero := ne_zero_of_lt hPT
    have h3 : Le (oadd P (ofSummands L)) (fund T .zero) := by
      refine D.tail_ge hTF hPT (fun u hu hPu => ?_) fun U hUF hLU hTe hUP => ?_
      · have huN := (nfl_summands hTF).1 u hu
        have huκ : Lt u κ := lt_of_le_of_ltY huN.1 hTF hκF (summand_le hTF hu) hTκ
        obtain ⟨f, hf, hPf⟩ := front_ge_of_between hκF hPF D.S.hPn hPκ D.S.hΩ D.S.hK u huN.1 huN.2 hPu huκ
        have hfF := huN.1.of_mem_subs (fr_spec hf).1
        have hfW : f ∈ fr κ W := (mem_fr_iff hWF).mpr ⟨u, by rw [hsW]; exact List.mem_append_right _ hu, hf⟩
        rcases fr_leY hκF huN.1 hf with e | hfu
        · rw [e] at hfW
          exact hret u huN.1 huN.2 hPu (hfrW u hfW)
        · have hu1 : u ≠ .one := fun e => by rw [e] at hf; simp [fr] at hf
          obtain ⟨hd0, hd1⟩ := dom_ne_of_principal huN.1 huN.2 hu1
          exact lt_of_le_of_ltY hPF hfF (fund_wnf huN.1 WNF.zero) hPf
            (gap_first huN.1 huN.2 hd0 hd1 (fr_spec hf).1 (fun e => by rw [e] at hfu; exact Lt.irrefl _ hfu) hfu)
      · -- `T = P ⊕ U`：`hLB2`
        have hsU : ∀ s, s ∈ H → ∀ u, u ∈ summands U → Le u s := fun s hs u hu =>
          le_transY ((nfl_summands hUF).1 u hu).1 hPF (D.hHN.1 s hs).1 (hUP u hu)
            (Or.inr (lt_of_lt_of_leY hPF hκF (D.hHN.1 s hs).1 hPκ (D.hH s hs)))
        have hHUF := wnf_oadd D.hHF hUF
        have hsHU := summands_oadd_le D.hHN hUF hsU
        have hsT : summands T = P :: summands U := by
          rw [hTe, show oadd P U = oadd (ofSummands [P]) U from rfl,
            summands_oadd_le (nfl_of_wnf_principal hPF hPp) hUF fun s hs u hu => by
              rw [List.mem_singleton.mp hs]; exact hUP u hu]
          rfl
        have hNW : NFL (H ++ P :: summands U) := by
          rw [← hsT, ← hsW]; exact nfl_summands hWF
        have hU0 : U ≠ .zero := ne_zero_of_lt hLU
        have h4 := hLB2 (oadd (ofSummands H) U) hHUF
          (by rw [D.hBe]; exact oadd_lt_oadd D.hHF D.hLF hUF hLU)
          (by
            have h5 := nsum_insert hNW
            rw [← hsHU, ofSummands_summands _ hHUF, ← hsT, ← hsW, ofSummands_summands _ hWF] at h5
            rw [h5]
            exact hWZ)
        rw [fund_oadd_pre D.hHN hUF hU0 hsU, D.hBe] at h4
        exact le_of_oadd_le D.hHF D.hLF (fund_wnf hUF WNF.zero) h4
    have hAW0 : Le (nsum B P) (fund W .zero) := by
      rw [hWe, fund_oadd_pre D.hHN hTF hT0 hge, D.hAe2]
      exact oadd_le_oadd D.hHF D.hTF (fund_wnf hTF WNF.zero) h3
    refine ⟨hAW0, ?_⟩
    have hAV := le_transY hAF hWf0F hVF hAW0 hW0V
    have hVκ := lt_transY hVF hWF (wnf_oadd D.hHF hκF) hVW hWκ
    obtain ⟨T', hT'F, hPT', hT'κ, hVe, hge'⟩ := between_pre D.hNκ D.hTF D.hTκ hVF (by rw [← D.hAe2]; exact hAV) hVκ
    have hPT'' := le_transY hPF D.hTF hT'F (le_oadd_left hPF D.hLF) hPT'
    obtain ⟨f, hf, hPf⟩ := D.S.front_ge hT'F hT'κ hPT''
    have hfV : f ∈ fr κ V := by rw [hVe]; exact fr_oadd_of_right D.hHF hT'F hf
    exact lt_of_le_of_ltY hPF (hT'F.of_mem_subs (fr_spec hf).1) hqV hPf (FWOrder.k2 hqV f hfV)
  -- `A ≤ V` か `L` が空
  have hor : Le (nsum B P) V ∨ L = [] := by
    by_cases hWκ : Lt W (oadd (ofSummands H) κ)
    · exact Or.inl (le_transY hAF hWf0F hVF (htail hWκ).1 hW0V)
    · rcases D.noskip_big hWF (le_of_not_ltY hWF (wnf_oadd D.hHF hκF) hWκ) hBW0 ⟨f₀, hf₀, hPf₀⟩ with h | h
      · exact Or.inl (le_transY hAF hWf0F hVF h hW0V)
      · exact Or.inr h
  have hkeyV : Lt P (.Psi .zero κ V) → Le (.Psi .zero κ (nsum B P)) (.Psi .zero κ V) := fun hPV =>
    D.key hy hqV (D.le_of_lt_psi hqV hVX hBV hor hPV) hPV
  rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
  · -- 素の近似
    refine le_transY hy hqV hw0F (hkeyV ?_) hle
    rcases le_transY hPF hf₀F hqV hPf₀ (hfrV f₀ hf₀) with e | h
    · exfalso
      -- `P = Ψ⁰_κ(V)` は閉包に反する
      have hlt := D.S.low0 hqV hVX fun f hf => by rw [e]; exact FWOrder.k2 hqV f hf
      rw [← e] at hlt
      exact Lt.irrefl _ hlt
    · exact h
  -- 種の挿入
  have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
  have hpn := fr_node hpm
  have hpp : isPrincipal p = true := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
  have hp0 : p ≠ .zero := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> intro e <;> cases e
  have hps : ¬ isSucc p = true := by
    rw [isSucc_principal hpp]
    rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> simp
  have hpκ : Lt p κ := (fr_spec hpm).2
  have hPp' : Le P p := le_transY hPF hf₀F hpF hPf₀ (hfp f₀ hf₀)
  have hpy : Lt p (.Psi .zero κ (nsum B P)) := hfrW p hpm
  have hcontra : Lt P (.Psi .zero κ V) → False := fun hPV =>
    not_lt_of_leY hy hqV (hkeyV hPV) (lt_transY hqV hpF hy hqp hpy)
  have hWκ : Le (oadd (ofSummands H) κ) W :=
    le_of_not_ltY hWF (wnf_oadd D.hHF hκF) fun h => hcontra (htail h).2
  have hsHκ : summands (oadd (ofSummands H) κ) = H ++ [κ] := by
    have h := summands_ofSummands _ (nfl_principal D.hNκ)
    rwa [eq_oadd_last (wnf_ofSummands D.hNκ) h] at h
  have hbigκ : ∀ u, u ∈ summands (oadd (ofSummands H) κ) → Lt p u := fun u hu => by
    rw [hsHκ] at hu
    refine lt_of_lt_of_leY hpF hκF (D.hNκ.1 u hu).1 hpκ ?_
    rcases List.mem_append.mp hu with h | h
    · exact D.hH u h
    · rw [List.mem_singleton.mp h]
      exact Or.inl rfl
  have hAκ : Lt (nsum B P) (oadd (ofSummands H) κ) := by
    rw [D.hAe2]
    exact oadd_lt_oadd D.hHF D.hTF hκF D.hTκ
  rcases ins_form_gen2 hw hpF hp0 hps hpκ with hall | ⟨HW, RW, LW, hsum, hpR, hLW, hform⟩
  · -- 全ての加数が `p` 以下：`W < κ`
    exfalso
    have hWκ' : Lt W κ := lt_prin_of_summands_le hWF hpF hpp hκF hκt.principal hpκ hall
    exact not_lt_of_leY hκF hWF (le_transY hκF (wnf_oadd D.hHF hκF) hWF (le_oadd_right D.hHF hκF) hWκ) hWκ'
  have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
  have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
  have hHRN := nfl_append_left hN2
  have hhiF := wnf_ofSummands hHRN
  have hRWN := hN.1 RW (List.mem_append_right _ List.mem_cons_self)
  have hHWF := wnf_ofSummands (nfl_append_left hHRN)
  have hhiW : Le (ofSummands (HW ++ [RW])) W := by
    rw [ofSummands_append_eq hHRN]
    exact top_le hWF hsum
  have hsHR : summands (ofSummands (HW ++ [RW])) = HW ++ [RW] := summands_ofSummands _ (nfl_principal hHRN)
  -- `A < HW ⊕ RW`
  have hlt : Lt (nsum B P) (ofSummands (HW ++ [RW])) := by
    refine lt_of_lt_of_leY hAF (wnf_oadd D.hHF hκF) hhiF hAκ ?_
    -- 閾値は `p` の後ろの最初の加数 `RW` と `κ` の小さい方
    have hWe : W = ofSummands ((HW ++ [RW]) ++ LW) := by
      rw [show (HW ++ [RW]) ++ LW = HW ++ RW :: LW by simp, ← hsum, ofSummands_summands _ hWF]
    refine big_le_init hκF (wnf_oadd D.hHF hκF) (fun u hu => ?_) LW (HW ++ [RW]) hN2
      (fun u hu => lt_of_le_of_ltY (hN.1 u (List.mem_append_right _ (List.mem_cons_of_mem _ hu))).1 hpF hκF (hLW u hu) hpκ)
      (by rw [← hWe]; exact hWκ)
    rw [hsHκ] at hu
    rcases List.mem_append.mp hu with h | h
    · exact D.hH u h
    · rw [List.mem_singleton.mp h]
      exact Or.inl rfl
  rcases hform with ⟨hC, hdead⟩ | ⟨q0, hra, hHRq⟩ | ⟨k, x, Q, hQ, hz, hkF, hxF, hRx, hkxR⟩
  · -- Mahlo 添字の種
    rw [hdead] at hins
    exact fseed_idx hw hs hW0 hpF hpκ hsum hpR hC hins hy hlt fun f hf =>
      le_transY (hAF.of_mem_subs (fr_spec hf).1) hPF hpF (D.hfrA f hf) hPp'
  · exfalso
    have hq0F := wnf_of_argR hκF hra
    rw [ofSummands_append_eq hHRN] at hlt
    exact not_lt_of_leY hq0F hAF (Or.inr (arg_lt_of_psi hy hra))
      (lt_of_lt_of_leY hAF (wnf_oadd hHWF hRWN.1) hq0F hlt hHRq)
  · have hBhi := hLB1 _ hhiF hlt (le_transY hhiF hWF hZF hhiW hWZ)
    rw [fund_of_summands_last HW hhiF hsHR] at hBhi
    have hAle := D.ins_le hHRN hpF hPp' hpR hpp hBhi hQ hkF hxF hRx hkxR
    rw [hins, hz] at hw0F hpw ⊢
    exact D.key hy hw0F hAle (lt_of_le_of_ltY hPF hpF hw0F hPp' hpw)

/-! ### 別の目標 -/

/-- 端 `k = Ψ^ζ_κ(c)`（`c ≥ A`、`c` の前線は `P` 未満）の底の列が種 `q`（`P ≤ q < k`）の挿入なら、
    その 0 番目は `Ψ^s_κ(e)`、`A ≤ e` -/
theorem ins_floor (D : SeedArg κ X₀ P B H L) {q c ζ : Tm} (hyF : WNF (.Psi .zero κ (nsum B P)))
    (hk : WNF (.Psi ζ κ c)) (ht0 : WNF (.Psi .zero κ c)) (hfrc : ∀ f, f ∈ fr κ c → Lt f P)
    (hAc : Le (nsum B P) c)
    (hLB1 : ∀ U, WNF U → Lt (nsum B P) U → Le U c → Le B (fund U .zero))
    (hqF : WNF q) (hqp : isPrincipal q = true) (hPq : Le P q) (hqT : Lt q (.Psi ζ κ c)) :
    ∃ s e, (insertAtM κ (info κ).fam (.Psi ζ κ c) q c (info c).sums).first = .Psi s κ e ∧
      Le (nsum B P) e := by
  have hκF := D.S.hκF
  have hκt := D.S.hκt
  have hPF := D.S.hPF
  have hPp := D.S.hPp
  have hPκ := D.S.hPκ
  have hPn := D.S.hPn
  have hΩ := D.S.hΩ
  have hK := D.S.hK
  have hmi := D.S.hmi
  have hAF := D.hAF
  have hcF := hk.psi.aF
  have hTκ : Lt (.Psi ζ κ c) κ := lt_psi_targetY hk
  have hqκ : Lt q κ := lt_transY hqF hk hκF hqT hTκ
  have hPA : P ∈ summands (nsum B P) := by
    rw [D.hAs]; exact List.mem_append_right _ List.mem_cons_self
  have hq1 : q ≠ .one := by
    intro e
    subst e
    rcases hPq with e' | h'
    · exact D.S.hP1 e'
    · exact D.S.hP0 (lt_oneY hPF h')
  -- `c` の加数は `P` 未満か `κ` 以上で、`P` ではない
  have hsplit : ∀ u, u ∈ summands c → Lt u P ∨ Le κ u := fun u hu =>
    summand_split_P hκF hPF hcF hPn hPκ hΩ hK hfrc hu
  have hneP : ∀ u, u ∈ summands c → u ≠ P := fun u hu e => by
    rcases hsplit u hu with h | h
    · rw [e] at h; exact Lt.irrefl _ h
    · rw [e] at h; exact not_lt_of_leY hκF hPF h hPκ
  have hAlt : Lt (nsum B P) c := by
    rcases hAc with e | h
    · exact absurd (e ▸ hPA) (fun h => hneP P h rfl)
    · exact h
  have hex : ∃ u, u ∈ summands c ∧ Le κ u := Classical.byContradiction fun hn => by
    have h : ∀ u, u ∈ summands c → Lt u P := fun u hu =>
      (hsplit u hu).resolve_right (fun h' => hn ⟨u, hu, h'⟩)
    have hcA : Lt c (nsum B P) :=
      lt_of_lt_of_leY hcF hPF hAF (lt_of_summands_lt hcF hPF hPp h) (summand_le hAF hPA)
    exact not_lt_of_leY hAF hcF hAc hcA
  -- 種 `q` で分ける
  have hsp : splitGtD q (info c).sums ≠ none := by
    intro h
    obtain ⟨u, hu, hκu⟩ := hex
    cases e : (info c).sums with
    | nil =>
      have := info_sums_fst c
      rw [e] at this
      rw [← this] at hu
      cases hu
    | cons y tl =>
      rw [e] at h
      have h1 := splitGtD_none_head h
      have hs : summands c = y.1 :: tl.map Prod.fst := by rw [← info_sums_fst c, e]; rfl
      have hN0 : NFL (y.1 :: tl.map Prod.fst) := by rw [← hs]; exact nfl_summands hcF
      have hu' : u ∈ y.1 :: tl.map Prod.fst := by rw [← hs]; exact hu
      have hyN := hN0.1 y.1 List.mem_cons_self
      have huy : Le u y.1 := nfl_le_head hN0 hu'
      have huF := (summands_WNF c hcF u hu).1
      have hqy : Lt q y.1 := lt_of_lt_of_leY hqF huF hyN.1 (lt_of_lt_of_leY hqF hκF huF hqκ hκu) huy
      rw [ltB_iff.mpr hqy] at h1
      cases h1
  obtain ⟨⟨pre2, R, r⟩, hspe⟩ := Option.ne_none_iff_exists'.mp hsp
  obtain ⟨hr, ⟨rest, hsc⟩, hqR⟩ := splitGtD_sums hcF ⟨[], by simp⟩ hspe
  subst hr
  have hNc : NFL (pre2 ++ R :: rest) := hsc ▸ nfl_summands hcF
  have hRN := hNc.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpre2N : NFL (pre2 ++ [R]) := nfl_append_left (l := pre2 ++ [R]) (by simpa using hNc)
  have hpre2F := wnf_ofSummands (nfl_append_left hpre2N)
  have hrest : ∀ s, s ∈ rest → Le s q :=
    splitGtD_rest_le hspe hNc (by rw [info_sums_fst]; exact hsc) hqF
  have hPR : Lt P R := lt_of_le_of_ltY hPF hqF hRN.1 hPq hqR
  have hlo : ∀ s, s ∈ rest → Lt s P := by
    intro s hs
    have hsm : s ∈ summands c := by rw [hsc]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
    have hsF := (summands_WNF c hcF s hsm).1
    rcases hsplit s hsm with h | h
    · exact h
    · exact absurd (lt_of_lt_of_leY hqF hκF hsF hqκ h) (not_lt_of_leY hsF hqF (hrest s hs))
  have hR1 : R ≠ .one := fun e => by
    rw [e] at hqR
    have := lt_oneY hqF hqR
    rw [this] at hqp
    cases hqp
  have harg : ∀ a, argR? κ = some a → Lt a (nsum B P) := fun a ha =>
    arg_lt_of_psi hyF ha
  -- 挿入の `mkApp` は塞がらない
  have hApR : Le (nsum B P) (ofSummands (pre2 ++ [R])) :=
    le_prefix_of_mem hAF hcF hPF hPA (by rw [hsc]; simp) hlo
      (fun u hu => hneP u (by
        rw [hsc]
        rcases List.mem_append.mp hu with h | h
        · exact List.mem_append_left _ h
        · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ List.mem_cons_self)) hAc
  have hmk : mkApp (.Psi ζ κ c) (.psi0 κ) pre2 R (info R).seq q .zero ≠ none := by
    intro h
    obtain ⟨a, rt, ha, hsa, hrtF, hRrt⟩ := mkApp_none_arg hκF rfl hqR hRN.1 h
    have haF := wnf_of_argR hκF ha
    have hae : a = oadd (ofSummands pre2) rt := by
      rw [eq_oadd_of_summands haF hsa, ofSummands_summands rt hrtF]
    have hpRe : ofSummands (pre2 ++ [R]) = oadd (ofSummands pre2) R := ofSummands_append_eq hpre2N
    have h1 : Le (nsum B P) a := by
      rw [hae]
      rw [hpRe] at hApR
      exact le_transY hAF (wnf_oadd hpre2F hRN.1) (wnf_oadd hpre2F hrtF) hApR
        (oadd_le_oadd hpre2F hRN.1 hrtF hRrt)
    exact not_lt_of_leY hAF haF h1 (harg a ha)
  by_cases hcond : (!ltB q (lastT (info c).sums) && idxOK κ q) = true
  · -- 塞がった挿入
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨hlB, hidx⟩ := hcond
    rw [insertAtM_dead hsp hlB hidx]
    have hc0 : c ≠ .zero := fun e => by
      rw [e] at hAlt
      exact not_lt_zero _ hAlt
    have hsumc := summands_pre_last hc0
    have hlm : lastT (info c).sums ∈ summands c := by
      rw [hsumc]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hlN := (nfl_summands hcF).1 _ hlm
    have hlq : Le (lastT (info c).sums) q :=
      le_of_not_ltY hqF hlN.1 (fun h => by rw [ltB_iff.mpr h] at hlB; cases hlB)
    have hlP : Lt (lastT (info c).sums) P := (hsplit _ hlm).resolve_right fun h =>
      not_lt_of_leY hlN.1 hqF hlq (lt_of_lt_of_leY hqF hκF hlN.1 hqκ h)
    have hApre : Le (nsum B P) (ofSummands (preT (info c).sums)) :=
      le_prefix_of_mem hAF hcF hPF hPA hsumc
        (fun u hu => by rw [List.mem_singleton.mp hu]; exact hlP)
        (fun u hu => hneP u (by rw [hsumc]; exact List.mem_append_left _ hu)) hAc
    have hmF : WNF (mi κ) := WFY.WNF.mi hκF
    have hqm : Lt q (mi κ) := by
      unfold idxOK at hidx
      rw [Bool.and_eq_true, mOfT_of_tgt hκt] at hidx
      exact ltB_iff.mp hidx.1
    have hκm : Le κ (mi κ) := le_of_not_ltY hmF hκF fun h =>
      not_lt_of_leY hmF hqF (le_transY hmF hPF hqF (hmi h) hPq) hqm
    by_cases hcs : isSucc c = true
    · have hd1 : (lastS (info c).sums).dom = .one := by
        rw [lastS_dom hcF hc0]
        exact (dom_eq_one_iff hcF).mpr hcs
      have hXF : WNF (pred c) := wnf_pred hcF
      have hAX : Le (nsum B P) (pred c) := le_pred hcF hcs hAF hAlt
      have hRc : R ∈ summands c := by rw [hsc]; exact List.mem_append_right _ List.mem_cons_self
      have hκR : Le κ R := (hsplit R hRc).resolve_left fun h => Lt.asymmY hRN.1 hPF h hPR
      have hRlt : Lt R c := by
        rcases summand_le hcF hRc with e | h
        · exfalso
          have hd := (dom_eq_one_iff hcF).mpr hcs
          rw [← e] at hd
          exact (dom_ne_of_principal hRN.1 hRN.2 hR1).2 hd
        · exact h
      have hκX : Le κ (pred c) := le_transY hκF hRN.1 hXF hκR (le_pred hcF hcs hRN.1 hRlt)
      have h1 : leB κ (mOfT κ) = true := by
        rw [mOfT_of_tgt hκt]
        exact leB_iff.mpr (ne_gt_of_le hκm)
      have h2 : leB κ (pred c) = true := leB_iff.mpr (ne_gt_of_le hκX)
      have h3 : validR κ (pred c) = true := validR_of fun a ha =>
        lt_of_lt_of_leY (wnf_of_argR hκF ha) hAF hXF (harg a ha) hAX
      obtain ⟨preM, R', rest', hspM, hqR', hsumM⟩ := split_mi hκF hκt hqF hqκ hκm
      have hspM' : splitGtD q (info κ).fam.mdl = some (preM, R', (info R').seq) := by
        rw [fam_mdl hκt]
        exact hspM
      rw [deadSeqM_succ hidx hd1 h1 h2 h3 hspM']
      have hNM : NFL (preM ++ R' :: rest') := hsumM ▸ nfl_summands hmF
      have hRN' := hNM.1 R' (List.mem_append_right _ List.mem_cons_self)
      have hpreMF : WNF (ofSummands preM) := wnf_ofSummands (nfl_append_left hNM)
      have hR1' : R' ≠ .one := fun e => by
        rw [e] at hqR'
        have := lt_oneY hqF hqR'
        rw [this] at hqp
        cases hqp
      obtain ⟨ι, hfirst, -⟩ := app_idx_first (ceil := .Psi ζ κ c) (π := κ) (X := pred c)
        hpreMF hRN'.1 hRN'.2 hR1' hqF hqT hk
      exact ⟨ι, pred c, hfirst, hAX⟩
    · have hd1' : (lastS (info c).sums).dom ≠ .one := by
        rw [lastS_dom hcF hc0]
        exact fun h => hcs ((dom_eq_one_iff hcF).mp h)
      have hlast : lastS (info c).sums = (info (lastT (info c).sums)).seq := lastS_coh (coh_sums c)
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
      have hlT : Lt (lastT (info c).sums) (.Psi ζ κ c) :=
        lt_transY hlN.1 hqF hk (lt_of_lt_of_leY hlN.1 hPF hqF hlP hPq) hqT
      cases hm : mkApp (.Psi ζ κ c) (.mahlo q κ) (preT (info c).sums)
          (lastT (info c).sums) (lastS (info c).sums) .zero .zero with
      | none =>
        exfalso
        exact (mkApp_none (rest := []) rfl ht0 hsumc (zero_lt hl0) hm).2 rfl
      | some s =>
        rw [deadSeqM_lim hidx hd1' hm]
        rw [hlast] at hm
        obtain ⟨k, hfirst, hkF, -⟩ := app_first_mahloD ht0 hsumc hl1 hlT hk hm
        have hpreTN : NFL (preT (info c).sums) := nfl_append_left (by rw [← hsumc]; exact nfl_summands hcF)
        have hpreTF := wnf_ofSummands hpreTN
        have hl0F := fund_wnf hlN.1 WNF.zero
        exact ⟨q, _, hfirst, le_transY hAF hpreTF (wnf_oadd hpreTF (wnf_oadd hkF hl0F)) hApre
          (le_oadd_left hpreTF (wnf_oadd hkF hl0F))⟩
  · -- 挿入の `mkApp`
    obtain ⟨s, hm⟩ := Option.ne_none_iff_exists'.mp hmk
    have hins : insertAtM κ (info κ).fam (.Psi ζ κ c) q c (info c).sums = s := by
      rw [insertAtM, hspe]
      dsimp only
      rw [ite_eq_right hcond, hm]
    rw [hins]
    have S : SeedHyp κ c q R := ⟨hqF, hqR, hqκ, by simp [isSucc, summands_principal hqp, hq1]⟩
    have hcK : ∀ m, 1 ≤ m → Le (.Psi ζ κ c) (.K m) → Le κ (.K m) := fun m hm hTK =>
      le_of_not_ltY (WNF.K' hm) hκF fun hlt => by
        have h1 := hK m (WNF.K' hm) hlt
        exact not_lt_of_leY hk hqF (le_transY hk (WNF.K' hm) hqF hTK (le_transY (WNF.K' hm) hPF hqF h1 hPq)) hqT
    obtain ⟨k, x, Q, hQ, hfirst, hkF, hxF', hRx, hkxR⟩ := app_first_genC ht0 hsc S hR1 hk hcK hm
    -- `A < pre2 ⊕ R`
    have hhiF := wnf_ofSummands hpre2N
    have hhi : Lt (nsum B P) (ofSummands (pre2 ++ [R])) := by
      rcases hApR with e | h
      · exfalso
        have h5 : P ∈ pre2 ++ [R] := by
          rw [← summands_ofSummands _ (nfl_principal hpre2N), ← e]; exact hPA
        refine hneP P ?_ rfl
        rw [hsc]
        rcases List.mem_append.mp h5 with h | h
        · exact List.mem_append_left _ h
        · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ List.mem_cons_self
      · exact h
    have hhic : Le (ofSummands (pre2 ++ [R])) c := by
      rw [ofSummands_append_eq hpre2N]
      exact top_le hcF hsc
    have hBhi := hLB1 _ hhiF hhi hhic
    rw [fund_of_summands_last pre2 hhiF (summands_ofSummands _ (nfl_principal hpre2N))] at hBhi
    exact ⟨.zero, _, hfirst, D.ins_le hpre2N hqF hPq hqR hqp hBhi hQ hkF hxF' hRx hkxR⟩

/-- 鎖の目標への崩壊は `P` と `y` を越える（端の添字に `P` 以上の前線がある） -/
theorem push (D : SeedArg κ X₀ P B H L) (hy : WNF (.Psi .zero κ (nsum B P))) {ζ₀ c₀ f : Tm}
    (hAc : Le (nsum B P) c₀) (hf : f ∈ fr κ ζ₀) (hPf : Le P f)
    (hyk : Lt (.Psi .zero κ (nsum B P)) (.Psi ζ₀ κ c₀)) {A' y' : Tm} {τ : Tm}
    (h : MChainZ κ A' .zero y' ζ₀ c₀ τ) :
    WNF τ → Lt f τ ∧ Lt (.Psi .zero κ (nsum B P)) τ ∧
      ∀ s g, WNF (.Psi s τ g) → Lt (.Psi .zero κ (nsum B P)) (.Psi s τ g) := by
  have hκF := D.S.hκF
  have hkF : WNF (.Psi ζ₀ κ c₀) := h.top_info.2.1
  have hζF := hkF.psi.xiF
  have hfF := hζF.of_mem_subs (fr_spec hf).1
  have key : ∀ τ, MChainZ κ A' .zero y' ζ₀ c₀ τ → Lt f τ → Lt (.Psi .zero κ (nsum B P)) τ →
      ∀ s g, WNF (.Psi s τ g) → Lt f (.Psi s τ g) ∧ Lt (.Psi .zero κ (nsum B P)) (.Psi s τ g) := by
    intro τ hch hfτ hyτ s g hv
    have hτF := hv.psi.piF
    have hgF := hv.psi.aF
    have hτC : inC τ g (.Psi s τ g) = true := inC_tgt_of_k2t hv fun u hu => FWOrder.k2t hv u hu
    obtain ⟨hkC, hvk⟩ := chainZ_comp hch hτF g _ hv (lt_psi_targetY hv) hτC
    have hvκ := lt_transY hv hkF hκF hvk (lt_psi_targetY hkF)
    rcases inC_psi_iff.mp hkC with h' | ⟨hκC, hζC, -, hcg⟩
    · exact absurd h' (Lt.asymmY hv hkF hvk)
    · have hfv : Lt f (.Psi s τ g) := by
        refine coll_psiY hv f hfF (fr_of_inC ζ₀ (fun w hw hn hlt => ?_) hζC f hf) hfτ
        exact hn (lt_transY (hζF.of_mem_subs hw) hv hκF hlt hvκ)
      have hPv := lt_of_le_of_ltY D.S.hPF hfF hv hPf hfv
      have hAg := lt_of_le_of_ltY D.hAF hkF.psi.aF hgF hAc hcg
      refine ⟨hfv, coll_psiY hv _ hy (inC_psi_iff.mpr (Or.inr ⟨hκC, inC_zero _ _, ?_, hAg⟩)) hyτ⟩
      exact inC_of_fr_lt D.hAF hκF hv D.hAF hgF hy.psi.Ca (Or.inr hvκ) (Or.inr hAg) fun u hu =>
        lt_of_le_of_ltY (D.hAF.of_mem_subs (fr_spec hu).1) D.S.hPF hv (D.hfrA u hu) hPv
  induction h with
  | top h0 h1 h2 h3 h4 =>
    intro _
    have h5 := FWOrder.k2s hkF f hf
    exact ⟨h5, hyk, fun s g hv => (key _ (MChainZ.top h0 h1 h2 h3 h4) h5 hyk s g hv).2⟩
  | @step ζ τ' c h0 h1 hch ih =>
    intro hτ
    obtain ⟨h2, h3, -⟩ := ih hτ.psi.piF
    obtain ⟨h4, h5⟩ := key _ hch h2 h3 _ _ hτ
    exact ⟨h4, h5, fun s g hv => (key _ (MChainZ.step h0 h1 hch) h4 h5 s g hv).2⟩

/-- 端の節点 `k = Ψ^{ζ₀}_κ(c₀)` への崩壊の底 -/
theorem base (D : SeedArg κ X₀ P B H L) (hy : WNF (.Psi .zero κ (nsum B P))) {ζ₀ c₀ a f : Tm}
    (hw : WNF (.Psi .zero (.Psi ζ₀ κ c₀) a)) (hs : isSucc a = true)
    (hv : validR (.Psi ζ₀ κ c₀) (pred a) = false) (hcX : Lt c₀ X₀)
    (hAc : Le (nsum B P) c₀) (hfrc : ∀ f, f ∈ fr κ c₀ → Lt f P) (hf : f ∈ fr κ ζ₀) (hPf : Le P f)
    (hLB1 : ∀ U, WNF U → Lt (nsum B P) U → Le U c₀ → Le B (fund U .zero)) :
    Le (.Psi .zero κ (nsum B P)) (fund (.Psi .zero (.Psi ζ₀ κ c₀) a) .zero) := by
  have hκF := D.S.hκF
  have hPF := D.S.hPF
  have hk : WNF (.Psi ζ₀ κ c₀) := hw.psi.piF
  have hζF : WNF ζ₀ := hk.psi.xiF
  have hkκ := lt_psi_targetY hk
  have hwF0 := fund_wnf hw WNF.zero
  have hζ0 : ζ₀ ≠ .zero := fun e => by rw [e] at hf; simp [fr] at hf
  have hζ1 : ζ₀ ≠ .one := fun e => by rw [e] at hf; simp [fr] at hf
  have hfF := hζF.of_mem_subs (fr_spec hf).1
  have hfk : Lt f (.Psi ζ₀ κ c₀) := FWOrder.k2s hk f hf
  have hfkk : f ∈ fr (.Psi ζ₀ κ c₀) (.Psi ζ₀ κ c₀) :=
    fr_psi_self (Or.inl rfl) (fr_of_fr hκF hk (Or.inr hkκ) hζF hf hfk)
  obtain ⟨p, hp⟩ : ∃ p, maxL (frB (.Psi ζ₀ κ c₀) (.Psi ζ₀ κ c₀)) = some p := by
    cases hmx : maxL (frB (.Psi ζ₀ κ c₀) (.Psi ζ₀ κ c₀)) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have := maxL_none hmx
      rw [← frB_eq_fr, this] at hfkk
      cases hfkk
  obtain ⟨-, hpm, hpmax⟩ := maxL_frt hw hp
  have hpF : WNF p := hk.of_mem_subs (fr_spec hpm).1
  have hpn := fr_node hpm
  have hpp : isPrincipal p = true := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
  have hp1 : p ≠ .one := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> intro e <;> cases e
  have hpk : Lt p (.Psi ζ₀ κ c₀) := (fr_spec hpm).2
  have hPp : Le P p := le_transY hPF hfF hpF hPf (hpmax f hfkk)
  have hpw : Lt p (.Psi .zero (.Psi ζ₀ κ c₀) a) := FWOrder.k2t hw p hpm
  have hpsub : p ∈ subs (.Psi .zero (.Psi ζ₀ κ c₀) a) := subs_psi_p (fr_spec hpm).1
  have hpne : p ≠ .Psi .zero (.Psi ζ₀ κ c₀) a := fun e => by
    rw [← e] at hpw
    exact Lt.irrefl _ hpw
  -- `P ≤ p < w[0]`
  have hdw := dom_psi0_ne hw
  have hpw0 := gap_first hw rfl hdw.1 hdw.2 hpsub hpne hpw
  have hPw0 := lt_of_le_of_ltY hPF hpF hwF0 hPp hpw0
  obtain ⟨hcanF, hcanle⟩ := mcanon_le_fund0 hw
  have ht0 : WNF (.Psi .zero κ c₀) := (fund0_ge_floor hw).1
  by_cases hsζ : isSucc ζ₀ = true
  · -- 後者：定数の種 `Ψ^{ζ₀ - 1}_κ(c₀)`
    have e : mcanon (.Psi ζ₀ κ c₀) κ c₀ ζ₀ = .Psi (pred ζ₀) κ c₀ := by
      unfold mcanon
      rw [ite_eq_right hζ1, ite_eq_left hsζ]
    rw [e] at hcanF hcanle
    have hfp : f ∈ fr κ (pred ζ₀) := by
      rw [← fr_succT κ (pred ζ₀), succT_pred hζF hsζ]
      exact hf
    exact le_transY hy hcanF hwF0
      (D.key hy hcanF hAc (lt_of_le_of_ltY hPF hfF hcanF hPf (FWOrder.k2s hcanF f hfp))) hcanle
  · -- 極限
    have hcane := mcanon_lim (ρ := .Psi ζ₀ κ c₀) (π := κ) (A := c₀) hζF hζ0 hζ1 hsζ
    have hcane' := hcane
    rw [hcane] at hcanF hcanle
    by_cases hPv : Lt P (.Psi (fund ζ₀ .zero) κ c₀)
    · exact le_transY hy hcanF hwF0 (D.key hy hcanF hAc hPv) hcanle
    · -- 素の 0 番目が種未満
      have hvP : Lt (.Psi (fund ζ₀ .zero) κ c₀) P := by
        rcases le_of_not_ltY hPF hcanF hPv with e | h
        · have h := D.S.low hcanF hcX (fun f hf => by rw [← e]; exact FWOrder.k2s hcanF f hf) hfrc
          exact h
        · exact h
      have hvp := lt_of_lt_of_leY hcanF hPF hpF hvP hPp
      have hfl : fund (.Psi .zero (.Psi ζ₀ κ c₀) a) .zero =
          (match splitGtD p (info ζ₀).sums with
          | some (pre, R, r) =>
            match mkApp (.Psi ζ₀ κ c₀) (.idx κ c₀) pre R r p .zero with
            | some s => s
            | none => insertAtM κ (info κ).fam (.Psi ζ₀ κ c₀) p c₀ (info c₀).sums
          | none => insertAtM κ (info κ).fam (.Psi ζ₀ κ c₀) p c₀ (info c₀).sums).first := by
        rw [fund_psi0_first hw, cs_floor hw hs hv, hp]
        have e1 : (info (.Psi ζ₀ κ c₀)).fam =
          .psi ζ₀ (info ζ₀).sums κ (info κ).fam c₀ (info c₀).sums := rfl
        have hs0 : ((mkApp (.Psi ζ₀ κ c₀) (.idx κ c₀) (preT (info ζ₀).sums) (lastT (info ζ₀).sums)
            (lastS (info ζ₀).sums) .zero .zero).getD .none).first = .Psi (fund ζ₀ .zero) κ c₀ := by
          rw [← hcane']
          unfold mcanon s0Of
          rw [ite_eq_right hζ1, ite_eq_right hsζ]
        have hb1 : ltB p (.Psi (fund ζ₀ .zero) κ c₀) = false :=
          Bool.eq_false_iff.mpr fun h => Lt.asymmY hpF hcanF (ltB_iff.mp h) hvp
        have hb2 : Tm.Psi (fund ζ₀ .zero) κ c₀ ≠ p := fun e => by
          rw [e] at hvp
          exact Lt.irrefl _ hvp
        rw [e1]
        unfold famSeq mahloSeq
        rw [ite_eq_right hζ1, ite_eq_right hsζ]
        dsimp only
        rw [hs0, hb1, ite_eq_right (by simp), ite_eq_right hb2]
        cases splitGtD p (info ζ₀).sums with
        | none => rfl
        | some t =>
          obtain ⟨t1, t2, t3⟩ := t
          dsimp only
          cases mkApp (.Psi ζ₀ κ c₀) (.idx κ c₀) t1 t2 t3 p .zero <;> rfl
      cases hsp : splitGtD p (info ζ₀).sums with
      | none =>
        rw [hsp] at hfl
        dsimp only at hfl
        obtain ⟨s, e, hse, hAe⟩ := D.ins_floor hy hk ht0 hfrc hAc hLB1 hpF hpp hPp hpk
        rw [hfl, hse] at hwF0 hPw0 ⊢
        exact D.key hy hwF0 hAe hPw0
      | some t =>
        obtain ⟨pre', R, r⟩ := t
        obtain ⟨hr', ⟨rest', hsum'⟩, hpR⟩ := splitGtD_sums hζF ⟨[], by simp⟩ hsp
        subst hr'
        rw [hsp] at hfl
        dsimp only at hfl
        rw [mkApp_idx (Or.inr (ltB_iff.mpr hpR))] at hfl
        dsimp only at hfl
        have hNζ : NFL (pre' ++ R :: rest') := hsum' ▸ nfl_summands hζF
        have hRN := hNζ.1 R (List.mem_append_right _ List.mem_cons_self)
        have hR1 : R ≠ .one := fun e => by
          rw [e] at hpR
          have h3 := lt_oneY hpF hpR
          rw [h3] at hpp
          cases hpp
        obtain ⟨hRd0, hRd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
        obtain ⟨z', hz'e, -⟩ := idx_first_ge (τ := κ) (Y := c₀) (ceil := .Psi ζ₀ κ c₀)
          (wnf_ofSummands (nfl_append_left hNζ)) hRN.1 hRd0 hRd1 hpF hk hpk
        rw [hfl, hz'e] at hwF0 hPw0 ⊢
        exact D.key hy hwF0 hAc hPw0

/-- 別の目標の極小な崩壊 `w = Ψ⁰_ρ(a)`（`ρ ≠ κ`、`y < w ≤ y'`）は `y ≤ w[0]` -/
theorem other (D : SeedArg κ X₀ P B H L) {Z' : Tm} (hy : WNF (.Psi .zero κ (nsum B P)))
    (hy' : WNF (.Psi .zero κ Z')) (hZX : Lt Z' X₀)
    (hfrZ : ∀ f, f ∈ fr κ Z' → Le f (.Psi .zero κ (nsum B P)))
    (hLB1 : ∀ U, WNF U → Lt (nsum B P) U → Le U Z' → Le B (fund U .zero))
    {ρ a : Tm} (hw : WNF (.Psi .zero ρ a)) (hρκ : ρ ≠ κ)
    (h1 : Lt (.Psi .zero κ (nsum B P)) (.Psi .zero ρ a)) (h2 : Le (.Psi .zero ρ a) (.Psi .zero κ Z'))
    (hmin : MinOver (.Psi .zero κ (nsum B P)) (.Psi .zero ρ a)) :
    Le (.Psi .zero κ (nsum B P)) (fund (.Psi .zero ρ a) .zero) := by
  have hκF := D.S.hκF
  have hZF := hy'.psi.aF
  have hAF := D.hAF
  have hρF := hw.psi.piF
  have haF := hw.psi.aF
  have hy'κ : Lt (.Psi .zero κ Z') κ := lt_psi_targetY hy'
  have hwκ : Lt (.Psi .zero ρ a) κ := lt_of_le_of_ltY hw hy' hκF h2 hy'κ
  obtain ⟨hyρ, hρκ', hminρ⟩ := min_tgt hy hw hρκ h1 hwκ hmin
  have hπ : ∀ c, κ ≠ .Om c := by
    intro c e
    obtain ⟨c₀, hch⟩ := chain_of_min hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρκ' hminρ
    exact chain_absurd (by rw [e]; rfl) hch hρF
  obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hy hπ (idxC4_gen hy) _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρκ' hminρ
  obtain ⟨-, hk, hyk, hc, hfrc⟩ := hch.top_info
  obtain ⟨hAc', -, hineq⟩ := chain_ineq hch.toM
  obtain ⟨hq, hle⟩ := hineq a hw
  obtain ⟨hc0F, hc0a⟩ := chain_arg hch.toM _ _ hw
  have hf := fund_wnf hw WNF.zero
  -- `y'` は引数が `Z'` を越える崩壊の閉包に入る
  have hz : ∀ s σ' g, WNF (.Psi s σ' g) → Lt Z' g → Lt (.Psi .zero κ (nsum B P)) (.Psi s σ' g) →
      Lt (.Psi s σ' g) κ → inC (.Psi .zero κ Z') g (.Psi s σ' g) = true := by
    intro s σ' g hdF hZg hyd hdκ
    have hgF := hdF.psi.aF
    refine inC_psi_iff.mpr (Or.inr ⟨?_, inC_zero _ _, ?_, hZg⟩)
    · exact inC_of_fr_lt hκF hκF hdF hZF hgF hy'.psi.Cpi (Or.inr hdκ) (Or.inr hZg)
        fun f hf => lt_transY (hκF.of_mem_subs (fr_spec hf).1) hy hdF (FWOrder.k2t hy f hf) hyd
    · exact inC_of_fr_lt hZF hκF hdF hZF hgF hy'.psi.Ca (Or.inr hdκ) (Or.inr hZg)
        fun f hf => lt_of_le_of_ltY (hZF.of_mem_subs (fr_spec hf).1) hy hdF (hfrZ f hf) hyd
  have hcZ : Lt c₀ Z' := by
    refine Classical.byContradiction fun hn => ?_
    have hZc : Le Z' c₀ := le_of_not_ltY hc0F hZF hn
    have hzρ := chain_push hy hZF hy' hy'κ hz (fun ζ hζ hζF => psi0_lt_idx hy' hζF hζ) hch.toM hρF hyρ hρκ' hZc
    have hZa : Lt Z' a := lt_of_le_of_ltY hZF hc0F haF hZc hc0a
    exact not_lt_of_leY hw hy' h2 (coll_psiY hw _ hy' (hz .zero ρ a hw hZa h1 hwκ) hzρ)
  have hcX := lt_transY hc0F hZF D.S.hXF hcZ hZX
  by_cases hex : ∃ f, f ∈ fr κ c₀ ∧ Le P f
  · -- `c₀` に種以上の前線：`y ≤ Ψ⁰_κ(c₀) ≤ w[0]`
    obtain ⟨f, hfm, hPf⟩ := hex
    exact le_transY hy hq hf (D.key hy hq hAc' (lt_of_le_of_ltY D.S.hPF (hc0F.of_mem_subs (fr_spec hfm).1) hq hPf
      (FWOrder.k2 hq f hfm))) hle
  have hfrc' : ∀ f, f ∈ fr κ c₀ → Lt f P := fun f hfm => Classical.byContradiction fun hn =>
    hex ⟨f, hfm, le_of_not_ltY (hc0F.of_mem_subs (fr_spec hfm).1) D.S.hPF hn⟩
  have hPy : Lt P (.Psi .zero κ (nsum B P)) :=
    FWOrder.k2 hy _ (fr_nsum_of_right D.hBF D.S.hPF (mem_fr_self D.S.hPn D.S.hPκ))
  -- 端の添字に種以上の前線
  obtain ⟨f, hfm, hPf⟩ : ∃ f, f ∈ fr κ ζ₀ ∧ Le P f := by
    refine Classical.byContradiction fun hn => ?_
    have h3 := D.S.low hk hcX (fun f hfm => Classical.byContradiction fun hn' =>
      hn ⟨f, hfm, le_of_not_ltY (hk.psi.xiF.of_mem_subs (fr_spec hfm).1) D.S.hPF hn'⟩) hfrc'
    exact Lt.asymmY hk D.S.hPF h3 (lt_transY D.S.hPF hy hk hPy hyk)
  have hpush := fun τ (h : MChainZ κ (nsum B P) .zero (.Psi .zero κ (nsum B P)) ζ₀ c₀ τ) (hτ : WNF τ) =>
    (D.push hy hAc' hfm hPf hyk h hτ).2.2
  have ha0 : a ≠ .zero := ne_zero_of_lt hc0a
  by_cases hs : isSucc a = true
  · by_cases hv : validR ρ (pred a) = true
    · obtain ⟨hq', hle'⟩ := zside_succ_gen hw hs hv
      exact le_transY hy hq' hf (Or.inr (hpush _ hch hρF _ _ hq')) hle'
    · have hv' : validR ρ (pred a) = false := by simpa using hv
      cases hch with
      | top h0 _ _ _ _ =>
        exact D.base hy hw hs hv' hcX hAc' hfrc' hfm hPf fun U hU hAU hUc =>
          hLB1 U hU hAU (le_transY hU hc0F hZF hUc (Or.inr hcZ))
      | @step ζ τ' c h0 _ hch' =>
        obtain ⟨hb, hle⟩ := fund0_ge_floor hw
        exact le_transY hy hb hf (Or.inr (hpush _ hch' hρF.psi.piF _ _ hb)) hle
  · have hm := mkApp_plain_ne_none haF ha0 hw.psi (ceil := ρ) (r := lastS (info a).sums)
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp hm
    obtain ⟨hs0F, A', hA'⟩ := plain_first_wnf hw ha0 hs hs0
    have hle := plain_le_first hw ha0 hs hs0
    rw [hA'] at hs0F hle
    exact le_transY hy hs0F hf (Or.inr (hpush _ hch hρF _ _ hs0F)) hle

/-- 種つきの `Ψ⁰` 型の段 -/
theorem step (D : SeedArg κ X₀ P B H L) {Z' : Tm} (hy : WNF (.Psi .zero κ (nsum B P)))
    (hy' : WNF (.Psi .zero κ Z')) (hZX : Lt Z' X₀)
    (hfrZ : ∀ f, f ∈ fr κ Z' → Le f (.Psi .zero κ (nsum B P)))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt P u → Lt u (.Psi .zero κ (nsum B P)) → Lt P (fund u .zero))
    (hLB1 : ∀ U, WNF U → Lt (nsum B P) U → Le U Z' → Le B (fund U .zero))
    (hLB2 : ∀ U, WNF U → Lt B U → Le (nsum U P) Z' → Le B (fund U .zero))
    (hR : RegLB (.Psi .zero κ (nsum B P)) (.Psi .zero κ Z')) :
    LBI (.Psi .zero κ (nsum B P)) (.Psi .zero κ Z') :=
  lbi_psi_reduce_abs hy hy' (lt_psi_targetY hy') hR
    (fun _ _ hw hρ h1 h2 hmin => D.other hy hy' hZX hfrZ hLB1 hw hρ h1 h2 hmin)
    fun _ hw h1 h2 hmin => D.same hy hy' hZX hfrZ hret hLB1 hLB2 hw h1 h2 hmin

end SeedArg

end RTKA.Fund
