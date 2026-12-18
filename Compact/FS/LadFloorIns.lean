import Compact.FS.LadFSeedC

/-! 別の目標 `κ` の ψ0 の塔の列の床の葉（`FSeedFloor2`・`FSeedCFloor2`）の核：
`A_n = pre ⊕ (x_n # P) ≤ c < A_{n+1}`、`c = pre ⊕ c'` の加数の比較。 -/

namespace RTKA.Fund

open Tm W

/-- 主要項 `x` が `P` 以上なら `x # P = x ⊕ P` -/
theorem nsum_eq_oadd_of_ge {x P : Tm} (hx : WNF x) (hxp : isPrincipal x = true) (hP : WNF P)
    (hPx : Le P x) : nsum x P = oadd x P := by
  refine nf_eq_of_perm (wnf_nsum hx hP) (wnf_oadd hx hP) ?_
  rw [summands_nsum hx hP, summands_principal hxp]
  have e2 : summands (oadd (ofSummands [x]) P) = [x] ++ summands P :=
    summands_oadd_le (nfl_of_wnf_principal hx hxp) hP
      (fun s hs u hu => by
        rw [List.mem_singleton] at hs
        rw [hs]
        exact le_transY (summands_WNF P hP u hu).1 hP hx (summand_le hP hu) hPx)
  rw [show ofSummands [x] = x from rfl] at e2
  rw [e2]
  exact merge_perm _ _

/-- `ofSummands (pre ++ M) = pre ⊕ ofSummands M` -/
theorem ofSummands_append_eq {pre M : List Tm} (hN : NFL (pre ++ M)) :
    ofSummands (pre ++ M) = oadd (ofSummands pre) (ofSummands M) := by
  have h := oadd_assoc_pre hN WNF.zero (fun s _ u hu => by simp [summands] at hu)
  rw [oadd_zero, oadd_zero] at h
  exact h.symm

/-- `c'` の段の比較：`x_n # P ≤ c' < x_{n+1} # P`、`c' = H ⊕ R ⊕ lo`（`H`・`R` は `P` より大きく、`lo` は `P` 未満）、
    `LBI(x_n, x_{n+1})`、`E` は `R[0]` 以下の `y` について `y # P` 以上なら、`x_n # P ≤ H ⊕ E` -/
theorem floor_lex {xn xn1 P E R c' : Tm} {H lo : List Tm}
    (hxF : WNF xn) (hxp : xn = .zero ∨ isPrincipal xn = true) (hx1F : WNF xn1)
    (hPF : WNF P) (hPp : isPrincipal P = true)
    (hc'F : WNF c') (hsc : summands c' = H ++ R :: lo)
    (hHR : ∀ s, s ∈ H ++ [R] → Lt P s) (hlo : ∀ s, s ∈ lo → Lt s P)
    (h1 : Le (nsum xn P) c') (h2 : Lt c' (nsum xn1 P)) (hL : LBI xn xn1)
    (hEF : WNF E) (hE : ∀ y, WNF y → Le y (fund R .zero) → Le (nsum y P) E) :
    Le (nsum xn P) (oadd (ofSummands H) E) := by
  have hN : NFL (H ++ R :: lo) := hsc ▸ nfl_summands hc'F
  have hHN := nfl_append_left hN
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hHF := wnf_ofSummands hHN
  have hAF := wnf_nsum hxF hPF
  have hA1F := wnf_nsum hx1F hPF
  have hPR : Lt P R := hHR R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hloF : WNF (ofSummands lo) := wnf_ofSummands (by
    have h := hN
    rw [show H ++ R :: lo = (H ++ [R]) ++ lo by simp] at h
    exact nfl_append_right h)
  cases H with
  | nil =>
    have hRc : Le R c' := summand_le hc'F (by rw [hsc]; exact List.mem_cons_self)
    have hRx1 : Le R xn1 := le_of_not_ltY hx1F hRN.1 fun h => by
      have h3 : Lt (nsum xn1 P) R := nsum_lt_prin hx1F hPF hRN.2 h hPR
      exact Lt.asymmY hc'F hA1F h2 (lt_of_lt_of_leY hA1F hRN.1 hc'F h3 hRc)
    have hxR : Lt xn R := by
      rcases hxp with e | hxp
      · rw [e]; exact zero_lt (fun e => by have := hRN.2; rw [e] at this; cases this)
      · rcases triY hxF hRN.1 with h | h | h
        · exact h
        · exfalso
          subst h
          have hc'e : c' = oadd (ofSummands [xn]) (ofSummands lo) := by
            rw [← ofSummands_append_eq (by simpa using hN), ← ofSummands_summands c' hc'F, hsc]
            rfl
          have hlt : Lt c' (nsum xn P) := by
            rw [hc'e, nsum_eq_oadd_of_ge hxF hxp hPF (Or.inr hPR)]
            exact oadd_lt_oadd hxF hloF hPF (lt_of_summands_lt hloF hPF hPp fun u hu => by
              rw [summands_ofSummands _ (nfl_principal (nfl_append_right (by simpa using hN : NFL ([xn] ++ lo))))] at hu
              exact hlo u hu)
          exact not_lt_of_leY hAF hc'F h1 hlt
        · exfalso
          have hlt : Lt c' xn := lt_prin_of_head hsc hxp hRN.2 h
          exact not_lt_of_leY hAF hc'F h1 (lt_of_lt_of_leY hc'F hxF hAF hlt (le_nsum_left hxF hPF))
    have hx0 : Le xn (fund R .zero) := hL R hRN.1 hxR hRx1
    have h3 := hE xn hxF hx0
    show Le (nsum xn P) (oadd .zero E)
    rw [zero_oadd hEF]
    exact h3
  | cons h0 H2 =>
    have hh0 := hN.1 h0 List.mem_cons_self
    have hPh0 : Lt P h0 := hHR h0 List.mem_cons_self
    have hh0e : Le h0 (oadd (ofSummands (h0 :: H2)) E) :=
      le_transY hh0.1 hHF (wnf_oadd hHF hEF)
        (summand_le hHF (by rw [summands_ofSummands _ (nfl_principal hHN)]; exact List.mem_cons_self))
        (le_oadd_left hHF hEF)
    have hlt0 : ∀ x, WNF x → Lt x h0 → Le (nsum x P) (oadd (ofSummands (h0 :: H2)) E) := fun x hx hxh =>
      Or.inr (lt_of_lt_of_leY (wnf_nsum hx hPF) hh0.1 (wnf_oadd hHF hEF)
        (nsum_lt_prin hx hPF hh0.2 hxh hPh0) hh0e)
    rcases hxp with e | hxp
    · rw [e]
      exact hlt0 .zero WNF.zero (zero_lt (fun e => by have := hh0.2; rw [e] at this; cases this))
    rcases triY hxF hh0.1 with h | h | h
    · exact hlt0 xn hxF h
    · subst h
      have hPx : Le P xn := Or.inr hPh0
      rw [nsum_eq_oadd_of_ge hxF hxp hPF hPx]
      cases H2 with
      | nil =>
        show Le (oadd xn P) (oadd xn E)
        have h3 := hE .zero WNF.zero (zero_le _)
        rw [zero_nsum P hPF] at h3
        exact oadd_le_oadd hxF hPF hEF h3
      | cons h1' H3 =>
        have hN2 : NFL (h1' :: H3) := nfl_append_right (by simpa using hHN : NFL ([xn] ++ h1' :: H3))
        have hH3F := wnf_ofSummands hN2
        have hh1 := hN2.1 h1' List.mem_cons_self
        have hPh1 : Lt P h1' := hHR h1' (by simp)
        have hP3 : Lt P (ofSummands (h1' :: H3)) := lt_of_lt_of_leY hPF hh1.1 hH3F hPh1
          (summand_le hH3F (by rw [summands_ofSummands _ (nfl_principal hN2)]; exact List.mem_cons_self))
        have hlt : Lt (oadd xn P) (ofSummands (xn :: h1' :: H3)) := by
          rw [show xn :: h1' :: H3 = [xn] ++ (h1' :: H3) from rfl, ofSummands_append_eq (by simpa using hHN)]
          exact oadd_lt_oadd hxF hPF hH3F hP3
        exact Or.inr (lt_of_lt_of_leY (wnf_oadd hxF hPF) hHF (wnf_oadd hHF hEF) hlt (le_oadd_left hHF hEF))
    · exfalso
      have hlt : Lt c' xn := lt_prin_of_head hsc hxp hh0.2 h
      exact not_lt_of_leY hAF hc'F h1 (lt_of_lt_of_leY hc'F hxF hAF hlt (le_nsum_left hxF hPF))

/-- 目標 `κ` の引数 `c` の加数は、前線が `P` 未満なら `P` 未満か `κ` 以上 -/
theorem summand_split_P {κ P c u : Tm} (hκF : WNF κ) (hPF : WNF P) (hcF : WNF c)
    (hPn : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ : Lt P κ)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P)
    (hfrc : ∀ f, f ∈ fr κ c → Lt f P) (hu : u ∈ summands c) : Lt u P ∨ Le κ u := by
  have huF := (summands_WNF c hcF u hu).1
  rcases triY huF hPF with h | h | h
  · exact Or.inl h
  · exfalso
    subst h
    have hfr : fr κ u = [u] := by
      rcases hPn with ⟨m, a, e⟩ | ⟨s, q, a, e⟩ <;> subst e <;> simp [fr, hPκ]
    have hm : u ∈ fr κ c := (mem_fr_iff hcF).mpr ⟨u, hu, by rw [hfr]; exact List.mem_singleton.mpr rfl⟩
    exact Lt.irrefl _ (hfrc u hm)
  · exact Or.inr (summand_ge_gen hκF hPF hcF hPn hPκ hΩ hK hfrc hu h)

/-- 挿入の 0 番目の比較：`A = pre ⊕ (x_n # P) ≤ c < A' = pre ⊕ (x_{n+1} # P)`（`x_n # P, x_{n+1} # P < B`、
    `pre ++ [B]` は標準形）、`c` の前線は `P` 未満、`c` の加数を `q`（`P ≤ q < κ`）で `pre2 ++ R :: rest` と分け、
    `E < R` が `R[0]` 以下の `y` について `y # P` 以上なら、`A ≤ pre2 ⊕ E` -/
theorem floor_ins_A {κ P q B xn xn1 c R E : Tm} {pre pre2 rest : List Tm}
    (hκF : WNF κ) (hPF : WNF P) (hPn : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ : Lt P κ)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P)
    (hNB : NFL (pre ++ [B]))
    (hxF : WNF xn) (hxp : xn = .zero ∨ isPrincipal xn = true) (hx1F : WNF xn1)
    (hxB : Lt (nsum xn P) B) (hx1B : Lt (nsum xn1 P) B) (hL : LBI xn xn1)
    (hcF : WNF c) (hfrc : ∀ f, f ∈ fr κ c → Lt f P)
    (hAc : Le (oadd (ofSummands pre) (nsum xn P)) c) (hcA' : Lt c (oadd (ofSummands pre) (nsum xn1 P)))
    (hqF : WNF q) (hPq : Le P q) (hqκ : Lt q κ)
    (hsc : summands c = pre2 ++ R :: rest) (hqR : Lt q R) (hrest : ∀ s, s ∈ rest → Le s q)
    (hEF : WNF E) (hER : Lt E R) (hE : ∀ y, WNF y → Le y (fund R .zero) → Le (nsum y P) E) :
    Le (oadd (ofSummands pre) (nsum xn P)) (oadd (ofSummands pre2) E) := by
  have hPp : isPrincipal P = true := by
    rcases hPn with ⟨m, a, e⟩ | ⟨s, q, a, e⟩ <;> subst e <;> rfl
  have hpreN := nfl_append_left hNB
  have hpreF := wnf_ofSummands hpreN
  have hBN := hNB.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hAF := wnf_nsum hxF hPF
  have hA1F := wnf_nsum hx1F hPF
  have hpB : Lt (oadd (ofSummands pre) (nsum xn1 P)) (oadd (ofSummands pre) B) :=
    oadd_lt_oadd hpreF hA1F hBN.1 hx1B
  obtain ⟨c', hc'F, hAc', hc'B, hce, hge⟩ :=
    between_pre hNB hAF hxB hcF hAc (lt_transY hcF (wnf_oadd hpreF hA1F) (wnf_oadd hpreF hBN.1) hcA' hpB)
  have hsc' : summands c = pre ++ summands c' := by
    rw [hce]
    exact summands_oadd_le hpreN hc'F hge
  have hc'A1 : Lt c' (nsum xn1 P) := Classical.byContradiction fun h => by
    have h' := le_of_not_ltY hc'F hA1F h
    rw [hce] at hcA'
    exact not_lt_of_leY (wnf_oadd hpreF hA1F) (wnf_oadd hpreF hc'F) (oadd_le_oadd hpreF hA1F hc'F h') hcA'
  -- `c` の加数は `P` 未満か `κ` 以上
  have hsplit : ∀ u, u ∈ summands c → Lt u P ∨ Le κ u := fun u hu =>
    summand_split_P hκF hPF hcF hPn hPκ hΩ hK hfrc hu
  have hNc : NFL (pre2 ++ R :: rest) := hsc ▸ nfl_summands hcF
  have hRN := hNc.1 R (List.mem_append_right _ List.mem_cons_self)
  have hPR : Lt P R := lt_of_le_of_ltY hPF hqF hRN.1 hPq hqR
  -- `rest` の加数は `P` 未満
  have hlo : ∀ s, s ∈ rest → Lt s P := by
    intro s hs
    have hsm : s ∈ summands c := by rw [hsc]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
    have hsF := (summands_WNF c hcF s hsm).1
    rcases hsplit s hsm with h | h
    · exact h
    · exact absurd (lt_of_lt_of_leY hqF hκF hsF hqκ h) (not_lt_of_leY hsF hqF (hrest s hs))
  -- `pre2 = pre ++ H`
  have hc'0 : ¬ ∀ u, u ∈ summands c' → Lt u P := fun h => by
    have h1 := lt_of_summands_lt hc'F hPF hPp h
    exact not_lt_of_leY hAF hc'F hAc' (lt_of_lt_of_leY hc'F hPF hAF h1 (le_nsum_right hxF hPF))
  rw [hsc'] at hsc
  obtain ⟨H, hpre2, hsH⟩ : ∃ H, pre2 = pre ++ H ∧ summands c' = H ++ R :: rest := by
    rcases List.append_eq_append_iff.mp hsc with ⟨a', h1, h2⟩ | ⟨c'', h1, h2⟩
    · exact ⟨a', h1, h2⟩
    · cases c'' with
      | nil =>
        refine ⟨[], by simpa using h1.symm, ?_⟩
        simpa using h2.symm
      | cons a0 a'' =>
        exfalso
        apply hc'0
        intro u hu
        have hur : u ∈ rest := by
          simp only [List.cons_append, List.cons.injEq] at h2
          rw [h2.2]
          exact List.mem_append_right _ hu
        exact hlo u hur
  have hHR : ∀ s, s ∈ H ++ [R] → Lt P s := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · have hN2 : NFL (H ++ R :: rest) := hsH ▸ nfl_summands hc'F
      have hsN := hN2.1 s (List.mem_append_left _ h)
      exact lt_of_lt_of_leY hPF hRN.1 hsN.1 hPR (le_of_ne_gtY hRN.1 hsN.1 (le_of_nfl_append (rest := rest) hN2 s h))
    · rw [List.mem_singleton.mp h]; exact hPR
  have hlex := floor_lex hxF hxp hx1F hPF hPp hc'F hsH hHR hlo hAc' hc'A1 hL hEF hE
  -- `pre2 ⊕ E = pre ⊕ (H ⊕ E)`
  have hNpre2 : NFL (pre ++ H) := by
    rw [← hpre2]; exact nfl_append_left hNc
  have hEle : ∀ s, s ∈ pre ++ H → ∀ u, u ∈ summands E → Le u s := by
    intro s hs u hu
    have huR : Lt u R := summands_lt_prin hEF hRN.1 hRN.2 hER u hu
    have hsN := hNpre2.1 s hs
    have hRs : Le R s := by
      rw [← hpre2] at hs
      exact le_of_ne_gtY hRN.1 hsN.1 (le_of_nfl_append (rest := rest) hNc s hs)
    exact Or.inr (lt_of_lt_of_leY (summands_WNF E hEF u hu).1 hRN.1 hsN.1 huR hRs)
  rw [hpre2, ← oadd_assoc_pre hNpre2 hEF hEle]
  exact oadd_le_oadd hpreF hAF (wnf_oadd (wnf_ofSummands (nfl_append_right hNpre2)) hEF) hlex

/-- `app_first_gen` の一般化（天井 `ceil` が目標と異なる場合）：`mkApp` の出力の 0 番目：`Ψ^0_π(pre ⊕ ((k ⊕ x) # P))`、`R[0] ≤ x`、`k ⊕ x < R` -/
theorem app_first_genC {π X P ceil : Tm} {pre rest : List Tm} {R : Tm} {s : SeqD}
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ R :: rest) (S : SeedHyp π X P R) (hR1 : R ≠ .one)
    (hceilF : WNF ceil) (hcK : ∀ m, 1 ≤ m → Le ceil (.K m) → Le π (.K m))
    (h : mkApp ceil (.psi0 π) pre R (info R).seq P .zero = some s) :
    ∃ k x Q, (Q = P ∨ (Q = .zero ∧ Lt (fund R .zero) x ∧ ∃ H z, summands (oadd k x) = H ++ [z] ∧ Lt P z)) ∧
      s.first = .Psi .zero π (oadd (ofSummands pre) (nsum (oadd k x) Q)) ∧
      WNF k ∧ WNF x ∧ Le (fund R .zero) x ∧ Lt (oadd k x) R := by
  have hXF := ht.psi.aF
  have hπ := ht.psi.piF
  have hN : NFL (pre ++ R :: rest) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreF := wnf_ofSummands (nfl_append_left hN)
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hRI := seqI_all R hRN.1
  obtain ⟨hx0F, hx0R⟩ := first_good hRI hd0 hd1
  have hk := kAdj_spec (ceil := ceil) (g := .psi0 π) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  obtain ⟨c, adj, -, -, ⟨rfl, hval⟩ | ⟨rfl, hcsv⟩⟩ := mkApp_psi (genPsi0 π) ht hsum S hR1 hx0F hx0R hk h
  · obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 ceil π pre R (info R).seq P c
    obtain ⟨hxF, hRx, -⟩ := first_x_spec hRN.1 hd0 hd1 adj.hF S.hPF hxd
    obtain ⟨adj', -⟩ := first_adj ht hsum S hR1 adj
      (fun σ hd q hq => by have := hval q hq; rwa [first_of_big hd] at this) hk'
    have hxR : Lt x R := first_x_lt hRN.1 hd0 hd1 adj.hF S.hPF hxd
    exact ⟨k', x, P, Or.inl rfl, hx, adj'.hF, hxF, hRx, oadd_lt_prin adj'.hF hxF hRN.2 adj'.hR hxR⟩
  · obtain ⟨m, hd, hlt, hcan, -⟩ := canonSecond_spec hcsv
    obtain ⟨hU, hreg⟩ := seqI_dom_big hRN.1 hd
    have hRG : BigGap R (.K m) (info R).seq := by
      have h := seqI_all R hRN.1
      unfold SeqI at h
      rw [hd] at h
      exact h.2.1 hRN.2
    have hm : 1 ≤ m := hU.hσF.k
    have hKF := WNF.K' hm
    have hπK : Le π (.K m) := hcK m hm
      (le_of_not_ltY hKF hceilF fun h => by rw [ltB_iff.mpr h] at hlt; cases hlt)
    obtain ⟨hGF, hGK, -⟩ := start_spec hm adj.hF S.hPF
    have hT : Lt (oadd (ofSummands pre) R) (succK m) := by
      rw [canonK_psi (genPsi0 π)] at hcan
      have h1 : ¬ leB (succK m) (oadd (ofSummands pre) R) = true := by
        intro h
        have h2 : kOld m pre R = true := h
        rw [h2] at hcan
        cases hcan
      refine lt_of_gtY (WNF.succK hm) (wnf_oadd hpreF hRN.1) ?_
      rw [leB_iff] at h1
      simpa using h1
    have H : KCanon m X pre rest R (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) :=
      ⟨hm, hXF, inC_mono_d hπ hKF hπK hXF ht.psi.Ca, hsum, ⟨hU, hRG⟩, hT, hGF, hGK⟩
    have hx1F := H.x_F 1
    have hx1R : Lt ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1)) R :=
      H.hxR (H.tower 1).1 (H.tower 1).2
    have hfirst : (SeqD.shift (.app ceil (.psi0 π) pre R (info R).seq P c)).first =
        .Psi .zero π (oadd (ofSummands pre)
          (nsum (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1)))
            (seedN ceil (.K m) (.psi0 π) pre R (info R).seq c P))) := by
      have hdt : (SeqD.shift (.app ceil (.psi0 π) pre R (info R).seq P c)).dom = .omega := by
        show (SeqD.app ceil (.psi0 π) pre R (info R).seq P c).dom = .omega
        simp only [SeqD.dom, hd, hlt]
        rfl
      unfold SeqD.first
      rw [hdt]
      show (SeqD.app ceil (.psi0 π) pre R (info R).seq P c).nat (0 + 1) = _
      rw [app_nat_bigS hd hlt (0 + 1) (Or.inr (Nat.succ_ne_zero 0)), gam_canon hcan, argOf_canon hcan]
      rfl
    have hR0e : fund R .zero = (info R).seq.big .zero := by
      rw [fund_zero_first hd0 hd1, first_of_big hd]
    have hQ : seedN ceil (.K m) (.psi0 π) pre R (info R).seq c P = P ∨
        (seedN ceil (.K m) (.psi0 π) pre R (info R).seq c P = .zero ∧
          Lt (fund R .zero) ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1)) ∧
          ∃ H z, summands (oadd c ((info R).seq.big (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1))) = H ++ [z] ∧
            Lt P z) := by
      by_cases hsP : seedN ceil (.K m) (.psi0 π) pre R (info R).seq c P = P
      · exact Or.inl hsP
      right
      have hs0 : seedN ceil (.K m) (.psi0 π) pre R (info R).seq c P = .zero := by
        rcases seedN_cases π (.K m) (.psi0 π) pre R (info R).seq c P with h | h
        · exact absurd h hsP
        · exact h
      have hGP : kStart m (oadd (ofSummands pre) R) (.psi0 π) c P = P := by
        have h := (seedN_eq_zero hsP).2
        rwa [gam_canon hcan 0] at h
      have hPG : Le P (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) := by rw [hGP]; exact Or.inl rfl
      obtain ⟨h1F, h1K⟩ := H.tower 1
      have hG1 : Lt (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) := H.mono 0
      obtain ⟨a1, ha1⟩ := kTow_succ_xi m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 0
      have hpr : isPrincipal (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) = true := by rw [ha1]; rfl
      have h0s : inC (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) .zero
          (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) = false := by rw [ha1]; exact inC_self_xi _ _
      obtain ⟨Hl, z, hsz, hηz⟩ := hU.tl _ h1F h1K hpr h0s
      obtain ⟨H', hsz'⟩ := tl_oadd_gen adj.hF hx1F hsz
      have hzF : WNF z := (summands_WNF _ hx1F z (by rw [hsz]; simp)).1
      have h01 : Lt .zero (kTow m pre (info R).seq (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) 1) :=
        lt_of_le_of_ltY WNF.zero hGF h1F (zero_le _) hG1
      refine ⟨hs0, ?_, H', z, hsz', ?_⟩
      · rw [hR0e]
        exact hU.good.2 .zero _ WNF.zero h1F h01 h1K
      · exact lt_of_le_of_ltY S.hPF hGF hzF hPG (lt_of_lt_of_leY hGF h1F hzF hG1 hηz)
    refine ⟨c, _, _, hQ, hfirst, adj.hF, hx1F, ?_, oadd_lt_prin adj.hF hx1F hRN.2 adj.hR hx1R⟩
    rw [hR0e]
    refine le_transY (hU.good.1 .zero WNF.zero (zero_lt hreg.ne_zero)).1 (H.x_F 0) hx1F ?_ (Or.inr (H.x_mono 0))
    show Le ((info R).seq.big .zero) ((info R).seq.big (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P))
    rcases zero_le (kStart m (oadd (ofSummands pre) R) (.psi0 π) c P) with e | h
    · rw [← e]
      exact Or.inl rfl
    · exact Or.inr (hU.good.2 _ _ WNF.zero hGF h hGK)

/-- 挿入の 0 番目の引数の末尾 `E = (k ⊕ x) # Q` の性質：`R` 未満で、`R[0]` 以下の `y` について `y # P ≤ E` -/
theorem ins_E {P q R k x Q : Tm} (hPF : WNF P) (hPp : isPrincipal P = true) (hqF : WNF q)
    (hRF : WNF R) (hRp : isPrincipal R = true) (hPq : Le P q) (hqR : Lt q R)
    (hQ : Q = q ∨ (Q = .zero ∧ Lt (fund R .zero) x ∧ ∃ H z, summands (oadd k x) = H ++ [z] ∧ Lt q z))
    (hk : WNF k) (hx : WNF x) (hRx : Le (fund R .zero) x) (hkxR : Lt (oadd k x) R) :
    WNF (nsum (oadd k x) Q) ∧ Lt (nsum (oadd k x) Q) R ∧
      ∀ y, WNF y → Le y (fund R .zero) → Le (nsum y P) (nsum (oadd k x) Q) := by
  have hkxF := wnf_oadd hk hx
  have hR0F := fund_wnf hRF WNF.zero
  have hxkx : Le x (oadd k x) := le_oadd_right hk hx
  rcases hQ with rfl | ⟨rfl, hlt, H, z, hsz, hqz⟩
  · refine ⟨wnf_nsum hkxF hqF, nsum_lt_prin hkxF hqF hRp hkxR hqR, fun y hy hyR => ?_⟩
    exact nsum_mono hy hkxF hPF hqF (le_transY hy hR0F hkxF hyR (le_transY hR0F hx hkxF hRx hxkx)) hPq
  · rw [nsum_zero _ hkxF]
    refine ⟨hkxF, hkxR, fun y hy hyR => Or.inr ?_⟩
    have hzF : WNF z := (summands_WNF _ hkxF z (by rw [hsz]; simp)).1
    refine nsum_lt_last hy hPF hkxF hsz (fun u hu => ?_) ?_
    · rw [summands_principal hPp] at hu
      rw [List.mem_singleton.mp hu]
      exact lt_of_le_of_ltY hPF hqF hzF hPq hqz
    · exact lt_of_le_of_ltY hy hR0F hkxF hyR (lt_of_lt_of_leY hR0F hx hkxF hlt hxkx)

theorem cmp_ne_gt_of_le {a b : Tm} (h : Le a b) : cmp a b ≠ .gt := by
  rcases h with rfl | h
  · rw [cmp_self]; simp
  · unfold Lt at h; rw [h]; simp

/-- 標準形の列の要素は先頭以下 -/
theorem nfl_le_head {a P : Tm} {la : List Tm} (hN : NFL (a :: la)) (hP : P ∈ a :: la) : Le P a := by
  have haN := hN.1 a List.mem_cons_self
  rcases List.mem_cons.mp hP with rfl | h
  · exact Or.inl rfl
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem h
    have hN' : NFL ((a :: s) ++ P :: t) := by simpa using hN
    have hPN := hN'.1 P (by simp)
    exact le_of_ne_gtY hPN.1 haN.1 (le_of_nfl_append hN' a List.mem_cons_self)

/-- 辞書式の比較：`la ≤ L1 ++ L2` で `P ∈ la`、`L2` は全て `P` 未満、`L1` に `P` がなければ `la ≤ L1` -/
theorem cmpList_prefix_of_mem : ∀ (L1 : List Tm) {la L2 : List Tm} {P : Tm}, NFL la → NFL (L1 ++ L2) → WNF P →
    P ∈ la → (∀ u, u ∈ L2 → Lt u P) → (∀ u, u ∈ L1 → u ≠ P) → cmpList la (L1 ++ L2) ≠ .gt →
    cmpList la L1 ≠ .gt
  | [], la, L2, P, hla, hL, hPF, hP, hL2, _, h => by
    exfalso
    cases la with
    | nil => cases hP
    | cons a la' =>
      have hPa := nfl_le_head hla hP
      have haN := hla.1 a List.mem_cons_self
      cases L2 with
      | nil => exact h (by simp [cmpList_cons_nil])
      | cons b L2' =>
        have hbN := hL.1 b (by simp)
        have hbP := hL2 b List.mem_cons_self
        have hPb : Lt P b → False := fun h' => Lt.irrefl _ (lt_transY hPF hbN.1 hPF h' hbP)
        by_cases e : cmpP a b = .eq
        · have hab := eq_of_cmpP_eqY haN.1 hbN.1 haN.2 hbN.2 e
          subst hab
          exact not_lt_of_leY hPF haN.1 hPa hbP
        · simp only [List.nil_append] at h
          rw [cmpList_cons_cons_ne _ _ e] at h
          have hlt : cmpP a b = .lt := by
            cases e' : cmpP a b with
            | lt => rfl
            | eq => exact absurd e' e
            | gt => exact absurd e' h
          have hab : Lt a b := by unfold Lt; rw [cmp_principal haN.2 hbN.2]; exact hlt
          exact hPb (lt_of_le_of_ltY hPF haN.1 hbN.1 hPa hab)
  | b :: L1', la, L2, P, hla, hL, hPF, hP, hL2, hL1, h => by
    cases la with
    | nil => cases hP
    | cons a la' =>
      have haN := hla.1 a List.mem_cons_self
      have hbN := hL.1 b (by simp)
      by_cases e : cmpP a b = .eq
      · have hab := eq_of_cmpP_eqY haN.1 hbN.1 haN.2 hbN.2 e
        rw [List.cons_append, cmpList_cons_cons_eq _ _ e] at h
        rw [cmpList_cons_cons_eq _ _ e]
        have hP' : P ∈ la' := by
          rcases List.mem_cons.mp hP with h' | h'
          · exact absurd (h'.trans hab) (fun e' => hL1 b List.mem_cons_self e'.symm)
          · exact h'
        have hla' : NFL la' := nfl_tail hla
        have hL' : NFL (L1' ++ L2) := nfl_tail (x := b) (by simpa using hL)
        exact cmpList_prefix_of_mem L1' hla' hL' hPF hP' hL2 (fun u hu => hL1 u (List.mem_cons_of_mem _ hu)) h
      · rw [List.cons_append, cmpList_cons_cons_ne _ _ e] at h
        rw [cmpList_cons_cons_ne _ _ e]
        exact h

/-- `A ≤ c`、`P` が `A` の加数で、`c` の加数が `L1 ++ L2`（`L2` は全て `P` 未満、`L1` に `P` はない）なら `A ≤ L1` -/
theorem le_prefix_of_mem {A c P : Tm} {L1 L2 : List Tm} (hAF : WNF A) (hcF : WNF c) (hPF : WNF P)
    (hPA : P ∈ summands A) (hsc : summands c = L1 ++ L2) (hL2 : ∀ u, u ∈ L2 → Lt u P)
    (hL1 : ∀ u, u ∈ L1 → u ≠ P) (hAc : Le A c) : Le A (ofSummands L1) := by
  have hN : NFL (L1 ++ L2) := hsc ▸ nfl_summands hcF
  have hN1 := nfl_append_left hN
  have h1 := cmp_ne_gt_of_le hAc
  rw [cmp_eq, hsc] at h1
  have h2 := cmpList_prefix_of_mem L1 (nfl_summands hAF) hN hPF hPA hL2 hL1 h1
  refine le_of_ne_gtY hAF (wnf_ofSummands hN1) ?_
  rw [cmp_eq, summands_ofSummands L1 (fun x hx => (hN1.1 x hx).2)]
  exact h2

/-- `mkApp` が塞がるとき（`P < R`）：目標の引数の下限 `a` が `pre ⊕ rt`（`R ≤ rt`） -/
theorem mkApp_none_arg {π ceil P R : Tm} {g : Gen} {pre : List Tm} {r : SeqD} (hπF : WNF π)
    (hg : g.tgt? = some π) (hPR : Lt P R) (hRF : WNF R) (h : mkApp ceil g pre R r P .zero = none) :
    ∃ a rt, argR? π = some a ∧ summands a = pre ++ summands rt ∧ WNF rt ∧ Le R rt := by
  unfold mkApp at h
  rw [hg] at h
  dsimp only at h
  rw [ite_eq_right (by simp [ltB_iff.mpr hPR])] at h
  cases htl : tailRaw (argR? π) pre with
  | none =>
    rw [htl] at h
    cases h
  | some rt =>
    rw [htl] at h
    dsimp only at h
    obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hπF htl
    by_cases hle : leB R rt = true
    · exact ⟨q, rt, hq, hsq, hrtF, le_of_ne_gtY hRF hrtF (leB_iff.mp hle)⟩
    · rw [ite_eq_right hle] at h
      split at h <;> (try split at h) <;> cases h

/-- 床の葉の本体：端 `T = Ψ^ζ_κ(c)` の底の列が種 `q`（`P ≤ q < T`）の挿入なら、その 0 番目は `Ψ^s_κ(e)`、`A ≤ e`。
    `A = pre ⊕ (x_n # P) ≤ c < pre ⊕ (x_{n+1} # P)`、`c` の前線は `P` 未満。 -/
theorem ins_floor_core {κ P q B xn xn1 c ζ : Tm} {pre : List Tm}
    (hκF : WNF κ) (hκt : IsTgt κ) (hPF : WNF P)
    (hPn : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ : Lt P κ)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P)
    (hmi : Lt (mi κ) κ → Le (mi κ) P)
    (hNB : NFL (pre ++ [B]))
    (hxF : WNF xn) (hxp : xn = .zero ∨ isPrincipal xn = true) (hx1F : WNF xn1)
    (hxB : Lt (nsum xn P) B) (hx1B : Lt (nsum xn1 P) B) (hL : LBI xn xn1)
    (hyF : WNF (.Psi .zero κ (oadd (ofSummands pre) (nsum xn P))))
    (hk : WNF (.Psi ζ κ c)) (ht0 : WNF (.Psi .zero κ c))
    (hfrc : ∀ f, f ∈ fr κ c → Lt f P)
    (hAc : Le (oadd (ofSummands pre) (nsum xn P)) c) (hcA' : Lt c (oadd (ofSummands pre) (nsum xn1 P)))
    (hqF : WNF q) (hqp : isPrincipal q = true) (hPq : Le P q) (hqT : Lt q (.Psi ζ κ c)) :
    ∃ s e, (insertAtM κ (info κ).fam (.Psi ζ κ c) q c (info c).sums).first = .Psi s κ e ∧
      Le (oadd (ofSummands pre) (nsum xn P)) e := by
  have hPp : isPrincipal P = true := by
    rcases hPn with ⟨m, a, e⟩ | ⟨s, q, a, e⟩ <;> subst e <;> rfl
  have hcF := hk.psi.aF
  have hTκ : Lt (.Psi ζ κ c) κ := lt_psi_targetY hk
  have hqκ : Lt q κ := lt_transY hqF hk hκF hqT hTκ
  have hpreN := nfl_append_left hNB
  have hpreF := wnf_ofSummands hpreN
  have hBN := hNB.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hAxF := wnf_nsum hxF hPF
  have hAF : WNF (oadd (ofSummands pre) (nsum xn P)) := wnf_oadd hpreF hAxF
  -- `P` は `A` の加数
  have hPA : P ∈ summands (oadd (ofSummands pre) (nsum xn P)) := by
    rw [summands_oadd_le hpreN hAxF ?_]
    · refine List.mem_append_right _ ?_
      rw [summands_nsum hxF hPF, summands_principal hPp]
      exact (merge_perm _ _).mem_iff.mpr (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    · intro s hs u hu
      have hsN := hNB.1 s (List.mem_append_left _ hs)
      have huF := (summands_WNF _ hAxF u hu).1
      have hBs : Le B s := le_of_ne_gtY hBN.1 hsN.1 (le_of_nfl_append (rest := []) hNB s hs)
      exact Or.inr (lt_of_le_of_ltY huF hAxF hsN.1 (summand_le hAxF hu) (lt_of_lt_of_leY hAxF hBN.1 hsN.1 hxB hBs))
  have hq1 : q ≠ .one := by
    intro e
    subst e
    rcases hPq with e' | h'
    · rcases hPn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases e'
    · have := lt_oneY hPF h'
      rcases hPn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases this
  -- `c` の加数は `P` 未満か `κ` 以上で、`P` ではない
  have hsplit : ∀ u, u ∈ summands c → Lt u P ∨ Le κ u := fun u hu =>
    summand_split_P hκF hPF hcF hPn hPκ hΩ hK hfrc hu
  have hneP : ∀ u, u ∈ summands c → u ≠ P := fun u hu e => by
    rcases hsplit u hu with h | h
    · rw [e] at h; exact Lt.irrefl _ h
    · rw [e] at h; exact not_lt_of_leY hκF hPF h hPκ
  have hAlt : Lt (oadd (ofSummands pre) (nsum xn P)) c := by
    rcases hAc with e | h
    · exact absurd (e ▸ hPA) (fun h => hneP P h rfl)
    · exact h
  have hex : ∃ u, u ∈ summands c ∧ Le κ u := Classical.byContradiction fun hn => by
    have h : ∀ u, u ∈ summands c → Lt u P := fun u hu =>
      (hsplit u hu).resolve_right (fun h' => hn ⟨u, hu, h'⟩)
    have hcA : Lt c (oadd (ofSummands pre) (nsum xn P)) :=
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
  have harg : ∀ a, argR? κ = some a → Lt a (oadd (ofSummands pre) (nsum xn P)) := fun a ha =>
    arg_lt_of_psi hyF ha
  -- 挿入の `mkApp` は塞がらない
  have hApR : Le (oadd (ofSummands pre) (nsum xn P)) (ofSummands (pre2 ++ [R])) :=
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
    have h1 : Le (oadd (ofSummands pre) (nsum xn P)) a := by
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
    have hApre : Le (oadd (ofSummands pre) (nsum xn P)) (ofSummands (preT (info c).sums)) :=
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
      have hAX : Le (oadd (ofSummands pre) (nsum xn P)) (pred c) := le_pred hcF hcs hAF hAlt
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
    obtain ⟨hEF, hER, hE⟩ := ins_E hPF hPp hqF hRN.1 hRN.2 hPq hqR hQ hkF hxF' hRx hkxR
    exact ⟨.zero, _, hfirst, floor_ins_A hκF hPF hPn hPκ hΩ hK hNB hxF hxp hx1F hxB hx1B hL hcF hfrc hAc hcA'
      hqF hPq hqκ hsc hqR hrest hEF hER hE⟩

end RTKA.Fund
