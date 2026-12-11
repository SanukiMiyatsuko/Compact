import Compact.FS.LadAdj

/-! 調整つきの崩壊の段の梯子（一般形）。`LadAdj` の `adj_inC`・`adj_mono`・`adj_key` は `R` の梯子
（`R[m]` が `(R[m], R)` の元の降下列に現れる）を使うが、ここでは区間 `(x, B]` の元が `x` を降下列に持つこと
（`B` は主要項で `pre` の後ろに置ける）だけを仮定する。big 型の背骨の段 `R[ζ] = Ψ^0_τ(Q ⊕ (c ⊕ R'[ζ]))` の
`ζ = ξ, η` の段の梯子に使う（`x = R'[ξ]`、`B = R'[η]`。区間の降下列は `R'` の段の梯子から）。

* `between_pre_le`：`pre ⊕ y ≤ W ≤ pre ⊕ B` なら `W = pre ⊕ u`（`y ≤ u ≤ B`）。
* `adj_inCG`・`adj_monoG`：`A ≤ V ≤ pre ⊕ B` で `Ψ^0_π(V)` が標準形なら `Ψ^0_π(A) ≤ Ψ^0_π(V)`。
* `adj_keyG`：`W ∈ (A, pre ⊕ B]` の素の近似の 0 番目の引数 `V` は `A` 以上（`x` は主要項、`c` は目標の
  引数の下限の接頭辞）。
* `lbi_coll_adj`：`LBI Ψ^0_π(A) Ψ^0_π(pre ⊕ B)`（`A = pre ⊕ (c ⊕ x)`）。 -/

namespace RTKA.Fund

open Tm W

theorem between_pre_le {pre : List Tm} {B y W : Tm} (hN : NFL (pre ++ [B])) (hy : WNF y) (hyB : Lt y B)
    (hW : WNF W) (h1 : Le (oadd (ofSummands pre) y) W) (h2 : Le W (oadd (ofSummands pre) B)) :
    ∃ W', WNF W' ∧ Le y W' ∧ Le W' B ∧ W = oadd (ofSummands pre) W' ∧
      ∀ s, s ∈ pre → ∀ u, u ∈ summands W' → Le u s := by
  have hpre := nfl_append_left hN
  have hBN := hN.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  rcases h2 with e | h2
  · refine ⟨B, hBN.1, Or.inr hyB, Or.inl rfl, e, fun s hs u hu => ?_⟩
    rw [summands_principal hBN.2, List.mem_singleton] at hu
    rw [hu]
    exact le_of_ne_gtY hBN.1 (hpre.1 s hs).1 (le_of_nfl_append (rest := []) hN s hs)
  · obtain ⟨W', h1', h2', h3', h4', h5'⟩ := between_pre hN hy hyB hW h1 h2
    exact ⟨W', h1', h2', Or.inr h3', h4', h5'⟩

/-- 調整つきの近似の閉包（一般形）：`A = pre ⊕ (c ⊕ x) ≤ U ≤ pre ⊕ B` で `U` が閉包に入れば `A` も入る -/
theorem adj_inCG {π A : Tm} {pre : List Tm} {B c x : Tm} (hN : NFL (pre ++ [B]))
    (hxF : WNF x) (hxB : Lt x B) (hD : ∀ v, WNF v → Lt x v → Le v B → DescT x v)
    (hcF : WNF c) (hcB : Lt c B)
    (hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true)
    (hAe : A = oadd (ofSummands pre) (oadd c x))
    {U g d : Tm} (hUF : WNF U) (hAU : Le A U) (hUB : Le U (oadd (ofSummands pre) B))
    (hg : WNF g) (hd : WNF d) (hg0 : Lt .zero g) (hdπ : Le d π)
    (hB : ∀ σ, WNF σ → BigOK σ g d) (hUC : inC U g d = true) (hπC : inC π g d = true) :
    inC A g d = true := by
  subst hAe
  have hBN := hN.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hyF := wnf_oadd hcF hxF
  have hyB : Lt (oadd c x) B := oadd_lt_prin hcF hxF hBN.2 hcB hxB
  obtain ⟨u, huF, hyu, huB, hUe, hge⟩ := between_pre_le hN hyF hyB hUF hAU hUB
  have hsU : summands U = pre ++ summands u := by rw [hUe]; exact summands_oadd_le hpreN huF hge
  have hpreC : inC (ofSummands pre) g d = true := by
    rw [inC_ofSummands]
    intro s hs
    exact inC_of_mem_summands hUF hUC (by rw [hsU]; exact List.mem_append_left _ hs)
  have huC : inC u g d = true := by
    rw [inC_iff_summands huF]
    intro s hs
    exact inC_of_mem_summands hUF hUC (by rw [hsU]; exact List.mem_append_right _ hs)
  have hxu : Le x u := le_transY hxF hyF huF (le_oadd_right hcF hxF) hyu
  have hD' : DescT x u := by
    rcases hxu with e | h
    · rw [e]; exact .refl
    · exact hD u huF h huB
  have hxC : inC x g d = true :=
    inC_of_descT hg hd hg0 hD' huF (fun v σ hv _ _ hdv => hB σ (seqI_dom_big hv hdv).1.hσF) huC
  exact inC_oadd hpreF hyF hpreC (inC_oadd hcF hxF (hcC g d hd hdπ hπC) hxC)

/-- 調整つきの近似の単調性（一般形）：`A ≤ V ≤ pre ⊕ B` で `Ψ^0_π(V)` が標準形なら `Ψ^0_π(A) ≤ Ψ^0_π(V)` -/
theorem adj_monoG {π A : Tm} {pre : List Tm} {B c x : Tm} (hN : NFL (pre ++ [B]))
    (hxF : WNF x) (hxB : Lt x B) (hD : ∀ v, WNF v → Lt x v → Le v B → DescT x v)
    (hcF : WNF c) (hcB : Lt c B) (hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true)
    (hAe : A = oadd (ofSummands pre) (oadd c x)) (hy : WNF (.Psi .zero π A)) :
    ∀ V : Tm, WNF (.Psi .zero π V) → Le A V → Le V (oadd (ofSummands pre) B) →
      Le (.Psi .zero π A) (.Psi .zero π V) := by
  have hπF := hy.psi.piF
  have hAF := hy.psi.aF
  have hBN := hN.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hYF : WNF (oadd (ofSummands pre) B) := wnf_oadd (wnf_ofSummands (nfl_append_left hN)) hBN.1
  intro V hq
  refine WellFounded.induction (C := fun V : NF => WNF (.Psi .zero π V.1) → Le A V.1 →
    Le V.1 (oadd (ofSummands pre) B) → Le (.Psi .zero π A) (.Psi .zero π V.1)) wellFounded_isNF ⟨V, hq.psi.aF⟩ ?_ hq
  intro V ih hq hAV hVB
  rcases hAV with e | hlt
  · rw [e]; exact Or.inl rfl
  by_cases hs : isSucc V.1 = true
  · have hpF := wnf_pred V.2
    have hAp : Le A (pred V.1) := le_pred V.2 hs hAF hlt
    have hv : validR π (pred V.1) = true := by
      unfold validR
      cases hr : argR? π with
      | none => rfl
      | some r =>
        simp only
        exact ltB_iff.mpr (lt_of_lt_of_leY (wnf_of_argR hπF hr) hAF hpF (arg_lt_of_psi hy hr) hAp)
    have hq' := (zside_succ_gen hq hs hv).1
    have h1 := ih ⟨pred V.1, hpF⟩ (pred_lt V.2 hs) hq' hAp
      (le_transY hpF V.2 hYF (Or.inr (pred_lt V.2 hs)) hVB)
    exact le_transY hy hq' hq h1 (Or.inr (psi_pred_lt hq' hq hs))
  · have hV0 : Lt .zero V.1 := lt_of_le_of_ltY WNF.zero hAF V.2 (zero_le A) hlt
    refine le_psi_of_inC hy hq (Or.inr hlt) ?_
    exact adj_inCG hN hxF hxB hD hcF hcB hcC hAe V.2 (Or.inr hlt) hVB V.2 hq hV0
      (Or.inr (lt_psi_targetY hq))
      (fun σ hσ => Or.inr fun q hq' hqV => succT_lt_of_not_succ (wnf_of_argR hσ hq') V.2 hs hqV)
      (inC_arg_psi hq) (inC_tgt_of_k2t hq fun v hv => FWOrder.k2t hq v hv)

/-- 鍵（一般形）：`W ∈ (A, pre ⊕ B]` の素の近似の 0 番目の引数 `V` は `A = pre ⊕ (c ⊕ x)` 以上 -/
theorem adj_keyG {π A : Tm} {pre : List Tm} {B c r x : Tm} {T : List Tm} {k : Nat}
    (hN : NFL (pre ++ [B])) (hxF : WNF x) (hx0 : x ≠ .zero) (hxp : isPrincipal x = true) (hxB : Lt x B)
    (hD : ∀ v, WNF v → Lt x v → Le v B → DescT x v)
    (hr : argR? π = some r) (hrT : summands r = pre ++ T) (hcT : c = ofSummands (T.take k))
    (hcF : WNF c) (hcB : Lt c B)
    (hAe : A = oadd (ofSummands pre) (oadd c x))
    {W V : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    (hAW : Lt A W) (hWB : Le W (oadd (ofSummands pre) B))
    (hVe : ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V) (hVF : WNF V) (hW0V : Le (fund W .zero) V) : Le A V := by
  have hWF := hw.psi.aF
  have hBN := hN.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hyF := wnf_oadd hcF hxF
  have hyB : Lt (oadd c x) B := oadd_lt_prin hcF hxF hBN.2 hcB hxB
  have hAF : WNF A := hAe ▸ wnf_oadd hpreF hyF
  have hW0F := fund_wnf hWF WNF.zero
  by_cases hA0 : Le A (fund W .zero)
  · exact le_transY hAF hW0F hVF hA0 hW0V
  have hW0A : Lt (fund W .zero) A := by
    rcases triY hAF hW0F with h | h | h
    · exact absurd (Or.inr h) hA0
    · exact absurd (Or.inl h) hA0
    · exact h
  -- `W = pre ⊕ u`
  obtain ⟨u, huF, hyu, huB, hWe, hge⟩ := between_pre_le hN hyF hyB hWF (hAe ▸ Or.inr hAW) hWB
  have hsW : summands W = pre ++ summands u := by rw [hWe]; exact summands_oadd_le hpreN huF hge
  have hu0 : u ≠ .zero := by
    intro e
    rw [e] at hyu
    exact hx0 (eq_zero_of_le_zero' (le_transY hxF hyF WNF.zero (le_oadd_right hcF hxF) hyu))
  have hsu := summands_ne_nil hu0
  have hsW' := summands_pre_last hW0
  have hcomb : (pre ++ (summands u).dropLast) ++ [(summands u).getLast hsu] =
      preT (info W).sums ++ [lastT (info W).sums] := by
    rw [← hsW', hsW, List.append_assoc, List.dropLast_concat_getLast hsu]
  obtain ⟨hpreT, hLe⟩ := List.append_inj' hcomb rfl
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (summands u).dropLast := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info W).sums := ⟨_, rfl⟩
  have hgl : (summands u).getLast hsu = L := by rw [hL]; exact List.singleton_inj.mp hLe
  have hsuQ : summands u = Q ++ [L] := by rw [hQ, ← hgl]; exact (List.dropLast_concat_getLast hsu).symm
  have hpreT' : preT (info W).sums = pre ++ Q := by rw [hQ]; exact hpreT.symm
  have hsWL : summands W = (pre ++ Q) ++ [L] := by rw [hsW, hsuQ, List.append_assoc]
  have hWN : NFL ((pre ++ Q) ++ L :: []) := hsWL ▸ nfl_summands hWF
  have hLN := hWN.1 L (List.mem_append_right _ List.mem_cons_self)
  have hL0 : L ≠ .zero := fun e => by rw [e] at hLN; cases hLN.2
  have hfLF := fund_wnf hLN.1 WNF.zero
  have hfLL : Lt (fund L .zero) L := fund_zero_lt hLN.1 hL0
  have huN : NFL (Q ++ [L]) := hsuQ ▸ nfl_summands huF
  have hLu : Le L u := by
    have := summand_le huF (show L ∈ summands u by rw [hsuQ]; exact List.mem_append_right _ List.mem_cons_self)
    exact this
  have hLB : Le L B := le_transY hLN.1 huF hBN.1 hLu huB
  -- 加数の列
  have hsfW : summands (fund W .zero) = pre ++ (Q ++ summands (fund L .zero)) := by
    rw [fund_of_summands_last (pre ++ Q) hWF hsWL,
      summands_oadd_pre (nfl_append_left hWN) hfLF (head_le_pre (rest := []) hWN hfLF hfLL), List.append_assoc]
  obtain ⟨h, rest, hS⟩ := List.exists_cons_of_ne_nil (summands_ne_nil hx0)
  have hcN := nfl_summands hcF
  have hxN := nfl_summands hxF
  have hyN := nfl_summands hyF
  have hsy : summands (oadd c x) = (summands c).takeWhile (fun s => leB h s) ++ summands x :=
    summands_oadd hS (nfl_principal hcN) (nfl_principal hxN)
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = (summands c).takeWhile (fun s => leB h s) := ⟨_, rfl⟩
  rw [← hcc] at hsy
  have hyB' := hyB
  have hsA : summands A = pre ++ (cc ++ summands x) := by
    rw [hAe, summands_oadd_pre hpreN hyF (head_le_pre (rest := []) hN hyF hyB'), hsy]
  have hlt1 : cmpList (Q ++ summands (fund L .zero)) (cc ++ summands x) = .lt := by
    have := hW0A
    unfold Lt at this
    rwa [cmp_eq, hsfW, hsA, cmpList_append_same] at this
  have hlt2 : cmpList (cc ++ summands x) (Q ++ [L]) = .lt := by
    have := hAW
    unfold Lt at this
    rwa [cmp_eq, hsA, hsWL, List.append_assoc, cmpList_append_same] at this
  have hP : ∀ s, s ∈ Q ++ (cc ++ summands x) → WNF s ∧ isPrincipal s = true := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact huN.1 s (List.mem_append_left _ hs)
    · rw [← hsy] at hs
      exact hyN.1 s hs
  obtain ⟨Z, hZ, hLZ, hZL⟩ := cmpList_sandwich Q hP hlt1 hlt2
  -- `Q` が `c` の吸収されない部分を含むことはない（区間の降下列に反する）
  have hB2 : ∀ a', Q = cc ++ a' → summands x = a' ++ Z → False := by
    intro a' hQa hSa
    have hsu' : summands u = cc ++ (a' ++ [L]) := by rw [hsuQ, hQa, List.append_assoc]
    have huN' := nfl_summands huF
    rw [hsu'] at huN'
    have hu'N : NFL (a' ++ L :: []) := nfl_append_right huN'
    have hu'F := wnf_ofSummands hu'N
    have hsu'' : summands (ofSummands (a' ++ [L])) = a' ++ [L] := summands_ofSummands _ (nfl_principal hu'N)
    have hxu' : Lt x (ofSummands (a' ++ [L])) := by
      unfold Lt
      rw [cmp_eq, hsu'', hSa, cmpList_append_same]
      exact hZL
    have hu'u : Le (ofSummands (a' ++ [L])) u := by
      have := le_ofSummands_prepend huN'
      rwa [← hsu', ofSummands_summands u huF] at this
    have hu'B : Le (ofSummands (a' ++ [L])) B := le_transY hu'F huF hBN.1 hu'u huB
    have hD2 := hD _ hu'F hxu' hu'B
    have hne : x ≠ ofSummands (a' ++ [L]) := fun e => by rw [e] at hxu'; exact Lt.irrefl _ hxu'
    have hle := DescT.le hxF (fund_wnf hu'F WNF.zero) (hD2.of_ne hne)
    rw [fund_of_summands_last a' hu'F hsu''] at hle
    have hsf : summands (oadd (ofSummands a') (fund L .zero)) = a' ++ summands (fund L .zero) :=
      summands_oadd_pre (nfl_append_left hu'N) hfLF (head_le_pre (rest := []) hu'N hfLF hfLL)
    have h3 := ne_gt_of_le hle
    rw [cmp_eq, hsf, hSa, cmpList_append_same] at h3
    have hZN : NFL Z := by
      have := hxN
      rw [hSa] at this
      exact nfl_append_right this
    have hZF := wnf_ofSummands hZN
    have hsZ := summands_ofSummands _ (nfl_principal hZN)
    have h4 : Le (ofSummands Z) (fund L .zero) := by
      apply le_of_ne_gtY hZF hfLF
      rw [cmp_eq, hsZ]
      exact h3
    have h5 : Lt (fund L .zero) (ofSummands Z) := by
      unfold Lt
      rw [cmp_eq, hsZ]
      exact hLZ
    exact not_lt_of_leY hZF hfLF h4 h5
  rcases List.append_eq_append_iff.mp hZ with ⟨a', hQa, hSa⟩ | ⟨E, hcE, hZE⟩
  · exact absurd (hB2 a' hQa hSa) id
  by_cases hE0 : E = []
  · subst hE0
    exact absurd (hB2 [] (by simp [hcE]) (by simp [hZE])) id
  -- 吸収の段：`cc = Q ++ E`
  obtain ⟨e₁, E', rfl⟩ := List.exists_cons_of_ne_nil hE0
  have hccm : ∀ s, s ∈ cc → leB h s = true := fun s hs => by
    rw [hcc] at hs
    exact mem_takeWhile_imp hs
  have hccN : NFL cc := by rw [hcc]; exact nfl_takeWhile _ hcN
  have he₁c : e₁ ∈ cc := by rw [hcE]; exact List.mem_append_right _ List.mem_cons_self
  have he₁ := hccN.1 e₁ he₁c
  have he₁L : cmpP e₁ L = .lt := by
    rw [hZE, List.cons_append] at hZL
    cases e : cmpP e₁ L with
    | lt => rfl
    | gt => rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at hZL; cases hZL
    | eq =>
      rw [cmpList_cons_cons_eq _ _ e] at hZL
      cases hh : E' ++ summands x with
      | nil => rw [hh, cmpList_nil_nil] at hZL; cases hZL
      | cons _ _ => rw [hh, cmpList_cons_nil] at hZL; cases hZL
  have he₁L' : Lt e₁ L := by unfold Lt; rw [cmp_principal he₁.2 hLN.2]; exact he₁L
  have hSx : summands x = [x] := summands_principal hxp
  have hhx : h = x := by rw [hSx] at hS; exact (List.cons.inj hS).1.symm
  have hxE : ∀ s, s ∈ e₁ :: E' → WNF s ∧ isPrincipal s = true ∧ cmpP x s ≠ .gt := by
    intro s hs
    have hsc : s ∈ cc := by rw [hcE]; exact List.mem_append_right _ hs
    have hsN := hccN.1 s hsc
    refine ⟨hsN.1, hsN.2, ?_⟩
    have := hccm s hsc
    rw [hhx] at this
    exact (leB_principal hxp hsN.2).mp this
  have hxe₁ : Le x e₁ := le_of_ne_gtY hxF he₁.1 (by rw [cmp_principal hxp he₁.2]; exact (hxE e₁ List.mem_cons_self).2.2)
  have hxL : Lt x L := lt_of_le_of_ltY hxF he₁.1 hLN.1 hxe₁ he₁L'
  have hxL0 : Le x (fund L .zero) := by
    have hD3 := hD L hLN.1 hxL hLB
    have hne : x ≠ L := fun e => by rw [e] at hxL; exact Lt.irrefl _ hxL
    exact DescT.le hxF hfLF (hD3.of_ne hne)
  -- `W` の素の近似の 0 番目の評価
  obtain ⟨kW, x₀, hkWF, hx₀F, hHx₀, hLx₀, hzL, hzV, hval⟩ := plain_valid_homog hw hW0 hs hVe
  rw [hpreT'] at hzV hval
  rw [← hL] at hLx₀ hzL
  have hxx₀ : Le x x₀ := le_transY hxF hfLF hx₀F hxL0 hLx₀
  have hx₀0 : x₀ ≠ .zero := fun e => by rw [e] at hxx₀; exact hx0 (eq_zero_of_le_zero' hxx₀)
  obtain ⟨p, hpF, hpp, hX0⟩ := homog_summands hx₀F hHx₀ hx₀0
  have hX0h : summands x₀ = p :: (summands x₀).tail := by rcases hX0 with e | e <;> rw [e] <;> rfl
  have hxX : ∀ h', (summands x₀).head? = some h' → cmpP x h' ≠ .gt := by
    intro h' hh'
    rw [hX0h] at hh'
    cases hh'
    exact prin_le_head hxp hxx₀ hX0h
  have hkWN := nfl_summands hkWF
  have hx₀N := nfl_summands hx₀F
  have hsz : summands (oadd kW x₀) = (summands kW).takeWhile (fun s => leB p s) ++ summands x₀ :=
    summands_oadd hX0h (nfl_principal hkWN) (nfl_principal hx₀N)
  have hĈ : ∀ s, s ∈ (summands kW).takeWhile (fun s => leB p s) →
      WNF s ∧ isPrincipal s = true ∧ ∀ h', (summands x₀).head? = some h' → cmpP h' s ≠ .gt := by
    intro s hs
    have hsN := (nfl_takeWhile _ hkWN).1 s hs
    refine ⟨hsN.1, hsN.2, fun h' hh' => ?_⟩
    rw [hX0h] at hh'
    cases hh'
    exact (leB_principal hpp hsN.2).mp (mem_takeWhile_imp hs)
  have hzF := wnf_oadd hkWF hx₀F
  have hpQN : NFL ((pre ++ Q) ++ L :: []) := hWN
  have hsPz : summands (oadd (ofSummands (pre ++ Q)) (oadd kW x₀)) = (pre ++ Q) ++ summands (oadd kW x₀) :=
    summands_oadd_pre (nfl_append_left hpQN) hzF (head_le_pre (rest := []) hpQN hzF hzL)
  -- 目標の引数の下限の加数：`pre ++ Q ++ E ++ G`
  have hsc : summands c = T.take k := by
    have hrN := nfl_summands (wnf_of_argR hw.psi.piF hr)
    rw [hrT] at hrN
    have hTk := (ofSummands_take_le (nfl_append_right hrN) k).1
    rw [hcT]
    exact summands_ofSummands _ (nfl_principal hTk)
  have hT : T = (Q ++ (e₁ :: E')) ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k) := by
    have e1 := List.takeWhile_append_dropWhile (p := fun s => leB h s) (l := summands c)
    rw [← hcc, hcE] at e1
    rw [← List.append_assoc, e1, hsc, List.take_append_drop]
  have hlt3 : cmpList ((e₁ :: E') ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k))
      ((summands kW).takeWhile (fun s => leB p s) ++ summands x₀) = .lt := by
    have := hval r hr
    unfold Lt at this
    rw [cmp_eq, hrT, hsPz, hsz, hT] at this
    rwa [show pre ++ ((Q ++ (e₁ :: E')) ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k)) =
      (pre ++ Q) ++ ((e₁ :: E') ++ ((summands c).dropWhile (fun s => leB h s) ++ T.drop k)) by
        simp only [List.append_assoc], cmpList_append_same] at this
  have hres := b1_core ⟨hxF, hxp⟩ ⟨p, hpF, hpp, hX0⟩ hxX (e₁ :: E') _ (List.cons_ne_nil _ _) hxE hĈ hlt3
  have hle : Le A (oadd (ofSummands (pre ++ Q)) (oadd kW x₀)) := by
    apply le_of_ne_gtY hAF (wnf_oadd (wnf_ofSummands (nfl_append_left hpQN)) hzF)
    rw [cmp_eq, hsA, hsPz, hsz, hcE, hSx]
    rwa [show pre ++ ((Q ++ (e₁ :: E')) ++ [x]) = (pre ++ Q) ++ ((e₁ :: E') ++ [x]) by
      simp only [List.append_assoc], cmpList_append_same]
  exact le_transY hAF (wnf_oadd (wnf_ofSummands (nfl_append_left hpQN)) hzF) hVF hle hzV


/-- 区間 `(0, v]` の元は `0` を降下列に持つ -/
theorem descT_zero_of {v : Tm} (hv : WNF v) : DescT .zero v := desc_zero ⟨v, hv⟩

/-- `y'` は引数が `A'` を越える崩壊の閉包に入る（`lbi_coll` の一部） -/
theorem coll_hz {π A A' : Tm} (hyF : WNF (.Psi .zero π A)) (hy'F : WNF (.Psi .zero π A')) (hAA' : Lt A A')
    (hfr' : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A)) :
    ∀ s κ g, WNF (.Psi s κ g) → Lt A' g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC (.Psi .zero π A') g (.Psi s κ g) = true := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hA'F := hy'F.psi.aF
  intro s κ g hdF hA'g hyd hdπ
  have hgF := hdF.psi.aF
  have hπC : inC π g (.Psi s κ g) = true :=
    inC_of_fr_lt hπF hπF hdF hAF hgF hyF.psi.Cpi (Or.inr hdπ) (Or.inr (lt_transY hAF hA'F hgF hAA' hA'g))
      fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2t hyF f hf) hyd
  have hA'C : inC A' g (.Psi s κ g) = true :=
    inC_of_fr_lt hA'F hπF hdF hA'F hgF hy'F.psi.Ca (Or.inr hdπ) (Or.inr hA'g)
      fun f hf => lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hyF hdF (hfr' f hf) hyd
  exact inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hA'C, hA'g⟩)

/-- 目標の引数の下限の加数は目標の閉包に入る -/
theorem argR_sub_inC {π r c : Tm} {pre T : List Tm} {k : Nat} (hπF : WNF π) (hr : argR? π = some r)
    (hrT : summands r = pre ++ T) (hcT : c = ofSummands (T.take k)) :
    ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true := by
  have hrF := wnf_of_argR hπF hr
  intro g d hdF hdπ hC
  rw [hcT, inC_ofSummands]
  intro u hu
  have hu' : u ∈ summands r := by rw [hrT]; exact List.mem_append_right _ (List.mem_of_mem_take hu)
  exact inC_of_mem_summands hrF (arg_of_inC hr hC (not_lt_of_leY hdF hπF hdπ)).1 hu'

/-- 調整つきの崩壊の段の区間の下界：`A = pre ⊕ (c ⊕ x)`（`x` は主要項、`c` は目標の引数の下限 `pre ⊕ T` の
    `T` の接頭辞）、`A' = pre ⊕ B`（`B` は主要項）で、`(x, B]` の元が `x` を降下列に持つなら
    `LBI Ψ^0_π(A) Ψ^0_π(A')`。同じ目標の極小な崩壊は z 側（後者は `W - 1`、極限は素の近似の 0 番目）と単調性、
    別の目標の極小な崩壊は鎖の端の `mcanon` と単調性 -/
theorem lbi_coll_adj {π A A' : Tm} {pre : List Tm} {B c r x : Tm} {T : List Tm} {k : Nat}
    (hyF : WNF (.Psi .zero π A)) (hy'F : WNF (.Psi .zero π A'))
    (hN : NFL (pre ++ [B])) (hxF : WNF x) (hx0 : x ≠ .zero) (hxp : isPrincipal x = true) (hxB : Lt x B)
    (hD : ∀ v, WNF v → Lt x v → Le v B → DescT x v)
    (hr : argR? π = some r) (hrT : summands r = pre ++ T) (hcT : c = ofSummands (T.take k))
    (hcB : Lt c B)
    (hAe : A = oadd (ofSummands pre) (oadd c x)) (hA'e : A' = oadd (ofSummands pre) B)
    (hfr' : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A))
    (hR : RegLB (.Psi .zero π A) (.Psi .zero π A')) :
    LBI (.Psi .zero π A) (.Psi .zero π A') := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hA'F := hy'F.psi.aF
  have hy'π : Lt (.Psi .zero π A') π := lt_psi_targetY hy'F
  have hBN := hN.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hrF := wnf_of_argR hπF hr
  have hrN := nfl_summands hrF
  rw [hrT] at hrN
  have hTN := nfl_append_right hrN
  have hcF : WNF c := by rw [hcT]; exact wnf_ofSummands (ofSummands_take_le hTN k).1
  have hcC := argR_sub_inC hπF hr hrT hcT
  have hMono := adj_monoG hN hxF hxB hD hcF hcB hcC hAe hyF
  have hAA' : Lt A A' := by
    rw [hAe, hA'e]
    exact oadd_lt_oadd hpreF (wnf_oadd hcF hxF) hBN.1 (oadd_lt_prin hcF hxF hBN.2 hcB hxB)
  have hz := coll_hz hyF hy'F hAA' hfr'
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π A') → Lt (.Psi .zero π A') (.Psi ζ π A') :=
    fun ζ hζ hζF => psi0_lt_idx hy'F hζF hζ
  have hYF : WNF (oadd (ofSummands pre) B) := hA'e ▸ hA'F
  refine lbi_psi_reduce_abs hyF hy'F hy'π hR (fun ρ a hw hρπ h1 h2 hmin => ?_) fun W hw h1 h2 hmin => ?_
  · refine other_lb2 hyF hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hA'F hy'F hy'π h2 hz htop
      fun ζ c' hk hζ hAc hcA' _ => ?_
    have hb := wnf_base_psi hk hζ
    obtain ⟨hcanF, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero π c') := (mctx_chain (X := sc c') hb (.refl _)).hw0
    exact le_transY hyF hq hcanF (hMono c' hq hAc (hA'e ▸ Or.inr hcA')) h0le
  · have hWF := hw.psi.aF
    have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
      hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
    have hAW : Lt A W := by
      rcases triY hAF hWF with h | h | h
      · exact h
      · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
      · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
    have hWA' : Le W A' := by
      refine le_of_not_ltY hA'F hWF fun h => ?_
      have := psi_lt_psi_of_arg hy'F hw h fun f hf =>
        lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hyF hw (hfr' f hf) h1
      exact not_lt_of_leY hw hy'F h2 this
    have hWB : Le W (oadd (ofSummands pre) B) := hA'e ▸ hWA'
    have hw0F := fund_wnf hw WNF.zero
    by_cases hs : isSucc W = true
    · have hpF := wnf_pred hWF
      have hAp : Le A (pred W) := le_pred hWF hs hAF hAW
      have hv : validR π (pred W) = true := by
        unfold validR
        rw [hr]
        exact ltB_iff.mpr (lt_of_lt_of_leY hrF hAF hpF (arg_lt_of_psi hyF hr) hAp)
      obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
      exact le_transY hyF hq hw0F (hMono (pred W) hq hAp
        (le_transY hpF hWF hYF (Or.inr (pred_lt hWF hs)) hWB)) hle
    · have hW0 : W ≠ .zero := fun e => by rw [e] at hAW; exact not_lt_zero _ hAW
      obtain ⟨V, hVe, hqF, hle, hVW⟩ := plain_V_gen hw hW0 hs
      have hVF := hqF.psi.aF
      have hAV := adj_keyG hN hxF hx0 hxp hxB hD hr hrT hcT hcF hcB hAe hw hW0 hs hAW hWB hVe hVF hle
      have hmono := hMono V hqF hAV (le_transY hVF hWF hYF (Or.inr hVW) hWB)
      rcases zcase_plain hw hW0 hs hVe hqF with h | ⟨p, hp, hqp⟩
      · exact le_transY hyF hqF hw0F hmono h
      · exfalso
        have hpF : WNF p := hWF.of_mem_subs (fr_spec hp).1
        have hpy := hfrW p hp
        exact Lt.asymmY hyF hpF (lt_of_le_of_ltY hyF hqF hpF hmono hqp) hpy

/-- 調整つきの崩壊の段の区間の下界（`x = 0`、調整は `c = T + 1`、つまり `A = r + 1`）：有効な引数は全て `A` 以上 -/
theorem lbi_coll_adj0 {π A A' : Tm} {pre : List Tm} {B c r : Tm} {T : List Tm}
    (hyF : WNF (.Psi .zero π A)) (hy'F : WNF (.Psi .zero π A'))
    (hN : NFL (pre ++ [B]))
    (hr : argR? π = some r) (hrT : summands r = pre ++ T) (hcT : c = succT (ofSummands T))
    (hcB : Lt c B)
    (hAe : A = oadd (ofSummands pre) c) (hA'e : A' = oadd (ofSummands pre) B)
    (hfr' : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A))
    (hR : RegLB (.Psi .zero π A) (.Psi .zero π A')) :
    LBI (.Psi .zero π A) (.Psi .zero π A') := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hA'F := hy'F.psi.aF
  have hy'π : Lt (.Psi .zero π A') π := lt_psi_targetY hy'F
  have hBN := hN.1 B (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hrF := wnf_of_argR hπF hr
  have hrN := nfl_summands hrF
  rw [hrT] at hrN
  have hTN := nfl_append_right hrN
  have hTF := wnf_ofSummands hTN
  have hcF : WNF c := by rw [hcT]; exact succT_WNF hTF
  have hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true := by
    intro g d hdF hdπ hC
    rw [hcT]
    exact inC_succT (argR_sub_inC (k := T.length) hπF hr hrT (by rw [List.take_length]) g d hdF hdπ hC)
  have hB0 : Lt .zero B := zero_lt (fun e => by rw [e] at hBN; cases hBN.2)
  have hAe' : A = oadd (ofSummands pre) (oadd c .zero) := by rw [hAe, oadd_zero]
  have hMono := adj_monoG hN WNF.zero hB0 (fun v hv _ _ => descT_zero_of hv) hcF hcB hcC hAe' hyF
  -- `A = r + 1`
  have hAr : A = succT r := by
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (ofSummands T) → Le u s := by
      intro s hs u hu
      rw [summands_ofSummands _ (nfl_principal hTN)] at hu
      obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hu
      have h' : NFL (pre ++ L1 ++ u :: L2) := by simpa [List.append_assoc] using hrN
      exact le_of_ne_gtY (hTN.1 u hu).1 (hpreN.1 s hs).1 (le_of_nfl_append h' s (List.mem_append_left _ hs))
    have h1 : ∀ s, s ∈ pre → Le .one s := fun s hs => by
      by_cases e : s = .one
      · exact Or.inl e.symm
      · exact Or.inr (one_lt_of_prin (hpreN.1 s hs).1 (hpreN.1 s hs).2 e)
    rw [hAe, hcT, oadd_succT hpreN hTF hge h1, ← eq_oadd_of_summands hrF hrT]
  have hAA' : Lt A A' := by
    rw [hAe, hA'e]
    exact oadd_lt_oadd hpreF hcF hBN.1 hcB
  have hz := coll_hz hyF hy'F hAA' hfr'
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π A') → Lt (.Psi .zero π A') (.Psi ζ π A') :=
    fun ζ hζ hζF => psi0_lt_idx hy'F hζF hζ
  have hYF : WNF (oadd (ofSummands pre) B) := hA'e ▸ hA'F
  refine lbi_psi_reduce_abs hyF hy'F hy'π hR (fun ρ a hw hρπ h1 h2 hmin => ?_) fun W hw h1 h2 hmin => ?_
  · refine other_lb2 hyF hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hA'F hy'F hy'π h2 hz htop
      fun ζ c' hk hζ hAc hcA' _ => ?_
    have hb := wnf_base_psi hk hζ
    obtain ⟨hcanF, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero π c') := (mctx_chain (X := sc c') hb (.refl _)).hw0
    exact le_transY hyF hq hcanF (hMono c' hq hAc (hA'e ▸ Or.inr hcA')) h0le
  · have hWF := hw.psi.aF
    have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
      hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
    have hAW : Lt A W := by
      rcases triY hAF hWF with h | h | h
      · exact h
      · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
      · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
    have hWA' : Le W A' := by
      refine le_of_not_ltY hA'F hWF fun h => ?_
      have := psi_lt_psi_of_arg hy'F hw h fun f hf =>
        lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hyF hw (hfr' f hf) h1
      exact not_lt_of_leY hw hy'F h2 this
    have hWB : Le W (oadd (ofSummands pre) B) := hA'e ▸ hWA'
    have hw0F := fund_wnf hw WNF.zero
    by_cases hs : isSucc W = true
    · have hpF := wnf_pred hWF
      have hAp : Le A (pred W) := le_pred hWF hs hAF hAW
      have hv : validR π (pred W) = true := by
        unfold validR
        rw [hr]
        exact ltB_iff.mpr (lt_of_lt_of_leY hrF hAF hpF (arg_lt_of_psi hyF hr) hAp)
      obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
      exact le_transY hyF hq hw0F (hMono (pred W) hq hAp
        (le_transY hpF hWF hYF (Or.inr (pred_lt hWF hs)) hWB)) hle
    · have hW0 : W ≠ .zero := fun e => by rw [e] at hAW; exact not_lt_zero _ hAW
      obtain ⟨V, hVe, hqF, hle, hVW⟩ := plain_V_gen hw hW0 hs
      have hVF := hqF.psi.aF
      have hAV : Le A V := by
        rw [hAr]
        exact succT_le_of_lt hrF hVF (arg_lt_of_psi hqF hr)
      have hmono := hMono V hqF hAV (le_transY hVF hWF hYF (Or.inr hVW) hWB)
      rcases zcase_plain hw hW0 hs hVe hqF with h | ⟨p, hp, hqp⟩
      · exact le_transY hyF hqF hw0F hmono h
      · exfalso
        have hpF : WNF p := hWF.of_mem_subs (fr_spec hp).1
        have hpy := hfrW p hp
        exact Lt.asymmY hyF hpF (lt_of_le_of_ltY hyF hqF hpF hmono hqp) hpy


/-! ### 背骨の調整つきの段 -/

/-- 降下列の並び `L` で `x'` 以上の先頭部分を除いた残りは全て `x'` 未満 -/
theorem dropWhile_lt {L : List Tm} {x' : Tm} (hL : NFL L) (hx'F : WNF x') :
    ∀ s, s ∈ L.dropWhile (fun s => leB x' s) → Lt s x' := by
  intro s hs
  have hsplit := List.takeWhile_append_dropWhile (p := fun s => leB x' s) (l := L)
  have hDN : NFL (L.dropWhile (fun s => leB x' s)) := by
    have h : NFL (L.takeWhile (fun s => leB x' s) ++ L.dropWhile (fun s => leB x' s)) := by
      rw [hsplit]; exact hL
    exact nfl_append_right h
  obtain ⟨d, rest, hdr⟩ : ∃ d rest, L.dropWhile (fun s => leB x' s) = d :: rest := by
    cases e : L.dropWhile (fun s => leB x' s) with
    | nil => rw [e] at hs; cases hs
    | cons d rest => exact ⟨d, rest, rfl⟩
  have hdn := head_dropWhile_not hdr
  rw [hdr] at hDN hs
  have hdN := hDN.1 d List.mem_cons_self
  have hdx : Lt d x' := Classical.byContradiction fun hn => by
    have h := le_of_not_ltY hdN.1 hx'F hn
    rw [leB_iff.mpr (ne_gt_of_le h)] at hdn
    cases hdn
  rcases List.mem_cons.mp hs with rfl | hs
  · exact hdx
  · have hsd : Le s d := nfl_split_ge (pre := [d]) (rest := rest) hDN d List.mem_cons_self s hs
    exact lt_of_le_of_ltY (hDN.1 s (List.mem_cons_of_mem _ hs)).1 hdN.1 hx'F hsd hdx

theorem takeWhile_append_one {p : Tm → Bool} (h1 : p .one = false) :
    ∀ T : List Tm, (T ++ [Tm.one]).takeWhile p = T.takeWhile p
  | [] => by simp [List.takeWhile, h1]
  | a :: T => by
    simp only [List.cons_append, List.takeWhile_cons]
    split
    · rw [takeWhile_append_one h1 T]
    · rfl

theorem dropWhile_append_one {p : Tm → Bool} (h1 : p .one = false) :
    ∀ T : List Tm, (T ++ [Tm.one]).dropWhile p = T.dropWhile p ++ [Tm.one]
  | [] => by simp [List.dropWhile, h1]
  | a :: T => by
    simp only [List.cons_append, List.dropWhile_cons]
    split
    · exact dropWhile_append_one h1 T
    · rfl

/-- 調整 `c`（`T` の接頭辞か `T + 1`）の `x'` に吸収されない部分 `c₁`（`T = c₁ ++ T₂`）と残り `c'` -/
theorem adj_split {c x' : Tm} {T : List Tm} (hTN : NFL T) (hx'F : WNF x') (hx'1 : Lt .one x')
    (hc : (∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T)) :
    ∃ c₁ T₂ c', T = c₁ ++ T₂ ∧ (∀ s, s ∈ c₁ → Le x' s) ∧ (∀ s, s ∈ summands c' → Lt s x') ∧ WNF c' ∧
      summands c = c₁ ++ summands c' ∧
      ((∃ k', c' = ofSummands (T₂.take k')) ∨ c' = succT (ofSummands T₂)) := by
  have h1 : leB x' .one = false := by
    cases e : leB x' .one with
    | false => rfl
    | true => exact absurd hx'1 (not_lt_of_leY hx'F WNF.one (le_of_ne_gtY hx'F WNF.one (leB_iff.mp e)))
  rcases hc with ⟨k, rfl⟩ | rfl
  · have hkN := (ofSummands_take_le hTN k).1
    have hsc : summands (ofSummands (T.take k)) = T.take k := summands_ofSummands _ (nfl_principal hkN)
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = (T.take k).takeWhile (fun s => leB x' s) := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = (T.take k).dropWhile (fun s => leB x' s) := ⟨_, rfl⟩
    have hsp : c₁ ++ c₂ = T.take k := by rw [hc₁, hc₂]; exact List.takeWhile_append_dropWhile
    have hTe : T = c₁ ++ (c₂ ++ T.drop k) := by rw [← List.append_assoc, hsp, List.take_append_drop]
    have hc₂N : NFL c₂ := by
      have h : NFL (c₁ ++ c₂) := by rw [hsp]; exact hkN
      exact nfl_append_right h
    refine ⟨c₁, c₂ ++ T.drop k, ofSummands c₂, hTe, fun s hs => ?_, fun s hs => ?_,
      wnf_ofSummands hc₂N, ?_, Or.inl ⟨c₂.length, by simp⟩⟩
    · rw [hc₁] at hs
      have hsN := hkN.1 s ((List.takeWhile_sublist _).subset hs)
      exact le_of_ne_gtY hx'F hsN.1 (leB_iff.mp (mem_takeWhile_imp hs))
    · rw [summands_ofSummands _ (nfl_principal hc₂N)] at hs
      rw [hc₂] at hs
      exact dropWhile_lt hkN hx'F s hs
    · rw [hsc, summands_ofSummands _ (nfl_principal hc₂N), hsp]
  · have hTF := wnf_ofSummands hTN
    have hsc : summands (succT (ofSummands T)) = T ++ [.one] := by
      rw [summands_succT, summands_ofSummands _ (nfl_principal hTN)]
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = T.takeWhile (fun s => leB x' s) := ⟨_, rfl⟩
    obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = T.dropWhile (fun s => leB x' s) := ⟨_, rfl⟩
    have hTe : T = c₁ ++ T₂ := by rw [hc₁, hT₂]; exact List.takeWhile_append_dropWhile.symm
    have hT₂N : NFL T₂ := by
      have h : NFL (c₁ ++ T₂) := by rw [← hTe]; exact hTN
      exact nfl_append_right h
    have hT₂F := wnf_ofSummands hT₂N
    have hsc' : summands (succT (ofSummands T₂)) = T₂ ++ [.one] := by
      rw [summands_succT, summands_ofSummands _ (nfl_principal hT₂N)]
    refine ⟨c₁, T₂, succT (ofSummands T₂), hTe, fun s hs => ?_, fun s hs => ?_, succT_WNF hT₂F, ?_, Or.inr rfl⟩
    · rw [hc₁] at hs
      have hsN := hTN.1 s ((List.takeWhile_sublist _).subset hs)
      exact le_of_ne_gtY hx'F hsN.1 (leB_iff.mp (mem_takeWhile_imp hs))
    · rw [hsc'] at hs
      rcases List.mem_append.mp hs with hs | hs
      · rw [hT₂] at hs
        exact dropWhile_lt hTN hx'F s hs
      · rw [List.mem_singleton.mp hs]
        exact hx'1
    · rw [hsc, hsc', ← List.append_assoc, ← hTe]

/-- 加数が全て主要項 `x'` 未満なら `x'` 未満 -/
theorem lt_prin_of_summands {c x' : Tm} (hcF : WNF c) (hx'F : WNF x') (hx'p : isPrincipal x' = true)
    (h : ∀ s, s ∈ summands c → Lt s x') : Lt c x' := by
  cases e : summands c with
  | nil =>
    rw [eq_zero_of_summands_nil e]
    exact zero_lt (fun e' => by rw [e'] at hx'p; cases hx'p)
  | cons h0 r =>
    have hN := nfl_summands hcF
    rw [e] at hN
    exact lt_prin_of_head e hx'p (hN.1 h0 List.mem_cons_self).2 (h h0 (by rw [e]; exact List.mem_cons_self))

/-- 背骨の調整つきの `Ψ^0` の段の梯子：`A = Q ⊕ (c ⊕ x)`、`A' = Q ⊕ (c ⊕ x')`（`c` は目標の引数の下限 `Q ⊕ T` の
    `T` の接頭辞か `T + 1`、`x` は `0` か `1` より大きい主要項、`x'` は主要項）で、`(x, x']` の元が `x` を降下列に持つ
    なら `LBI Ψ^0_τ(A) Ψ^0_τ(A')`。`c` の `x'` に吸収されない部分を接頭辞に移して `lbi_coll_adj`・`lbi_coll_adj0` -/
theorem lbi_level_adj {τ c r x x' : Tm} {Q T : List Tm}
    (hyF : WNF (.Psi .zero τ (oadd (ofSummands Q) (oadd c x))))
    (hy'F : WNF (.Psi .zero τ (oadd (ofSummands Q) (oadd c x'))))
    (hN : NFL (Q ++ [x'])) (hx'1 : Lt .one x')
    (hr : argR? τ = some r) (hrT : summands r = Q ++ T)
    (hc : (∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T))
    (hxF : WNF x) (hx : x = .zero ∨ (isPrincipal x = true ∧ Lt .one x)) (hxx' : Lt x x')
    (hD : ∀ v, WNF v → Lt x v → Le v x' → DescT x v)
    (hfr' : ∀ f, f ∈ fr τ (oadd (ofSummands Q) (oadd c x')) →
      Le f (.Psi .zero τ (oadd (ofSummands Q) (oadd c x))))
    (hR : RegLB (.Psi .zero τ (oadd (ofSummands Q) (oadd c x)))
      (.Psi .zero τ (oadd (ofSummands Q) (oadd c x')))) :
    LBI (.Psi .zero τ (oadd (ofSummands Q) (oadd c x))) (.Psi .zero τ (oadd (ofSummands Q) (oadd c x'))) := by
  have hτF := hyF.psi.piF
  have hrF := wnf_of_argR hτF hr
  have hrN : NFL (Q ++ T) := hrT ▸ nfl_summands hrF
  have hQN := nfl_append_left hrN
  have hTN := nfl_append_right hrN
  have hx'N := hN.1 x' (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hx'F := hx'N.1
  have hx'p := hx'N.2
  have hcF : WNF c := by
    rcases hc with ⟨k, rfl⟩ | rfl
    · exact wnf_ofSummands (ofSummands_take_le hTN k).1
    · exact succT_WNF (wnf_ofSummands hTN)
  obtain ⟨c₁, T₂, c', hTe, hc₁, hc', hc'F, hsc, hc'k⟩ := adj_split hTN hx'F hx'1 hc
  -- 接頭辞 `pre = Q ++ c₁`
  have hrT' : summands r = (Q ++ c₁) ++ T₂ := by rw [hrT, hTe, List.append_assoc]
  have hpN : NFL (Q ++ c₁) := by
    have h : NFL ((Q ++ c₁) ++ T₂) := by rw [← hrT']; exact nfl_summands hrF
    exact nfl_append_left h
  have hpge : ∀ s, s ∈ Q ++ c₁ → Le x' s := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact nfl_split_ge hN s hs x' (List.mem_singleton.mpr rfl)
    · exact hc₁ s hs
  have hpN' : NFL ((Q ++ c₁) ++ [x']) := nfl_append hpN (nfl_of_wnf_principal hx'F hx'p) fun a b ha hb => by
    have hb' : b = x' := by simpa using hb.symm
    subst hb'
    exact ne_gt_of_le (hpge a (List.mem_of_getLast? ha))
  have hpF := wnf_ofSummands hpN
  have hc'B : Lt c' x' := lt_prin_of_summands hc'F hx'F hx'p hc'
  have hsc'N := nfl_summands hc'F
  have hcN := nfl_summands hcF
  -- `A' = pre ⊕ x'`
  have hA' : oadd (ofSummands Q) (oadd c x') = oadd (ofSummands (Q ++ c₁)) x' := by
    have hs1 : summands (oadd c x') = c₁ ++ [x'] := by
      rw [summands_oadd (summands_principal hx'p) (nfl_principal hcN) (fun s hs => by
        rw [summands_principal hx'p, List.mem_singleton] at hs; rw [hs]; exact hx'p), hsc,
        takeWhile_append_of_all _ (fun a ha => leB_iff.mpr (ne_gt_of_le (hc₁ a ha))),
        summands_principal hx'p]
      have : (summands c').takeWhile (fun s => leB x' s) = [] := by
        cases e : summands c' with
        | nil => rfl
        | cons d rest =>
          have hd := hc' d (by rw [e]; exact List.mem_cons_self)
          have hn : leB x' d = false := by
            cases e2 : leB x' d with
            | false => rfl
            | true => exact absurd hd (not_lt_of_leY hx'F (hsc'N.1 d (by rw [e]; exact List.mem_cons_self)).1
                (le_of_ne_gtY hx'F (hsc'N.1 d (by rw [e]; exact List.mem_cons_self)).1 (leB_iff.mp e2)))
          simp [List.takeWhile_cons, hn]
      rw [this, List.append_nil]
    have hcx'F := wnf_oadd hcF hx'F
    refine eq_of_summands_eq (wnf_oadd (wnf_ofSummands hQN) hcx'F) (wnf_oadd hpF hx'F) ?_
    rw [summands_oadd_le hQN hcx'F (fun s hs u hu => by
        rw [hs1] at hu
        rcases List.mem_append.mp hu with hu | hu
        · have := nfl_split_ge hrN s hs u (by rw [hTe]; exact List.mem_append_left _ hu)
          exact this
        · rw [List.mem_singleton.mp hu]; exact nfl_split_ge hN s hs x' (List.mem_singleton.mpr rfl)),
      hs1, summands_oadd_le hpN hx'F (fun s hs u hu => by
        rw [summands_principal hx'p, List.mem_singleton] at hu; rw [hu]; exact hpge s hs),
      summands_principal hx'p, List.append_assoc]
  -- `A = pre ⊕ (c' ⊕ x)`
  have hge' : ∀ y, WNF y → (∀ u, u ∈ summands y → Lt u x' ∨ u ∈ summands c') →
      ∀ s, s ∈ Q ++ c₁ → ∀ u, u ∈ summands y → Le u s := by
    intro y hyF' hy s hs u hu
    have huF := ((nfl_summands hyF').1 u hu).1
    rcases hy u hu with h | h
    · exact Or.inr (lt_of_lt_of_leY huF hx'F (hpN.1 s hs).1 h (hpge s hs))
    · exact Or.inr (lt_of_lt_of_leY huF hx'F (hpN.1 s hs).1 (hc' u h) (hpge s hs))
  have hA : oadd (ofSummands Q) (oadd c x) = oadd (ofSummands (Q ++ c₁)) (oadd c' x) := by
    have hcxF := wnf_oadd hcF hxF
    have hc'xF := wnf_oadd hc'F hxF
    have hs1 : summands (oadd c x) = c₁ ++ summands (oadd c' x) := by
      rcases hx with rfl | ⟨hxp, -⟩
      · rw [oadd_zero, oadd_zero, hsc]
      · rw [summands_oadd (summands_principal hxp) (nfl_principal hcN) (fun s hs => by
          rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp), hsc,
          takeWhile_append_of_all _ (fun a ha => leB_iff.mpr (ne_gt_of_le
            (le_transY hxF hx'F (hpN.1 a (List.mem_append_right _ ha)).1 (Or.inr hxx') (hc₁ a ha)))),
          summands_oadd (summands_principal hxp) (nfl_principal hsc'N) (fun s hs => by
            rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp), List.append_assoc]
    have hc'x : ∀ u, u ∈ summands (oadd c' x) → Lt u x' ∨ u ∈ summands c' := by
      intro u hu
      rcases hx with rfl | ⟨hxp, -⟩
      · rw [oadd_zero] at hu; exact Or.inr hu
      · rw [summands_oadd (summands_principal hxp) (nfl_principal hsc'N) (fun s hs => by
          rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp)] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact Or.inr ((List.takeWhile_sublist _).subset hu)
        · rw [summands_principal hxp, List.mem_singleton] at hu; rw [hu]; exact Or.inl hxx'
    refine eq_of_summands_eq (wnf_oadd (wnf_ofSummands hQN) hcxF) (wnf_oadd hpF hc'xF) ?_
    rw [summands_oadd_le hQN hcxF (fun s hs u hu => by
        rw [hs1] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact nfl_split_ge hrN s hs u (by rw [hTe]; exact List.mem_append_left _ hu)
        · exact hge' _ hc'xF hc'x s (List.mem_append_left _ hs) u hu),
      hs1, summands_oadd_le hpN hc'xF (hge' _ hc'xF hc'x), List.append_assoc]
  rw [hA] at hyF
  rw [hA'] at hy'F
  rw [hA, hA'] at hfr' hR ⊢
  have hc'C := hc'k
  rcases hx with rfl | ⟨hxp, hx1⟩
  · -- `x = 0`
    rcases hc'k with ⟨k', rfl⟩ | rfl
    · exfalso
      have hle : Le (oadd (ofSummands (Q ++ c₁)) (oadd (ofSummands (T₂.take k')) .zero)) r := by
        rw [oadd_zero, eq_oadd_of_summands hrF hrT']
        refine oadd_le_oadd hpF (wnf_ofSummands (ofSummands_take_le (nfl_append_right
          (show NFL ((Q ++ c₁) ++ T₂) by rw [← hrT']; exact nfl_summands hrF)) k').1)
          (wnf_ofSummands (nfl_append_right (show NFL ((Q ++ c₁) ++ T₂) by rw [← hrT']; exact nfl_summands hrF)))
          (ofSummands_take_le (nfl_append_right (show NFL ((Q ++ c₁) ++ T₂) by rw [← hrT']; exact nfl_summands hrF)) k').2
      exact not_lt_of_leY hyF.psi.aF hrF hle (arg_lt_of_psi hyF hr)
    · rw [oadd_zero] at hyF hfr' hR ⊢
      exact lbi_coll_adj0 hyF hy'F hpN' hr hrT' rfl hc'B rfl rfl hfr' hR
  · -- `x` は主要項
    have hx0 : x ≠ .zero := fun e => by rw [e] at hxp; cases hxp
    rcases hc'k with ⟨k', rfl⟩ | rfl
    · exact lbi_coll_adj hyF hy'F hpN' hxF hx0 hxp hxx' hD hr hrT' rfl hc'B rfl rfl hfr' hR
    · -- `(T₂ + 1) ⊕ x = T₂ ⊕ x`
      have hT₂N : NFL T₂ := nfl_append_right (show NFL ((Q ++ c₁) ++ T₂) by rw [← hrT']; exact nfl_summands hrF)
      have hT₂F := wnf_ofSummands hT₂N
      have hex : oadd (succT (ofSummands T₂)) x = oadd (ofSummands (T₂.take T₂.length)) x := by
        rw [List.take_length]
        have h1x : leB x .one = false := by
          cases e : leB x .one with
          | false => rfl
          | true => exact absurd hx1 (not_lt_of_leY hxF WNF.one (le_of_ne_gtY hxF WNF.one (leB_iff.mp e)))
        refine eq_of_summands_eq (wnf_oadd (succT_WNF hT₂F) hxF) (wnf_oadd hT₂F hxF) ?_
        rw [summands_oadd (summands_principal hxp) (nfl_principal (nfl_summands (succT_WNF hT₂F))) (fun s hs => by
            rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp),
          summands_oadd (summands_principal hxp) (nfl_principal (nfl_summands hT₂F)) (fun s hs => by
            rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp),
          summands_succT, takeWhile_append_one h1x]
      have hc''B : Lt (ofSummands (T₂.take T₂.length)) x' := by
        rw [List.take_length]
        refine lt_prin_of_summands hT₂F hx'F hx'p fun s hs => hc' s ?_
        rw [summands_succT]
        exact List.mem_append_left _ hs
      rw [hex] at hyF hfr' hR ⊢
      exact lbi_coll_adj hyF hy'F hpN' hxF hx0 hxp hxx' hD hr hrT' rfl hc''B rfl rfl hfr' hR

end RTKA.Fund
