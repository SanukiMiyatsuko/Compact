import Compact.FS.LadSeedLimK

/-! 調整つきの近似の列の一般形：`LadAdj` の `adj_inC`・`adj_mono`・`adj_key`・`lbi_adj` は `R` の梯子（`R[m]` が `(R[m], R)` の
元の降下列に現れる）を使うが、ここでは列の項 `x_n`（主要項、`R` 未満）と「`(x_n, R)` の元は `x_n` を降下列に持つ」だけを
仮定する（`adj_inCS`・`adj_monoS`・`adj_keyS`・`lbi_adjS`）。big 型の `R` の塔 `x_n = R[γ_n]`（降下列は塔の連鎖）に使う。 -/

namespace RTKA.Fund

open Tm W

theorem adj_inCS {π X A : Tm} {pre : List Tm} {R c : Tm} (hXF : WNF X) (hsum : summands X = pre ++ [R])
    {x : Tm} (hxF : WNF x) (hxR : Lt x R) (hD : ∀ v, WNF v → Lt x v → Lt v R → DescT x v)
    (hcF : WNF c) (hcR : Lt c R)
    (hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true)
    (hAe : A = oadd (ofSummands pre) (oadd c x))
    {U g d : Tm} (hUF : WNF U) (hAU : Le A U) (hUX : Lt U X)
    (hg : WNF g) (hd : WNF d) (hg0 : Lt .zero g) (hdπ : Le d π)
    (hB : ∀ σ, WNF σ → BigOK σ g d) (hUC : inC U g d = true) (hπC : inC π g d = true) :
    inC A g d = true := by
  subst hAe
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hyF := wnf_oadd hcF hxF
  have hyR : Lt (oadd c x) R := oadd_lt_prin hcF hxF hRN.2 hcR hxR
  have hXe := eq_oadd_last hXF hsum
  rw [hXe] at hUX
  obtain ⟨u, huF, hyu, huR, hUe, hge⟩ := between_pre hN hyF hyR hUF hAU hUX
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
    · exact hD u huF h huR
  have hxC : inC x g d = true :=
    inC_of_descT hg hd hg0 hD' huF (fun v σ hv _ _ hdv => hB σ (seqI_dom_big hv hdv).1.hσF) huC
  exact inC_oadd hpreF hyF hpreC (inC_oadd hcF hxF (hcC g d hd hdπ hπC) hxC)

/-- 調整つきの近似の単調性：`A ≤ V < X` で `Ψ^0_π(V)` が標準形なら `Ψ^0_π(A) ≤ Ψ^0_π(V)` -/
theorem adj_monoS {π X A : Tm} {pre : List Tm} {R c : Tm} (hXF : WNF X) (hsum : summands X = pre ++ [R])
    {x : Tm} (hxF : WNF x) (hxR : Lt x R) (hD : ∀ v, WNF v → Lt x v → Lt v R → DescT x v)
    (hcF : WNF c) (hcR : Lt c R) (hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true)
    (hAe : A = oadd (ofSummands pre) (oadd c x)) (hy : WNF (.Psi .zero π A)) :
    ∀ V : Tm, WNF (.Psi .zero π V) → Le A V → Lt V X → Le (.Psi .zero π A) (.Psi .zero π V) := by
  have hπF := hy.psi.piF
  have hAF := hy.psi.aF
  intro V hq
  refine WellFounded.induction (C := fun V : NF => WNF (.Psi .zero π V.1) → Le A V.1 → Lt V.1 X →
    Le (.Psi .zero π A) (.Psi .zero π V.1)) wellFounded_isNF ⟨V, hq.psi.aF⟩ ?_ hq
  intro V ih hq hAV hVX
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
    have h1 := ih ⟨pred V.1, hpF⟩ (pred_lt V.2 hs) hq' hAp (lt_transY hpF V.2 hXF (pred_lt V.2 hs) hVX)
    exact le_transY hy hq' hq h1 (Or.inr (psi_pred_lt hq' hq hs))
  · have hV0 : Lt .zero V.1 := lt_of_le_of_ltY WNF.zero hAF V.2 (zero_le A) hlt
    refine le_psi_of_inC hy hq (Or.inr hlt) ?_
    exact adj_inCS hXF hsum hxF hxR hD hcF hcR hcC hAe V.2 (Or.inr hlt) hVX V.2 hq hV0
      (Or.inr (lt_psi_targetY hq))
      (fun σ hσ => Or.inr fun q hq' hqV => succT_lt_of_not_succ (wnf_of_argR hσ hq') V.2 hs hqV)
      (inC_arg_psi hq) (inC_tgt_of_k2t hq fun v hv => FWOrder.k2t hq v hv)

/-! ### 素の近似の 0 番目の評価 -/


theorem adj_keyS {π X A : Tm} {pre : List Tm} {R c r : Tm} {T : List Tm} {k : Nat}
    (hXF : WNF X) (hsum : summands X = pre ++ [R])
    {x : Tm} (hxF : WNF x) (hx0 : x ≠ .zero) (hxp : isPrincipal x = true) (hxR : Lt x R)
    (hD : ∀ v, WNF v → Lt x v → Lt v R → DescT x v)
    (hr : argR? π = some r) (hrT : summands r = pre ++ T) (hcT : c = ofSummands (T.take k))
    (hcF : WNF c) (hcR : Lt c R)
    (hAe : A = oadd (ofSummands pre) (oadd c x))
    {W V : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    (hAW : Lt A W) (hWX : Lt W X)
    (hVe : ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V) (hVF : WNF V) (hW0V : Le (fund W .zero) V) : Le A V := by
  have hWF := hw.psi.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hyF := wnf_oadd hcF hxF
  have hyR : Lt (oadd c x) R := oadd_lt_prin hcF hxF hRN.2 hcR hxR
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
  have hXe := eq_oadd_last hXF hsum
  obtain ⟨u, huF, hyu, huR, hWe, hge⟩ := between_pre hN hyF hyR hWF (hAe ▸ Or.inr hAW) (hXe ▸ hWX)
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
  have hLRl : Lt L R := lt_of_le_of_ltY hLN.1 huF hRN.1 hLu huR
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
  have hsA : summands A = pre ++ (cc ++ summands x) := by
    rw [hAe, summands_oadd_pre hpreN hyF (head_le_pre (rest := []) hN hyF hyR), hsy]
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
  -- `Q` が `c` の吸収されない部分を含むことはない（`R` の梯子に反する）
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
    have hu'R := lt_of_le_of_ltY hu'F huF hRN.1 hu'u huR
    have hD2 := hD _ hu'F hxu' hu'R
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
    have hD3 := hD L hLN.1 hxL hLRl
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

/-! ### 調整つきの素の近似の列の区間の下界 -/

/-- 調整つきの近似の列（`t[n] = Ψ^0_π(pre ⊕ (c ⊕ x_n))`、`c` は目標の引数の下限 `pre ⊕ T` の `T` の接頭辞、`x_n` は主要項で
    `(x_n, R)` の元は `x_n` を降下列に持つ）の隣り合う項の区間の下界 -/
theorem lbi_adjS {π X : Tm} {pre : List Tm} {R c : Tm} {x : Nat → Tm}
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ [R])
    (hd : dom (.Psi .zero π X) = .omega)
    (hseq : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c (x n))))
    (hxF : ∀ n, WNF (x n)) (hxR : ∀ n, Lt (x n) R) (hx0 : ∀ n, x n ≠ .zero) (hxp : ∀ n, isPrincipal (x n) = true)
    (hD : ∀ n v, WNF v → Lt (x n) v → Lt v R → DescT (x n) v)
    (hcT : ∃ r T k, argR? π = some r ∧ summands r = pre ++ T ∧ c = ofSummands (T.take k)) (n : Nat) :
    LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨r, T, k, hr, hrT, hcT⟩ := hcT
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hy := hseq n
  obtain ⟨A, hAe⟩ : ∃ A, A = oadd (ofSummands pre) (oadd c (x n)) := ⟨_, rfl⟩
  rw [← hAe] at hy
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hG n).1
  have hyt : Lt (.Psi .zero π A) (.Psi .zero π X) := hy ▸ (hG n).2.1
  have hy'F := (hG (n + 1)).1
  have hy't := (hG (n + 1)).2.1
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hAF := hyF.psi.aF
  have htπ := lt_psi_targetY ht
  have hy'π : Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) π := lt_transY hy'F ht hπF hy't htπ
  -- `X` の前線は `t[n]` 未満（隙間）
  have hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A) := fun f hf => by
    have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hy] at this
  have hAX : Lt A X := by
    rcases triY hAF hXF with h | h | h
    · exact h
    · rw [h] at hyt; exact absurd hyt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hyF h hgapX) (Lt.asymmY hyF ht hyt)
  -- 調整 `c` の性質
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hrF := wnf_of_argR hπF hr
  have hrN := nfl_summands hrF
  rw [hrT] at hrN
  have hTN := nfl_append_right hrN
  have hcF : WNF c := by rw [hcT]; exact wnf_ofSummands (ofSummands_take_le hTN k).1
  have hxnF := hxF n
  have hyR : Lt (oadd c (x n)) R := by
    refine Classical.byContradiction fun hn => ?_
    have hRy : Le R (oadd c (x n)) := le_of_not_ltY (wnf_oadd hcF hxnF) hRN.1 hn
    have h1 := oadd_le_oadd hpreF hRN.1 (wnf_oadd hcF hxnF) hRy
    rw [← eq_oadd_last hXF hsum, ← hAe] at h1
    exact not_lt_of_leY hXF hAF h1 hAX
  have hcR : Lt c R := lt_of_le_of_ltY hcF (wnf_oadd hcF hxnF) hRN.1 (le_oadd_left hcF hxnF) hyR
  have hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true := by
    intro g d hdF hdπ hC
    rw [hcT, inC_ofSummands]
    intro u hu
    have hu' : u ∈ summands r := by rw [hrT]; exact List.mem_append_right _ (List.mem_of_mem_take hu)
    exact inC_of_mem_summands hrF (arg_of_inC hr hC (not_lt_of_leY hdF hπF hdπ)).1 hu'
  have hMono := adj_monoS hXF hsum hxnF (hxR n) (hD n) hcF hcR hcC hAe hyF
  -- 別の目標の極小な崩壊：鎖の端の `mcanon`
  have hM : ∀ ζ c', WNF (.Psi ζ π c') → ζ ≠ .zero → Le A c' → Lt c' X →
      (∀ f, f ∈ fr π c' → Lt f (.Psi .zero π A)) →
      Le (.Psi .zero π A) (mcanon (.Psi ζ π c') π c' ζ) := by
    intro ζ c' hk hζ hAc hcX _
    have hb := wnf_base_psi hk hζ
    obtain ⟨hcanF, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero π c') := (mctx_chain (X := sc c') hb (.refl _)).hw0
    exact le_transY hyF hq hcanF (hMono c' hq hAc hcX) h0le
  refine lbi_psi_reduce ht hd n hy hy'π (other_of_hM ht hd n hy hM) ?_
  -- 同じ目標の極小な崩壊 `w = Ψ^0_π(W)`
  intro W hw h1 h2 hmin
  have hWF := hw.psi.aF
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
    hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
  have hAW : Lt A W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
  have hwt : Lt (.Psi .zero π W) (.Psi .zero π X) := lt_of_le_of_ltY hw hy'F ht h2 hy't
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at hwt; exact absurd hwt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hw
        (hgapX f hf) h1) (Lt.asymmY hw ht hwt)
  have hw0F := fund_wnf hw WNF.zero
  by_cases hs : isSucc W = true
  · -- 後者：`Ψ^0_π(W - 1) ≤ w[0]`
    have hpF := wnf_pred hWF
    have hAp : Le A (pred W) := le_pred hWF hs hAF hAW
    have hv : validR π (pred W) = true := by
      unfold validR
      rw [hr]
      exact ltB_iff.mpr (lt_of_lt_of_leY hrF hAF hpF (arg_lt_of_psi hyF hr) hAp)
    obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
    exact le_transY hyF hq hw0F (hMono (pred W) hq hAp (lt_transY hpF hWF hXF (pred_lt hWF hs) hWX)) hle
  · -- 極限：素の近似の 0 番目 `Ψ^0_π(V)`（`V ≥ A`）
    have hW0 : W ≠ .zero := fun e => by rw [e] at hAW; exact not_lt_zero _ hAW
    obtain ⟨V, hVe, hqF, hle, hVW⟩ := plain_V_gen hw hW0 hs
    have hVF := hqF.psi.aF
    have hAV := adj_keyS hXF hsum hxnF (hx0 n) (hxp n) (hxR n) (hD n) hr hrT hcT hcF hcR hAe hw hW0 hs hAW hWX hVe hVF hle
    have hmono := hMono V hqF hAV (lt_transY hVF hWF hXF hVW hWX)
    rcases zcase_plain hw hW0 hs hVe hqF with h | ⟨p, hp, hqp⟩
    · exact le_transY hyF hqF hw0F hmono h
    · exfalso
      have hpF : WNF p := hWF.of_mem_subs (fr_spec hp).1
      have hpy := hfrW p hp
      exact Lt.asymmY hyF hpF (lt_of_le_of_ltY hyF hqF hpF hmono hqp) hpy



/-- `lbi_adjS` の一段の形（列の項 `x` についての仮定はこの段だけ） -/
theorem lbi_adjS1 {π X : Tm} {pre : List Tm} {R c : Tm} {x : Tm}
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ [R])
    (hd : dom (.Psi .zero π X) = .omega)
    (n : Nat) (hseq : (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c x)))
    (hxF : WNF x) (hxR : Lt x R) (hx0 : x ≠ .zero) (hxp : isPrincipal x = true)
    (hD : ∀ v, WNF v → Lt x v → Lt v R → DescT x v)
    (hcT : ∃ r T k, argR? π = some r ∧ summands r = pre ++ T ∧ c = ofSummands (T.take k)) :
    LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨r, T, k, hr, hrT, hcT⟩ := hcT
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hy := hseq
  obtain ⟨A, hAe⟩ : ∃ A, A = oadd (ofSummands pre) (oadd c x) := ⟨_, rfl⟩
  rw [← hAe] at hy
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hG n).1
  have hyt : Lt (.Psi .zero π A) (.Psi .zero π X) := hy ▸ (hG n).2.1
  have hy'F := (hG (n + 1)).1
  have hy't := (hG (n + 1)).2.1
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hAF := hyF.psi.aF
  have htπ := lt_psi_targetY ht
  have hy'π : Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) π := lt_transY hy'F ht hπF hy't htπ
  -- `X` の前線は `t[n]` 未満（隙間）
  have hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A) := fun f hf => by
    have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hy] at this
  have hAX : Lt A X := by
    rcases triY hAF hXF with h | h | h
    · exact h
    · rw [h] at hyt; exact absurd hyt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hyF h hgapX) (Lt.asymmY hyF ht hyt)
  -- 調整 `c` の性質
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hrF := wnf_of_argR hπF hr
  have hrN := nfl_summands hrF
  rw [hrT] at hrN
  have hTN := nfl_append_right hrN
  have hcF : WNF c := by rw [hcT]; exact wnf_ofSummands (ofSummands_take_le hTN k).1
  have hxnF := hxF
  have hyR : Lt (oadd c x) R := by
    refine Classical.byContradiction fun hn => ?_
    have hRy : Le R (oadd c x) := le_of_not_ltY (wnf_oadd hcF hxnF) hRN.1 hn
    have h1 := oadd_le_oadd hpreF hRN.1 (wnf_oadd hcF hxnF) hRy
    rw [← eq_oadd_last hXF hsum, ← hAe] at h1
    exact not_lt_of_leY hXF hAF h1 hAX
  have hcR : Lt c R := lt_of_le_of_ltY hcF (wnf_oadd hcF hxnF) hRN.1 (le_oadd_left hcF hxnF) hyR
  have hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true := by
    intro g d hdF hdπ hC
    rw [hcT, inC_ofSummands]
    intro u hu
    have hu' : u ∈ summands r := by rw [hrT]; exact List.mem_append_right _ (List.mem_of_mem_take hu)
    exact inC_of_mem_summands hrF (arg_of_inC hr hC (not_lt_of_leY hdF hπF hdπ)).1 hu'
  have hMono := adj_monoS hXF hsum hxnF hxR hD hcF hcR hcC hAe hyF
  -- 別の目標の極小な崩壊：鎖の端の `mcanon`
  have hM : ∀ ζ c', WNF (.Psi ζ π c') → ζ ≠ .zero → Le A c' → Lt c' X →
      (∀ f, f ∈ fr π c' → Lt f (.Psi .zero π A)) →
      Le (.Psi .zero π A) (mcanon (.Psi ζ π c') π c' ζ) := by
    intro ζ c' hk hζ hAc hcX _
    have hb := wnf_base_psi hk hζ
    obtain ⟨hcanF, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero π c') := (mctx_chain (X := sc c') hb (.refl _)).hw0
    exact le_transY hyF hq hcanF (hMono c' hq hAc hcX) h0le
  refine lbi_psi_reduce ht hd n hy hy'π (other_of_hM ht hd n hy hM) ?_
  -- 同じ目標の極小な崩壊 `w = Ψ^0_π(W)`
  intro W hw h1 h2 hmin
  have hWF := hw.psi.aF
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
    hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
  have hAW : Lt A W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
  have hwt : Lt (.Psi .zero π W) (.Psi .zero π X) := lt_of_le_of_ltY hw hy'F ht h2 hy't
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at hwt; exact absurd hwt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hw
        (hgapX f hf) h1) (Lt.asymmY hw ht hwt)
  have hw0F := fund_wnf hw WNF.zero
  by_cases hs : isSucc W = true
  · -- 後者：`Ψ^0_π(W - 1) ≤ w[0]`
    have hpF := wnf_pred hWF
    have hAp : Le A (pred W) := le_pred hWF hs hAF hAW
    have hv : validR π (pred W) = true := by
      unfold validR
      rw [hr]
      exact ltB_iff.mpr (lt_of_lt_of_leY hrF hAF hpF (arg_lt_of_psi hyF hr) hAp)
    obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
    exact le_transY hyF hq hw0F (hMono (pred W) hq hAp (lt_transY hpF hWF hXF (pred_lt hWF hs) hWX)) hle
  · -- 極限：素の近似の 0 番目 `Ψ^0_π(V)`（`V ≥ A`）
    have hW0 : W ≠ .zero := fun e => by rw [e] at hAW; exact not_lt_zero _ hAW
    obtain ⟨V, hVe, hqF, hle, hVW⟩ := plain_V_gen hw hW0 hs
    have hVF := hqF.psi.aF
    have hAV := adj_keyS hXF hsum hxnF hx0 hxp hxR hD hr hrT hcT hcF hcR hAe hw hW0 hs hAW hWX hVe hVF hle
    have hmono := hMono V hqF hAV (lt_transY hVF hWF hXF hVW hWX)
    rcases zcase_plain hw hW0 hs hVe hqF with h | ⟨p, hp, hqp⟩
    · exact le_transY hyF hqF hw0F hmono h
    · exfalso
      have hpF : WNF p := hWF.of_mem_subs (fr_spec hp).1
      have hpy := hfrW p hp
      exact Lt.asymmY hyF hpF (lt_of_le_of_ltY hyF hqF hpF hmono hqp) hpy




/-- 調整 `c = T + 1`、列の項 `0` の段（`A = r + 1`：有効な引数は全て `A` 以上） -/
theorem lbi_adjS0 {π X : Tm} {pre : List Tm} {R c : Tm} 
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ [R])
    (hd : dom (.Psi .zero π X) = .omega)
    (n : Nat) (hseq : (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c .zero)))
    (hcT : ∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧ c = succT (ofSummands T)) :
    LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨r, T, hr, hrT, hcT⟩ := hcT
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hy := hseq
  obtain ⟨A, hAe⟩ : ∃ A, A = oadd (ofSummands pre) (oadd c .zero) := ⟨_, rfl⟩
  rw [← hAe] at hy
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hG n).1
  have hyt : Lt (.Psi .zero π A) (.Psi .zero π X) := hy ▸ (hG n).2.1
  have hy'F := (hG (n + 1)).1
  have hy't := (hG (n + 1)).2.1
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hAF := hyF.psi.aF
  have htπ := lt_psi_targetY ht
  have hy'π : Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) π := lt_transY hy'F ht hπF hy't htπ
  -- `X` の前線は `t[n]` 未満（隙間）
  have hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A) := fun f hf => by
    have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hy] at this
  have hAX : Lt A X := by
    rcases triY hAF hXF with h | h | h
    · exact h
    · rw [h] at hyt; exact absurd hyt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hyF h hgapX) (Lt.asymmY hyF ht hyt)
  -- 調整 `c` の性質
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hrF := wnf_of_argR hπF hr
  have hrN := nfl_summands hrF
  rw [hrT] at hrN
  have hTN := nfl_append_right hrN
  have hTF := wnf_ofSummands hTN
  have hcF : WNF c := by rw [hcT]; exact succT_WNF hTF
  have hxnF : WNF Tm.zero := WNF.zero
  have hyR : Lt (oadd c .zero) R := by
    refine Classical.byContradiction fun hn => ?_
    have hRy : Le R (oadd c .zero) := le_of_not_ltY (wnf_oadd hcF hxnF) hRN.1 hn
    have h1 := oadd_le_oadd hpreF hRN.1 (wnf_oadd hcF hxnF) hRy
    rw [← eq_oadd_last hXF hsum, ← hAe] at h1
    exact not_lt_of_leY hXF hAF h1 hAX
  have hcR : Lt c R := lt_of_le_of_ltY hcF (wnf_oadd hcF hxnF) hRN.1 (le_oadd_left hcF hxnF) hyR
  have hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true := by
    intro g d hdF hdπ hC
    rw [hcT]
    refine inC_succT ?_
    rw [inC_ofSummands]
    intro u hu
    have hu' : u ∈ summands r := by rw [hrT]; exact List.mem_append_right _ hu
    exact inC_of_mem_summands hrF (arg_of_inC hr hC (not_lt_of_leY hdF hπF hdπ)).1 hu'
  have hR0 : Lt .zero R := zero_lt (fun e => by rw [e] at hRN; cases hRN.2)
  have hMono := adj_monoS hXF hsum hxnF hR0 (fun v hv _ _ => desc_zero ⟨v, hv⟩) hcF hcR hcC hAe hyF
  -- `A = r + 1`
  have hAr : A = succT r := by
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (ofSummands T) → Le u s := by
      intro s hs u hu
      rw [summands_ofSummands _ (nfl_principal hTN)] at hu
      exact nfl_split_ge hrN s hs u hu
    have h1 : ∀ s, s ∈ pre → Le .one s := fun s hs => by
      by_cases e : s = .one
      · exact Or.inl e.symm
      · exact Or.inr (one_lt_of_prin (hpreN.1 s hs).1 (hpreN.1 s hs).2 e)
    rw [hAe, oadd_zero, hcT, oadd_succT hpreN hTF hge h1, ← eq_oadd_of_summands hrF hrT]
  -- 別の目標の極小な崩壊：鎖の端の `mcanon`
  have hM : ∀ ζ c', WNF (.Psi ζ π c') → ζ ≠ .zero → Le A c' → Lt c' X →
      (∀ f, f ∈ fr π c' → Lt f (.Psi .zero π A)) →
      Le (.Psi .zero π A) (mcanon (.Psi ζ π c') π c' ζ) := by
    intro ζ c' hk hζ hAc hcX _
    have hb := wnf_base_psi hk hζ
    obtain ⟨hcanF, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero π c') := (mctx_chain (X := sc c') hb (.refl _)).hw0
    exact le_transY hyF hq hcanF (hMono c' hq hAc hcX) h0le
  refine lbi_psi_reduce ht hd n hy hy'π (other_of_hM ht hd n hy hM) ?_
  -- 同じ目標の極小な崩壊 `w = Ψ^0_π(W)`
  intro W hw h1 h2 hmin
  have hWF := hw.psi.aF
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
    hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
  have hAW : Lt A W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
  have hwt : Lt (.Psi .zero π W) (.Psi .zero π X) := lt_of_le_of_ltY hw hy'F ht h2 hy't
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at hwt; exact absurd hwt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hw
        (hgapX f hf) h1) (Lt.asymmY hw ht hwt)
  have hw0F := fund_wnf hw WNF.zero
  by_cases hs : isSucc W = true
  · -- 後者：`Ψ^0_π(W - 1) ≤ w[0]`
    have hpF := wnf_pred hWF
    have hAp : Le A (pred W) := le_pred hWF hs hAF hAW
    have hv : validR π (pred W) = true := by
      unfold validR
      rw [hr]
      exact ltB_iff.mpr (lt_of_lt_of_leY hrF hAF hpF (arg_lt_of_psi hyF hr) hAp)
    obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
    exact le_transY hyF hq hw0F (hMono (pred W) hq hAp (lt_transY hpF hWF hXF (pred_lt hWF hs) hWX)) hle
  · -- 極限：素の近似の 0 番目 `Ψ^0_π(V)`（`V ≥ A`）
    have hW0 : W ≠ .zero := fun e => by rw [e] at hAW; exact not_lt_zero _ hAW
    obtain ⟨V, hVe, hqF, hle, hVW⟩ := plain_V_gen hw hW0 hs
    have hVF := hqF.psi.aF
    have hAV : Le A V := by
      rw [hAr]
      exact succT_le_of_lt hrF hVF (arg_lt_of_psi hqF hr)
    have hmono := hMono V hqF hAV (lt_transY hVF hWF hXF hVW hWX)
    rcases zcase_plain hw hW0 hs hVe hqF with h | ⟨p, hp, hqp⟩
    · exact le_transY hyF hqF hw0F hmono h
    · exfalso
      have hpF : WNF p := hWF.of_mem_subs (fr_spec hp).1
      have hpy := hfrW p hp
      exact Lt.asymmY hyF hpF (lt_of_le_of_ltY hyF hqF hpF hmono hqp) hpy



/-- `1` より大きい主要項は後ろの `+1` を吸収する：`(a + 1) ⊕ x = a ⊕ x` -/
theorem oadd_succT_absorb {a x : Tm} (haF : WNF a) (hxF : WNF x) (hxp : isPrincipal x = true) (hx1 : Lt .one x) :
    oadd (succT a) x = oadd a x := by
  have h1x : leB x .one = false := by
    cases e : leB x .one with
    | false => rfl
    | true => exact absurd hx1 (not_lt_of_leY hxF WNF.one (le_of_ne_gtY hxF WNF.one (leB_iff.mp e)))
  refine eq_of_summands_eq (wnf_oadd (succT_WNF haF) hxF) (wnf_oadd haF hxF) ?_
  rw [summands_oadd (summands_principal hxp) (nfl_principal (nfl_summands (succT_WNF haF))) (fun s hs => by
      rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp),
    summands_oadd (summands_principal hxp) (nfl_principal (nfl_summands haF)) (fun s hs => by
      rw [summands_principal hxp, List.mem_singleton] at hs; rw [hs]; exact hxp),
    summands_succT, takeWhile_append_one h1x]

/-- 旧方式の K の対角化で外側に有効性の調整 `c`（`π` の引数の下限の `pre` の後ろの接頭辞か `+1`）がある列の区間の下界
    （`R` は `KOldLad`。各段は `lbi_adjS1`、`0` 番目の段の列の項が `0` なら `lbi_adjS0`） -/
theorem lbi_diag_Kold_c {π X c : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} {R : Tm} (hsum : summands X = pre ++ [R]) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hL : KOldLad m R) (i j : Nat)
    (hc : ∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧
      ((∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T)))
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨r, T, hr, hrT, hcf⟩ := hc
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hrF := wnf_of_argR hπF hr
  have hrN : NFL (pre ++ T) := hrT ▸ nfl_summands hrF
  have hTN := nfl_append_right hrN
  have hTF := wnf_ofSummands hTN
  have hcF : WNF c := by
    rcases hcf with ⟨k, rfl⟩ | rfl
    · exact wnf_ofSummands (ofSummands_take_le hTN k).1
    · exact succT_WNF hTF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).2
  have H : KOld m X c .zero pre [] R (info R).seq :=
    ⟨hm, hXF, hsum, hB, hcF, WNF.zero,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq c .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq c .zero k) (.K m) := fun k => (H.tower k).2
  have hLx := hL.1 _ _ _ _ _ H
  obtain ⟨hbx, hγp, hsh, -, hξx⟩ := H.tower_facts
  -- 共終性
  have hRC : SeqC R (info R).seq := seqC_all R hRF
  unfold SeqC at hRC
  rw [hrd] at hRC
  have hcof : ∀ c', WNF c' → Lt c' R → ∃ k, Lt c' ((info R).seq.big (oT m pre (info R).seq c .zero k)) := by
    intro c' hcF' hcR
    obtain ⟨N, hN'⟩ := virt_bound hm (fr (.K m) c') fun f hf =>
      ⟨hcF'.of_mem_subs (fr_spec hf).1, (fr_spec hf).2⟩
    refine ⟨N + 1 + 1, ?_⟩
    have e := H.form2 N
    refine hRC c' _ hcF' hcR (hγF _) (hγK _) (by rw [e]; exact Cl.of_xi (wnf_virtK hm _)) fun f hf => ?_
    rw [e]
    exact lt_transY (hcF'.of_mem_subs (fr_spec hf).1) (wnf_virtK hm N) (wnf_virtK hm _) (hN' f hf)
      (virtK_mono hm N)
  -- 列の項は `Ψ^0_π(pre ⊕ (c ⊕ R[γ_{n+i}]))`
  have hval : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c ((info R).seq.big (oT m pre (info R).seq c .zero (n + i))))) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j (n + i) hrd hlt, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)),
      gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c _) .zero)) = _
    rw [nsum_zero _ (wnf_oadd hcF (H.x_F _))]
  have hD : ∀ k v, WNF v → Lt ((info R).seq.big (oT m pre (info R).seq c .zero k)) v → Lt v R →
      DescT ((info R).seq.big (oT m pre (info R).seq c .zero k)) v := fun k v hv h1 h2 =>
    desc_of_tower (x := fun k => (info R).seq.big (oT m pre (info R).seq c .zero k))
      H.x_F H.x_mono hLx hcof k v hv h1 h2
  intro n
  have hxF := H.x_F (n + i)
  have hxR := H.hxR (hγF (n + i)) (hγK (n + i))
  -- 列の項は `0` か `1` でない主要項
  have hxc : (info R).seq.big (oT m pre (info R).seq c .zero (n + i)) = .zero ∨
      (isPrincipal ((info R).seq.big (oT m pre (info R).seq c .zero (n + i))) = true ∧
        Lt .one ((info R).seq.big (oT m pre (info R).seq c .zero (n + i)))) := by
    by_cases hRK : R = .K m
    · subst hRK
      rcases hξx (n + i) with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, one_lt_of_prin hxF h1 h2⟩
    · have hKR : Lt (.K m) R := by
        rcases hRU.hσle with e | h
        · exact absurd e.symm hRK
        · exact h
      have hRG : BigGap R (.K m) (info R).seq := by
        have h := seqI_all R hRF
        unfold SeqI at h
        rw [hrd] at h
        exact h.2.1 (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).2
      have hKx := hRG _ (hγF (n + i)) (hγK (n + i)) (.K m) hRU.hσs hKR.ne hKR
      have hx0 : (info R).seq.big (oT m pre (info R).seq c .zero (n + i)) ≠ .zero := fun e => by
        rw [e] at hKx
        exact not_lt_zero _ hKx
      have hxp : isPrincipal ((info R).seq.big (oT m pre (info R).seq c .zero (n + i))) = true := by
        cases hk : n + i with
        | zero =>
          rw [hk] at hx0
          rcases hL.2.2.1 with h | h
          · exact absurd h hx0
          · exact h
        | succ k' =>
          exact hL.2.1 _ (hk ▸ hγF (n + i)) (by rw [hbx k']; exact hγp k')
      refine Or.inr ⟨hxp, lt_transY WNF.one hKF hxF ?_ hKx⟩
      exact lt_of_lev_lt' (by simp only [lev]; omega)
  rcases hxc with hx0 | ⟨hxp, hx1⟩
  · -- `x = 0`：調整は `T + 1`
    rcases hcf with ⟨k, hk⟩ | hk
    · exfalso
      have hy := (seqI_dom_nat ht hd).1.good n |>.1
      rw [hval n, hx0, oadd_zero] at hy
      have hle : Le (oadd (ofSummands pre) c) r := by
        rw [hk, eq_oadd_of_summands hrF hrT]
        exact oadd_le_oadd hpreF (wnf_ofSummands (ofSummands_take_le hTN k).1) hTF
          (ofSummands_take_le hTN k).2
      exact not_lt_of_leY hy.psi.aF hrF hle (arg_lt_of_psi hy hr)
    · have hv := hval n
      rw [hx0] at hv
      exact lbi_adjS0 ht hsum hd n hv ⟨r, T, hr, hrT, hk⟩
  · have hx0 : (info R).seq.big (oT m pre (info R).seq c .zero (n + i)) ≠ .zero := fun e => by
      rw [e] at hxp
      cases hxp
    rcases hcf with ⟨k, hk⟩ | hk
    · exact lbi_adjS1 ht hsum hd n (hval n) hxF hxR hx0 hxp (hD (n + i)) ⟨r, T, k, hr, hrT, hk⟩
    · have heq : oadd c ((info R).seq.big (oT m pre (info R).seq c .zero (n + i))) =
          oadd (ofSummands (T.take T.length)) ((info R).seq.big (oT m pre (info R).seq c .zero (n + i))) := by
        rw [List.take_length, ← oadd_succT_absorb hTF hxF hxp hx1, ← hk]
      have hv := hval n
      rw [heq] at hv
      exact lbi_adjS1 ht hsum hd n hv hxF hxR hx0 hxp (hD (n + i)) ⟨r, T, T.length, hr, hrT, rfl⟩


/-! ### 葉の帰着 -/

/-- 対角化の残り（旧方式の K の対角化で外側に調整 `c` がある場合も除く） -/
def DiagRestGen10 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true) →
    ¬ (σ = π ∧ R ≠ π ∧ c = .zero ∧ i = 0) →
    ¬ (σ ≠ π ∧ IsTgt σ ∧ R ≠ σ ∧ c = .zero ∧ i = 0 ∧ PSpine σ R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ OSp m R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) →
    ¬ (∃ m, σ = .K m ∧ c = .zero ∧ kOld m pre R = true ∧ KOldLad m R) →
    ¬ (∃ m, σ = .K m ∧ kOld m pre R = true ∧ KOldLad m R ∧ ∃ r T, argR? π = some r ∧ summands r = pre ++ T ∧
      ((∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T))) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen9_of (h : DiagRestGen10) : DiagRestGen9 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hko hkc hkp hkl hIH
  by_cases hkc' : ∃ m, σ = .K m ∧ kOld m pre R = true ∧ KOldLad m R ∧ ∃ r T, argR? π = some r ∧
      summands r = pre ++ T ∧ ((∃ k, c = ofSummands (T.take k)) ∨ c = succT (ofSummands T))
  · obtain ⟨m, rfl, hold, hL, hc⟩ := hkc'
    exact ladL_of_nat fun hd n => lbi_diag_Kold_c ht hd hsum hdR hl hold hL i j hc he n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hin hout hko hkc hkp hkl hkc' hIH

/-- 全体の帰着（旧方式の K の対角化で外側に調整 `c` がある場合を証明した後の葉） -/
theorem ladderLB_of_leaves48 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest4)
    (hSA : SuccAppRest21) (hSD : SuccDeadRest) (hSI : SuccIdxRest7) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves47 hI (diagRestGen9_of hD) hS hSA hSD hSI hSM hFS hFL hFM

end RTKA.Fund
