import Compact.FS.LadAdjS

/-! `LadAdjS` の調整つきの近似の列の一般形の変形：降下列の仮定を `(x_n, B)`（`B` は `t[n+1]` の引数より上の上界）に
制限し、`C` への所属は直接仮定する（`K_m` の正準な塔は `K_m` に共終でなく、その頂点より上では降下列が塔を飛ばすため）。 -/

namespace RTKA.Fund

open Tm W

theorem adj_inCT {π X A : Tm} {pre : List Tm} {R c : Tm} (hXF : WNF X) (hsum : summands X = pre ++ [R])
    {x : Tm} (hxF : WNF x) (hxR : Lt x R) (hxCg : ∀ g d, WNF g → WNF d → Le d π → inC π g d = true → inC (ofSummands pre) g d = true → Le A g → inC x g d = true)
    (hcF : WNF c) (hcR : Lt c R)
    (hcC : ∀ g d, WNF d → Le d π → inC π g d = true → inC c g d = true)
    (hAe : A = oadd (ofSummands pre) (oadd c x))
    {U g d : Tm} (hUF : WNF U) (hAU : Le A U) (hUX : Lt U X)
    (hg : WNF g) (hd : WNF d) (hg0 : Lt .zero g) (hdπ : Le d π)
    (hB : ∀ σ, WNF σ → BigOK σ g d) (hUC : inC U g d = true) (hπC : inC π g d = true) (hAg : Le A g) :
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
  have hxC : inC x g d = true := hxCg g d hg hd hdπ hπC hpreC hAg
  exact inC_oadd hpreF hyF hpreC (inC_oadd hcF hxF (hcC g d hd hdπ hπC) hxC)

/-- 調整つきの近似の単調性（`C` への所属を直接仮定）：`A ≤ V < X` で `Ψ^0_π(V)` が標準形なら `Ψ^0_π(A) ≤ Ψ^0_π(V)` -/
theorem adj_monoT {π X A : Tm} {pre : List Tm} {R c : Tm} (hXF : WNF X) (hsum : summands X = pre ++ [R])
    {x : Tm} (hxF : WNF x) (hxR : Lt x R) (hxCg : ∀ g d, WNF g → WNF d → Le d π → inC π g d = true → inC (ofSummands pre) g d = true → Le A g → inC x g d = true)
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
    exact adj_inCT hXF hsum hxF hxR hxCg hcF hcR hcC hAe V.2 (Or.inr hlt) hVX V.2 hq hV0
      (Or.inr (lt_psi_targetY hq))
      (fun σ hσ => Or.inr fun q hq' hqV => succT_lt_of_not_succ (wnf_of_argR hσ hq') V.2 hs hqV)
      (inC_arg_psi hq) (inC_tgt_of_k2t hq fun v hv => FWOrder.k2t hq v hv) (Or.inr hlt)

theorem adj_keyT {π X A : Tm} {pre : List Tm} {R c r : Tm} {T : List Tm} {k : Nat}
    (hXF : WNF X) (hsum : summands X = pre ++ [R])
    {x : Tm} (hxF : WNF x) (hx0 : x ≠ .zero) (hxp : isPrincipal x = true) (hxR : Lt x R)
    {B : Tm} (hBF : WNF B) (hD : ∀ v, WNF v → Lt x v → Lt v B → DescT x v)
    (hr : argR? π = some r) (hrT : summands r = pre ++ T) (hcT : c = ofSummands (T.take k))
    (hcF : WNF c) (hcR : Lt c R)
    (hAe : A = oadd (ofSummands pre) (oadd c x))
    {W V : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero) (hs : ¬ isSucc W = true)
    (hAW : Lt A W) (hWX : Lt W X)
    (hVe : ((mkApp π (.psi0 π) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero
        .zero).getD .none).first = .Psi .zero π V) (hVF : WNF V) (hW0V : Le (fund W .zero) V) (hWB : Lt W (oadd (ofSummands pre) B)) : Le A V := by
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
  have huB : Lt u B := by
    refine Classical.byContradiction fun hn => ?_
    have hBu : Le B u := le_of_not_ltY huF hBF hn
    have h1 := oadd_le_oadd hpreF hBF huF hBu
    rw [← hWe] at h1
    exact not_lt_of_leY (wnf_oadd hpreF hBF) hWF h1 hWB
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
    have hD2 := hD _ hu'F hxu' (lt_of_le_of_ltY hu'F huF hBF hu'u huB)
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
    have hD3 := hD L hLN.1 hxL (lt_of_le_of_ltY hLN.1 huF hBF hLu huB)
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

/-- `lbi_adjS1` の変形（降下列は `B` 未満、`C` への所属は直接） -/
theorem lbi_adjT1 {π X : Tm} {pre : List Tm} {R c : Tm} {x : Tm}
    (ht : WNF (.Psi .zero π X)) (hsum : summands X = pre ++ [R])
    (hd : dom (.Psi .zero π X) = .omega)
    (n : Nat) (hseq : (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (oadd c x)))
    (hxF : WNF x) (hxR : Lt x R) (hx0 : x ≠ .zero) (hxp : isPrincipal x = true)
    (hxCg : ∀ g d, WNF g → WNF d → Le d π → inC π g d = true → inC (ofSummands pre) g d = true →
      Le (oadd (ofSummands pre) (oadd c x)) g → inC x g d = true)
    {B A' : Tm} (hBF : WNF B) (hD : ∀ v, WNF v → Lt x v → Lt v B → DescT x v)
    (hseq' : (info (.Psi .zero π X)).seq.nat (n + 1) = .Psi .zero π A')
    (hA'B : Lt A' (oadd (ofSummands pre) B))
    (hfrA' : ∀ f, f ∈ fr π A' → Le f ((info (.Psi .zero π X)).seq.nat n))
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
  have hMono := adj_monoT hXF hsum hxnF hxR (hAe ▸ hxCg) hcF hcR hcC hAe hyF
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
  -- `W ≤ A'`（`t[n+1]` の引数の前線は `t[n]` 以下）
  have hy'A := hseq'
  have hA'F : WNF (.Psi .zero π A') := hy'A ▸ hy'F
  have hWA' : Le W A' := by
    refine Classical.byContradiction fun hn => ?_
    have hA'W : Lt A' W := by
      rcases triY hWF hA'F.psi.aF with h | h | h
      · exact absurd (Or.inr h) hn
      · exact absurd (Or.inl h) hn
      · exact h
    have hlt := psi_lt_psi_of_arg hA'F hw hA'W fun f hf =>
      lt_of_le_of_ltY (hA'F.psi.aF.of_mem_subs (fr_spec hf).1) hyF hw (hy ▸ hfrA' f hf) h1
    rw [hy'A] at h2
    exact not_lt_of_leY hw hA'F h2 hlt
  have hWB : Lt W (oadd (ofSummands pre) B) :=
    lt_of_le_of_ltY hWF hA'F.psi.aF (wnf_oadd (wnf_ofSummands (nfl_append_left (hsum ▸ nfl_summands hXF))) hBF) hWA' hA'B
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
    have hAV := adj_keyT hXF hsum hxnF hx0 hxp hxR hBF hD hr hrT hcT hcF hcR hAe hw hW0 hs hAW hWX hVe hVF hle hWB
    have hmono := hMono V hqF hAV (lt_transY hVF hWF hXF hVW hWX)
    rcases zcase_plain hw hW0 hs hVe hqF with h | ⟨p, hp, hqp⟩
    · exact le_transY hyF hqF hw0F hmono h
    · exfalso
      have hpF : WNF p := hWF.of_mem_subs (fr_spec hp).1
      have hpy := hfrW p hp
      exact Lt.asymmY hyF hpF (lt_of_le_of_ltY hyF hqF hpF hmono hqp) hpy

end RTKA.Fund
