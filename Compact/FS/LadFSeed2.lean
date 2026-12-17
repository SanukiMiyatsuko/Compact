import Compact.FS.LadFSeed

/-! 別の目標の種（`P = Ψ^ξ_π(Y)`、崩壊の目標 `κ ≠ π`）つきの近似の区間の下界の道具。 -/

namespace RTKA.Fund

open Tm W

theorem mkApp_mahlo_ne_none {π X : Tm} (hX : WNF X) (hX0 : X ≠ zero) (hP : PsiNF zero π X) (ceil q : Tm)
    (r : SeqD) : mkApp ceil (.mahlo q π) (preT (info X).sums) (lastT (info X).sums) r zero zero ≠ none := by
  rw [preT_info, lastT_info]
  unfold mkApp
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Gen.tgt?]
  split
  · simp
  · rename_i rt hrt
    have hlt := lt_tailRaw hX hX0 hP hrt
    have hne := summands_ne_nil hX0
    have hRW : WNF ((summands X).getLast?.getD zero) := by
      rw [List.getLast?_eq_some_getLast hne]
      exact ((nfl_summands hX).1 _ (List.getLast_mem hne)).1
    cases hr : argR? π with
    | none => rw [hr] at hrt; simp [tailRaw] at hrt
    | some r =>
      rw [hr] at hrt
      have hrtW := wnf_tailRaw (wnf_argR hP.piF hr) hrt
      have hleB : leB ((summands X).getLast?.getD zero) rt = false := by
        cases e : leB ((summands X).getLast?.getD zero) rt with
        | false => rfl
        | true =>
          exfalso
          have : cmp ((summands X).getLast?.getD zero) rt ≠ .gt := by simpa [leB] using e
          exact not_lt_of_leY hRW hrtW (le_of_ne_gtY hRW hrtW this) hlt
      simp only [hleB, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals simp


/-- `ins_form_gen` の添字の分岐で、挿入が `deadSeq` に進む条件を保つ版 -/
theorem ins_form_gen2 {π W p : Tm} (hw : WNF (.Psi .zero π W)) (hpF : WNF p) (hp0 : p ≠ .zero)
    (hps : ¬ isSucc p = true) (hpπ : Lt p π) :
    (∀ s, s ∈ summands W → Le s p) ∨
    ∃ HW RW LW, summands W = HW ++ RW :: LW ∧ Lt p RW ∧ (∀ s, s ∈ LW → Le s p) ∧
      (((!ltB p (lastT (info W).sums) && idxOK π p) = true ∧
          insertAtL π (info π).fam π p (info W).sums = deadSeq π (info π).fam π p (info W).sums) ∨
        (∃ q, argR? π = some q ∧ Le (oadd (ofSummands HW) RW) q) ∨
        ∃ k x Q, (Q = p ∨ (Q = .zero ∧ Lt (fund RW .zero) x ∧ ∃ H z, summands (oadd k x) = H ++ [z] ∧ Lt p z)) ∧
          (insertAtL π (info π).fam π p (info W).sums).first =
            .Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) Q)) ∧
          WNF k ∧ WNF x ∧ Le (fund RW .zero) x ∧ Lt (oadd k x) RW) := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  unfold insertAtL
  cases hsp : splitGtD p (info W).sums with
  | none =>
    left
    intro s hs
    have hN := nfl_summands hWF
    rw [← info_sums_fst W] at hs hN
    cases hxs : (info W).sums with
    | nil => rw [hxs] at hs; cases hs
    | cons q ys =>
      rw [hxs] at hsp hs hN
      have h0 := splitGtD_none_head hsp
      have hqF := (hN.1 q.1 List.mem_cons_self).1
      have hqp : Le q.1 p := le_of_not_ltY hpF hqF fun h => by rw [ltB_iff.mpr h] at h0; cases h0
      exact le_transY (hN.1 s hs).1 hqF hpF (le_head_mem hN hs) hqp
  | some q =>
    obtain ⟨HW, RW, rW⟩ := q
    right
    obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hWF ⟨[], by simp⟩ hsp
    subst hr
    have hNs : NFL (HW ++ RW :: rest) := hsum ▸ nfl_summands hWF
    have hRN := hNs.1 RW (List.mem_append_right _ List.mem_cons_self)
    have hHWN := nfl_append_left hNs
    have hR1 : RW ≠ .one := fun e => by
      rw [e] at hpR
      exact hp0 (lt_oneY hpF hpR)
    have hrest : ∀ s, s ∈ rest → Le s p := splitGtD_rest_le hsp hNs (by rw [info_sums_fst W]; exact hsum) hpF
    refine ⟨HW, RW, rest, hsum, hpR, hrest, ?_⟩
    dsimp only
    by_cases hC : (!ltB p (lastT (info W).sums) && idxOK π p) = true
    · left
      exact ⟨hC, by rw [if_pos hC]⟩
    · rw [ite_eq_right hC]
      cases hm : mkApp π (.psi0 π) HW RW (info RW).seq p .zero with
      | none =>
        right; left
        unfold mkApp at hm
        have hpRb : ltB p RW = true := ltB_iff.mpr hpR
        simp only [ne_eq, hp0, not_false_eq_true, hpRb, Bool.true_eq_false, and_false, ↓reduceIte,
          Gen.tgt?] at hm
        cases hra : argR? π with
        | none =>
          rw [hra] at hm
          simp [tailRaw] at hm
        | some q =>
          rw [hra] at hm
          cases htr : tailRaw (some q) HW with
          | none => rw [htr] at hm; simp at hm
          | some rt =>
            rw [htr] at hm
            simp only at hm
            by_cases hle : leB RW rt = true
            · refine ⟨q, rfl, ?_⟩
              have hqF := wnf_of_argR hπ hra
              have hsq := tailRaw_spec hqF htr
              have hsHR : summands (oadd (ofSummands HW) RW) = HW ++ [RW] := by
                rw [summands_oadd_le hHWN hRN.1 fun s hs u hu => by
                  rw [summands_principal hRN.2, List.mem_singleton] at hu
                  rw [hu]
                  exact le_of_ne_gtY hRN.1 (hHWN.1 s hs).1 (le_of_nfl_append hNs s hs), summands_principal hRN.2]
              apply le_of_ne_gtY (wnf_oadd (wnf_ofSummands hHWN) hRN.1) hqF
              rw [cmp_eq, hsHR, hsq, cmpList_append_same]
              have := leB_iff.mp hle
              rwa [cmp_eq, summands_principal hRN.2] at this
            · rw [ite_eq_right hle] at hm
              split at hm <;> (try split at hm) <;> cases hm
      | some s =>
        right; right
        have S : SeedHyp π W p RW := ⟨hpF, hpR, hpπ, hps⟩
        exact app_first_gen hw hsum S hR1 hm


/-- 挿入が `deadSeq`（Mahlo 添字 `p`）に進む場合：`A < HW ⊕ RW` で `A` の前線が `p` 以下なら `Ψ^0_κ(A) ≤ w[0]` -/
theorem fseed_idx {κ W p A RW : Tm} {HW LW : List Tm}
    (hw : WNF (.Psi .zero κ W)) (hs : ¬ isSucc W = true) (hW0 : W ≠ .zero)
    (hpF : WNF p) (hpκ : Lt p κ)
    (hsum : summands W = HW ++ RW :: LW) (hpR : Lt p RW)
    (hC : (!ltB p (lastT (info W).sums) && idxOK κ p) = true)
    (hins : fund (.Psi .zero κ W) .zero = (deadSeq κ (info κ).fam κ p (info W).sums).first)
    (hy : WNF (.Psi .zero κ A)) (hlt : Lt A (ofSummands (HW ++ [RW])))
    (hfrA : ∀ f, f ∈ fr κ A → Le f p) :
    Le (.Psi .zero κ A) (fund (.Psi .zero κ W) .zero) := by
  have hWF := hw.psi.aF
  have hκF := hw.psi.piF
  have hAF := hy.psi.aF
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hC
  obtain ⟨hlast, hidx⟩ := hC
  have hsum' : summands W = preT (info W).sums ++ [lastT (info W).sums] := summands_pre_last hW0
  have hNs := nfl_summands hWF
  have hRmem : lastT (info W).sums ∈ summands W := by rw [hsum']; simp
  have hRN := hNs.1 _ hRmem
  have hRp : Le (lastT (info W).sums) p :=
    le_of_not_ltY hpF hRN.1 fun h => by rw [ltB_iff.mpr h] at hlast; cases hlast
  have hRWm : RW ∈ summands W := by rw [hsum]; simp
  have hRWF := (hNs.1 _ hRWm).1
  have hLW : LW ≠ [] := by
    intro e
    subst e
    have e2 : lastT (info W).sums = RW := (append_singleton_inj (hsum'.symm.trans hsum)).2
    rw [e2] at hRp
    exact not_lt_of_leY hRWF hpF hRp hpR
  have hpre : preT (info W).sums = HW ++ RW :: LW.dropLast := by
    have h1 : HW ++ RW :: LW = (HW ++ RW :: LW.dropLast) ++ [LW.getLast hLW] := by
      have e4 := List.dropLast_concat_getLast hLW
      calc HW ++ RW :: LW = HW ++ RW :: (LW.dropLast ++ [LW.getLast hLW]) := by rw [e4]
        _ = (HW ++ RW :: LW.dropLast) ++ [LW.getLast hLW] := by simp
    exact (append_singleton_inj (hsum'.symm.trans (hsum.trans h1))).1
  have hpreN : NFL (preT (info W).sums) := nfl_append_left (hsum' ▸ hNs)
  have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa [hsum] using hNs
  have hHRN := nfl_append_left hN2
  have hlS : lastS (info W).sums = (info (lastT (info W).sums)).seq := lastS_coh (coh_sums W)
  have hR1 : lastT (info W).sums ≠ .one := by
    intro e
    apply hs
    show (summands W).getLast? == some one
    rw [hsum', e]
    simp
  unfold deadSeq at hins
  rw [if_pos hidx] at hins
  cases hm : mkApp κ (.mahlo p κ) (preT (info W).sums) (lastT (info W).sums) (lastS (info W).sums) .zero .zero with
  | none => exact absurd hm (mkApp_mahlo_ne_none hWF hW0 hw.psi κ p _)
  | some s =>
    rw [hm] at hins
    simp only at hins
    rw [hlS] at hm
    obtain ⟨k, hs1, hkF, hkR⟩ :=
      app_first_mahloD hw hsum' hR1 (lt_of_le_of_ltY hRN.1 hpF hκF hRp hpκ) hκF hm
    rw [hins, hs1]
    have hq : WNF (.Psi p κ (oadd (ofSummands (preT (info W).sums)) (oadd k (fund (lastT (info W).sums) .zero)))) := by
      rw [← hs1, ← hins]
      exact fund_wnf hw WNF.zero
    have hle1 : Le (ofSummands (HW ++ [RW])) (ofSummands (preT (info W).sums)) := by
      apply le_of_ne_gtY (wnf_ofSummands hHRN) (wnf_ofSummands hpreN)
      rw [cmp_eq, summands_ofSummands _ (nfl_principal hHRN), summands_ofSummands _ (nfl_principal hpreN), hpre]
      have e3 := cmpList_append_same (HW ++ [RW]) [] LW.dropLast
      rw [List.append_nil] at e3
      rw [show HW ++ RW :: LW.dropLast = (HW ++ [RW]) ++ LW.dropLast by simp, e3]
      cases LW.dropLast <;> simp [cmpList]
    refine Or.inr (psi0_lt_psi_of_arg hy hq ?_ ?_)
    · exact lt_of_lt_of_leY hAF (wnf_ofSummands hHRN) hq.psi.aF hlt
        (le_transY (wnf_ofSummands hHRN) (wnf_ofSummands hpreN) hq.psi.aF hle1
          (le_oadd_left (wnf_ofSummands hpreN) (wnf_oadd hkF (fund_wnf hRN.1 WNF.zero))))
    · intro f hf
      exact lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hpF hq (hfrA f hf) (idx_lt_psi hq hpκ)

/-! ### 別の目標の種の z 側（`LadSeedM` の一般化：種 `P` と目標 `κ` を抽象化） -/

theorem seed_gt_plain_genF {κ P B V : Tm} (hBF : WNF B) (hq : WNF P) (hκF0 : WNF κ) (hκt0 : IsTgt κ) (hPp0 : isPrincipal P = true)
    (hPn0 : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ0 : Lt P κ) (hP00 : P ≠ .zero)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P) (hfrP0 : fr κ P = [P])
    (hBP : ∀ u, u ∈ summands B → Lt P u)
    (hfrB : ∀ f, f ∈ fr κ B → Lt f P)
    (hqV : WNF (.Psi .zero κ V))
    (hlowV : (∀ f, f ∈ fr κ V → Lt f P) → Lt (.Psi .zero κ V) P)
    (hPV : Lt P (.Psi .zero κ V)) (hBV : Le B V) :
    Le (nsum B P) V := by
  have hVF := hqV.psi.aF
  have hPF := hq
  have hBN := nfl_summands hBF
  have hN : NFL (summands B ++ [P]) :=
    nfl_append hBN (nfl_of_wnf_principal hq hPp0) fun a b ha hb => by
      have hb' : b = P := by simpa using hb.symm
      have ha' : a ∈ summands B := List.mem_of_getLast? ha
      rw [hb']
      exact ne_gt_of_le (Or.inr (hBP a ha'))
  have hns : nsum B P = oadd (ofSummands (summands B)) P := by
    have h1 := nsum_insert (hi := summands B) (lo := []) (P := P) hN
    rw [List.append_nil, ofSummands_summands B hBF] at h1
    rw [h1]
    exact eq_oadd_last (wnf_ofSummands hN) (summands_ofSummands _ (nfl_principal hN))
  refine le_of_not_ltY hVF (wnf_nsum hBF hPF) fun hlt => ?_
  rw [hns] at hlt
  obtain ⟨δ, hδF, -, hδP, hVe, -⟩ := between_pre hN WNF.zero (zero_lt hP00) hVF
    (by rw [oadd_zero, ofSummands_summands B hBF]; exact hBV) hlt
  have hfrV : ∀ f, f ∈ fr κ V → Lt f P := by
    intro f hf
    rw [hVe] at hf
    rcases mem_fr_oadd (wnf_ofSummands hBN) hδF hf with hf | hf
    · rw [ofSummands_summands B hBF] at hf
      exact hfrB f hf
    · exact lt_of_le_of_ltY (hδF.of_mem_subs (fr_spec hf).1) hδF hPF (fr_leY hκF0 hδF hf) hδP
  exact Lt.asymmY hq hqV hPV (hlowV hfrV)

/-- `P ≤ x < κ`（`P = Ψ^0_κ(Vp)`）なら `x` に `P` 以上の前線がある -/
theorem front_of_ge_genF {κ P x : Tm} (hq : WNF P) (hκF0 : WNF κ) (hκt0 : IsTgt κ) (hPp0 : isPrincipal P = true)
    (hPn0 : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ0 : Lt P κ) (hP00 : P ≠ .zero)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P) (hfrP0 : fr κ P = [P]) (hx : WNF x) (hxκ : Lt x κ)
    (hPx : Le P x) : ∃ f, f ∈ fr κ x ∧ Le P f := by
  have hκ := hκF0
  have hPp := hPp0
  have hPn := hPn0
  have hPκ : Lt P κ := hPκ0
  have hN := nfl_summands hx
  have hx0 : x ≠ .zero := fun e => by
    rw [e] at hPx
    rcases hPx with e' | h
    · exact hP00 e'
    · exact not_lt_zero _ h
  obtain ⟨h, l, hs⟩ : ∃ h l, summands x = h :: l := by
    cases e : summands x with
    | nil => exact absurd (eq_zero_of_summands_nil e) hx0
    | cons a l => exact ⟨a, l, rfl⟩
  have hhm : h ∈ summands x := by rw [hs]; exact List.mem_cons_self
  have hhN := hN.1 h hhm
  rw [hs] at hN
  have hPh : Le P h := by
    refine le_of_not_ltY hhN.1 hq fun hlt => ?_
    have h1 := lt_prin_of_summands_le hx hhN.1 hhN.2 hq hPp hlt fun u hu => le_head_mem hN (hs ▸ hu)
    exact not_lt_of_leY hq hx hPx h1
  have hhκ : Lt h κ := lt_of_le_of_ltY hhN.1 hx hκ (summand_le hx hhm) hxκ
  rcases hPh with e | hlt
  · refine ⟨h, (mem_fr_iff hx).mpr ⟨h, hhm, ?_⟩, Or.inl e⟩
    rw [← e]
    exact mem_fr_self hPn hPκ
  · obtain ⟨f, hf, hPf⟩ := front_ge_of_between hκ hq hPn hPκ (hΩ) (hK) h hhN.1 hhN.2 hlt hhκ
    exact ⟨f, (mem_fr_iff hx).mpr ⟨h, hhm, hf⟩, hPf⟩

/-- 種より大きい加数だけの種つきの近似の区間の極小な崩壊の z 側 -/
theorem zle_fseed_hgt {κ P R r r' : Tm} {H : List Tm}
    (hq : WNF P) (hκF0 : WNF κ) (hκt0 : IsTgt κ) (hPp0 : isPrincipal P = true)
    (hPn0 : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ0 : Lt P κ) (hP00 : P ≠ .zero)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P) (hfrP0 : fr κ P = [P]) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr0 : r ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt P R) 
    (hlow : ∀ V, WNF (.Psi .zero κ V) → Lt V (oadd (ofSummands H) R) → (∀ f, f ∈ fr κ V → Lt f P) →
      Lt (.Psi .zero κ V) P) (hPne : ∀ V, P ≠ .Psi .zero κ V)
    (hfrH : ∀ f, f ∈ fr κ (ofSummands H) → Lt f P)
    (hfrr : ∀ f, f ∈ fr κ r → Lt f P)
    (hfrr' : ∀ f, f ∈ fr κ r' → Lt f P)
    (hgt : ∀ u, u ∈ summands r → Lt P u)
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' P) → DescT r W₁)
    (hy : WNF (.Psi .zero κ (oadd (ofSummands H) (nsum r P))))
    (hy' : WNF (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt P u →
      Lt u (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) →
      Lt P (fund u .zero))
    {W : Tm} (hw : WNF (.Psi .zero κ W))
    (h1 : Lt (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (.Psi .zero κ W))
    (h2 : Le (.Psi .zero κ W) (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))))
    (hmin : MinOver (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (.Psi .zero κ W)) :
    Le (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (fund (.Psi .zero κ W) .zero) := by
  -- 記号
  have hκF := hκF0
  have hκt := hκt0
  have hWF := hw.psi.aF
  have hPF := hq
  have hPp := hPp0
  have hPκ : Lt P κ := hPκ0
  have hP0 := hP00
  have hPn := hPn0
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hRN := hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hrPF := wnf_nsum hrF hPF
  have hr'PF := wnf_nsum hr'F hPF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hrPR : Lt (nsum r P) R := nsum_lt_prin hrF hPF hRN.2 hrR hPR
  have hr'PR : Lt (nsum r' P) R := nsum_lt_prin hr'F hPF hRN.2 hr'R hPR
  have hw0F := fund_wnf hw WNF.zero
  -- 区間の崩壊の前線は `y` 未満
  have hfrW : ∀ f, f ∈ fr κ W → Lt f (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) :=
    fun f hf => hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
      (FWOrder.k2 hw f hf)
  -- `A`・`A'` の前線は `P` 以下
  have hfrP := hfrP0
  have hfrA : ∀ f, f ∈ fr κ (oadd (ofSummands H) (nsum r P)) → Le f P := by
    intro f hf
    rcases mem_fr_oadd hHF hrPF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hrF hPF hf with hf | hf
      · exact Or.inr (hfrr f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hfrA' : ∀ f, f ∈ fr κ (oadd (ofSummands H) (nsum r' P)) → Le f P := by
    intro f hf
    rcases mem_fr_oadd hHF hr'PF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hr'F hPF hf with hf | hf
      · exact Or.inr (hfrr' f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  -- `P < y < w`
  have hPfrA : P ∈ fr κ (oadd (ofSummands H) (nsum r P)) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self hPn0 hPκ))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  -- `A < W ≤ A'`
  have hAW : Lt (oadd (ofSummands H) (nsum r P)) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWA' : Le W (oadd (ofSummands H) (nsum r' P)) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hPF hw (hfrA' f hf) hPw
  have hA'HR : Lt (oadd (ofSummands H) (nsum r' P)) (oadd (ofSummands H) R) :=
    oadd_lt_oadd hHF hr'PF hRN.1 hr'PR
  have hWHR : Lt W (oadd (ofSummands H) R) := lt_of_le_of_ltY hWF hA'F (wnf_oadd hHF hRN.1) hWA' hA'HR
  -- 保護
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr κ W ∧ Le P f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP' : ∀ f, f ∈ fr κ W → Lt f P := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    exact Lt.asymmY hPF hw hPw (hlow W hw hWHR hfrP')
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  -- `W = H ⊕ W₁`、`r ∈ D(W₁)`
  obtain ⟨W₁, hW₁F, hrW₁', hW₁R, hWe, hge⟩ := between_pre hNR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW₁ : Lt (nsum r P) W₁ := by
    rcases hrW₁' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hrW₁ : Lt r W₁ := lt_transY hrF hrPF hW₁F (lt_nsum_left hrF hPF hP0) hrPW₁
  have hW₁le : Le W₁ (nsum r' P) := by
    rw [hWe] at hWA'
    exact le_of_oadd_le hHF hW₁F hr'PF hWA'
  have hDr := hD W₁ hW₁F hrW₁ hW₁le
  -- `B = H ⊕ r`
  have hRs : ∀ s, s ∈ H → Le R s := fun s hs =>
    le_of_ne_gtY hRN.1 (hHN.1 s hs).1 (le_of_nfl_append (rest := []) hNR s hs)
  have hgeR : ∀ s, s ∈ H → ∀ u, u ∈ summands r → Le u s := fun s hs u hu =>
    summands_le_of_le (hHN.1 s hs).1 (hHN.1 s hs).2 hRN.1 hrF (fun v hv => by
      rw [summands_principal hRN.2, List.mem_singleton] at hv; rw [hv]; exact hRs s hs) (Or.inr hrR) u hu
  have hPH : ∀ s, s ∈ H → Le P s := fun s hs =>
    le_transY hPF hRN.1 (hHN.1 s hs).1 (Or.inr hPR) (hRs s hs)
  have hBF := wnf_oadd hHF hrF
  have hNs : nsum (oadd (ofSummands H) r) P =
      oadd (ofSummands H) (nsum r P) :=
    nsum_oadd_pre hHN hrF hPF hPp hgeR hPH
  have hDB : DescT (oadd (ofSummands H) r) W := by
    rw [hWe]
    exact desc_oadd_pre hHN hDr hW₁F hge
  have hBA : Le (oadd (ofSummands H) r) (oadd (ofSummands H) (nsum r P)) := by
    rw [← hNs]
    exact le_nsum_left hBF hPF
  have hBW : Lt (oadd (ofSummands H) r) W := lt_of_le_of_ltY hBF hAF hWF hBA hAW
  have hDB0 := hDB.of_ne (fun e => by rw [e] at hBW; exact Lt.irrefl _ hBW)
  have hW0F := fund_wnf hWF WNF.zero
  have hBW0 : Le (oadd (ofSummands H) r) (fund W .zero) := DescT.le hBF hW0F hDB0
  -- `B` の加数は全て `P` より大きく、`κ` 以上
  have hsB : summands (oadd (ofSummands H) r) = H ++ summands r := summands_oadd_le hHN hrF hgeR
  have hBbig : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Lt P u := by
    intro u hu
    rw [hsB] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact lt_of_lt_of_leY hPF hRN.1 (hHN.1 u hu).1 hPR (hRs u hu)
    · exact hgt u hu
  have hfrB : ∀ f, f ∈ fr κ (oadd (ofSummands H) r) → Lt f P := by
    intro f hf
    rcases mem_fr_oadd hHF hrF hf with hf | hf
    · exact hfrH f hf
    · exact hfrr f hf
  have hBκ : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Le κ u := fun u hu =>
    summand_ge_gen hκF hPF hBF hPn hPκ (hΩ) (hK) hfrB hu (hBbig u hu)
  have hBPN : NFL (summands (oadd (ofSummands H) r) ++ [P]) :=
    nfl_append (nfl_summands hBF) (nfl_of_wnf_principal hq hPp0) fun a b ha hb => by
      have hb' : b = P := by simpa using hb.symm
      rw [hb']
      exact ne_gt_of_le (Or.inr (hBbig a (List.mem_of_getLast? ha)))
  have hBPe : nsum (oadd (ofSummands H) r) P = oadd (oadd (ofSummands H) r) P := by
    have h1 := nsum_insert (lo := []) (P := P) hBPN
    rw [List.append_nil, ofSummands_summands _ hBF] at h1
    rw [h1, eq_oadd_last (wnf_ofSummands hBPN) (summands_ofSummands _ (nfl_principal hBPN)),
      ofSummands_summands _ hBF]
  have hBPA : oadd (oadd (ofSummands H) r) P = oadd (ofSummands H) (nsum r P) :=
    hBPe.symm.trans hNs
  have hW0 : W ≠ .zero := ne_zero_of_lt hAW
  -- 鍵：`A ≤ V` で `P < Ψ^0_κ(V)` なら `y ≤ Ψ^0_κ(V)`
  have key : ∀ V, WNF (.Psi .zero κ V) → Le (oadd (ofSummands H) (nsum r P)) V →
      Lt P (.Psi .zero κ V) →
      Le (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (.Psi .zero κ V) :=
    fun V hqV hAV hPV => le_psi_of_fr hy hqV hAV fun f hf =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hPF hqV (hfrA f hf) hPV
  by_cases hs : isSucc W = true
  · -- 後者の引数
    have hpWF := wnf_pred hWF
    have hAp : Le (oadd (ofSummands H) (nsum r P)) (pred W) :=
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
    exact le_transY hy hq' hw0F (key _ hq' hAp hPq') hle'
  -- 極限の引数
  obtain ⟨V, hqV, hW0V, hVW, ⟨k, x, hVe, hkF, hxF, hRx, hkxR⟩, hcase⟩ := zcase_gen_lim hw hW0 hs
  have hVF := hqV.psi.aF
  have hVHR : Lt V (oadd (ofSummands H) R) := lt_transY hVF hWF (wnf_oadd hHF hRN.1) hVW hWHR
  have hPneq := hPne V
  rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
  · -- 素の近似
    have hPV : Lt P (.Psi .zero κ V) := by
      rcases le_transY hPF hf₀F hqV hPf₀ (hfrV f₀ hf₀) with e | h
      · exact absurd e hPneq
      · exact h
    have hBV : Le (oadd (ofSummands H) r) V := le_transY hBF hW0F hVF hBW0 hW0V
    have hAV : Le (oadd (ofSummands H) (nsum r P)) V := by
      rw [← hNs]
      exact seed_gt_plain_genF hBF hq hκF0 hκt0 hPp0 hPn0 hPκ0 hP00 hΩ hK hfrP0 hBbig hfrB hqV (hlow V hqV hVHR) hPV hBV
    exact le_transY hy hqV hw0F (key V hqV hAV hPV) hle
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
  have hpy : Lt p (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) := hfrW p hpm
  rcases ins_form_gen2 hw hpF hp0 hps hpκ with hall | ⟨HW, RW, LW, hsum, hpR, hLW, hform⟩
  · -- 全ての加数が `p` 以下：起こらない
    exfalso
    obtain ⟨b, bs, hsb⟩ : ∃ b bs, summands (oadd (ofSummands H) r) = b :: bs := by
      cases e : summands (oadd (ofSummands H) r) with
      | nil =>
        exfalso
        have := le_oadd_right hHF hrF
        rw [eq_zero_of_summands_nil e] at this
        rcases this with e' | h'
        · exact hr0 e'
        · exact not_lt_zero _ h'
      | cons a l => exact ⟨a, l, rfl⟩
    have hbm : b ∈ summands (oadd (ofSummands H) r) := by rw [hsb]; exact List.mem_cons_self
    have hbN := (nfl_summands hBF).1 b hbm
    have hWb : Lt W b := lt_prin_of_summands_le hWF hpF hpp hbN.1 hbN.2
      (lt_of_lt_of_leY hpF hκF hbN.1 hpκ (hBκ b hbm)) hall
    exact Lt.asymmY hBF hWF hBW (lt_of_lt_of_leY hWF hbN.1 hBF hWb (summand_le hBF hbm))
  have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
  have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
  have hHRN := nfl_append_left hN2
  have hLWN := nfl_append_right hN2
  have hHWN := nfl_append_left hHRN
  have hHWF := wnf_ofSummands hHWN
  have hRWN := hN.1 RW (List.mem_append_right _ List.mem_cons_self)
  have hhiF := wnf_ofSummands hHRN
  by_cases hlt : Lt (oadd (ofSummands H) (nsum r P)) (ofSummands (HW ++ [RW]))
  · rcases hform with ⟨hC, hdead⟩ | ⟨q0, hra, hHRq⟩ | ⟨k', x', Q', hQ', hz, hk'F, hx'F, hRx', hkxR'⟩
    · rw [hdead] at hins
      exact fseed_idx hw hs hW0 hpF hpκ hsum hpR hC hins hy hlt fun f hf =>
        le_transY (hAF.of_mem_subs (fr_spec hf).1) hPF hpF (hfrA f hf) hPp'
    · -- `A < HW ⊕ RW ≤` 目標の引数の下限：`y` の有効性に反する
      exfalso
      have hq0F := wnf_of_argR hκF hra
      have hHR' : ofSummands (HW ++ [RW]) = oadd (ofSummands HW) RW :=
        eq_oadd_last hhiF (summands_ofSummands _ (nfl_principal hHRN))
      rw [hHR'] at hlt
      exact not_lt_of_leY hq0F hAF (Or.inr (arg_lt_of_psi hy hra))
        (lt_of_lt_of_leY hAF (wnf_oadd hHWF hRWN.1) hq0F hlt hHRq)
    · -- 挿入の近似：`A ≤ V_ins`
      have hkx := wnf_oadd hk'F hx'F
      have hWe2 : W = oadd (ofSummands (HW ++ [RW])) (ofSummands LW) :=
        eq_oadd_of_summands hWF (by rw [hsum]; simp)
      have hDhi : DescT (ofSummands (HW ++ [RW])) W := by
        rw [hWe2]
        exact desc_prefix hHRN (wnf_ofSummands hLWN) fun s hs u hu => by
          rw [summands_ofSummands _ (nfl_principal hLWN)] at hu
          exact nfl_split_ge hN2 s hs u hu
      have hBlt : Lt (oadd (ofSummands H) r) (ofSummands (HW ++ [RW])) :=
        lt_of_le_of_ltY hBF hAF hhiF hBA hlt
      have hDB' := desc_lin hhiF hBlt hDhi hWF hDB
      have hDB0' := hDB'.of_ne (fun e => by rw [e] at hBlt; exact Lt.irrefl _ hBlt)
      have hsHR : summands (ofSummands (HW ++ [RW])) = HW ++ [RW] := summands_ofSummands _ (nfl_principal hHRN)
      have hfhi : fund (ofSummands (HW ++ [RW])) .zero = oadd (ofSummands HW) (fund RW .zero) :=
        fund_of_summands_last HW hhiF hsHR
      have hR0F := fund_wnf hRWN.1 WNF.zero
      have hhi0F := fund_wnf hhiF WNF.zero
      have hle1 : Le (fund (ofSummands (HW ++ [RW])) .zero) (oadd (ofSummands HW) (oadd k' x')) := by
        rw [hfhi]
        exact oadd_le_oadd hHWF hR0F hkx (le_transY hR0F hx'F hkx hRx' (le_oadd_right hk'F hx'F))
      have hBle := DescT.le hBF hhi0F hDB0'
      rcases hQ' with hQp | ⟨hQp, hRx0, Hz, z, hsz, hpz⟩ <;> rw [hQp] at hz
      rotate_left
      · have hAle : Le (oadd (ofSummands H) (nsum r P))
            (oadd (ofSummands HW) (nsum (oadd k' x') .zero)) := by
          rw [← hNs]
          exact seed0_ins_le hBF hPF hPp0 hpF hHWF hk'F hx'F hR0F (hfhi ▸ hBle) hRx0 hsz hPp' hpz
        have hqI : WNF (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          rw [← hz, ← hins]
          exact hw0F
        have hPI : Lt P (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          refine lt_of_le_of_ltY hPF hpF hqI hPp' ?_
          rw [← hz, ← hins]
          exact hpw
        rw [hins, hz]
        exact key _ hqI hAle hPI
      have hgeH : ∀ s, s ∈ HW → ∀ u, u ∈ summands (oadd k' x') → Le u s := fun s hs u hu => by
        have hsN := hHWN.1 s hs
        have hRs' : Le RW s := le_of_ne_gtY hRWN.1 hsN.1 (le_of_nfl_append hN s hs)
        exact summands_le_of_le hsN.1 hsN.2 hRWN.1 hkx (fun v hv => by
          rw [summands_principal hRWN.2, List.mem_singleton] at hv; rw [hv]; exact hRs') (Or.inr hkxR') u hu
      have hpH : ∀ s, s ∈ HW → Le p s := fun s hs => by
        have hsN := hHWN.1 s hs
        exact le_transY hpF hRWN.1 hsN.1 (Or.inr hpR) (le_of_ne_gtY hRWN.1 hsN.1 (le_of_nfl_append hN s hs))
      have hAle : Le (oadd (ofSummands H) (nsum r P)) (oadd (ofSummands HW) (nsum (oadd k' x') p)) := by
        have h1 := nsum_mono hBF (wnf_oadd hHWF hkx) hPF hpF
          (le_transY hBF hhi0F (wnf_oadd hHWF hkx) hBle hle1) hPp'
        rwa [nsum_oadd_pre hHWN hkx hpF hpp hgeH hpH, hNs] at h1
      have hqI : WNF (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        rw [← hz, ← hins]
        exact hw0F
      have hPI : Lt P (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        refine lt_of_le_of_ltY hPF hpF hqI hPp' ?_
        rw [← hz, ← hins]
        exact hpw
      rw [hins, hz]
      exact key _ hqI hAle hPI
  · -- `A ≥ HW ⊕ RW`：`W = B ⊕ L`、`P < L` から矛盾
    exfalso
    have hBbigp : ∀ u, u ∈ summands (oadd (ofSummands H) r) → Lt p u := fun u hu =>
      lt_of_lt_of_leY hpF hκF (summands_WNF _ hBF u hu).1 hpκ (hBκ u hu)
    obtain ⟨hWe2, hPL⟩ := seed_gt_ins_split hWF hBF hPF hpF hBbigp hBPN hsum hpR hLW hPp'
      (by rw [hBPA]; exact hAW) (by rw [hBPA]; exact hlt)
    have hLF := wnf_ofSummands hLWN
    have hsL : summands (ofSummands LW) = LW := summands_ofSummands _ (nfl_principal hLWN)
    have hgeBL : ∀ s, s ∈ summands (oadd (ofSummands H) r) → ∀ u, u ∈ summands (ofSummands LW) → Le u s :=
      fun s hs u hu => by
        rw [hsL] at hu
        exact Or.inr (lt_of_le_of_ltY (hLWN.1 u hu).1 hpF (summands_WNF _ hBF s hs).1 (hLW u hu) (hBbigp s hs))
    have hsW : summands W = summands (oadd (ofSummands H) r) ++ LW := by
      have := summands_oadd_le (nfl_summands hBF) hLF hgeBL
      rw [ofSummands_summands _ hBF, hsL] at this
      rw [hWe2]
      exact this
    have hL0 : ofSummands LW ≠ .zero := ne_zero_of_lt hPL
    have hW0e : fund W .zero = oadd (oadd (ofSummands H) r) (fund (ofSummands LW) .zero) := by
      have := fund_oadd_pre (nfl_summands hBF) hLF hL0 hgeBL
      rw [ofSummands_summands _ hBF] at this
      rw [hWe2]
      exact this
    obtain ⟨μ, rest, hLWe⟩ : ∃ μ rest, LW = μ :: rest := by
      cases LW with
      | nil => exact absurd rfl hL0
      | cons a l => exact ⟨a, l, rfl⟩
    have hμm : μ ∈ LW := by rw [hLWe]; exact List.mem_cons_self
    have hμN := hLWN.1 μ hμm
    have hLWN' : NFL (μ :: rest) := hLWe ▸ hLWN
    have hμp : Le μ p := hLW μ hμm
    have hμκ : Lt μ κ := lt_of_le_of_ltY hμN.1 hpF hκF hμp hpκ
    have hμy : Lt μ (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) :=
      lt_of_le_of_ltY hμN.1 hpF hy hμp hpy
    have hPμ : Le P μ := le_head_of_prin_lt hPF hPp hLF (by rw [hsL, hLWe]) hPL
    -- `P ≤ L[0]` と、素の近似の引数 `V` の `P` 以上の前線
    have hPL0 : Le P (fund (ofSummands LW) .zero) ∧
        ∃ f, f ∈ fr κ V ∧ Le P f := by
      by_cases hrest : rest = []
      · subst hrest
        have hLμ : ofSummands LW = μ := by rw [hLWe]; rfl
        have hμP : Lt P μ := by
          rcases hPμ with e | h
          · exfalso
            rw [hLμ, ← e, hBPA] at hWe2
            rw [hWe2] at hAW
            exact Lt.irrefl _ hAW
          · exact h
        have hμ0 := hret μ hμN.1 hμN.2 hμP hμy
        refine ⟨by rw [hLμ]; exact Or.inr hμ0, ?_⟩
        have hpre : preT (info W).sums = summands (oadd (ofSummands H) r) := by
          rw [preT_info, hsW, hLWe]
          simp
        have hlast : lastT (info W).sums = μ := by
          rw [lastT_info, hsW, hLWe]
          simp
        rw [hpre, ofSummands_summands _ hBF] at hVe
        rw [hlast] at hRx hkxR
        have hkx := wnf_oadd hkF hxF
        have hμ0F := fund_wnf hμN.1 WNF.zero
        have hPkx : Le P (oadd k x) :=
          le_transY hPF hμ0F hkx (Or.inr hμ0) (le_transY hμ0F hxF hkx hRx (le_oadd_right hkF hxF))
        have hkxκ : Lt (oadd k x) κ := lt_transY hkx hμN.1 hκF hkxR hμκ
        obtain ⟨f, hf, hPf⟩ := front_of_ge_genF hq hκF0 hκt0 hPp0 hPn0 hPκ0 hP00 hΩ hK hfrP0 hkx hkxκ hPkx
        exact ⟨f, by rw [hVe]; exact fr_oadd_of_right hBF hkx hf, hPf⟩
      · have hrN := nfl_tail hLWN'
        have hRF' := wnf_ofSummands hrN
        have hR0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hrest (nfl_principal hrN)
        have hLe : ofSummands LW = oadd μ (ofSummands rest) := by
          rw [hLWe]
          exact eq_oadd_of_summands (pre := [μ]) (rest := rest) (wnf_ofSummands hLWN') (by
            rw [summands_ofSummands _ (nfl_principal hLWN')]; rfl)
        have hgeμ : ∀ s, s ∈ [μ] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
          intro s hs u hu
          rw [List.mem_singleton] at hs
          rw [summands_ofSummands _ (nfl_principal hrN)] at hu
          rw [hs]
          exact le_head_mem hLWN' (List.mem_cons_of_mem _ hu)
        refine ⟨?_, ?_⟩
        · rw [hLe, show oadd μ (ofSummands rest) = oadd (ofSummands [μ]) (ofSummands rest) from rfl,
            fund_oadd_pre (nfl_of_wnf_principal hμN.1 hμN.2) hRF' hR0 hgeμ]
          exact le_transY hPF hμN.1 (wnf_oadd hμN.1 (fund_wnf hRF' WNF.zero)) hPμ
            (le_oadd_left hμN.1 (fund_wnf hRF' WNF.zero))
        · obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr κ μ ∧ Le P f := by
            rcases hPμ with e | h
            · exact ⟨_, by rw [← e]; exact mem_fr_self hPn0 hPκ, Or.inl rfl⟩
            · exact front_ge_of_between hκF hPF hPn hPκ (hΩ) (hK) μ hμN.1 hμN.2 h hμκ
          have hμpre : μ ∈ preT (info W).sums := by
            rw [preT_info, hsW, hLWe]
            obtain ⟨μ₂, rest₂, rfl⟩ : ∃ a l, rest = a :: l := by
              cases rest with
              | nil => exact absurd rfl hrest
              | cons a l => exact ⟨a, l, rfl⟩
            rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp)]
            simp
          have hsumW := summands_pre_last hW0
          have hNW : NFL (preT (info W).sums ++ [lastT (info W).sums]) := hsumW ▸ nfl_summands hWF
          have hpreN := nfl_append_left hNW
          have hRWN' := hNW.1 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          have hfpre : f ∈ fr κ (ofSummands (preT (info W).sums)) :=
            (mem_fr_iff (wnf_ofSummands hpreN)).mpr
              ⟨μ, by rw [summands_ofSummands _ (nfl_principal hpreN)]; exact hμpre, hf⟩
          have hkx := wnf_oadd hkF hxF
          have hfV : f ∈ fr κ V := by
            rw [hVe]
            refine fr_oadd_of_left (wnf_ofSummands hpreN) hkx (fun s hd r'' hs hsd => ?_) hfpre
            rw [summands_ofSummands _ (nfl_principal hpreN)] at hs
            have hsF := (hpreN.1 s hs).1
            have hdm : hd ∈ summands (oadd k x) := by rw [hsd]; exact List.mem_cons_self
            have hdle : Le hd (oadd k x) := summand_le hkx hdm
            have hRs : Le (lastT (info W).sums) s :=
              le_of_ne_gtY hRWN'.1 hsF (le_of_nfl_append (rest := []) hNW s hs)
            exact le_leB (Or.inr (lt_of_le_of_ltY (summands_WNF _ hkx hd hdm).1 hkx hsF hdle
              (lt_of_lt_of_leY hkx hRWN'.1 hsF hkxR hRs)))
          exact ⟨f, hfV, hPf⟩
    obtain ⟨hPL0', f, hfV, hPf⟩ := hPL0
    have hPq : Lt P (.Psi .zero κ V) :=
      lt_of_le_of_ltY hPF (hVF.of_mem_subs (fr_spec hfV).1) hqV hPf (FWOrder.k2 hqV f hfV)
    have hAW0 : Le (oadd (ofSummands H) (nsum r P)) (fund W .zero) := by
      rw [hW0e, ← hBPA]
      exact oadd_le_oadd hBF hPF (fund_wnf hLF WNF.zero) hPL0'
    have hAV : Le (oadd (ofSummands H) (nsum r P)) V := le_transY hAF hW0F hVF hAW0 hW0V
    have hyq := key V hqV hAV hPq
    exact not_lt_of_leY hy hqV hyq (lt_transY hqV hpF hy hqp hpy)

/-- 種より小さい加数だけの場合（`A = H ⊕ P ⊕ r`）の跳び越しのなさ（一般の目標）：`A ≤ W[0]`。
    `Ω_c` の帯の分類の代わりに、種の厳密な戻り（`(P, y)` の主要項 `u` は `P < u[0]`）と前線・隙間を使う -/
theorem seed_lt_noskip_genF {κ P W W₁ r r' : Tm} {H : List Tm}
    (hHN : NFL H) (hrF : WNF r) (hr'F : WNF r') (hq : WNF P) (hκF0 : WNF κ) (hκt0 : IsTgt κ) (hPp0 : isPrincipal P = true)
    (hPn0 : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ0 : Lt P κ) (hP00 : P ≠ .zero)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P) (hfrP0 : fr κ P = [P])
    (hlo : ∀ u, u ∈ summands r → Lt u P)
    (hr'split : (∀ u, u ∈ summands r' → Lt P u) ∨
      ∀ u, u ∈ summands r' → Lt u P)
    (hr'0 : r' ≠ .zero) (hLBI : LBI r r')
    (hy : WNF (.Psi .zero κ (oadd (ofSummands H) (nsum r P))))
    (hfrH : ∀ f, f ∈ fr κ (ofSummands H) → Lt f P)
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt P u →
      Lt u (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) →
      Lt P (fund u .zero))
    (hw : WNF (.Psi .zero κ W))
    (hfr : ∀ f, f ∈ fr κ W →
      Lt f (.Psi .zero κ (oadd (ofSummands H) (nsum r P))))
    (hprot : ∃ f, f ∈ fr κ W ∧ Le P f)
    (hW₁F : WNF W₁) (hWe : W = oadd (ofSummands H) W₁) (hrW₁ : Lt (nsum r P) W₁)
    (hge : ∀ s, s ∈ H → ∀ u, u ∈ summands W₁ → Le u s)
    (hW₁le : Le W₁ (nsum r' P)) :
    Le (oadd (ofSummands H) (nsum r P)) (fund W .zero) := by
  have hPF := hq
  have hPp := hPp0
  have hκ := hκF0
  have hPκ : Lt P κ := hPκ0
  have hPn := hPn0
  have hHF := wnf_ofSummands hHN
  have hns := nsum_eq_oadd_of_lt hrF hPF hPp hlo
  have hrP := lt_of_summands_lt hrF hPF hPp hlo
  have hW₁0 : W₁ ≠ .zero := ne_zero_of_lt hrW₁
  rw [hWe, fund_oadd_pre hHN hW₁F hW₁0 hge]
  refine oadd_le_oadd hHF (wnf_nsum hrF hPF) (fund_wnf hW₁F WNF.zero) ?_
  rw [hns]
  obtain ⟨ν, rest, hsW₁⟩ : ∃ ν rest, summands W₁ = ν :: rest := by
    cases h : summands W₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hW₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hW₁N := nfl_summands hW₁F
  rw [hsW₁] at hW₁N
  have hνN := hW₁N.1 ν List.mem_cons_self
  have hνle : ∀ u, u ∈ summands W₁ → Le u ν := fun u hu => le_head_mem hW₁N (hsW₁ ▸ hu)
  have hrestN := nfl_tail hW₁N
  have hW₂F := wnf_ofSummands hrestN
  have hW₁e : W₁ = oadd ν (ofSummands rest) :=
    eq_oadd_of_summands hW₁F (show summands W₁ = [ν] ++ rest from hsW₁)
  have hgeν : ∀ s, s ∈ [ν] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
    intro s hs u hu
    rw [List.mem_singleton] at hs
    rw [summands_ofSummands _ (nfl_principal hrestN)] at hu
    rw [hs]
    exact hνle u (by rw [hsW₁]; exact List.mem_cons_of_mem _ hu)
  rcases triY hνN.1 hPF with hνP | hνP | hνP
  · exfalso
    have h1 := lt_prin_of_summands_le hW₁F hνN.1 hνN.2 hPF hPp hνP hνle
    rw [hns] at hrW₁
    exact not_lt_of_leY hPF (wnf_oadd hPF hrF) (le_oadd_left hPF hrF)
      (lt_transY (wnf_oadd hPF hrF) hW₁F hPF hrW₁ h1)
  · subst ν
    have hrW₂ : Lt r (ofSummands rest) := by
      rw [hW₁e, hns] at hrW₁
      exact lt_of_oadd_lt hPF hrF hW₂F hrW₁
    have hW₂0 : ofSummands rest ≠ .zero := ne_zero_of_lt hrW₂
    have hW₂r' : Le (ofSummands rest) r' := by
      rcases hr'split with hgt | hlt
      · obtain ⟨b, l, hsr'⟩ : ∃ b l, summands r' = b :: l := by
          cases h : summands r' with
          | nil => exact absurd (eq_zero_of_summands_nil h) hr'0
          | cons a l => exact ⟨a, l, rfl⟩
        have hbm : b ∈ summands r' := by rw [hsr']; exact List.mem_cons_self
        have hbN := (nfl_summands hr'F).1 b hbm
        have h1 : Lt (ofSummands rest) b := lt_prin_of_summands_le hW₂F hPF hPp hbN.1 hbN.2 (hgt b hbm)
          fun u hu => hgeν _ (List.mem_singleton.mpr rfl) u hu
        exact Or.inr (lt_of_lt_of_leY hW₂F hbN.1 hr'F h1 (summand_le hr'F hbm))
      · rw [hW₁e, nsum_eq_oadd_of_lt hr'F hPF hPp hlt] at hW₁le
        exact le_of_oadd_le hPF hW₂F hr'F hW₁le
    have h1 := hLBI (ofSummands rest) hW₂F hrW₂ hW₂r'
    rw [hW₁e, show oadd (P) (ofSummands rest) =
        oadd (ofSummands [P]) (ofSummands rest) from rfl,
      fund_oadd_pre (nfl_of_wnf_principal hPF hPp) hW₂F hW₂0 hgeν]
    exact oadd_le_oadd hPF hrF (fund_wnf hW₂F WNF.zero) h1
  · have hν1 : ν ≠ .one := fun e => by
      rw [e] at hνP
      exact absurd (lt_oneY hPF hνP) hP00
    by_cases hrest : rest = []
    · subst hrest
      have hW₁ν : W₁ = ν := by rw [hW₁e]; rfl
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hνN.1 hνN.2 hν1
      have hPν0 : Lt P (fund ν .zero) := by
        by_cases hνκ : Lt ν κ
        · obtain ⟨f, hf, hPf⟩ :=
            front_ge_of_between hκ hPF hPn hPκ (hΩ) (hK) ν hνN.1 hνN.2 hνP hνκ
          have hfF := hνN.1.of_mem_subs (fr_spec hf).1
          have hfW : f ∈ fr κ W := by
            rw [hWe, hW₁ν]
            exact fr_oadd_of_right hHF hνN.1 hf
          rcases fr_leY hκ hνN.1 hf with e | hfν
          · -- `ν` 自身が前線：`ν < y` で種の厳密な戻り
            rw [e] at hfW
            exact hret ν hνN.1 hνN.2 hνP (hfr ν hfW)
          · have hfne : f ≠ ν := fun e => by rw [e] at hfν; exact Lt.irrefl _ hfν
            exact lt_of_le_of_ltY hPF hfF (fund_wnf hνN.1 WNF.zero) hPf
              (gap_first hνN.1 hνN.2 hd0 hd1 (fr_spec hf).1 hfne hfν)
        · obtain ⟨f, hf, hPf⟩ := hprot
          have hfF := hw.psi.aF.of_mem_subs (fr_spec hf).1
          rw [hWe] at hf
          rcases mem_fr_oadd hHF hW₁F hf with hf | hf
          · exact absurd (hfrH f hf) (not_lt_of_leY hPF hfF hPf)
          · rw [hW₁ν] at hf
            have hfκ := (fr_spec hf).2
            have hfν : Lt f ν := lt_of_lt_of_leY hfF hκ hνN.1 hfκ (le_of_not_ltY hνN.1 hκ hνκ)
            have hfne : f ≠ ν := fun e => by rw [e] at hfν; exact Lt.irrefl _ hfν
            exact lt_of_le_of_ltY hPF hfF (fund_wnf hνN.1 WNF.zero) hPf
              (gap_first hνN.1 hνN.2 hd0 hd1 (fr_spec hf).1 hfne hfν)
      rw [hW₁ν]
      exact Or.inr (homog_gt (homog_first hνN.1 hνN.2) (fund_wnf hνN.1 WNF.zero) hPF hPp hrF hrP hPν0)
    · have hW₂0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hrest (nfl_principal hrestN)
      rw [hW₁e, show oadd ν (ofSummands rest) = oadd (ofSummands [ν]) (ofSummands rest) from rfl,
        fund_oadd_pre (nfl_of_wnf_principal hνN.1 hνN.2) hW₂F hW₂0 hgeν]
      refine Or.inr (lt_of_lt_of_leY (wnf_oadd hPF hrF) hνN.1 (wnf_oadd hνN.1 (fund_wnf hW₂F WNF.zero)) ?_
        (le_oadd_left hνN.1 (fund_wnf hW₂F WNF.zero)))
      exact oadd_lt_prin hPF hrF hνN.2 hνP (lt_transY hrF hPF hνN.1 hrP hνP)

/-- 種より小さい加数だけの種つきの近似（`A = H ⊕ P ⊕ r`）の区間の極小な崩壊の z 側 -/
theorem zle_fseed_hlo {κ P R r r' : Tm} {H : List Tm}
    (hq : WNF P) (hκF0 : WNF κ) (hκt0 : IsTgt κ) (hPp0 : isPrincipal P = true)
    (hPn0 : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ0 : Lt P κ) (hP00 : P ≠ .zero)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P) (hfrP0 : fr κ P = [P]) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr'0 : r' ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt P R) (hRκ : Le κ R) 
    (hlow : ∀ V, WNF (.Psi .zero κ V) → Lt V (oadd (ofSummands H) R) → (∀ f, f ∈ fr κ V → Lt f P) →
      Lt (.Psi .zero κ V) P) (hPne : ∀ V, P ≠ .Psi .zero κ V)
    (hfrH : ∀ f, f ∈ fr κ (ofSummands H) → Lt f P)
    (hfrr : ∀ f, f ∈ fr κ r → Lt f P)
    (hfrr' : ∀ f, f ∈ fr κ r' → Lt f P)
    (hlo : ∀ u, u ∈ summands r → Lt u P)
    (hr'split : (∀ u, u ∈ summands r' → Lt P u) ∨
      ∀ u, u ∈ summands r' → Lt u P)
    (hLBI : LBI r r')
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' P) → DescT r W₁)
    (hy : WNF (.Psi .zero κ (oadd (ofSummands H) (nsum r P))))
    (hy' : WNF (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt P u →
      Lt u (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) →
      Lt P (fund u .zero))
    {W : Tm} (hw : WNF (.Psi .zero κ W))
    (h1 : Lt (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (.Psi .zero κ W))
    (h2 : Le (.Psi .zero κ W) (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))))
    (hmin : MinOver (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (.Psi .zero κ W)) :
    Le (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (fund (.Psi .zero κ W) .zero) := by
  have hκF := hκF0
  have hκt := hκt0
  have hWF := hw.psi.aF
  have hPF := hq
  have hPp := hPp0
  have hPκ : Lt P κ := hPκ0
  have hP0 := hP00
  have hPn := hPn0
  have hHN := nfl_append_left hNR
  have hHF := wnf_ofSummands hHN
  have hRN := hNR.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hrPF := wnf_nsum hrF hPF
  have hr'PF := wnf_nsum hr'F hPF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hrPR : Lt (nsum r P) R := nsum_lt_prin hrF hPF hRN.2 hrR hPR
  have hr'PR : Lt (nsum r' P) R := nsum_lt_prin hr'F hPF hRN.2 hr'R hPR
  have hw0F := fund_wnf hw WNF.zero
  have hfrW : ∀ f, f ∈ fr κ W → Lt f (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) :=
    fun f hf => hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
      (FWOrder.k2 hw f hf)
  have hfrP := hfrP0
  have hfrA : ∀ f, f ∈ fr κ (oadd (ofSummands H) (nsum r P)) → Le f P := by
    intro f hf
    rcases mem_fr_oadd hHF hrPF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hrF hPF hf with hf | hf
      · exact Or.inr (hfrr f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hfrA' : ∀ f, f ∈ fr κ (oadd (ofSummands H) (nsum r' P)) → Le f P := by
    intro f hf
    rcases mem_fr_oadd hHF hr'PF hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum hr'F hPF hf with hf | hf
      · exact Or.inr (hfrr' f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPfrA : P ∈ fr κ (oadd (ofSummands H) (nsum r P)) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self hPn0 hPκ))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  have hAW : Lt (oadd (ofSummands H) (nsum r P)) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfrW) (Lt.asymmY hy hw h1)
  have hWA' : Le W (oadd (ofSummands H) (nsum r' P)) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    refine not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h fun f hf => ?_)
    exact lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hPF hw (hfrA' f hf) hPw
  have hA'HR : Lt (oadd (ofSummands H) (nsum r' P)) (oadd (ofSummands H) R) :=
    oadd_lt_oadd hHF hr'PF hRN.1 hr'PR
  have hWHR : Lt W (oadd (ofSummands H) R) := lt_of_le_of_ltY hWF hA'F (wnf_oadd hHF hRN.1) hWA' hA'HR
  obtain ⟨f₀, hf₀, hPf₀⟩ : ∃ f, f ∈ fr κ W ∧ Le P f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP' : ∀ f, f ∈ fr κ W → Lt f P := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    exact Lt.asymmY hPF hw hPw (hlow W hw hWHR hfrP')
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  obtain ⟨W₁, hW₁F, hrW₁', hW₁R, hWe, hge⟩ := between_pre hNR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW₁ : Lt (nsum r P) W₁ := by
    rcases hrW₁' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hrW₁ : Lt r W₁ := lt_transY hrF hrPF hW₁F (lt_nsum_left hrF hPF hP0) hrPW₁
  have hW₁le : Le W₁ (nsum r' P) := by
    rw [hWe] at hWA'
    exact le_of_oadd_le hHF hW₁F hr'PF hWA'
  have hDr := hD W₁ hW₁F hrW₁ hW₁le
  have hRs : ∀ s, s ∈ H → Le R s := fun s hs =>
    le_of_ne_gtY hRN.1 (hHN.1 s hs).1 (le_of_nfl_append (rest := []) hNR s hs)
  have hgeR : ∀ s, s ∈ H → ∀ u, u ∈ summands r → Le u s := fun s hs u hu =>
    summands_le_of_le (hHN.1 s hs).1 (hHN.1 s hs).2 hRN.1 hrF (fun v hv => by
      rw [summands_principal hRN.2, List.mem_singleton] at hv; rw [hv]; exact hRs s hs) (Or.inr hrR) u hu
  have hPH : ∀ s, s ∈ H → Le P s := fun s hs =>
    le_transY hPF hRN.1 (hHN.1 s hs).1 (Or.inr hPR) (hRs s hs)
  have hBF := wnf_oadd hHF hrF
  have hNs : nsum (oadd (ofSummands H) r) P =
      oadd (ofSummands H) (nsum r P) :=
    nsum_oadd_pre hHN hrF hPF hPp hgeR hPH
  have hDB : DescT (oadd (ofSummands H) r) W := by
    rw [hWe]
    exact desc_oadd_pre hHN hDr hW₁F hge
  have hBA : Le (oadd (ofSummands H) r) (oadd (ofSummands H) (nsum r P)) := by
    rw [← hNs]
    exact le_nsum_left hBF hPF
  have hBW : Lt (oadd (ofSummands H) r) W := lt_of_le_of_ltY hBF hAF hWF hBA hAW
  have hW0F := fund_wnf hWF WNF.zero
  have hW0 : W ≠ .zero := ne_zero_of_lt hAW
  -- 跳び越しのなさ：`A ≤ W[0]`
  have hAW0 : Le (oadd (ofSummands H) (nsum r P)) (fund W .zero) :=
    seed_lt_noskip_genF hHN hrF hr'F hq hκF0 hκt0 hPp0 hPn0 hPκ0 hP00 hΩ hK hfrP0 hlo hr'split hr'0 hLBI hy hfrH hret hw hfrW ⟨f₀, hf₀, hPf₀⟩
      hW₁F hWe hrPW₁ hge hW₁le
  have key : ∀ V, WNF (.Psi .zero κ V) → Le (oadd (ofSummands H) (nsum r P)) V →
      Lt P (.Psi .zero κ V) →
      Le (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (.Psi .zero κ V) :=
    fun V hqV hAV hPV => le_psi_of_fr hy hqV hAV fun f hf =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hf).1) hPF hqV (hfrA f hf) hPV
  by_cases hs : isSucc W = true
  · have hpWF := wnf_pred hWF
    have hAp : Le (oadd (ofSummands H) (nsum r P)) (pred W) :=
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
    exact le_transY hy hq' hw0F (key _ hq' hAp hPq') hle'
  obtain ⟨V, hqV, hW0V, hVW, -, hcase⟩ := zcase_gen_lim hw hW0 hs
  have hVF := hqV.psi.aF
  have hVHR : Lt V (oadd (ofSummands H) R) := lt_transY hVF hWF (wnf_oadd hHF hRN.1) hVW hWHR
  have hAV : Le (oadd (ofSummands H) (nsum r P)) V := le_transY hAF hW0F hVF hAW0 hW0V
  have hPneq := hPne V
  rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
  · have hPV : Lt P (.Psi .zero κ V) := by
      rcases le_transY hPF hf₀F hqV hPf₀ (hfrV f₀ hf₀) with e | h
      · exact absurd e hPneq
      · exact h
    exact le_transY hy hqV hw0F (key V hqV hAV hPV) hle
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
  have hpy : Lt p (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) := hfrW p hpm
  -- `P < q` なら矛盾
  have hcontra : Lt P (.Psi .zero κ V) → False := fun hPV =>
    not_lt_of_leY hy hqV (key V hqV hAV hPV) (lt_transY hqV hpF hy hqp hpy)
  -- `V` に `P` 以上の前線があれば `P < q`
  have hfrq : ∀ f, f ∈ fr κ V → Le P f → Lt P (.Psi .zero κ V) :=
    fun f hf hPf => lt_of_le_of_ltY hPF (hVF.of_mem_subs (fr_spec hf).1) hqV hPf (FWOrder.k2 hqV f hf)
  -- `V = H ⊕ V₁`
  obtain ⟨V₁, hV₁F, hrPV₁, hV₁R, hVe1, hgeV⟩ :=
    between_pre hNR hrPF hrPR hVF hAV (lt_transY hVF hWF (wnf_oadd hHF hRN.1) hVW hWHR)
  have hPV₁ : Le P V₁ := le_transY hPF hrPF hV₁F (le_nsum_right hrF hPF) hrPV₁
  have hV₁0 : V₁ ≠ .zero := ne_zero_of_lt (lt_of_lt_of_leY WNF.zero hPF hV₁F (zero_lt hP0) hPV₁)
  obtain ⟨v, vs, hsV₁⟩ : ∃ v vs, summands V₁ = v :: vs := by
    cases h : summands V₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hV₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hvm : v ∈ summands V₁ := by rw [hsV₁]; exact List.mem_cons_self
  have hvN := (nfl_summands hV₁F).1 v hvm
  have hPv : Le P v := by
    rcases hPV₁ with e | h
    · rw [← e, summands_principal hPp] at hsV₁
      injection hsV₁ with hv _
      exact Or.inl hv
    · exact le_head_of_prin_lt hPF hPp hV₁F hsV₁ h
  by_cases hvκ : Lt v κ
  · -- `v < κ`：`V` に `P` 以上の前線
    exfalso
    obtain ⟨f, hf, hPf⟩ : ∃ f, f ∈ fr κ v ∧ Le P f := by
      rcases hPv with e | h
      · exact ⟨_, by rw [← e]; exact mem_fr_self hPn0 hPκ, Or.inl rfl⟩
      · exact front_ge_of_between hκF hPF hPn hPκ (hΩ) (hK) v hvN.1 hvN.2 h hvκ
    have hfV : f ∈ fr κ V := by
      rw [hVe1]
      exact fr_oadd_of_right hHF hV₁F ((mem_fr_iff hV₁F).mpr ⟨v, hvm, hf⟩)
    exact hcontra (hfrq f hfV hPf)
  -- `v ≥ κ`
  have hκv : Le κ v := le_of_not_ltY hvN.1 hκF hvκ
  have hvV : Le v V := by
    rw [hVe1]
    exact le_transY hvN.1 hV₁F (wnf_oadd hHF hV₁F) (summand_le hV₁F hvm) (le_oadd_right hHF hV₁F)
  have hV₁W₁ : Lt V₁ W₁ := by
    rw [hVe1, hWe] at hVW
    exact lt_of_oadd_lt hHF hV₁F hW₁F hVW
  have hW₁0 : W₁ ≠ .zero := ne_zero_of_lt hV₁W₁
  obtain ⟨w₁, ws, hsW₁⟩ : ∃ w₁ ws, summands W₁ = w₁ :: ws := by
    cases h : summands W₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hW₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hw₁m : w₁ ∈ summands W₁ := by rw [hsW₁]; exact List.mem_cons_self
  have hw₁N := (nfl_summands hW₁F).1 w₁ hw₁m
  have hvw₁ : Le v w₁ := by
    refine le_of_not_ltY hw₁N.1 hvN.1 fun h => ?_
    have hW₁v : Lt W₁ v := lt_prin_of_summands_le hW₁F hw₁N.1 hw₁N.2 hvN.1 hvN.2 h fun u hu => by
      rw [hsW₁] at hu
      have hN' := nfl_summands hW₁F
      rw [hsW₁] at hN'
      exact le_head_mem hN' hu
    exact Lt.asymmY hV₁F hW₁F hV₁W₁ (lt_of_lt_of_leY hW₁F hvN.1 hV₁F hW₁v (summand_le hV₁F hvm))
  have hpw₁ : Lt p w₁ := lt_of_lt_of_leY hpF hκF hw₁N.1 hpκ (le_transY hκF hvN.1 hw₁N.1 hκv hvw₁)
  rcases ins_form_gen2 hw hpF hp0 hps hpκ with hall | ⟨HW, RW, LW, hsum, hpR, hLW, hform⟩
  · -- 全ての加数が `p` 以下：`W < κ ≤ v ≤ V < W`
    exfalso
    have hWκ : Lt W κ := lt_prin_of_summands_le hWF hpF hpp hκF hκt.principal hpκ hall
    exact Lt.asymmY hVF hWF hVW (lt_of_lt_of_leY hWF hκF hVF hWκ (le_transY hκF hvN.1 hVF hκv hvV))
  ·     -- `HW ⊕ RW` は `H ⊕ w₁` で始まるので `A < HW ⊕ RW`
    have hsW : summands W = H ++ w₁ :: ws := by
      rw [hWe, summands_oadd_le hHN hW₁F hge, hsW₁]
    obtain ⟨M, hM⟩ := ins_prefix (hsum.symm.trans hsW) hLW hw₁N.1 hpF hpw₁
    have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
    have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
    have hHRN := nfl_append_left hN2
    have hLWN := nfl_append_right hN2
    have hHWN := nfl_append_left hHRN
    have hHWF := wnf_ofSummands hHWN
    have hRWN := hN.1 RW (List.mem_append_right _ List.mem_cons_self)
    have hhiF := wnf_ofSummands hHRN
    have hHRN' : NFL (H ++ w₁ :: M) := hM ▸ hHRN
    have hwMN : NFL (w₁ :: M) := nfl_append_right hHRN'
    have hwMF := wnf_ofSummands hwMN
    have hhie : ofSummands (HW ++ [RW]) = oadd (ofSummands H) (ofSummands (w₁ :: M)) := by
      rw [hM]
      exact eq_oadd_of_summands (wnf_ofSummands hHRN') (summands_ofSummands _ (nfl_principal hHRN'))
    have hrP := lt_of_summands_lt hrF hPF hPp hlo
    have hκw₁ : Le κ w₁ := le_transY hκF hvN.1 hw₁N.1 hκv hvw₁
    have hPw₁ : Lt P w₁ := lt_of_lt_of_leY hPF hκF hw₁N.1 hPκ hκw₁
    have hrPw : Lt (nsum r P) (ofSummands (w₁ :: M)) :=
      lt_of_lt_of_leY hrPF hw₁N.1 hwMF (nsum_lt_prin hrF hPF hw₁N.2 (lt_transY hrF hPF hw₁N.1 hrP hPw₁) hPw₁)
        (le_ofSummands_of_mem hwMN List.mem_cons_self)
    have hlt : Lt (oadd (ofSummands H) (nsum r P)) (ofSummands (HW ++ [RW])) := by
      rw [hhie]
      exact oadd_lt_oadd hHF hrPF hwMF hrPw
    rcases hform with ⟨hC, hdead⟩ | ⟨q0, hra, hHRq⟩ | ⟨k', x', Q', hQ', hz, hk'F, hx'F, hRx', hkxR'⟩
    · rw [hdead] at hins
      exact fseed_idx hw hs hW0 hpF hpκ hsum hpR hC hins hy hlt fun f hf =>
        le_transY (hAF.of_mem_subs (fr_spec hf).1) hPF hpF (hfrA f hf) hPp'
    · exfalso
      have hq0F := wnf_of_argR hκF hra
      have hHR' : ofSummands (HW ++ [RW]) = oadd (ofSummands HW) RW :=
        eq_oadd_last hhiF (summands_ofSummands _ (nfl_principal hHRN))
      rw [hHR'] at hlt
      exact not_lt_of_leY hq0F hAF (Or.inr (arg_lt_of_psi hy hra))
        (lt_of_lt_of_leY hAF (wnf_oadd hHWF hRWN.1) hq0F hlt hHRq)
    · have hkx := wnf_oadd hk'F hx'F
      have hWe2 : W = oadd (ofSummands (HW ++ [RW])) (ofSummands LW) :=
        eq_oadd_of_summands hWF (by rw [hsum]; simp)
      have hDhi : DescT (ofSummands (HW ++ [RW])) W := by
        rw [hWe2]
        exact desc_prefix hHRN (wnf_ofSummands hLWN) fun s hs u hu => by
          rw [summands_ofSummands _ (nfl_principal hLWN)] at hu
          exact nfl_split_ge hN2 s hs u hu
      have hBlt : Lt (oadd (ofSummands H) r) (ofSummands (HW ++ [RW])) :=
        lt_of_le_of_ltY hBF hAF hhiF hBA hlt
      have hDB' := desc_lin hhiF hBlt hDhi hWF hDB
      have hDB0' := hDB'.of_ne (fun e => by rw [e] at hBlt; exact Lt.irrefl _ hBlt)
      have hsHR : summands (ofSummands (HW ++ [RW])) = HW ++ [RW] := summands_ofSummands _ (nfl_principal hHRN)
      have hfhi : fund (ofSummands (HW ++ [RW])) .zero = oadd (ofSummands HW) (fund RW .zero) :=
        fund_of_summands_last HW hhiF hsHR
      have hR0F := fund_wnf hRWN.1 WNF.zero
      have hhi0F := fund_wnf hhiF WNF.zero
      have hle1 : Le (fund (ofSummands (HW ++ [RW])) .zero) (oadd (ofSummands HW) (oadd k' x')) := by
        rw [hfhi]
        exact oadd_le_oadd hHWF hR0F hkx (le_transY hR0F hx'F hkx hRx' (le_oadd_right hk'F hx'F))
      have hBle := DescT.le hBF hhi0F hDB0'
      rcases hQ' with hQp | ⟨hQp, hRx0, Hz, z, hsz, hpz⟩ <;> rw [hQp] at hz
      rotate_left
      · have hAle : Le (oadd (ofSummands H) (nsum r P))
            (oadd (ofSummands HW) (nsum (oadd k' x') .zero)) := by
          rw [← hNs]
          exact seed0_ins_le hBF hPF hPp0 hpF hHWF hk'F hx'F hR0F (hfhi ▸ hBle) hRx0 hsz hPp' hpz
        have hqI : WNF (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          rw [← hz, ← hins]
          exact hw0F
        have hPI : Lt P (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') .zero))) := by
          refine lt_of_le_of_ltY hPF hpF hqI hPp' ?_
          rw [← hz, ← hins]
          exact hpw
        rw [hins, hz]
        exact key _ hqI hAle hPI
      have hgeH : ∀ s, s ∈ HW → ∀ u, u ∈ summands (oadd k' x') → Le u s := fun s hs u hu => by
        have hsN := hHWN.1 s hs
        have hRs' : Le RW s := le_of_ne_gtY hRWN.1 hsN.1 (le_of_nfl_append hN s hs)
        exact summands_le_of_le hsN.1 hsN.2 hRWN.1 hkx (fun v hv => by
          rw [summands_principal hRWN.2, List.mem_singleton] at hv; rw [hv]; exact hRs') (Or.inr hkxR') u hu
      have hpH : ∀ s, s ∈ HW → Le p s := fun s hs => by
        have hsN := hHWN.1 s hs
        exact le_transY hpF hRWN.1 hsN.1 (Or.inr hpR) (le_of_ne_gtY hRWN.1 hsN.1 (le_of_nfl_append hN s hs))
      have hAle : Le (oadd (ofSummands H) (nsum r P)) (oadd (ofSummands HW) (nsum (oadd k' x') p)) := by
        have h1 := nsum_mono hBF (wnf_oadd hHWF hkx) hPF hpF
          (le_transY hBF hhi0F (wnf_oadd hHWF hkx) hBle hle1) hPp'
        rwa [nsum_oadd_pre hHWN hkx hpF hpp hgeH hpH, hNs] at h1
      have hqI : WNF (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        rw [← hz, ← hins]
        exact hw0F
      have hPI : Lt P (.Psi .zero κ (oadd (ofSummands HW) (nsum (oadd k' x') p))) := by
        refine lt_of_le_of_ltY hPF hpF hqI hPp' ?_
        rw [← hz, ← hins]
        exact hpw
      rw [hins, hz]
      exact key _ hqI hAle hPI



/-! ### 種の添字の大きさ -/



/-- 別の目標の種つき（種 `P`、目標 `κ`）の区間の下界：同じ目標は `zle_fseed_*`、別の目標は仮定 `hOther` -/
theorem lbi_fseed_gen {κ P R r r' : Tm} {H : List Tm}
    (hq : WNF P) (hκF0 : WNF κ) (hκt0 : IsTgt κ) (hPp0 : isPrincipal P = true)
    (hPn0 : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPκ0 : Lt P κ) (hP00 : P ≠ .zero)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) κ → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) P) (hfrP0 : fr κ P = [P]) (hNR : NFL (H ++ [R]))
    (hrF : WNF r) (hr'F : WNF r') (hr'0 : r' ≠ .zero) (hrR : Lt r R) (hr'R : Lt r' R)
    (hPR : Lt P R) (hRκ : Le κ R)
    (hlow : ∀ V, WNF (.Psi .zero κ V) → Lt V (oadd (ofSummands H) R) → (∀ f, f ∈ fr κ V → Lt f P) →
      Lt (.Psi .zero κ V) P) (hPne : ∀ V, P ≠ .Psi .zero κ V)
    (hfrH : ∀ f, f ∈ fr κ (ofSummands H) → Lt f P)
    (hfrr : ∀ f, f ∈ fr κ r → Lt f P)
    (hfrr' : ∀ f, f ∈ fr κ r' → Lt f P)
    (hsplit : (∀ u, u ∈ summands r → Lt P u) ∨ ∀ u, u ∈ summands r → Lt u P)
    (hr'split : (∀ u, u ∈ summands r' → Lt P u) ∨ ∀ u, u ∈ summands r' → Lt u P)
    (hLBI : LBI r r')
    (hD : ∀ W₁, WNF W₁ → Lt r W₁ → Le W₁ (nsum r' P) → DescT r W₁)
    (hy : WNF (.Psi .zero κ (oadd (ofSummands H) (nsum r P))))
    (hy' : WNF (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))))
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt P u →
      Lt u (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) →
      Lt P (fund u .zero))
    (hR : RegLB (.Psi .zero κ (oadd (ofSummands H) (nsum r P)))
      (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))))
    (hOther : ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ κ →
      Lt (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))) →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero κ (oadd (ofSummands H) (nsum r P)))) →
      Le (.Psi .zero κ (oadd (ofSummands H) (nsum r P))) (fund (.Psi .zero ρ a) .zero)) :
    LBI (.Psi .zero κ (oadd (ofSummands H) (nsum r P)))
      (.Psi .zero κ (oadd (ofSummands H) (nsum r' P))) := by
  refine lbi_psi_reduce_abs hy hy' (lt_psi_targetY hy') hR hOther fun W hw h1 h2 hmin => ?_
  by_cases hr0 : r = .zero
  · subst hr0
    exact zle_fseed_hlo hq hκF0 hκt0 hPp0 hPn0 hPκ0 hP00 hΩ hK hfrP0 hNR hrF hr'F hr'0 hrR hr'R hPR hRκ
      hlow hPne hfrH hfrr hfrr' (fun u hu => by simp [summands] at hu) hr'split hLBI hD hy hy' hret
      hw h1 h2 hmin
  rcases hsplit with hgt | hlo
  · exact zle_fseed_hgt hq hκF0 hκt0 hPp0 hPn0 hPκ0 hP00 hΩ hK hfrP0 hNR hrF hr'F hr0 hrR hr'R hPR
      hlow hPne hfrH hfrr hfrr' hgt hD hy hy' hret hw h1 h2 hmin
  · exact zle_fseed_hlo hq hκF0 hκt0 hPp0 hPn0 hPκ0 hP00 hΩ hK hfrP0 hNR hrF hr'F hr'0 hrR hr'R hPR hRκ
      hlow hPne hfrH hfrr hfrr' hlo hr'split hLBI hD hy hy' hret hw h1 h2 hmin

end RTKA.Fund
