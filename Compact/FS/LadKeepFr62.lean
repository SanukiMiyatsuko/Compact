import Compact.FS.LadKeepFr61

/-!
# 前線の保存（62）：族の列に入った分岐でも最後の加数が種

`FamInfo` の分岐（どの加数も種以下、または塞がった挿入）では最後の加数が種で、
どの加数も種以下なら引数は種そのもの（`pre = []`）。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 族の列に入った分岐では最後の加数が種。どの加数も種以下なら `pre = []` -/
theorem famInfo_last {π X p : Tm} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hl : ¬ isSucc X = true) (hp : maxL (frB π X) = some p) (hdi : FamInfo π X p) :
    lastT (info X).sums = p ∧ (splitGtD p (info X).sums = none → preT (info X).sums = []) := by
  obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp (mkApp_plain_ne_none ht.psi.aF hX0 ht.psi π (lastS (info X).sums))
  obtain ⟨hge, hbr, -⟩ := hdi
  rw [hs0] at hge
  simp only [Option.getD_some] at hge
  have hpm : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hP := ht.psi
  have hX := hP.aF
  have hπF := hP.piF
  have hsum := summands_pre_last hX0
  have hlast : lastS (info X).sums = (info (lastT (info X).sums)).seq := lastS_coh (coh_sums X)
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = lastT (info X).sums := ⟨_, rfl⟩
  rw [← hpre, ← hR] at hsum
  rw [← hR] at hlast
  rw [← hpre, ← hR, hlast] at hs0
  have hRm : R ∈ summands X := by
    rw [hsum]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRne : R ≠ .one := by
    intro e
    apply hl
    show (summands X).getLast? == some one
    rw [hsum, e]
    simp
  have hRF := hX.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRp := nfl_principal (nfl_summands hX) R hRm
  have hR0 : R ≠ .zero := by
    intro e
    rw [e] at hRp
    cases hRp
  obtain ⟨h0, h1⟩ := dom_ne_of_principal hRF hRp hRne
  have hRI := seqI_all R hRF
  have hπK : ∀ m, 1 ≤ m → ¬ Lt (.K m) π → Lt π (.K m) := fun m hm h => by
    rcases triY hπF (WNF.K' hm) with h' | h' | h'
    · exact h'
    · exact absurd h' (IsTgt.ne_K hP.tgt m)
    · exact absurd h' h
  have S0 : SeedHyp π X .zero R := seed_zero hP.tgt.ne_zero hR0
  obtain ⟨hx0F, hx0R⟩ := first_good hRI h0 h1
  have hsum0 : summands X = pre ++ R :: [] := hsum
  have pk0 := pack_mkApp (genPsi0 π) ht hsum0 S0 hRne hx0F hx0R hs0 (IdxHyp.zero ht) (zero_le _) hRI h0 h1
    hRp hπF (Or.inl rfl) (fun _ _ _ _ h h' => absurd h h') hπK (fun _ hd => dom_ne_succK hd) (fun h => absurd rfl h)
  obtain ⟨P', x₀, hP', hfirst, H₀, hx₀0, hx₀g⟩ := pk0.form pk0.first_mem
  have e0 : P' = .zero := by
    rcases hP' with h | h <;> exact h
  subst e0
  have hy₀ := H₀.hnf
  have hpF : WNF p := hX.of_mem_subs (fr_spec hpm).1
  -- 種は `pre` の前線にない
  have hpre' : ∀ s, s ∈ pre → p ∉ fr π s := by
    intro s hs hps'
    have h3 : p ∈ fr π (ofSummands pre) := (mem_fr_iff H₀.hpreF).mpr
      ⟨s, by rw [summands_ofSummands _ (nfl_principal H₀.hpreN)]; exact hs, hps'⟩
    have h4 := FWOrder.k2 hy₀ p (H₀.fr_approx_of_pre h3)
    rw [← hfirst] at h4
    exact hge (ltB_iff.mpr h4)
  have hpR : p ∈ fr π R := by
    obtain ⟨s, hs, hps'⟩ := (mem_fr_iff hX).mp hpm
    rw [hsum] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact absurd hps' (hpre' s hs)
    · rw [List.mem_singleton.mp hs] at hps'
      exact hps'
  have hpleR : Le p R := fr_leY hπF hRF hpR
  have hnone : splitGtD p (info X).sums = none → pre = [] ∧ R = p := by
    intro hsn
    have hhead : ∀ a l, summands X = a :: l → ¬ Lt p a := by
      intro a l e h
      have e' : (info X).sums.map Prod.fst = a :: l := by rw [info_sums_fst]; exact e
      cases hxs : (info X).sums with
      | nil => rw [hxs] at e'; cases e'
      | cons q ys =>
        rw [hxs] at e' hsn
        simp only [List.map_cons, List.cons.injEq] at e'
        have h0' := splitGtD_none_head hsn
        rw [e'.1, ltB_iff.mpr h] at h0'
        cases h0'
    have hN := nfl_summands hX
    have hpκ : Lt p π := (fr_spec hpm).2
    have hpn : p ∈ fr π p := by
      rcases fr_node hpm with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> simp [fr, hpκ]
    cases hpe : pre with
    | nil =>
      subst hpe
      exact ⟨rfl, le_antisymmY hRF hpF (le_of_not_ltY hpF hRF (hhead R [] hsum)) hpleR⟩
    | cons a l =>
      exfalso
      subst hpe
      have ham : a ∈ a :: l := List.mem_cons_self
      have haN := (hsum ▸ hN : NFL ((a :: l) ++ [R]))
      have haF := (haN.1 a (List.mem_cons_self)).1
      have h3 : Le a p := le_of_not_ltY hpF haF (hhead a _ (by rw [hsum]; rfl))
      have h4 : Le R a := le_of_ne_gtY hRF haF (le_of_nfl_append haN a ham)
      have h5 : a = p := le_antisymmY haF hpF h3 (le_transY hpF hRF haF hpleR h4)
      exact hpre' a ham (by rw [h5]; exact hpn)
  rw [← hR, ← hpre]
  refine ⟨?_, fun h => (hnone h).1⟩
  rcases hbr with hsn | hbr | ⟨pre₂, R₂, r₂, hsp, hmk⟩
  · exact (hnone hsn).2
  · exact le_antisymmY hRF hpF (le_of_not_ltY hpF hRF fun h => hbr (by rw [← hR]; exact ltB_iff.mpr h)) hpleR
  · obtain ⟨L, rest, hys, hL, hpR₂, -, hhd⟩ := splitGtD_spec hsp
    have hpR' : Lt p R₂ := ltB_iff.mp hpR₂
    have hsum₂ : summands X = pre₂ ++ R₂ :: rest.map Prod.fst := by
      rw [← info_sums_fst, hys, List.map_append, hL, List.map_cons]
    have hrc : r₂ = (info R₂).seq := by
      have hm' : (R₂, r₂) ∈ (info X).sums := by
        rw [hys]
        simp
      exact coh_sums X (R₂, r₂) hm'
    subst hrc
    have hne := (mkApp_none rfl ht hsum₂ hpR' hmk).2
    have hhd' : ∀ a l, rest.map Prod.fst = a :: l → ¬ Lt p a := by
      intro a l e h
      cases hr : rest with
      | nil =>
        rw [hr] at e
        cases e
      | cons q tl =>
        rw [hr] at e
        simp only [List.map_cons, List.cons.injEq] at e
        have := hhd q tl hr
        rw [e.1, ltB_iff.mpr h] at this
        cases this
    exact (rest_eq_seed hX hsum hsum₂ hpF hpleR hhd' hne).1


end RTKA.Fund
