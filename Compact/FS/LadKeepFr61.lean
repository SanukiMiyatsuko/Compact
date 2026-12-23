import Compact.FS.LadKeepFr60

/-!
# 前線の保存（61）：塞がった挿入では最後の加数が種

`deadSeq` に入る分岐（素の近似の 0 番目が種以下で、種が最後の加数以上か種つきの近似が塞がる）では、
種は最後の加数の前線にあり（`pre` の前線なら素の近似の 0 番目より小さい）、最後の加数は種に等しい
（`fr_leY`、`rest_eq_seed`）。よって Mahlo 型の「最後の加数の前線が添字に入らない」形は起きない。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 塞がった挿入に入った分岐では最後の加数が種 -/
theorem deadInfo_last {π X p : Tm} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hl : ¬ isSucc X = true) (hp : maxL (frB π X) = some p) (hdi : DeadInfo π X p) :
    lastT (info X).sums = p := by
  obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp (mkApp_plain_ne_none ht.psi.aF hX0 ht.psi π (lastS (info X).sums))
  obtain ⟨hge, hbr⟩ := hdi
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
  rw [← hR]
  rcases hbr with hbr | ⟨pre₂, R₂, r₂, hsp, hmk⟩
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

/-- `LimResid6` から Mahlo 型を除いたもの -/
def LimResid7 (m : Nat) (π X : Tm) : Prop :=
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagResB π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：極限の引数で `LimResid7` の形では前線が保たれる -/
def LimResid7Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid7 m π X → KeptFr m (.Psi .zero π X)

theorem limResid6Kept_of (h : LimResid7Kept) : LimResid6Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  rcases hr with hr | hr | ⟨p, s, hp, -, hdi, -, -, hfr⟩
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inl hr)
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inr hr)
  · exact absurd (fun f hf => by rw [deadInfo_last hRF hX hs hp hdi] at hf; exact hf) hfr

theorem ladderLB_of_leaves182 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid4Kept) (hLR : LimResid7Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves181 hI hD hS hSA hSD hSI hFL hLS (limResid6Kept_of hLR) hB hBK hFM

end RTKA.Fund
