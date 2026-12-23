import Compact.FS.LadKeepFr55

/-!
# 前線の保存（56）：近似の 0 番目が種に等しい形は起きない

素の近似の 0 番目は引数（目標）の前線の元でない（既存の `first_ne_fr`・`floor_nefirst(x)` による）。
これで `LimResid2` の 1 つ目と `SuccResid` の 1・2 つ目を除く。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 素の近似の 0 番目は引数の前線の元でない -/
theorem plain_first_ne_fr {π X p : Tm} {s0 : SeqD} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hl : ¬ isSucc X = true)
    (hs0 : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0)
    (hp : p ∈ fr π X) : s0.first ≠ p := by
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
  intro e
  exact first_ne_fr H₀ hx₀0 hx₀g hp (by rw [← hfirst]; exact e)

theorem sx1_false {j : Nat} {q p : Tm} (hρ : WNF (.Xi j q)) (hs : ¬ isSucc q = true)
    (hP : maxL (frB (.Xi j q) (.Xi j q)) = some p)
    (hfe : (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
      .zero .one).first = p) : False := by
  have ht := wnf_base_xi hρ
  exact floor_nefirstx ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hs p (maxL_frt ht hP).2.1 hfe

theorem sp1_false {ζ κ γ p : Tm} (hρ : WNF (.Psi ζ κ γ)) (hζ0 : ζ ≠ .zero) (hs : ¬ isSucc ζ = true)
    (hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p)
    (hfe : (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
      .zero .zero).first = p) : False := by
  have ht := wnf_base_psi hρ hζ0
  refine floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hs p (maxL_frt ht hP).2.1 ?_
  unfold s0Of
  rw [mkApp_idx_zero]
  exact hfe


/-- `SuccResid` の 3・4 つ目 -/
def SuccResid2 (m : Nat) (π X : Tm) : Prop :=
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

theorem succResid2_of {m : Nat} {π X : Tm} (hRF : WNF (.Psi .zero π X)) (h : SuccResid m π X) :
    SuccResid2 m π X := by
  rcases h with ⟨j, q, p, rfl, hs, hP, hfe⟩ | ⟨ζ, κ, γ, p, rfl, hs, hP, hfe⟩ | h | h
  · exact (sx1_false hRF.psi.piF hs hP hfe).elim
  · have hζ0 : ζ ≠ .zero := by
      rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h⟩
      · cases e
      · cases e
      · cases e; exact h
    exact (sp1_false hRF.psi.piF hζ0 hs hP hfe).elim
  · exact Or.inl h
  · exact Or.inr h

/-- 葉：後者の引数で `SuccResid2` の形では前線が保たれる -/
def SuccResid2Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid2 m π X →
    KeptFr m (.Psi .zero π X)

theorem succResidKept_of (h : SuccResid2Kept) : SuccResidKept := by
  intro m π X hm hRF hd hs hRK hR0 hr
  exact h m π X hm hRF hd hs hRK hR0 (succResid2_of hRF hr)

/-- `LimResid2` の 2〜5 つ目 -/
def LimResid3 (m : Nat) (π X : Tm) : Prop :=
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagSeed π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ p pre' R' r' s t, maxL (frB π X) = some p ∧ splitGtD p (info X).sums = some (pre', R', r') ∧
      mkApp π (.psi0 π) pre' R' r' p .zero = some s ∧ (info (.Psi .zero π X)).seq = s ∧ s = .shift t) ∨
  (∃ p s, maxL (frB π X) = some p ∧ idxOK π p = true ∧ DeadInfo π X p ∧
      mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s ∧
      (info (.Psi .zero π X)).seq = s ∧
      ¬ (dom (lastT (info X).sums) = .omega ∧
        (∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p) ∧
        ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧
          s = .app π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (info (lastT (info X).sums)).seq .zero c))

theorem limResid3_of {m : Nat} {π X : Tm} (hRF : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hs : ¬ isSucc X = true) (h : LimResid2 m π X) : LimResid3 m π X := by
  rcases h with ⟨p, s0, hs0, hp, hfe⟩ | h | h | h | h
  · have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
    exact (plain_first_ne_fr hRF hX0 hs hs0 hpX hfe).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- 葉：極限の引数で `LimResid3` の形では前線が保たれる -/
def LimResid3Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid3 m π X → KeptFr m (.Psi .zero π X)

theorem limResid2Kept_of (h : LimResid3Kept) : LimResid2Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  exact h m π X hm hRF hd hX hs hRK hR0 (limResid3_of hRF hX hs hr)

theorem ladderLB_of_leaves176 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid2Kept) (hLR : LimResid3Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves175 hI hD hS hSA hSD hSI hFL (succResidKept_of hLS) (limResid2Kept_of hLR) hB hBK hFM

end RTKA.Fund
