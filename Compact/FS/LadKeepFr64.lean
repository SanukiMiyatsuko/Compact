import Compact.FS.LadKeepFr63

/-!
# 前線の保存（64）：族の閉包では `π` の前線は種 `p` の前線に入る
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- `fr_pi_sub_seed` を、`Ψ^0_π(A) ≤ p` と `MinOver` から -/
theorem fr_pi_sub_seed' {m : Nat} {π p A : Tm} (hm : 1 ≤ m) (hpF : WNF p)
    (hsh : (∃ j a, p = .Xi j a) ∨ ∃ s τ a, p = .Psi s τ a)
    (hy : WNF (.Psi .zero π A)) (hmin : MinOver (.Psi .zero π A) p) (hyp : ¬ Lt p (.Psi .zero π A))
    (hpπ : Lt p π) (hlev : m < lev π) :
    ∀ f, f ∈ fr (.K m) π → f ∈ fr (.K m) p := by
  have hyl : lev (.Psi .zero π A) = lev π := by simp only [lev]
  have hd : dom p ≠ .zero ∧ dom p ≠ .one := by
    rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
    · rw [dom_xi]; exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
    · by_cases hs : s = .zero
      · subst hs; exact dom_psi0_ne hpF
      · rw [dom_psi, if_neg hs]; exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
  have hup : isPrincipal p = true := by
    rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩ <;> rfl
  have hc : Chain p π ∧ m < lev p := by
    rcases triY hy hpF with h | h | h
    · have hl := lev_le_of_lt_gen h
      refine ⟨?_, by omega⟩
      rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
      · obtain ⟨c₀, hch⟩ := chain_of_min hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inl ⟨j, a, rfl⟩)) h hpπ hmin
        exact chain_of_mchain hch
      · by_cases hs : s = .zero
        · subst hs
          by_cases hτ : τ = π
          · subst hτ; exact Chain.step (Chain.refl _)
          · obtain ⟨hyτ, hτπ, hminτ⟩ := min_tgt hy hpF hτ h hpπ hmin
            obtain ⟨c₀, hch⟩ := chain_of_min hy _ τ (Nat.le_refl _) hpF.psi.piF hpF.psi.tgt hyτ hτπ hminτ
            exact Chain.step (chain_of_mchain hch)
        · obtain ⟨c₀, hch⟩ := chain_of_min hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inr ⟨s, τ, a, rfl, hs⟩))
            h hpπ hmin
          exact chain_of_mchain hch
    · rw [← h]
      exact ⟨Chain.step (Chain.refl π), by rw [hyl]; exact hlev⟩
    · exact absurd h hyp
  exact fun f hf => fr_chain hc.1 hpF hm hc.2 hf

/-- 族の閉包（`FamInfo`）では、素の近似の 0 番目 `Ψ^0_π(A)` が種 `p` 未満で、`p` の真の部分項で `p` 未満のものはそれ未満 -/
theorem fam_minOver {π X p : Tm} (ht : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero)
    (hl : ¬ isSucc X = true) (hp : maxL (frB π X) = some p) (hdi : FamInfo π X p) :
    ∃ A, WNF (.Psi .zero π A) ∧ MinOver (.Psi .zero π A) p ∧ ¬ Lt p (.Psi .zero π A) := by
  have hlp := (famInfo_last ht hX0 hl hp hdi).1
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
  have hRp' : R = p := by rw [hR]; exact hlp
  subst hRp'
  have hge' : ¬ Lt R (.Psi .zero π (approx pre .zero x₀)) := by
    rw [← hfirst]; intro h'; exact hge (ltB_iff.mpr h')
  have hne := first_ne_fr H₀ hx₀0 hx₀g hpm
  have hlt : Lt (.Psi .zero π (approx pre .zero x₀)) R := by
    rcases le_of_not_ltY hRF hy₀ hge' with e | e
    · exact absurd e hne
    · exact e
  have hpt : Lt R (.Psi .zero π X) := FWOrder.k2 ht R hpm
  have hfr : ∀ f, f ∈ fr π X → Le f R := fun f hf =>
    le_maxL (fun x hx => by rw [frB_eq_fr] at hx; exact hX.of_mem_subs (fr_spec hx).1) hp (by rw [frB_eq_fr]; exact hf)
  refine ⟨_, hy₀, ?_, hge'⟩
  intro v hv hvne hvlt
  exact sub_lt_first H₀ hx₀0 hx₀g hlt (fr_spec hpm).2 hpt hfr hv hvne (lt_transY (hRF.of_mem_subs hv) hRF ht hvlt hpt)

/-- 族の閉包で、`X` の前線が種 `p` の前線から外れる形（`X ≠ p`） -/
def LimResid9 (m : Nat) (π X : Tm) : Prop :=
  ∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ X ≠ p ∧
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
    Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) p)

/-- 葉：極限の引数で `LimResid9` の形では前線が保たれる -/
def LimResid9Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid9 m π X → KeptFr m (.Psi .zero π X)

theorem limResid8Kept_of (h : LimResid9Kept) : LimResid8Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  obtain ⟨p, hp, hdi, hseq, hcar, hnc⟩ := hr
  have hXF := hRF.psi.aF
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := hXF.of_mem_subs (fr_spec hpX).1
  have hpπ : Lt p π := (fr_spec hpX).2
  have hlR : m < lev π := by
    have : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    simpa only [lev] using this
  obtain ⟨A, hyF, hmin, hyp⟩ := fam_minOver hRF hX hs hp hdi
  have hsub := fr_pi_sub_seed' hm hpF (fr_shape hpX) hyF hmin hyp hpπ hlR
  by_cases hXs : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) p
  · exfalso
    apply hnc
    intro f hf
    rcases (mem_fr_psi0_K hRK).mp hf with h' | h'
    · exact hsub f h'
    · exact hXs f h'
  · have hXp : X ≠ p := by rintro rfl; exact hXs (fun f hf => hf)
    exact h m π X hm hRF hd hX hs hRK hR0 ⟨p, hp, hdi, hXp, hseq, hcar, hXs⟩

theorem ladderLB_of_leaves184 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid5Kept) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves183 hI hD hS hSA hSD hSI hFL hLS (limResid8Kept_of hLR) hB hBK hFM

end RTKA.Fund
