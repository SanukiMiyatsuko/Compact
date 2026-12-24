import Compact.FS.LadKeepFr104

/-!
# 前線の保存（105）：共終数が正則項の、極限の引数の族の閉包（葉 `BigKeepRest23` の第 1 形）。
引数の前線は種 `p` の前線に入り（Fr104 の議論）、族の閉包は種を運び、0 番目は種より大きいので `K_m` 以上
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 極限の引数の族の閉包（共終数が正則項）は、`FamInfo` つき -/
theorem limit_hyp6 {π X σ : Tm} (hg : ¬ GenForm2 π X (info (.Psi .zero π X)).seq)
    (hs : ¬ isSucc X = true) (hX0 : X ≠ .zero) (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .big σ) :
    ∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
  have hXF := ht.psi.aF
  have he0 : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0, cs_lim ht hX0 hs]
  obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp (mkApp_plain_ne_none hXF hX0 ht.psi π (lastS (info X).sums))
  rcases limitSeq_cases2 (πf := (info π).fam) (s0 := s0) (s1 := _) (by rw [hs0]; rfl) rfl with h | h | ⟨p, hp, hge, h⟩
  · rw [h] at he0
    exact absurd (plain_genform ht hX0 (Or.inl rfl) (by rw [he0, hs0]; rfl) hd).to2 hg
  · rw [h] at he0
    exact absurd (plain_genform ht hX0 (Or.inr rfl) he0 hd).to2 hg
  rw [h] at he0
  have hpF := (wnf_of_maxL_frB hXF hp).1
  have hge' : ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums)
      .zero .zero).getD .none).first = true := by rw [hs0]; exact hge
  have hdeadI : (info (.Psi .zero π X)).seq = deadSeq π (info π).fam π p (info X).sums →
      idxOK π p = false ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
    intro hD
    by_cases hi : idxOK π p = true
    · exfalso
      obtain ⟨s, hs'⟩ := Option.ne_none_iff_exists'.mp
        (mkApp_mahlo_ne_none hXF hX0 ht.psi π p (lastS (info X).sums))
      have he' : (info (.Psi .zero π X)).seq = s := by rw [hD]; unfold deadSeq; simp [hi, hs']
      exact hg (deadL_genform ht hXF hX0 (fun _ _ h => h) (lastT_size X) hs' he' hd).to2
    · exact ⟨by simpa using hi, by rw [hD]; unfold deadSeq; simp [hi]⟩
  refine ⟨p, hp, ?_⟩
  cases hsp : splitGtD p (info X).sums with
  | none =>
    exact ⟨⟨hge', Or.inl hsp, Or.inl hsp⟩, by rw [he0]; unfold insertAtL; simp [hsp]⟩
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    by_cases hc : (!ltB p (lastT (info X).sums) && idxOK π p) = true
    · exfalso
      have hix : idxOK π p = true := by
        cases h' : idxOK π p
        · simp [h'] at hc
        · rfl
      have := (hdeadI (by rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_pos hc])).1
      rw [hix] at this
      cases this
    cases hm : mkApp π (.psi0 π) pre R r p .zero with
    | none =>
      obtain ⟨hix, hf⟩ := hdeadI (by rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_neg hc, hm])
      exact ⟨⟨hge', Or.inr (Or.inr ⟨pre, R, r, hsp, hm⟩), Or.inr (Or.inr ⟨pre, R, r, hsp, hm, hix⟩)⟩, hf⟩
    | some s =>
      exfalso
      have he' : (info (.Psi .zero π X)).seq = s := by
        rw [he0]; unfold insertAtL; simp only [hsp]; rw [if_neg hc, hm]
      by_cases hr : ∀ rest, summands X = pre ++ R :: rest → ∀ m s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p
      · exact hg (seededL_genform ht hpF hsp hm he' hd hr).to2
      · exact seedRestBad_false ht hX0 hs ⟨p, pre, R, r, hp, hsp, he' ▸ hm, hr⟩

/-- 族の閉包の分岐（`FamInfo`）では、`Ψ^0_π(X)` の前線は種 `p` の前線に入る -/
theorem famInfo_fr_sub {m : Nat} {π X p : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X)) (hX : X ≠ .zero)
    (hs : ¬ isSucc X = true) (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hp : maxL (frB π X) = some p)
    (hdi : FamInfo π X p) : ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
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
  have hπK : ¬ Lt π (.K m) := fun h => by have := (lt_K_iffY hπF hm).mp h; omega
  have hlast := (famInfo_last hRF hX hs hp hdi).1
  have hpL : Le p (lastT (info X).sums) := Or.inl hlast.symm
  intro f hf0
  rcases (mem_fr_psi0_K hRK).mp hf0 with hf | hf
  · exact hsub f hf
  obtain ⟨s, hsX, hfs⟩ := (mem_fr_iff hXF).mp hf
  rcases hdi.2.2 with hsn | hmk | ⟨pre', R', r', hsp, hmk, -⟩
  · rw [split_none_all_p hXF hX hpF hpL hsn s hsX] at hfs
    exact hfs
  · exact absurd hmk (mkApp_mahlo_ne_none hXF hX hRF.psi π p (lastS (info X).sums))
  · obtain ⟨restL, hsum, hrest, hpR, -⟩ := split_rest_p hXF hX hpF hpL hsp
    have hRm : R' ∈ summands X := by rw [hsum]; simp
    obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
    obtain ⟨a, rt, ha, hsa, hrtF, hle⟩ := mkApp_none_arg hπF rfl hpR hR'F hmk
    have haF := wnf_argR hπF ha
    have hlt := lt_argR hRF.psi ha
    obtain ⟨t, ht⟩ := head_eq_of_le_tail hXF haF hR'F hrtF hR'p hsum hsa hle hlt
    rw [hsum] at hsX
    rcases List.mem_append.mp hsX with hs1 | hs2
    · have hsa' : s ∈ summands a := by rw [hsa]; exact List.mem_append_left _ hs1
      exact hsub f (fr_argR_sub ha hπK f ((mem_fr_iff haF).mpr ⟨s, hsa', hfs⟩))
    · rcases List.mem_cons.mp hs2 with e | hs3
      · have hsa' : s ∈ summands a := by rw [hsa, ht, e]; simp
        exact hsub f (fr_argR_sub ha hπK f ((mem_fr_iff haF).mpr ⟨s, hsa', hfs⟩))
      · rw [hrest s hs3] at hfs
        exact hfs

/-- 共終数が正則項の、極限の引数の族の閉包の分岐では、前線は 0 番目に保たれる -/
theorem bigKeep_lim_fam {π X : Tm} (hBK : ∀ L, BigKeepKAt L)
    (hg : ¬ GenForm2 π X (info (.Psi .zero π X)).seq) (hs : ¬ isSucc X = true) (hX0 : X ≠ .zero) :
    BigKeepAt (.Psi .zero π X) := by
  intro m σ hm hRF hd hKσ f hf
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  obtain ⟨p, hp, hdi, hseq⟩ := limit_hyp6 hg hs hX0 hRF hd
  have hUB := (seqI_dom_big hRF hd).1
  have hσF := dom_big_wnf hRF hd
  have hKR : Lt (.K m) (.Psi .zero π X) := lt_of_lt_of_leY hKF hσF hRF hKσ hUB.hσle
  have hRK : ¬ Lt (.Psi .zero π X) (.K m) := Lt.asymmY hKF hRF hKR
  have hKπ : Lt (.K m) π := lt_transY hKF hRF hπF hKR (lt_psi_targetY hRF)
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := hXF.of_mem_subs (fr_spec hpX).1
  have hpπ : Lt p π := (fr_spec hpX).2
  have hfp := famInfo_fr_sub hm hRF hX0 hs hRK hp hdi f hf
  obtain ⟨A, hyF, -, hyp⟩ := fam_minOver hRF hX0 hs hp hdi
  have hle : Le (.Psi .zero π A) p := le_of_not_ltY hpF hyF hyp
  have hcar : Carries m p (info (.Psi .zero π X)).seq := by
    rcases famSeq_chain_carries_y m hRF hyF hpF hle π hπF hRF.psi.tgt (Chain.refl π) with hc | hdg
    · rw [hseq]; exact hc
    · rw [hseq]; exact carries_of_diagSeed hm hBK hπF hpF hpπ hKπ hdg
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  have hfirst : (info (.Psi .zero π X)).seq.first = (info (.Psi .zero π X)).seq.big .zero := by
    unfold SeqD.first; rw [hd']
  have hfund : fund (.Psi .zero π X) .zero = (info (.Psi .zero π X)).seq.big .zero := by
    unfold fund; simp only [hd']; split <;> rfl
  have hpb : Lt p ((info (.Psi .zero π X)).seq.big .zero) := by
    rw [← hfund]; exact seed_lt_first_gen hRF hpF hpX (Or.inl rfl)
  have hbF : WNF ((info (.Psi .zero π X)).seq.big .zero) := by
    rw [← hfund]; exact fund_wnf hRF WNF.zero
  have hKp : Lt (.K m) p := lt_of_lt_of_leY hKF hyF hpF (K_lt_psi hyF hKπ) hle
  have hbK : ¬ Lt ((info (.Psi .zero π X)).seq.big .zero) (.K m) :=
    Lt.asymmY hKF hbF (lt_transY hKF hpF hbF hKp hpb)
  rw [← hfirst] at hbK ⊢
  exact hcar hbK f hfp

/-- 葉：`BigKeepRest23` で、極限の引数の族の閉包の形を除いたもの -/
def BigKeepRest24 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R r P c, (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R r P c) →
    ¬ GenForm2 π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X = .zero) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepAt (.Psi .zero π X)

theorem bigKeepRest23_of_24 (hBK : ∀ L, BigKeepKAt L) (h : BigKeepRest24) : BigKeepRest23 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 _ h9 h10
  by_cases hs : isSucc X = true
  · exact h π X hIH h1 h2 h3 h4 h5 h6 h7 (fun h' => absurd hs h') h9 h10
  by_cases hX0 : X = .zero
  · exact h π X hIH h1 h2 h3 h4 h5 h6 h7 (fun _ => hX0) h9 h10
  · exact bigKeep_lim_fam hBK h7 hs hX0

/-- 族の閉包の分岐（`FamInfo`）では、種は崩壊 `Ψ^s_ρ(a)` で、目標 `ρ` は `π` か `π` へ鎖でつながる -/
theorem fam_seed_chain {π X p : Tm} (hRF : WNF (.Psi .zero π X)) (hX : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hp : maxL (frB π X) = some p) (hdi : FamInfo π X p) :
    ∃ s ρ a, p = .Psi s ρ a ∧ (ρ = π ∨ Chain ρ π) := by
  have hXF := hRF.psi.aF
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := hXF.of_mem_subs (fr_spec hpX).1
  have hpπ : Lt p π := (fr_spec hpX).2
  obtain ⟨A, hy, hmin, hyp⟩ := fam_minOver hRF hX hs hp hdi
  have hsh := fr_shape hpX
  rcases triY hy hpF with h | h | h
  · rcases hsh with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
    · exfalso
      have hc := chain_of_minM hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inl ⟨j, a, rfl⟩)) h hpπ hmin
      cases hc with
      | refl => exact Lt.irrefl _ hpπ
    · by_cases hs0 : s = .zero
      · subst hs0
        by_cases hτ : τ = π
        · exact ⟨_, τ, a, rfl, Or.inl hτ⟩
        · obtain ⟨hyτ, hτπ, hminτ⟩ := min_tgtM hy hpF hτ h hpπ hmin
          exact ⟨_, τ, a, rfl, Or.inr (chain_of_minM hy _ τ (Nat.le_refl _) hpF.psi.piF hpF.psi.tgt hyτ hτπ hminτ)⟩
      · have hc := chain_of_minM hy _ _ (Nat.le_refl _) hpF (Or.inr (Or.inr ⟨s, τ, a, rfl, hs0⟩)) h hpπ hmin
        cases hc with
        | refl => exact absurd hpπ (Lt.irrefl _)
        | step hc' => exact ⟨s, τ, a, rfl, Or.inr hc'⟩
  · exact ⟨_, π, A, h.symm, Or.inl rfl⟩
  · exact absurd h hyp

/-- 葉：`BigKeepKRest21` で、極限の引数の族の閉包は種の目標が `π` より下の場合だけ -/
def BigKeepKRest22 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R P c, WNF R → R.size < (Tm.Psi .zero π X).size →
      (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R (info R).seq P c) →
    ¬ GenForm2 π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p s ρ a, maxL (frB π X) = some p ∧ FamInfo π X p ∧ p = .Psi s ρ a ∧ ρ ≠ π ∧ Chain ρ π ∧
        (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepKRest21_of_22 (h : BigKeepKRest22) : BigKeepKRest21 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 _ h9 h10
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 ?_ h9 h10
  intro hs hX0 hRF ⟨σ, hd⟩
  obtain ⟨p, hp, hdi, hseq⟩ := limit_hyp6 h7 hs hX0 hRF hd
  obtain ⟨s, ρ, a, hpe, hρ⟩ := fam_seed_chain hRF hX0 hs hp hdi
  have hXF := hRF.psi.aF
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := hXF.of_mem_subs (fr_spec hpX).1
  by_cases hρπ : ρ = π
  · exfalso
    subst hpe
    subst hρπ
    have C : FamCtx ρ X s ρ a σ :=
      { ht := hRF, hp := hpF, hlev := rfl, hκs := by simp only [Tm.size]; omega,
        hcov := fun m f hm hLK hf => famInfo_fr_sub hm hRF hX0 hs hLK hp hdi f hf,
        hd := hd }
    rcases famChain2 C (Or.inl rfl) _ ρ (Nat.le_refl _) (Chain.refl ρ) hseq with g | l
    · exact h7 g.to2
    · exact l
  · rcases hρ with e | hc
    · exact absurd e hρπ
    · exact ⟨p, s, ρ, a, hp, hdi, hpe, hρπ, hc, hseq⟩

/-- `LadderLB` への帰着（葉 221） -/
theorem ladderLB_of_leaves221 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest24)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves220 hI hD hS hSA hSD hSI hFL (bigKeepRest23_of_24 (bigKeepK_of_21 hBK) hB) hBK hFM


/-- 葉：`BigKeepKRest22` の極限の族の閉包を、鎖の末端の素の近似（種が最初の項より小さい）に絞ったもの -/
def BigKeepKRest23 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R P c, WNF R → R.size < (Tm.Psi .zero π X).size →
      (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R (info R).seq P c) →
    ¬ GenForm2 π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p s ρ a, maxL (frB π X) = some p ∧ FamInfo π X p ∧ p = .Psi s ρ a ∧ ρ ≠ π ∧ Chain ρ π ∧
        FamLimLeaf π p (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepKRest22_of_23 (h : BigKeepKRest23) : BigKeepKRest22 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 ?_ h9 h10
  intro hs hX0 hRF ⟨σ, hd⟩
  obtain ⟨p, s, ρ, a, hp, hdi, hpe, hρπ, hc, hseq⟩ := h8 hs hX0 hRF ⟨σ, hd⟩
  have hXF := hRF.psi.aF
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := hXF.of_mem_subs (fr_spec hpX).1
  have hpsX : p.size ≤ X.size := size_le_of_mem_subs (fr_spec hpX).1
  subst hpe
  have C : FamCtx π X s ρ a σ :=
    { ht := hRF, hp := hpF, hlev := hc.lev_eq,
      hκs := by simp only [Tm.size] at hpsX ⊢; omega,
      hcov := fun m f hm hLK hf => famInfo_fr_sub hm hRF hX0 hs hLK hp hdi f hf,
      hd := hd }
  rcases famChain C _ π (Nat.le_refl _) hc hseq with g | l
  · exact absurd g.to2 h7
  · exact ⟨_, s, ρ, a, hp, hdi, rfl, hρπ, hc, l⟩

/-- `LadderLB` への帰着（葉 222） -/
theorem ladderLB_of_leaves222 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest24)
    (hBK : BigKeepKRest22) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves221 hI hD hS hSA hSD hSI hFL hB (bigKeepKRest21_of_22 hBK) hFM

/-- `LadderLB` への帰着（葉 223） -/
theorem ladderLB_of_leaves223 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest24)
    (hBK : BigKeepKRest23) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves222 hI hD hS hSA hSD hSI hFL hB (bigKeepKRest22_of_23 hBK) hFM

end RTKA.Fund
