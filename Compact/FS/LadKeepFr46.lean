import Compact.FS.LadKeepFr45

/-! 塞がった挿入の Mahlo の生成が作れない（`mkApp` が `none`）のは、引数 `Y` が目標の引数以下のときだけで、
`Y` が目標の引数より大きければ起きない。残る族の閉包は `Y` が後者のときだけ。 -/

namespace RTKA.Fund

open Tm W

/-- 生成の `mkApp` が作れなければ、`pre ⊕ R` は目標の引数以下 -/
theorem mkApp_none_le_arg {τ Y : Tm} {g : Gen} (hτF : WNF τ) (hYF : WNF Y) (hY0 : Y ≠ .zero)
    (hg : g.tgt? = some τ) {ceil : Tm}
    (h : mkApp ceil g (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero = none) :
    ∃ a, argR? τ = some a ∧ Le Y a := by
  have hsum := summands_pre_last hY0
  have hLm : lastT (info Y).sums ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hYF _ hLm
  have hL0 : lastT (info Y).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
  obtain ⟨a, rt, ha, hsa, hrtF, hLrt⟩ := mkApp_none_arg hτF hg (zero_lt hL0) hLF h
  have haF : WNF a := by
    cases τ with
    | Xi n b => simp [argR?] at ha; subst ha; exact hτF.xi.2.1
    | Psi z κ b => simp [argR?] at ha; subst ha; exact hτF.psi.aF
    | _ => simp [argR?] at ha
  refine ⟨a, ha, le_of_ne_gtY hYF haF ?_⟩
  rw [cmp_eq, hsum, hsa, cmpList_prefix]
  have := ne_gt_of_le hLrt
  rwa [cmp_eq, summands_principal hLp] at this

theorem deadMQ_cases3 {π X p τ Y σ : Tm} (G : InsQ π X p τ Y) (hτs : τ.size < (Tm.Psi .zero π X).size)
    (harg : ∀ a, argR? τ = some a → Lt a Y) (hY0' : Y ≠ .zero)
    (he : (info (.Psi .zero π X)).seq = deadSeqM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm2 π X (info (.Psi .zero π X)).seq ∨
      (isSucc Y = true ∧ (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p)) := by
  have hi := G.hidx
  have hYF := G.hYF
  cases hdom : (lastS (info Y).sums).dom with
  | one =>
    have hY0 : Y ≠ .zero := by
      intro e; rw [e] at hdom; simp [info, lastS, SeqD.dom] at hdom
    have hs2 : isSucc Y = true := by
      rw [lastS_dom hYF hY0] at hdom; exact (dom_eq_one_iff hYF).mp hdom
    rcases deadMQ_cases2 G hτs he hd with g | f
    · exact Or.inl g
    · exact Or.inr ⟨hs2, f⟩
  | zero | omega | big _ =>
    all_goals
    cases hm : mkApp π (.mahlo p τ) (preT (info Y).sums) (lastT (info Y).sums)
        (lastS (info Y).sums) .zero .zero with
    | none =>
      exfalso
      obtain ⟨a, ha, hYa⟩ := mkApp_none_le_arg G.hτF hYF hY0' rfl hm
      have haF : WNF a := by
        cases τ with
        | Xi n b => simp [argR?] at ha; subst ha; exact G.hτF.xi.2.1
        | Psi z κ b => simp [argR?] at ha; subst ha; exact G.hτF.psi.aF
        | _ => simp [argR?] at ha
      exact not_lt_of_leY hYF haF hYa (harg a ha)
    | some s =>
      left
      have he' : (info (.Psi .zero π X)).seq = s := by rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
      have hY0 : Y ≠ .zero := by
        intro e
        have hd' : (info (.Psi .zero π X)).seq.dom = _ := hd
        rw [he'] at hd'
        have := (mkApp_dom_big_lt hm hd').1
        rw [e] at this; simp [info, lastS, SeqD.dom] at this
      exact (deadMahloQ_genform G hY0 hm he' hd).to2

theorem insMQ_cases3 {π X p τ Y σ : Tm} (G : InsQ π X p τ Y) (hτs : τ.size < (Tm.Psi .zero π X).size)
    (harg : ∀ a, argR? τ = some a → Lt a Y)
    (he : (info (.Psi .zero π X)).seq = insertAtM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) (hsome : ∃ t, splitGtD p (info Y).sums = some t) :
    GenForm2 π X (info (.Psi .zero π X)).seq ∨
      (isSucc Y = true ∧ (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p)) := by
  obtain ⟨⟨pre, R, r⟩, hsp⟩ := hsome
  have hY0 : Y ≠ .zero := fun e => by subst e; simp [info, splitGtD] at hsp
  by_cases hc : (!ltB p (lastT (info Y).sums) && idxOK τ p) = true
  · exact deadMQ_cases3 G hτs harg hY0 (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_pos hc]) hd
  cases hm : mkApp π (.psi0 τ) pre R r p .zero with
  | none => exact deadMQ_cases3 G hτs harg hY0 (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd
  | some s =>
    left
    have hpL : ltB p (lastT (info Y).sums) = true := by
      rw [G.hidx] at hc; simpa using hc
    exact (seededQ_genform G (ltB_iff.mp hpL) hsp hm
      (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd).to2

/-- 目標 `Ψ^ζ_κ(γ)` の `κ` の引数は `γ` 未満 -/
theorem arg_tgt_lt {ζ κ γ : Tm} (hπF : WNF (.Psi ζ κ γ)) : ∀ a, argR? κ = some a → Lt a γ := by
  intro a ha
  have hP := hπF.psi
  have hκF := hP.piF
  rcases hP.tgt with ⟨c, rfl, -⟩ | ⟨n, b, rfl⟩ | ⟨ξ', κ', γ', rfl, -⟩
  · simp [argR?] at ha
  · simp [argR?] at ha; subst ha
    rcases inC_xi_iff.mp hP.Cpi with h | ⟨-, hbγ⟩
    · exact absurd h (Lt.irrefl _)
    · exact hbγ
  · simp [argR?] at ha; subst ha
    rcases inC_psi_iff.mp hP.Cpi with h | ⟨-, -, -, hγ'γ⟩
    · exact absurd h (Lt.irrefl _)
    · exact hγ'γ

theorem psi_hyp9 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm2 π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  subst e
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  rcases psi_false_cases4 ht hs hv hd with g | pl | ⟨hζs, hζ0, p, hP, hall, hge, he⟩ | ⟨hζs, hf⟩
  · exact absurd g.to2 hg
  · exact absurd pl (h3 ζ κ γ rfl hXe)
  · have hsome : ∃ t, splitGtD p (info γ).sums = some t := by
      cases hsp : splitGtD p (info γ).sums with
      | none => exact (psi_none_false ht hζ0 hζs hP hge hsp).elim
      | some t => exact ⟨t, rfl⟩
    refine ⟨hζs, hζ0, p, hP, hall, hsome, ?_⟩
    rcases insMQ_cases3 (insQ_psi ht hXe hζ0 hall) (by simp only [Tm.size]; omega)
        (arg_tgt_lt ht.psi.piF) he hd hsome with g | f
    · exact absurd g hg
    · exact f
  · exact (famL5' ht hs hv hd hζs hf (fun g => hg g.to2)).elim

/-- 葉：`BigKeepRest21` で、`γ` が極限の場合はない -/
def BigKeepRest22 : Prop :=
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
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest19` で、同上 -/
def BigKeepKRest20 : Prop :=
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
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest21_of_22 (h : BigKeepRest22) : BigKeepRest21 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp9 h3 h7)

theorem bigKeepKRest19_of_20 (h : BigKeepKRest20) : BigKeepKRest19 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp9 h3 h7)

theorem ladderLB_of_leaves166 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest22) (hBK : BigKeepKRest20)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves165 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest21_of_22 hB) (bigKeepKRest19_of_20 hBK) hFM

end RTKA.Fund
