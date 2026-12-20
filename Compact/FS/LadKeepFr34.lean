import Compact.FS.LadKeepFr33

/-! 共終数が正則項の崩壊の列の形（後者の引数で `X - 1` が有効）：種 `Ψ^z_π(X - 1)` の挿入と塞がりは一般形。
残りは族の閉包だけ（Mahlo 添字の閉包 `idx π (X - 1)` は既に除いてある）。 -/

namespace RTKA.Fund

open Tm W

/-- 種 `Ψ^z_π(Y)` の前線は、目標と引数の前線を含む -/
theorem fr_seedP {m : Nat} {π X z Y f : Tm} (ht : WNF (.Psi .zero π X)) (hpF : WNF (.Psi z π Y))
    (hm : 1 ≤ m) (hLK : ¬ Lt (.Psi .zero π X) (.K m)) :
    (f ∈ fr (.K m) π ∨ f ∈ fr (.K m) Y) → f ∈ fr (.K m) (.Psi z π Y) := by
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY ht hm).mpr (by omega))
  have hpK : ¬ Lt (.Psi z π Y) (.K m) := not_lt_K_of_lev hm hpF (by simpa [lev] using hlR)
  intro h
  rcases h with h | h
  · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inl h))
  · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inr h))

/-- 目標の Mahlo 添字の上限の加数：`Ξ_j(q)` なら `q`、`Ψ^ζ_κ(γ)` なら `ζ`、それ以外は `[(1, 1)]` -/
theorem mdl_cases {π : Tm} (hπF : WNF π) :
    (∃ T, (info π).fam.mdl = (info T).sums ∧ T.size < π.size ∧ WNF T ∧
      ∀ m f, ¬ Lt π (.K m) → f ∈ fr (.K m) T → f ∈ fr (.K m) π) ∨ (info π).fam.mdl = [(.one, .one)] := by
  cases π with
  | Xi j q =>
    left
    refine ⟨q, rfl, by simp only [Tm.size]; omega, hπF.xi.2.1, fun m f hK h => ?_⟩
    rw [fr, if_neg hK]; exact h
  | Psi ζ κ γ =>
    left
    refine ⟨ζ, rfl, by simp only [Tm.size]; omega, hπF.psi.xiF, fun m f hK h => ?_⟩
    exact (mem_fr_psi_K hK).mpr (Or.inl h)
  | _ => right; rfl

theorem fr_of_summand {m : Nat} {T s f : Tm} (hTF : WNF T) (hs : s ∈ summands T) (h : f ∈ fr (.K m) s) :
    f ∈ fr (.K m) T := (mem_fr_iff hTF).mpr ⟨s, hs, h⟩

/-- 種の挿入（後者）の分割の種つきの近似は一般形 -/
theorem seededM_genform {π X z σ R : Tm} {pre : List Tm} {r s : SeqD} (ht : WNF (.Psi .zero π X))
    (hs : isSucc X = true) (hpF : WNF (.Psi z π (pred X)))
    (hsp : splitGtD (.Psi z π (pred X)) (info (pred X)).sums = some (pre, R, r))
    (hm : mkApp π (.psi0 π) pre R r (.Psi z π (pred X)) .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have hYF := wnf_pred hXF
  obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hYF ⟨[], by simp⟩ hsp
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hRm : R ∈ summands (pred X) := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hYF _ hRm
  subst hr
  have hR1 : R ≠ .one := fun e => by
    have := one_lt_of_big hRF hrd; rw [e] at this; exact Lt.irrefl _ this
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hπF hRF hRp hR1 hrd hl hm
  have hXY : ∀ m f, f ∈ fr (.K m) X → f ∈ fr (.K m) (pred X) := fun m f h => by
    rw [← succT_pred hXF hs, fr_succT] at h; exact h
  refine ⟨pred X, pre, R, (info R).seq, rest, _, c, π, .psi0 π, ⟨rfl, fun _ => rfl⟩, hYF, ?_, hsum,
    ?_, hcF, hcL, hpF, hpR, fun _ => rfl, ?_, rfl⟩
  · have := size_le_of_mem_summands X R (mem_summands_of_pred hXF hRm); simp only [Tm.size]; omega
  · intro m hm1 hLK s hs' f hf
    exact fr_seedP ht hpF hm1 hLK (Or.inr (fr_of_summand hYF (by rw [hsum]; simp [hs']) hf))
  · intro m f _ hLK hf
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi0_K hZ).mpr (Or.inl h))
    · exact Or.inl (hXY m f h)

/-- 塞がった挿入（後者）の Mahlo 添字の閉包 `Ψ^{…}_π(X - 2)` は一般形 -/
theorem deadIdx_genform {π X z σ R : Tm} {pre : List Tm} {r : SeqD} (ht : WNF (.Psi .zero π X))
    (hs : isSucc X = true) (hpF : WNF (.Psi z π (pred X))) (hs2 : isSucc (pred X) = true)
    (hsp : splitGtD (.Psi z π (pred X)) (info π).fam.mdl = some (pre, R, r))
    (he : (info (.Psi .zero π X)).seq = .app π (.idx π (pred (pred X))) pre R r (.Psi z π (pred X)) .zero)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have hπF := ht.psi.piF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, -⟩ := app_big_dom' rfl hd'
  rcases mdl_cases hπF with ⟨T, hT, hTs, hTF, hTπ⟩ | hT
  · rw [hT] at hsp
    obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hTF ⟨[], by simp⟩ hsp
    subst hr
    have hRm : R ∈ summands T := by rw [hsum]; simp
    obtain ⟨hRF, hRp⟩ := summands_WNF _ hTF _ hRm
    have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
    have hYF := wnf_pred hXF
    refine ⟨T, pre, R, (info R).seq, rest, _, .zero, π, .idx π (pred (pred X)), ⟨rfl, fun _ => rfl⟩, hTF, ?_,
      hsum, ?_, WNF.zero, zero_lt hR0, hpF, hpR, fun _ => rfl, ?_, rfl⟩
    · have := size_le_of_mem_summands T R hRm; simp only [Tm.size]; omega
    · intro m hm1 hLK s hs' f hf
      have hπK : ¬ Lt π (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
      exact fr_seedP ht hpF hm1 hLK (Or.inl (hTπ m f hπK (fr_of_summand hTF (by rw [hsum]; simp [hs']) hf)))
    · intro m f _ hLK hf
      rcases (mem_fr_psi0_K hLK).mp hf with h | h
      · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
      · rw [← succT_pred hXF hs, fr_succT, ← succT_pred hYF hs2, fr_succT] at h
        exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))
  · rw [hT] at hsp
    exfalso
    have hm := mem_splitGtD hsp
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    cases hrd

/-- 塞がった挿入（後者）は一般形か族の閉包 -/
theorem deadM_cases {π X z σ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hpF : WNF (.Psi z π (pred X)))
    (he : (info (.Psi .zero π X)).seq =
      deadSeqM π (info π).fam π (.Psi z π (pred X)) (pred X) (info (pred X)).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))) := by
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  by_cases hi : idxOK π (.Psi z π (pred X)) = true
  · cases hdom : (lastS (info (pred X)).sums).dom with
    | one =>
      have hY0 : pred X ≠ .zero := by
        intro e; rw [e] at hdom; simp [info, lastS, SeqD.dom] at hdom
      have hs2 : isSucc (pred X) = true := by
        rw [lastS_dom hYF hY0] at hdom; exact (dom_eq_one_iff hYF).mp hdom
      by_cases hc : (leB π (mOfT π) && leB π (pred (pred X)) && validR π (pred (pred X))) = true
      · cases hsp : splitGtD (.Psi z π (pred X)) (info π).fam.mdl with
        | none => right; rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]
        | some t =>
          obtain ⟨pre, R, r⟩ := t
          left
          exact deadIdx_genform ht hs hpF hs2 hsp (by rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]) hd
      · right; rw [he]; unfold deadSeqM; simp [hi, hdom, hc]
    | zero | omega | big _ =>
      all_goals
      cases hm : mkApp π (.mahlo (.Psi z π (pred X)) π) (preT (info (pred X)).sums) (lastT (info (pred X)).sums)
          (lastS (info (pred X)).sums) .zero .zero with
      | none => right; rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
      | some s =>
        left
        have he' : (info (.Psi .zero π X)).seq = s := by rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
        have hY0 : pred X ≠ .zero := by
          intro e
          have hd' : (info (.Psi .zero π X)).seq.dom = _ := hd
          rw [he'] at hd'
          have := (mkApp_dom_big_lt hm hd').1
          rw [e] at this; simp [info, lastS, SeqD.dom] at this
        exact deadL_genform ht hYF hY0 (fun m f h => by rw [← succT_pred hXF hs, fr_succT] at h; exact h)
          (lastT_pred_size hXF) hm he' hd
  · right; rw [he]; unfold deadSeqM; simp [hi]

/-- 種 `Ψ^z_π(X - 1)` の挿入（後者）は一般形か族の閉包 -/
theorem insM_cases {π X z σ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hpF : WNF (.Psi z π (pred X)))
    (he : (info (.Psi .zero π X)).seq =
      insertAtM π (info π).fam π (.Psi z π (pred X)) (pred X) (info (pred X)).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))) := by
  cases hsp : splitGtD (.Psi z π (pred X)) (info (pred X)).sums with
  | none => right; rw [he]; unfold insertAtM; simp [hsp]
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    by_cases hc : (!ltB (.Psi z π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi z π (pred X))) = true
    · exact deadM_cases ht hs hpF (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_pos hc]) hd
    cases hm : mkApp π (.psi0 π) pre R r (.Psi z π (pred X)) .zero with
    | none => exact deadM_cases ht hs hpF (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd
    | some s =>
      left
      exact seededM_genform ht hs hpF hsp hm (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd

/-- 後者の引数で `X - 1` が有効なら、共終数が正則項の列は一般形か、Mahlo 添字の閉包か、族の閉包 -/
theorem succ_true_cases {π X σ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hv : validR π (pred X) = true) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
      ∃ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
  have he0 : (info (.Psi .zero π X)).seq = mahloSeq π (info π).fam π (pred X) (info (pred X)).sums (mi π)
      (info (mi π)).sums none := by rw [info_seq_psi0, cs_succ ht hs hv]
  have C := mctx_succ ht hs hv
  have hins : ∀ z, WNF (.Psi z π (pred X)) → (info (.Psi .zero π X)).seq =
      insertAtM π (info π).fam π (.Psi z π (pred X)) (pred X) (info (pred X)).sums →
      GenForm π X (info (.Psi .zero π X)).seq ∨
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
      ∃ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) := by
    intro z hzF hI
    rcases insM_cases ht hs hzF hI hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨_, h⟩)
  have hidx : ∀ pre R r P c s, mkApp π (.idx π (pred X)) pre R r P c = some s →
      (info (.Psi .zero π X)).seq = s →
      ∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c := by
    intro pre R r P c s hm he
    obtain ⟨c', e | ⟨e, n, -, hcK⟩⟩ := mkApp_form2 hm
    · exact ⟨_, _, _, _, _, _, he.trans e⟩
    · obtain ⟨τ, hτ⟩ := tgt_of_canonK hcK
      simp [Gen.tgt?] at hτ
  by_cases hμ1 : mi π = .one
  · have he : (info (.Psi .zero π X)).seq =
        insertAtM π (info π).fam π (.Psi .zero π (pred X)) (pred X) (info (pred X)).sums := by
      rw [he0]; unfold mahloSeq; simp [hμ1, maxO]
    exact hins _ (zside_succ_gen ht hs hv).1 he
  by_cases hμs : isSucc (mi π) = true
  · have hzF : WNF (.Psi (pred (mi π)) π (pred X)) :=
      C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hμs) hμ1 (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
    cases hsp : splitPosD π (info (mi π)).sums.dropLast with
    | none =>
      exact hins _ hzF (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hsp, maxO])
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      cases hm : mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero with
      | none => exact hins _ hzF (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hsp, hm, maxO])
      | some s =>
        exact Or.inr (Or.inl (hidx _ _ _ _ _ _ hm (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hsp, hm, maxO])))
  · cases hm : mkApp π (.idx π (pred X)) (preT (info (mi π)).sums) (lastT (info (mi π)).sums)
        (lastS (info (mi π)).sums) .zero .zero with
    | none =>
      exfalso
      have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
      rw [he0] at hd'; unfold mahloSeq at hd'; simp [hμ1, hμs, hm, SeqD.dom] at hd'
    | some s =>
      exact Or.inr (Or.inl (hidx _ _ _ _ _ _ hm (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hm])))

/-- 葉：`BigKeepRest9` で、後者の引数で `X - 1` が有効なら族の閉包だけ -/
def BigKeepRest10 : Prop :=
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
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      SeedRestBad π X (info (.Psi .zero π X)).seq ∨
        ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest7` で、後者の引数で `X - 1` が有効なら Mahlo 添字の閉包か族の閉包だけ -/
def BigKeepKRest8 : Prop :=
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
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      SeedRestBad π X (info (.Psi .zero π X)).seq ∨
        ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        ∃ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest9_of_10 (h : BigKeepRest10) : BigKeepRest9 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 fun hs hv ht ⟨σ, hd⟩ => ?_
  rcases succ_true_cases ht hs hv hd with g | ⟨ceil, pre, R, r, P, c, e⟩ | f
  · exact absurd g h7
  · exact absurd e (h6 hs ceil pre R r P c)
  · exact f

theorem bigKeepKRest7_of_8 (h : BigKeepKRest8) : BigKeepKRest7 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 fun hs hv ht ⟨σ, hd⟩ => ?_
  rcases succ_true_cases ht hs hv hd with g | i | f
  · exact absurd g h7
  · exact Or.inl i
  · exact Or.inr f

theorem ladderLB_of_leaves154 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest10) (hBK : BigKeepKRest8)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves153 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest9_of_10 hB) (bigKeepKRest7_of_8 hBK) hFM

end RTKA.Fund
