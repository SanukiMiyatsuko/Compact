import Compact.FS.LadKeepFr43

/-! 目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）の前線の最大 `p` を種とする挿入で、`γ` の加数がすべて `p` 以下なら矛盾：
目標の Mahlo 添字 `m(κ)` は `p` と `γ` の間にあるので `p` を加数に持ち、素の近似の最初の項の `C` に入る。 -/

namespace RTKA.Fund

open Tm W

theorem split_none_le {γ p : Tm} (hγF : WNF γ) (hpF : WNF p) (hsp : splitGtD p (info γ).sums = none) :
    ∀ s, s ∈ summands γ → Le s p := by
  intro s hs
  have hN := nfl_summands hγF
  have hmap := info_sums_fst γ
  cases e : summands γ with
  | nil => rw [e] at hs; cases hs
  | cons h r =>
    have hhm : h ∈ summands γ := by rw [e]; simp
    have hhF := (summands_WNF _ hγF _ hhm).1
    have hsF := (summands_WNF _ hγF _ hs).1
    have hhp : Le h p := by
      apply le_of_not_ltY hpF hhF
      intro hlt
      rw [e] at hmap
      cases hys : (info γ).sums with
      | nil => rw [hys] at hmap; cases hmap
      | cons q tl =>
        rw [hys] at hmap
        simp only [List.map_cons, List.cons.injEq] at hmap
        unfold splitGtD at hsp
        rw [hys] at hsp
        simp only [List.takeWhile, hmap.1, ltB_iff.mpr hlt] at hsp
        generalize hg : (q :: List.takeWhile (fun s => ltB p s.fst) tl).getLast? = g at hsp
        cases g with
        | none => simp at hg
        | some v => obtain ⟨R, r⟩ := v; simp at hsp
    rw [e] at hs hN
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hhp
    · exact le_transY hsF hhF hpF (le_of_ne_gtY hsF hhF (le_head_of_nfl hN s hs')) hhp

/-- `p < x < γ`、`γ` の加数がすべて `p` 以下なら、`p` は `x` の加数 -/
theorem mem_summands_between {x p γ : Tm} (hxF : WNF x) (hpF : WNF p) (hpp : isPrincipal p = true)
    (hγF : WNF γ) (hpx : Lt p x) (hxγ : Lt x γ) (hγ : ∀ s, s ∈ summands γ → Le s p) : p ∈ summands x := by
  cases e : summands x with
  | nil =>
    rw [eq_zero_of_summands_nil e] at hpx; exact absurd hpx (not_lt_zero _)
  | cons h r =>
    have hhm : h ∈ summands x := by rw [e]; simp
    obtain ⟨hhF, hhp⟩ := summands_WNF _ hxF _ hhm
    by_cases h1 : Lt p h
    · exfalso
      have hγh : Lt γ h := lt_prin_of_summands_le hγF hpF hpp hhF hhp h1 hγ
      have hhx : Le h x := summand_le hxF hhm
      exact Lt.asymmY hxF hγF hxγ (lt_of_lt_of_leY hγF hhF hxF hγh hhx)
    · rcases le_of_not_ltY hpF hhF h1 with e' | h2
      · rw [e']; exact List.mem_cons_self
      · exfalso
        exact Lt.asymmY hpF hxF hpx (lt_prin_of_head e hpp hhp h2)

theorem psi_key {ζ κ γ X p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hζ0 : ζ ≠ .zero)
    (hs : ¬ isSucc ζ = true)
    (hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true) :
    ∃ A, (s0Of (.Psi ζ κ γ) κ γ ζ).first = .Psi A κ γ ∧ WNF (.Psi A κ γ) ∧
      ∀ x, WNF x → inC x γ (.Psi A κ γ) = true → p ∈ fr (.Psi ζ κ γ) x → False := by
  have hρ := ht.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hγF := hPρ.aF
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) X) → u ≠ .Psi .zero (.Psi ζ κ γ) X → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hc : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain ht hc
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, hsum, -, -, hR, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, -, -, -, -, -⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by rcases hP₀ with h | h <;> exact h
  subst e0
  have hz₀' := hz₀
  rw [hz₀] at hfF hge
  have hltπ : Lt (.Psi (approx pre .zero x₀) κ γ) (.Psi ζ κ γ) := by rw [← hz₀]; exact o0.ltπ
  have hfP := hfF.psi
  have hfκ : Lt (.Psi (approx pre .zero x₀) κ γ) κ := lt_psi_targetY hfF
  have hρκ : Lt (.Psi ζ κ γ) κ := lt_psi_targetY hρ
  -- `x ∈ C(γ, first)` なら `x` の前線（`π` について）の元は `first` 未満
  have key : ∀ x, WNF x → inC x γ (.Psi (approx pre .zero x₀) κ γ) = true → p ∈ fr (.Psi ζ κ γ) x → False := by
    intro x hx hC hpx
    have h0 := inC_mono_d hfF hρ (Or.inr hltπ) hx hC
    have hpC := (inC_frY hx hρ hfF hγF hγF h0 (Or.inr hltπ) (Or.inl rfl)).mp hC p hpx
    obtain ⟨hpsub, hpπ⟩ := fr_spec hpx
    have hpF := hx.of_mem_subs hpsub
    exact hge (ltB_iff.mpr (coll_psiY hfF p hpF hpC (lt_transY hpF hρ hκF hpπ hρκ)))
  exact ⟨_, hz₀', hfF, key⟩

/-- `γ` の加数がすべて種 `p` 以下にはならない -/
theorem psi_none_false {ζ κ γ X p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hζ0 : ζ ≠ .zero)
    (hs : ¬ isSucc ζ = true) (hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p)
    (hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true)
    (hsp : splitGtD p (info γ).sums = none) : False := by
  have hρ := ht.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hγF := hPρ.aF
  obtain ⟨A, -, hfF, key⟩ := psi_key ht hζ0 hs hge
  have hpL := psi_seed_from_last ht hζ0 hs hP hge
  have hsum := summands_pre_last hζ0
  have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [hsum]; simp
  have hLF := (summands_WNF _ hζF _ hLm).1
  have hpF := hLF.of_mem_subs (fr_spec hpL).1
  have hpπ := (fr_spec hpL).2
  have hshape := fr_shape hpL
  have hpp : isPrincipal p = true := by
    rcases hshape with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
  have hself : p ∈ fr (.Psi ζ κ γ) p := mem_fr_self hshape hpπ
  have hpζ : Le p ζ := le_transY hpF hLF hζF (le_last_of_fr hρ hLF hpF hpL) (summand_le hζF hLm)
  have hγle := split_none_le hγF hpF hsp
  have hfκ : Lt (.Psi A κ γ) κ := lt_psi_targetY hfF
  have hCpi := hPρ.Cpi
  -- `x ∈ C(γ, first)`、`p < x < γ` なら矛盾
  have fin : ∀ x, WNF x → inC x γ (.Psi A κ γ) = true → Lt p x → Lt x γ → False := by
    intro x hxF hxC hpx hxγ
    have hpm := mem_summands_between hxF hpF hpp hγF hpx hxγ hγle
    exact key x hxF hxC ((mem_fr_iff hxF).mpr ⟨p, hpm, hself⟩)
  have hmlt := hPρ.mlt
  have htg := hPρ.tgt
  have toF : ∀ x, WNF x → mi κ = x → inC x γ κ = true → inC x γ (.Psi A κ γ) = true := by
    intro x hxF hmx hxC
    exact inC_of_fr_lt hxF hκF hfF hγF hγF hxC (Or.inr hfκ) (Or.inl rfl)
      (fun w hw => FWOrder.k2t hfF w (fr_mi_sub htg (by rw [hmx]; exact hw)))
  rcases hPρ.tgt with ⟨c, rfl, -⟩ | ⟨n, b, rfl⟩ | ⟨ξ', κ', γ', rfl, -⟩
  · exact hζ0 (lt_oneY hζF hmlt)
  · rcases inC_xi_iff.mp hCpi with h | ⟨hbC, hbγ⟩
    · exact Lt.irrefl _ h
    have hbF : WNF b := hκF.xi.2.1
    exact fin b hbF (toF b hbF rfl hbC) (lt_of_le_of_ltY hpF hζF hbF hpζ hmlt) hbγ
  · rcases inC_psi_iff.mp hCpi with h | ⟨-, hξC, -, hγ'γ⟩
    · exact Lt.irrefl _ h
    have hκP := hκF.psi
    have hξF := hκP.xiF
    have hξγ : Le ξ' γ' := le_of_ne_gtY hξF hκP.aF hκP.le
    exact fin ξ' hξF (toF ξ' hξF rfl hξC) (lt_of_le_of_ltY hpF hζF hξF hpζ hmlt)
      (lt_of_le_of_ltY hξF hκP.aF hγF hξγ hγ'γ)

theorem psi_hyp7 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧
          ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∨
            ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ (pred γ)) pre R r p .zero) := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  subst e
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  rcases psi_false_cases4 ht hs hv hd with g | pl | ⟨hζs, hζ0, p, hP, hall, hge, he⟩ | ⟨hζs, hf⟩
  · exact absurd g hg
  · exact absurd pl (h3 ζ κ γ rfl hXe)
  · refine ⟨hζs, hζ0, p, hP, hall, ?_, ?_⟩
    · cases hsp : splitGtD p (info γ).sums with
      | none => exact (psi_none_false ht hζ0 hζs hP hge hsp).elim
      | some t => exact ⟨t, rfl⟩
    rcases insMQ_cases (insQ_psi ht hXe hζ0 hall) he hd with g | f | i
    · exact absurd g hg
    · exact Or.inl f
    · exact Or.inr i
  · exact (famL5' ht hs hv hd hζs hf hg).elim

/-- 葉：`BigKeepRest19` で、`γ` の加数がすべて種以下の場合はない -/
def BigKeepRest20 : Prop :=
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
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧
          ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∨
            ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ (pred γ)) pre R r p .zero)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest17` で、同上 -/
def BigKeepKRest18 : Prop :=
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
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧
          ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∨
            ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ (pred γ)) pre R r p .zero)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest19_of_20 (h : BigKeepRest20) : BigKeepRest19 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp7 h3 h7)

theorem bigKeepKRest17_of_18 (h : BigKeepKRest18) : BigKeepKRest17 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp7 h3 h7)

theorem ladderLB_of_leaves164 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest20) (hBK : BigKeepKRest18)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves163 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest19_of_20 hB) (bigKeepKRest17_of_18 hBK) hFM

end RTKA.Fund
