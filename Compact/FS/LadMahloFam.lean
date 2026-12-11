import Compact.FS.LadIdxOmL

/-! 後者の引数で、種 `P = Ψ^ξ_π(Y)` の挿入が加数で塞がらず目標 `π = Ψ^ζ_κ(γ)` の族の閉包に落ちる場合
（`SuccMahloFamCase`）。

族をたどる各段の目標 `τ` は `C(Y, P)` に入り `P` より大きいので、その Mahlo 添字・引数・`Ξ` の引数は
全て `Y` 未満で、崩壊の性質から `P` 未満。よって段ごとの分割（`splitPosD`・`splitGtD`）は全て空で、
列は最後に `Ω` の塔（`tower`）か倍数（`mul`）になる。極限の添字の段では、素の近似の 0 番目は `π` 未満で
`C(Y, P)` に入る（`s0_out`・`s0x_out`）ので、崩壊の性質から `P` 未満。 -/

namespace RTKA.Fund

open Tm W

/-- 添字が極限の段の、添字の生成の素の近似の 0 番目 -/
def idxFirst (π κ γ ζ : Tm) : Tm :=
  ((mkApp π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).getD
    .none).first

/-- 引数が極限の `Ξ` の段の、Ξ の生成の素の近似の 0 番目 -/
def xiFirst (π : Tm) (m : Nat) (q : Tm) : Tm :=
  (SeqD.app π (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first

/-- 先頭が閾値を越えなければ `splitGtD` は空 -/
theorem splitGtD_none_of_head {th : Tm} {ys : DL} (h : ∀ q tl, ys = q :: tl → ltB th q.1 = false) :
    splitGtD th ys = none := by
  cases ys with
  | nil => rfl
  | cons q tl =>
    unfold splitGtD
    rw [List.takeWhile_cons, h q tl rfl]
    rfl

/-- 先頭が閾値未満なら `splitPosD` は空 -/
theorem splitPosD_none_of_head {th : Tm} {ys : DL} (h : ∀ q tl, ys = q :: tl → leB th q.1 = false) :
    splitPosD th ys = none := by
  cases ys with
  | nil => rfl
  | cons q tl =>
    unfold splitPosD
    rw [List.takeWhile_cons, h q tl rfl]
    rfl

theorem le_maxO_some {p x : Tm} : Le p (maxO (some p) x) := by
  show Le p (if ltB p x = true then x else p)
  by_cases h : ltB p x = true
  · rw [ite_eq_left h]
    exact Or.inr (ltB_iff.mp h)
  · rw [ite_eq_right h]
    exact Or.inl rfl

/-- 加数の並びの先頭は項以下 -/
theorem head_sums_le {x : Tm} (hx : WNF x) {q : Tm × SeqD} {tl : DL} (e : (info x).sums = q :: tl) :
    Le q.1 x := by
  have hm : q.1 ∈ summands x := by
    rw [← info_sums_fst, e]
    exact List.mem_cons_self
  exact summand_le hx hm

theorem head_sums_dropLast_le {x : Tm} (hx : WNF x) {q : Tm × SeqD} {tl : DL}
    (e : (info x).sums.dropLast = q :: tl) : Le q.1 x := by
  have hm : q ∈ (info x).sums := by
    apply List.dropLast_subset
    rw [e]
    exact List.mem_cons_self
  have hm' : q.1 ∈ summands x := by
    rw [← info_sums_fst]
    exact List.mem_map_of_mem hm
  exact summand_le hx hm'

/-- `x < th` の項の加数の並び（`dropLast` も）での分割は空 -/
theorem ltB_false_of_le_lt {th u x : Tm} (hthF : WNF th) (huF : WNF u) (hxF : WNF x) (hux : Le u x)
    (hxt : Lt x th) : ltB th u = false := by
  cases e : ltB th u with
  | false => rfl
  | true =>
    exfalso
    exact not_lt_of_leY huF hthF (Or.inr (lt_of_le_of_ltY huF hxF hthF hux hxt)) (ltB_iff.mp e)

theorem leB_false_of_le_lt {th u x : Tm} (hthF : WNF th) (huF : WNF u) (hxF : WNF x) (hux : Le u x)
    (hxt : Lt x th) : leB th u = false := by
  cases e : leB th u with
  | false => rfl
  | true =>
    exfalso
    have h1 : Le th u := le_of_ne_gtY hthF huF (leB_iff.mp e)
    exact not_lt_of_leY hthF huF h1 (lt_of_le_of_ltY huF hxF hthF hux hxt)

/-- Mahlo 添字を 0 にした崩壊も標準形 -/
theorem wnf_psi_zero_of {s k a : Tm} (h : WNF (.Psi s k a)) : WNF (.Psi .zero k a) := by
  have H := h.psi
  have hsm : Lt s (mi k) := H.mlt
  have hmF : WNF (mi k) := WFY.WNF.mi H.piF
  exact WNF.mk_psi {
    tgt := H.tgt
    xiF := WNF.zero
    piF := H.piF
    aF := H.aF
    le := by
      by_cases ha : a = .zero
      · subst ha; simp [cmp_self]
      · exact ne_gt_of_le (Or.inr (zero_lt ha))
    Ca := H.Ca
    Cxi := inC_zero _ _
    Cpi := H.Cpi
    mlt := by
      by_cases hs : s = .zero
      · subst hs; exact hsm
      · exact lt_transY WNF.zero H.xiF hmF (zero_lt hs) hsm
    mC := inC_zero _ _ }

/-- 後者の Mahlo 添字を一つ下げた崩壊も標準形 -/
theorem wnf_psi_pred_of {s k a : Tm} (h : WNF (.Psi s k a)) (hs : isSucc s = true) :
    WNF (.Psi (pred s) k a) := by
  have H := h.psi
  have hpF := wnf_pred H.xiF
  have hps : Lt (pred s) s := pred_lt H.xiF hs
  exact WNF.mk_psi {
    tgt := H.tgt
    xiF := hpF
    piF := H.piF
    aF := H.aF
    le := ne_gt_of_le (Or.inr (lt_of_lt_of_leY hpF H.xiF H.aF hps (le_of_ne_gtY H.xiF H.aF H.le)))
    Ca := H.Ca
    Cxi := inC_pred_of H.xiF H.Cxi
    Cpi := H.Cpi
    mlt := lt_transY hpF H.xiF (WFY.WNF.mi H.piF) hps H.mlt
    mC := inC_pred_of H.xiF H.mC }


/-- `x < th` の項の加数の並びは `th` で分割されない -/
theorem splitGtD_sums_none {th x : Tm} (hthF : WNF th) (hxF : WNF x) (hxt : Lt x th) :
    splitGtD th (info x).sums = none :=
  splitGtD_none_of_head fun q tl e => by
    have hm : q.1 ∈ summands x := by
      rw [← info_sums_fst, e]
      exact List.mem_cons_self
    exact ltB_false_of_le_lt hthF (hxF.of_mem_subs (mem_subs_of_mem_summands hm)) hxF (summand_le hxF hm) hxt

theorem splitPosD_sums_dropLast_none {th x : Tm} (hthF : WNF th) (hxF : WNF x) (hxt : Lt x th) :
    splitPosD th (info x).sums.dropLast = none :=
  splitPosD_none_of_head fun q tl e => by
    have hm : q ∈ (info x).sums := by
      apply List.dropLast_subset
      rw [e]
      exact List.mem_cons_self
    have hm' : q.1 ∈ summands x := by
      rw [← info_sums_fst]
      exact List.mem_map_of_mem hm
    exact leB_false_of_le_lt hthF (hxF.of_mem_subs (mem_subs_of_mem_summands hm')) hxF (summand_le hxF hm') hxt

/-- 0 は `γ < Y` の `Y` 未満 -/
theorem zero_lt_of_lt {γ Y : Tm} (hγF : WNF γ) (hYF : WNF Y) (h : Lt γ Y) : Lt .zero Y := by
  by_cases h0 : γ = .zero
  · subst h0
    exact h
  · exact lt_transY WNF.zero hγF hYF (zero_lt h0) h

/-- 鎖の上の極限の Mahlo 添字の段：素の近似の 0 番目は種未満 -/
theorem idxFirst_lt {ξ π Y ζ κ γ : Tm} (hP : WNF (.Psi ξ π Y)) (hc : Chain π (.Psi ζ κ γ))
    (hκC : inC κ Y (.Psi ξ π Y) = true) (hγC : inC γ Y (.Psi ξ π Y) = true) (hγY : Lt γ Y)
    (hζC : inC ζ Y (.Psi ξ π Y) = true) (hζ0 : ζ ≠ .zero) (hs : ¬ isSucc ζ = true) :
    WNF (idxFirst π κ γ ζ) ∧ Lt (idxFirst π κ γ ζ) (.Psi ξ π Y) := by
  have ht : WNF (.Psi .zero π Y) := wnf_psi_zero_of hP
  have hIH : ∀ u, u ∈ subs (.Psi .zero π Y) → u ≠ .Psi .zero π Y → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have C := mctx_chain ht hc
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH hc
  obtain ⟨pre, R, -, -, -, -, -, o⟩ := s0_out C hSμ hμs hζ0 hs
  have e : idxFirst π κ γ ζ = (s0Of π κ γ ζ).first := rfl
  rw [e]
  obtain ⟨P', x, -, hy, hyF, -⟩ := o.form _ o.mem
  have hYF : WNF Y := hP.psi.aF
  have hγF : WNF γ := C.hYF
  have hζF : WNF ζ := C.hμF
  have hfC := o.ubF Y (.Psi ξ π Y) hYF hP (zero_lt_of_lt hγF hYF hγY)
    (fun v hv hvπ hvC => coll_psiY hP v (hζF.of_mem_subs hv) hvC hvπ) hκC hγC hγY hζC (inC_zero _ _)
  exact ⟨hyF, coll_psiY hP _ hyF hfC o.ltπ⟩

/-- 鎖の上の極限の引数の `Ξ` の段：素の近似の 0 番目は種未満 -/
theorem xiFirst_lt {ξ π Y q : Tm} {m : Nat} (hP : WNF (.Psi ξ π Y)) (hc : Chain π (.Xi m q))
    (hqC : inC q Y (.Psi ξ π Y) = true) (hqY : Lt q Y) (hs : ¬ isSucc q = true) :
    WNF (xiFirst π m q) ∧ Lt (xiFirst π m q) (.Psi ξ π Y) := by
  have ht : WNF (.Psi .zero π Y) := wnf_psi_zero_of hP
  have hIH : ∀ u, u ∈ subs (.Psi .zero π Y) → u ≠ .Psi .zero π Y → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hρ : WNF (.Xi m q) := hc.wnf hP.psi.piF
  have hqF := hρ.xi.2.1
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
  obtain ⟨pre, R, -, -, -, -, -, o⟩ := s0x_out ht hc hS hqs hqσ hρ.xi.2.2.1 hs
  have e : xiFirst π m q = (s0X π m q).first := rfl
  rw [e]
  obtain ⟨P', x, -, hy, hyF, -⟩ := o.form _ o.mem
  have hYF : WNF Y := hP.psi.aF
  have hfC := o.ubF Y (.Psi ξ π Y) hYF hP (zero_lt_of_lt hqF hYF hqY)
    (fun v hv hvπ hvC => coll_psiY hP v (hqF.of_mem_subs hv) hvC hvπ) hqC hqY (inC_zero _ _)
  exact ⟨hyF, coll_psiY hP _ hyF hfC o.ltπ⟩

/-- 族の閉包は、各段の目標が `C(Y, P)` に入り `P` より大きければ、`Ω` の塔か倍数になる -/
theorem ladL_famLow {ξ π Y : Tm} (hP : WNF (.Psi ξ π Y)) (hYπ : Lt Y π) :
    ∀ τ : Tm, WNF τ → IsTgt τ → Chain π τ → inC τ Y (.Psi ξ π Y) = true → Lt (.Psi ξ π Y) τ →
    ∀ p, WNF p → FixZ p → Le (.Psi ξ π Y) p → LadL (famSeq (info τ).fam π (some p)) := by
  have hπF : WNF π := hP.psi.piF
  have hYF : WNF Y := hP.psi.aF
  have hcoll : ∀ x, WNF x → inC x Y (.Psi ξ π Y) = true → Lt x Y → Lt x (.Psi ξ π Y) :=
    fun x hx hC hxY => coll_psiY hP x hx hC (lt_transY hx hYF hπF hxY hYπ)
  intro τ
  induction τ with
  | zero | one | K _ | plus _ _ _ _ =>
    intro _ hT _
    rcases hT with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, -⟩ <;> cases e
  | Om c _ =>
    intro _ _ _ _ _ p hp hfp hPp
    show LadL (famSeq .om π (some p))
    rw [famSeq]
    refine ladL_mul hp ?_ 2
    rcases hfp with rfl | ⟨m, rfl⟩ | h
    · exfalso
      rcases hPp with e | h
      · cases e
      · exact not_lt_of_leY WNF.zero hP (Or.inr (zero_lt (by intro e; cases e))) (by simpa using h) |>.elim
    · rfl
    · exact h.principal
  | Xi m q _ =>
    intro hτ _ hch hC hPτ p hp hfp hPp
    have hqF : WNF q := hτ.xi.2.1
    rw [inC_xi] at hC
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hC
    rcases hC with h | ⟨hqC, hqY⟩
    · exact absurd h (not_lt_of_leY hP hτ (Or.inr hPτ))
    have hqY' : Lt q Y := hqY
    have hqπ : Lt q π := lt_transY hqF hYF hπF hqY' hYπ
    show LadL (famSeq (.xi m q (info q).sums) π (some p))
    have e1 : famSeq (.xi m q (info q).sums) π (some p) = mahloVK m q (info q).sums π (some p) := by
      unfold famSeq
      rfl
    rw [e1]
    unfold mahloVK
    by_cases hq1 : q = .one
    · rw [ite_eq_left hq1]
      exact ladL_tower (wnf_maxO hp (wnf_floorLev m)) (fixZ_maxO hfp (fixZ_floorLev m))
    rw [ite_eq_right hq1]
    by_cases hqs : isSucc q = true
    · rw [ite_eq_left hqs, splitPosD_sums_dropLast_none hπF hqF hqπ]
      dsimp only
      exact ladL_tower (wnf_maxO hp (wnf_xi_pred_of hτ hqs hq1))
        (fixZ_maxO hfp (Or.inr (Or.inr (Or.inl ⟨m, pred q, rfl⟩))))
    · rw [ite_eq_right hqs]
      obtain ⟨hfF, hfP⟩ := xiFirst_lt hP hch hqC hqY' hqs
      have hfp' : Lt (xiFirst π m q) p := lt_of_lt_of_leY hfF hP hp hfP hPp
      have n1 : ¬ ltB p (SeqD.app π (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
          .zero .one).first = true := fun e => not_lt_of_leY hfF hp (Or.inr hfp') (ltB_iff.mp e)
      have n2 : ¬ (SeqD.app π (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
          .zero .one).first = p := fun e => not_lt_of_leY hp hp (Or.inl rfl) (by
            have h' : Lt (xiFirst π m q) p := hfp'
            unfold xiFirst at h'
            rwa [e] at h')
      dsimp only
      rw [if_neg n1, if_neg n2,
        splitGtD_sums_none hp hqF (lt_of_lt_of_leY hqF hP hp (hcoll q hqF hqC hqY') hPp)]
      exact ladL_tower hp hfp
  | Psi ζ κ γ _ ihκ _ =>
    intro hτ hT hch hC hPτ p hp hfp hPp
    have H := hτ.psi
    have hζ0 : ζ ≠ .zero := by
      rcases hT with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h⟩
      · cases e
      · cases e
      · cases e
        exact h
    rw [inC_psi_iff] at hC
    rcases hC with h | ⟨hκC, hζC, hγC, hγY⟩
    · exact absurd h (not_lt_of_leY hP hτ (Or.inr hPτ))
    have hγP := hcoll γ H.aF hγC hγY
    have hζγ : Le ζ γ := le_of_ne_gtY H.xiF H.aF H.le
    have hζY : Lt ζ Y := lt_of_le_of_ltY H.xiF H.aF hYF hζγ hγY
    have hζP := hcoll ζ H.xiF hζC hζY
    have hζπ : Lt ζ π := lt_transY H.xiF hYF hπF hζY hYπ
    have hPκ : Lt (.Psi ξ π Y) κ := lt_transY hP hτ H.piF hPτ (lt_psi_targetY hτ)
    have hκOm : ∀ c, κ ≠ .Om c := fun c e => by
      subst e
      exact hζ0 (lt_oneY H.xiF H.mlt)
    have hrec : ∀ p', WNF p' → FixZ p' → Le (.Psi ξ π Y) p' →
        LadL (insertAtM κ (info κ).fam π p' γ (info γ).sums) := fun p' hp' hfp' hPp' => by
      unfold insertAtM
      rw [splitGtD_sums_none hp' H.aF (lt_of_lt_of_leY H.aF hP hp' hγP hPp')]
      exact ihκ H.piF H.tgt (hch.snoc rfl) hκC hPκ p' hp' hfp' hPp'
    show LadL (famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) π (some p))
    have e1 : famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) π (some p) =
        mahloSeq κ (info κ).fam π γ (info γ).sums ζ (info ζ).sums (some p) := by
      unfold famSeq
      rfl
    rw [e1]
    unfold mahloSeq
    by_cases h1 : ζ = .one
    · rw [ite_eq_left h1]
      have hxF := wnf_psi_zero_of hτ
      exact hrec _ (wnf_maxO hp hxF) (fixZ_maxO hfp (Or.inr (Or.inr (Or.inr ⟨.zero, κ, γ, rfl, hxF, hκOm⟩))))
        (le_transY hP hp (wnf_maxO hp hxF) hPp le_maxO_some)
    rw [ite_eq_right h1]
    by_cases hs : isSucc ζ = true
    · rw [ite_eq_left hs, splitPosD_sums_dropLast_none hπF H.xiF hζπ]
      dsimp only
      have hxF := wnf_psi_pred_of hτ hs
      exact hrec _ (wnf_maxO hp hxF)
        (fixZ_maxO hfp (Or.inr (Or.inr (Or.inr ⟨pred ζ, κ, γ, rfl, hxF, hκOm⟩))))
        (le_transY hP hp (wnf_maxO hp hxF) hPp le_maxO_some)
    · rw [ite_eq_right hs]
      obtain ⟨hfF, hfP⟩ := idxFirst_lt hP hch hκC hγC hγY hζC hζ0 hs
      have hfp' : Lt (idxFirst π κ γ ζ) p := lt_of_lt_of_leY hfF hP hp hfP hPp
      have n1 : ¬ ltB p ((mkApp π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
          .zero .zero).getD .none).first = true := fun e => not_lt_of_leY hfF hp (Or.inr hfp') (ltB_iff.mp e)
      have n2 : ¬ ((mkApp π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums)
          .zero .zero).getD .none).first = p := fun e => not_lt_of_leY hp hp (Or.inl rfl) (by
            have h' : Lt (idxFirst π κ γ ζ) p := hfp'
            unfold idxFirst at h'
            rwa [e] at h')
      dsimp only
      rw [if_neg n1, if_neg n2,
        splitGtD_sums_none hp H.xiF (lt_of_lt_of_leY H.xiF hP hp hζP hPp)]
      exact hrec p hp hfp hPp

/-- `SuccMahloFamCase` の証明 -/
theorem succMahloFamCase : SuccMahloFamCase := by
  intro ζ κ γ X ξ ht hs hval hξ hpF hsp he hIH
  rw [he]
  have hπF : WNF (.Psi ζ κ γ) := hpF.psi.piF
  have hYF : WNF (pred X) := hpF.psi.aF
  have hPπ : Lt (.Psi ξ (.Psi ζ κ γ) (pred X)) (.Psi ζ κ γ) := lt_psi_targetY hpF
  have hYπ : Lt (pred X) (.Psi ζ κ γ) := by
    refine lt_prin_of_summands hYF hπF rfl (all_lt_of_head hπF (nfl_summands hYF) fun q tl e h' => ?_)
    have hqF : WNF q := hYF.of_mem_subs (mem_subs_of_mem_summands (by rw [e]; exact List.mem_cons_self))
    have e2 : ((info (pred X)).sums.map Prod.fst) = q :: tl := by rw [info_sums_fst, e]
    cases hsm : (info (pred X)).sums with
    | nil => rw [hsm] at e2; cases e2
    | cons a l =>
      rw [hsm] at e2 hsp
      simp only [List.map_cons, List.cons.injEq] at e2
      have h0 := splitGtD_none_head hsp
      rw [e2.1] at h0
      have : ltB (.Psi ξ (.Psi ζ κ γ) (pred X)) q = true :=
        ltB_iff.mpr (lt_of_lt_of_leY hpF hπF hqF hPπ h')
      rw [this] at h0
      cases h0
  have hCπ : inC (.Psi ζ κ γ) (pred X) (.Psi ξ (.Psi ζ κ γ) (pred X)) = true :=
    inC_of_fr_lt hπF hπF hpF hYF hYF hpF.psi.Cpi (Or.inr hPπ) (Or.inl rfl) fun w hw => FWOrder.k2t hpF w hw
  have e1 : famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some (.Psi ξ (.Psi ζ κ γ) (pred X))) =
      mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums
        (some (.Psi ξ (.Psi ζ κ γ) (pred X))) := by
    show famSeq (.psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums) _ _ = _
    unfold famSeq
    rfl
  rw [← e1]
  exact ladL_famLow hpF hYπ _ hπF ht.psi.tgt (.refl _) hCπ hPπ _ hpF
    (Or.inr (Or.inr (Or.inr ⟨ξ, _, _, rfl, hpF, fun c e => by cases e⟩))) (Or.inl rfl)

theorem ladderLB_of_leaves65 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves64 hI hD hS hSA hSD hSI succMahloFamCase hFS hFL hFM

end RTKA.Fund
