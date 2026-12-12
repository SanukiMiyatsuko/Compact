import Compact.FS.LadMahloFam

/-! 後者の引数の種の挿入が塞がる場合（`SuccDeadRest`）を狭める。

種の挿入に来る経路では Mahlo 添字 `mi π` は `π` 未満（`mi π = 1`、または後者で全ての加数が `π` 未満。
添字の生成が作れない場合は起きない）。`mi π ∈ C(Y, P)` なので崩壊の性質から `mi π < P`、よって
`P` を Mahlo 添字に持てない（`idxOK` が偽）。残るのは種の近似が作れない場合の族の閉包。 -/

namespace RTKA.Fund

open Tm W

theorem dropLast_append_of_getLast? {α} : ∀ {l : List α} {a : α}, l.getLast? = some a → l.dropLast ++ [a] = l
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; simp [h]
  | x :: y :: ys, a, h => by
    have h' : (y :: ys).getLast? = some a := by simpa [List.getLast?_cons_cons] using h
    have := dropLast_append_of_getLast? h'
    simp only [List.dropLast_cons_cons, List.cons_append, this]

theorem isPrincipal_of_tgt {π : Tm} (h : IsTgt π) : isPrincipal π = true := by
  rcases h with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨a, b, c, rfl, -⟩ <;> rfl

theorem ne_one_of_tgt {π : Tm} (h : IsTgt π) : π ≠ .one := by
  rcases h with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨a, b, c, rfl, -⟩ <;> intro e <;> cases e

/-- 後者で、最後以外の加数が全て `π` 未満なら `π` 未満 -/
theorem lt_of_splitPosD_none {π μ : Tm} (hπF : WNF π) (hπp : isPrincipal π = true) (hπ1 : π ≠ .one)
    (hμF : WNF μ) (hs : isSucc μ = true) (hsp : splitPosD π (info μ).sums.dropLast = none) : Lt μ π := by
  have hpS : summands (pred μ) = (summands μ).dropLast := by
    rw [summands_pred_sums hμF, List.map_dropLast, info_sums_fst]
  have hkey : ∀ u, u ∈ summands (pred μ) → Lt u π :=
    all_lt_of_head hπF (nfl_summands (wnf_pred hμF)) fun q tl e hle => by
      rw [summands_pred_sums hμF] at e
      cases hd : (info μ).sums.dropLast with
      | nil => rw [hd] at e; cases e
      | cons a l =>
        rw [hd] at e hsp
        simp only [List.map_cons, List.cons.injEq] at e
        have h0 := splitPosD_none_head hsp
        rw [e.1] at h0
        exact absurd (leB_iff.mpr (ne_gt_of_le hle)) (by rw [h0]; simp)
  refine lt_prin_of_summands hμF hπF hπp fun u hu => ?_
  have hl : (summands μ).getLast? = some .one := by
    have := hs
    unfold isSucc at this
    simpa using this
  have hsplit := dropLast_append_of_getLast? hl
  rw [← hsplit] at hu
  rcases List.mem_append.mp hu with h | h
  · exact hkey u (by rw [hpS]; exact h)
  · rw [List.mem_singleton.mp h]
    exact one_lt_of_prin hπF hπp hπ1

/-- 種の挿入の経路では `mi π < π` -/
theorem mi_lt_of_route {π X : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hro : SeedRoute π X) : Lt (mi π) π := by
  have C := mctx_succ ht hs hval
  have hπF := ht.psi.piF
  have hπp := isPrincipal_of_tgt ht.psi.tgt
  have hπ1 := ne_one_of_tgt ht.psi.tgt
  have hμF := C.hμF
  rcases hro with h1 | ⟨hμs, hn | ⟨pre, R, r, hsp, hm⟩⟩
  · rw [h1]
    exact one_lt_of_prin hπF hπp hπ1
  · exact lt_of_splitPosD_none hπF hπp hπ1 hμF hμs hn
  · by_cases h1 : mi π = .one
    · rw [h1]
      exact one_lt_of_prin hπF hπp hπ1
    exfalso
    have hy₁ : WNF (.Psi (pred (mi π)) π (pred X)) :=
      C.nfI (wnf_pred hμF) (pred_lt hμF hμs) h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
    obtain ⟨L, rest, hys, -, hle⟩ := splitPosD_spec hsp
    have hRm : R ∈ summands (mi π) := by
      rw [← info_sums_fst]
      have : (R, r) ∈ (info (mi π)).sums := by
        apply List.dropLast_subset
        rw [hys]
        exact List.mem_append_right _ List.mem_cons_self
      exact List.mem_map_of_mem this
    have hRF : WNF R := hμF.of_mem_subs (mem_subs_of_mem_summands hRm)
    have hlt : ltB (.Psi (pred (mi π)) π (pred X)) R = true :=
      ltB_iff.mpr (lt_of_lt_of_leY hy₁ hπF hRF (lt_psi_targetY hy₁) (le_of_ne_gtY hπF hRF (leB_iff.mp hle)))
    have hm' : mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = none := hm
    unfold mkApp at hm'
    simp [hlt, Gen.tgt?] at hm'

/-- `mi π < π` なら種 `Ψ^ξ_π(Y)` を Mahlo 添字に持てない -/
theorem idxOK_seed_false {π Y ξ : Tm} (hpF : WNF (.Psi ξ π Y)) (hμπ : Lt (mi π) π) :
    idxOK π (.Psi ξ π Y) = false := by
  have hπF := hpF.psi.piF
  have hYF := hpF.psi.aF
  have hPπ : Lt (.Psi ξ π Y) π := lt_psi_targetY hpF
  have hCπ : inC π Y (.Psi ξ π Y) = true :=
    inC_of_fr_lt hπF hπF hpF hYF hYF hpF.psi.Cpi (Or.inr hPπ) (Or.inl rfl) fun w hw => FWOrder.k2t hpF w hw
  have hmF : WNF (mi π) := WFY.WNF.mi hπF
  have hmC : inC (mi π) Y (.Psi ξ π Y) = true := by
    rcases hpF.psi.tgt with ⟨c, e, -⟩ | ⟨m, q, e⟩ | ⟨a, b, c, e, -⟩ <;> subst e
    · exact inC_one _ _
    · rw [inC_xi] at hCπ
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hCπ
      rcases hCπ with h | ⟨hq, -⟩
      · exact absurd h (not_lt_of_leY hpF hπF (Or.inr hPπ))
      · exact hq
    · rcases inC_psi_iff.mp hCπ with h | ⟨-, hζ, -, -⟩
      · exact absurd h (not_lt_of_leY hpF hπF (Or.inr hPπ))
      · exact hζ
  have hmP : Lt (mi π) (.Psi ξ π Y) := coll_psiY hpF _ hmF hmC hμπ
  unfold idxOK
  rw [mOfT_of_tgt hpF.psi.tgt]
  have : ltB (.Psi ξ π Y) (mi π) = false :=
    Bool.eq_false_iff.mpr fun h => Lt.irrefl _ (lt_transY hpF hmF hpF (ltB_iff.mp h) hmP)
  rw [this]
  rfl

/-- 塞がる挿入の残り：種の近似が作れず族の閉包になる場合 -/
def SuccDeadRest3 : Prop :=
  ∀ π X ξ (pre : List Tm) R r, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ → Lt (mi π) π →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = none →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi ξ π (pred X))) →
    SubLad (.Psi .zero π X) → ¬ ((∃ c, π = .Om c) ∨ ∃ m, π = .Xi m .one) → LadL (info (.Psi .zero π X)).seq

theorem succDeadRest_of (h : SuccDeadRest3) : SuccDeadRest := by
  intro π X ξ ht hs hval hξ hro hdr he hIH hc
  have C := mctx_succ ht hs hval
  have hμF := C.hμF
  have hμπ := mi_lt_of_route ht hs hval hro
  have hpF : WNF (.Psi ξ π (pred X)) := by
    rcases hξ with ⟨-, rfl⟩ | ⟨h1, hμs, rfl⟩
    · exact C.hw0
    · exact C.nfI (wnf_pred hμF) (pred_lt hμF hμs) h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
  have hI := idxOK_seed_false hpF hμπ
  obtain ⟨pre, R, r, hsp, hor⟩ := hdr
  rcases hor with hC | hm
  · rw [hI] at hC
    simp at hC
  · have e : deadSeqM π (info π).fam π (.Psi ξ π (pred X)) (pred X) (info (pred X)).sums =
        famSeq (info π).fam π (some (.Psi ξ π (pred X))) := by
      unfold deadSeqM
      rw [hI]
      rfl
    rw [e] at he
    exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc

theorem ladderLB_of_leaves66 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest3) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves65 hI hD hS hSA (succDeadRest_of hSD) hSI hFS hFL hFM

end RTKA.Fund
