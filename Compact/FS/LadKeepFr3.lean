import Compact.FS.LadKeepFr2

/-! 後者の引数（`X - 1` が有効）で、列が目標の族の閉包（種 `Ψ^z_π(X - 1)`）のとき：
目標が `Ω_c`（倍数）と `Ξ_j(q)`（種が上限に負けない場合）を証明する。 -/

namespace RTKA.Fund

open Tm W

/-- `Ξ` の族の閉包で種が負ける・素の近似になる場合 -/
def XiStuck (j : Nat) (q : Tm) (qs : DL) (ceil p : Tm) : Prop :=
  (q = .one ∧ ltB p (floorLev j) = true) ∨
  (q ≠ .one ∧ isSucc q = true ∧ ltB p (.Xi j (pred q)) = true) ∨
  (q ≠ .one ∧ ¬ isSucc q = true ∧
    (ltB p (SeqD.app ceil (.xi j) (preT qs) (lastT qs) (lastS qs) .zero .one).first = true ∨
      (SeqD.app ceil (.xi j) (preT qs) (lastT qs) (lastS qs) .zero .one).first = p))

theorem maxO_some_of_not {p x : Tm} (h : ¬ ltB p x = true) : maxO (some p) x = p := by
  simp [maxO, h]

theorem mahloVK_seed_cases (m j : Nat) (q : Tm) (qs : DL) (ceil p : Tm) (hqs : DLok qs) (hql : DLlt ceil qs) :
    Carries m p (mahloVK j q qs ceil (some p)) ∨ DiagSeed ceil p (mahloVK j q qs ceil (some p)) ∨
      XiStuck j q qs ceil p := by
  unfold mahloVK
  by_cases h1 : q = .one
  · rw [if_pos h1]
    by_cases hl : ltB p (floorLev j) = true
    · exact Or.inr (Or.inr (Or.inl ⟨h1, hl⟩))
    · rw [maxO_some_of_not hl]; exact Or.inl carries_tower
  rw [if_neg h1]
  by_cases hs : isSucc q = true
  · rw [if_pos hs]
    by_cases hl : ltB p (.Xi j (pred q)) = true
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hs, hl⟩)))
    rw [maxO_some_of_not hl]
    split
    · rename_i pre R r eS
      split
      · rename_i s hm
        rcases mkApp_carries_or (m := m) hm (dlok_splitPosD (dlok_dropLast hqs) eS)
          (fun _ => hql _ (List.dropLast_subset _ (mem_splitPosD eS))) (fun τ h => by simp [Gen.tgt?] at h) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inl carries_tower
    · exact Or.inl carries_tower
  rw [if_neg hs]
  dsimp only
  by_cases hl : ltB p (SeqD.app ceil (.xi j) (preT qs) (lastT qs) (lastS qs) .zero .one).first = true
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hs, Or.inl hl⟩)))
  rw [if_neg hl]
  by_cases he : (SeqD.app ceil (.xi j) (preT qs) (lastT qs) (lastS qs) .zero .one).first = p
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hs, Or.inr he⟩)))
  rw [if_neg he]
  split
  · rename_i pre R r eS
    split
    · rename_i s hm
      rcases mkApp_carries_or (m := m) hm (dlok_splitGtD hqs eS) (fun _ => hql _ (mem_splitGtD eS)) (fun τ h => by simp [Gen.tgt?] at h) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inl carries_tower
  · exact Or.inl carries_tower

theorem keptFr_of_carries {m : Nat} {R q : Tm} (hd : dom R = .omega)
    (hR0 : ¬ Lt ((info R).seq.nat 0) (.K m)) (hc : Carries m q (info R).seq)
    (hsub : ∀ f, f ∈ fr (.K m) R → f ∈ fr (.K m) q) : KeptFr m R := by
  have hd' : (info R).seq.dom = .omega := hd
  have e0 := first_of_nat hd'
  intro f hf
  rw [← e0] at hR0 ⊢
  exact hc hR0 f (hsub f hf)

/-- 葉：`LostFrPsiRest10` で、族の閉包は目標が `Ψ` のものか、`Ξ` の種が負ける・素の近似の場合 -/
def LostFrPsiRest11 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      (DiagSeed π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq ∨
        (∃ ζ κ γ, π = .Psi ζ κ γ ∧
          (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X)))) ∨
        (∃ j q, π = .Xi j q ∧ XiStuck j q (info q).sums π (.Psi z π (pred X))))) →
    KeptOr m π X

theorem rest10_of_rest11 (h : LostFrPsiRest11) : LostFrPsiRest10 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4
  by_cases hB : isSucc X = true ∧ validR π (pred X) = true
  · obtain ⟨z, hzF, hc⟩ := h4 hB.1 hB.2
    have hsub := fr_sub_seed hm hRF hB.1 hRK hzF
    rcases hc with he | hD
    · -- 族の閉包
      have hT := hRF.psi.tgt
      rcases hT with ⟨c, rfl, -⟩ | ⟨j, q, rfl⟩ | ⟨ζ, κ, γ, rfl, -⟩
      · have e : famSeq (info (.Om c)).fam (.Om c) (some (.Psi z (.Om c) (pred X))) =
            .mul (.Psi z (.Om c) (pred X)) 2 := by
          rw [info_fam_om]; unfold famSeq; rfl
        rw [e] at he
        exact Or.inl <| keptFr_of_carries hd hR0 (by rw [he]; exact carries_mul) hsub
      · have e : famSeq (info (.Xi j q)).fam (.Xi j q) (some (.Psi z (.Xi j q) (pred X))) =
            mahloVK j q (info q).sums (.Xi j q) (some (.Psi z (.Xi j q) (pred X))) := by
          rw [info_fam_xi]; unfold famSeq; rfl
        rw [e] at he
        rcases mahloVK_seed_cases m j q (info q).sums (.Xi j q) (.Psi z (.Xi j q) (pred X))
          (dlok_info q hRF.psi.piF.xi.2.1) (dllt_sums (by simp only [Tm.size]; omega)) with hc | hc | hc
        · exact Or.inl <| keptFr_of_carries hd hR0 (by rw [he]; exact hc) hsub
        · exact h m _ X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, Or.inl (by rw [he]; exact hc)⟩
        · exact h m _ X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, Or.inr (Or.inr ⟨j, q, rfl, hc⟩)⟩
      · exact h m _ X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, Or.inr (Or.inl ⟨ζ, κ, γ, rfl, he⟩)⟩
    · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, Or.inl hD⟩
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun h1' h2' => absurd ⟨h1', h2'⟩ hB

theorem ladderLB_of_leaves122 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest11) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves121 hI hD hS hSA hSD hSI hFL (rest10_of_rest11 hLP) hFM

/-- `Ξ` の族の閉包で、種 `Ψ^z_{Ξ_j(q)}(Y)`（`q < Y`）が負けるのは `q` が後者（`1` でない）のときだけ -/
theorem xiStuck_succ {j : Nat} {q z Y : Tm} (hP : WNF (.Psi z (.Xi j q) Y)) (hqY : Lt q Y)
    (h : XiStuck j q (info q).sums (.Xi j q) (.Psi z (.Xi j q) Y)) :
    q ≠ .one ∧ isSucc q = true ∧ ltB (.Psi z (.Xi j q) Y) (.Xi j (pred q)) = true := by
  rcases h with ⟨h1, hl⟩ | h | ⟨h1, hs, hc⟩
  · exfalso
    have hl' := ltB_iff.mp hl
    unfold floorLev at hl'
    by_cases hj : j ≤ 1
    · rw [if_pos hj] at hl'; exact not_lt_zero _ hl'
    · rw [if_neg hj] at hl'
      have hlev : lev (.Psi z (.Xi j q) Y) = j := by simp [lev]
      have hK : Lt (.K (j - 1)) (.Psi z (.Xi j q) Y) :=
        bot_ltY rfl (by rw [hlev]; simp only [lev]; omega) rfl rfl hP
      exact Lt.asymmY (WNF.K' (by omega)) hP hK hl'
  · exact h
  · exfalso
    obtain ⟨hfF, hfP⟩ := xiFirst_lt hP (Chain.refl _) (argR_inCG hP rfl) hqY hs
    rcases hc with hl | he
    · exact Lt.asymmY hfF hP hfP (ltB_iff.mp hl)
    · have : Lt (xiFirst (.Xi j q) j q) (.Psi z (.Xi j q) Y) := hfP
      unfold xiFirst at this
      rw [he] at this
      exact Lt.irrefl _ this

/-- 葉：`LostFrPsiRest11` で、`Ξ` の種が負けるのは `q` が後者で `Ξ_j(q - 1)` に負けるときだけ -/
def LostFrPsiRest12 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      (DiagSeed π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq ∨
        (∃ ζ κ γ, π = .Psi ζ κ γ ∧
          (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X)))) ∨
        (∃ j q, π = .Xi j q ∧ q ≠ .one ∧ isSucc q = true ∧
          ltB (.Psi z π (pred X)) (.Xi j (pred q)) = true))) →
    KeptOr m π X

theorem rest11_of_rest12 (h : LostFrPsiRest12) : LostFrPsiRest11 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun hs hv => ?_
  obtain ⟨z, hzF, hc⟩ := h4 hs hv
  refine ⟨z, hzF, ?_⟩
  rcases hc with hc | hc | ⟨j, q, rfl, hst⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · have hqY : Lt q (pred X) := validR_lt hv rfl
    exact Or.inr (Or.inr ⟨j, q, rfl, xiStuck_succ hzF hqY hst⟩)

theorem ladderLB_of_leaves123 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest12) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves122 hI hD hS hSA hSD hSI hFL (rest11_of_rest12 hLP) hFM

/-- 種 `Ψ^z_{Ξ_j(q)}(Y)`（`q < Y`、`q` は後者）は `Ξ_j(q - 1)` より大きい -/
theorem xi_pred_lt_seed {j : Nat} {q z Y : Tm} (hP : WNF (.Psi z (.Xi j q) Y)) (hqY : Lt q Y)
    (hs : isSucc q = true) (h1 : q ≠ .one) : Lt (.Xi j (pred q)) (.Psi z (.Xi j q) Y) := by
  have hρ : WNF (.Xi j q) := hP.psi.piF
  have hqF : WNF q := hρ.xi.2.1
  have hYF : WNF Y := hP.psi.aF
  have hy₁ : WNF (.Xi j (pred q)) := wnf_xi_pred_of hρ hs h1
  have hpF := wnf_pred hqF
  have hpq : Lt (pred q) q := pred_lt hqF hs
  have hlt : Lt (.Xi j (pred q)) (.Xi j q) := by
    refine (lt_xi_xi0 (fun e => Lt.irrefl _ (e ▸ hpq))).mpr (Or.inl ⟨hpq, ?_⟩)
    refine inC_of_fr (pred q) hy₁.xi.2.2.2.2 (fun v hv h => lt_transY (hpF.of_mem_subs hv) hpF hqF h hpq)
      (fun w hw => inC_of_lt_node (fr_node hw) (FWOrder.k2x hρ w ?_))
    have e := fr_succT (.K j) (pred q)
    rw [succT_pred hqF hs] at e
    rw [e]; exact hw
  have hC : inC (.Xi j (pred q)) Y (.Psi z (.Xi j q) Y) = true :=
    inC_xi_iff.mpr (Or.inr ⟨inC_pred_of hqF (argR_inCG hP rfl), lt_transY hpF hqF hYF hpq hqY⟩)
  exact coll_psiY hP _ hy₁ hC hlt

/-- 葉：`LostFrPsiRest12` から `Ξ` の場合を除いたもの（`Ξ` の種は負けない） -/
def LostFrPsiRest13 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      (DiagSeed π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq ∨
        (∃ ζ κ γ, π = .Psi ζ κ γ ∧
          (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X)))))) →
    KeptOr m π X

theorem rest12_of_rest13 (h : LostFrPsiRest13) : LostFrPsiRest12 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun hs hv => ?_
  obtain ⟨z, hzF, hc⟩ := h4 hs hv
  refine ⟨z, hzF, ?_⟩
  rcases hc with hc | hc | ⟨j, q, rfl, hq1, hqs, hl⟩
  · exact Or.inl hc
  · exact Or.inr hc
  · exfalso
    have hqY : Lt q (pred X) := validR_lt hv rfl
    have hlt := xi_pred_lt_seed hzF hqY hqs hq1
    exact Lt.asymmY (wnf_xi_pred_of hzF.psi.piF hqs hq1) hzF hlt (ltB_iff.mp hl)

theorem ladderLB_of_leaves124 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest13) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves123 hI hD hS hSA hSD hSI hFL (rest12_of_rest13 hLP) hFM

end RTKA.Fund
