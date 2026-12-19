import Compact.FS.LadLostFrIdx

/-! `LostFrPsiRest7` の残りを「`R` の前線が `R[0]` に保たれる」葉 `LostFrPsiRest8` に言い換え、
後者の引数（`W - 1` が有効）で列の 0 番目が `Ψ^z_π(W - 1)` の場合を証明する。 -/

namespace RTKA.Fund

open Tm W

/-- `R` の（`K_m` での）前線が `R[0]` の前線に含まれる -/
def KeptFr (m : Nat) (R : Tm) : Prop :=
  ∀ f, f ∈ fr (.K m) R → f ∈ fr (.K m) ((info R).seq.nat 0)

/-- 落ちる種について前線の性質（帰納の仮定つき） -/
def LostOK (n m : Nat) (π X : Tm) : Prop :=
  IHF n m → sizeOf (Tm.Psi .zero π X) ≤ n + 1 →
    ∀ p, p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
      p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → FrConcl m (.Psi .zero π X) p

/-- 前線が保たれるか、落ちる種について前線の性質が成り立つ -/
def KeptOr (m : Nat) (π X : Tm) : Prop := KeptFr m (.Psi .zero π X) ∨ ∀ n, LostOK n m π X

/-- 葉：`LostFrPsiRest7` の場合で、前線が保たれるか、落ちる種について前線の性質が成り立つ -/
def LostFrPsiRest8 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    KeptOr m π X

theorem rest7_of_rest8 (h : LostFrPsiRest8) : LostFrPsiRest7 := by
  intro n m π X p ih hn hm hRF hd hX hRK hp hpR hp0 hR0 h1 h2 h3
  rcases h m π X hm hRF hd hX hRK hR0 h1 h2 h3 with hk | hl
  · exact absurd (hk p hp) hp0
  · exact hl n ih hn p hp hpR hp0

theorem ladderLB_of_leaves119 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest8) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves118 hI hD hS hSA hSD hSI hFL (rest7_of_rest8 hLP) hFM

/-- 種なしの Mahlo の上限つきの閉包は、0 番目が `Ψ^z_τ(Y')` の添字の生成か、種 `Ψ^z_τ(Y')` の挿入 -/
theorem mahlo_first_cases_none (τ : Tm) (τf : Fam) (ceil Y' : Tm) (ys : DL) (μ : Tm) (ms : DL) :
    (∃ z, (mahloSeq τ τf ceil Y' ys μ ms none).first = .Psi z τ Y') ∨
      ∃ z, (z = .zero ∨ (μ ≠ .one ∧ isSucc μ = true ∧ z = pred μ)) ∧
        mahloSeq τ τf ceil Y' ys μ ms none = insertAtM τ τf ceil (.Psi z τ Y') Y' ys := by
  rw [mahloSeq]
  by_cases h1 : μ = one
  · rw [ite_eq_left h1]
    exact Or.inr ⟨_, Or.inl rfl, rfl⟩
  rw [ite_eq_right h1]
  by_cases hs : isSucc μ = true
  · rw [ite_eq_left hs]
    cases hsp : splitPosD ceil ms.dropLast with
    | none => exact Or.inr ⟨_, Or.inr ⟨h1, hs, rfl⟩, rfl⟩
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      simp only []
      cases hm : mkApp ceil (.idx τ Y') pre R r (maxO none (Psi (pred μ) τ Y')) zero with
      | none => exact Or.inr ⟨_, Or.inr ⟨h1, hs, rfl⟩, rfl⟩
      | some s => exact Or.inl (idx_first_of_some hm)
  rw [ite_eq_right hs]
  simp only []
  rw [mkApp_idx_zero]
  exact Or.inl (app_first_ap _ _ _ _ _ _ _)

/-- 後者の引数で、`R[0] = Ψ^z_π(X - 1)` なら前線は保たれる -/
theorem keptFr_of_psi_pred {m : Nat} {π X z : Tm} (hRF : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0K : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (h0 : (info (.Psi .zero π X)).seq.nat 0 = .Psi z π (pred X)) : KeptFr m (.Psi .zero π X) := by
  intro f hf
  rw [h0] at hR0K ⊢
  have e : X = succT (pred X) := (succT_pred hRF.psi.aF hs).symm
  rcases (mem_fr_psi0_K hRK).mp hf with h | h
  · exact (mem_fr_psi_K hR0K).mpr (Or.inr (Or.inl h))
  · rw [e, fr_succT] at h
    exact (mem_fr_psi_K hR0K).mpr (Or.inr (Or.inr h))


/-- 葉：`LostFrPsiRest8` で、後者の引数（`X - 1` が有効）なら列は種 `Ψ^z_π(X - 1)` の挿入 -/
def LostFrPsiRest9 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      (info (.Psi .zero π X)).seq = insertAtM π (info π).fam π (.Psi z π (pred X)) (pred X) (info (pred X)).sums) →
    KeptOr m π X

theorem rest8_of_rest9 (h : LostFrPsiRest9) : LostFrPsiRest8 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3
  by_cases hB : isSucc X = true ∧ validR π (pred X) = true
  · have e : (info (.Psi .zero π X)).seq = cs π X := info_seq_psi0 π X
    rw [cs_succ hRF hB.1 hB.2] at e
    rcases mahlo_first_cases_none π (info π).fam π (pred X) (info (pred X)).sums (mi π) (info (mi π)).sums
      with ⟨z, hz⟩ | ⟨z, hzc, hz⟩
    · have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
      have h0 : (info (.Psi .zero π X)).seq.nat 0 = .Psi z π (pred X) := by
        rw [← first_of_nat hd', e, hz]
      exact Or.inl <| keptFr_of_psi_pred hRF hB.1 hRK hR0 h0
    · have C := mctx_succ hRF hB.1 hB.2
      have hzF : WNF (.Psi z π (pred X)) := by
        rcases hzc with rfl | ⟨hmi, hsμ, rfl⟩
        · exact C.hw0
        · exact C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hsμ) hmi (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
      exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun _ _ => ⟨z, hzF, by rw [e, hz]⟩
  · exact h m π X hm hRF hd hX hRK hR0 h1 h2 h3 fun h1' h2' => absurd ⟨h1', h2'⟩ hB

theorem ladderLB_of_leaves120 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest9) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves119 hI hD hS hSA hSD hSI hFL (rest8_of_rest9 hLP) hFM

end RTKA.Fund
