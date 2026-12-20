import Compact.FS.LadKeepFr7

/-! 対角化（種 `P`）の 0 番目が種を運ぶ場合：`startCut`・正準な K の塔・外に足す型・種を外に足す生成で σ が K でない。 -/

namespace RTKA.Fund

open Tm W

/-- 種を運ばないかもしれない対角化：素の近似の型（`startCut`・`canonK`・外に足す型でない）で、
σ が K か生成が種を外に足さない、あるいは一つずらしたもの -/
def DiagRes (ceil p : Tm) (s : SeqD) : Prop :=
  ∃ g pre R r c σ, r.dom = .big σ ∧ ltB σ ceil = false ∧ (r = (info R).seq ∧ WNF R) ∧
    (seedOut g = false → R = .one ∨ R.size < ceil.size) ∧
    ((s = .app ceil g pre R r p c ∧ startCut ceil σ g pre R r c p = false ∧ canonK σ g pre R = false ∧
        outsideMode ceil σ g pre R = false ∧ ((∃ m, σ = .K m) ∨ seedOut g = false)) ∨
      (s = .shift (.app ceil g pre R r p c) ∧ canonK σ g pre R = true ∧
        ∃ τ, g.tgt? = some τ ∧ WNF τ ∧ Chain ceil τ ∧
          ∃ X rest, WNF X ∧ summands X = pre ++ R :: rest ∧ inC X X τ = true))

theorem diag_carries_or {m : Nat} {ceil p : Tm} {s : SeqD} (h : DiagSeed ceil p s) :
    Carries m p s ∨ DiagRes ceil p s := by
  obtain ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, e⟩ := h
  cases e with
  | inr e => exact Or.inr ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, Or.inr e⟩
  | inl e =>
  subst e
  have hdA : (SeqD.app ceil g pre R r p c).dom = .omega := by simp [SeqD.dom, hd, hl]
  have hcar : ∀ c' x, (SeqD.app ceil g pre R r p c).nat 0 = g.ap (combine g pre c' p x) →
      Carries m p (.app ceil g pre R r p c) := fun c' x he hK f hf => by
    rw [first_of_nat hdA, he] at hK ⊢
    exact fr_ap g hK (fr_combine_P g pre c' x hf)
  have e0 : (SeqD.app ceil g pre R r p c).nat 0 =
      (if 0 = 0 ∧ startCut ceil σ g pre R r c p = true then
        g.ap (combine g pre (adjCut g pre p (r.big zero) c) p (r.big zero))
      else g.ap (argOf ceil σ g pre R r c (seedN ceil σ g pre R r c p) (gam ceil σ g pre R r c p 0))) := by
    show (match r.dom with
      | .big σ =>
        if ltB σ ceil then zero
        else if 0 = 0 ∧ startCut ceil σ g pre R r c p = true then
          g.ap (combine g pre (adjCut g pre p (r.big zero) c) p (r.big zero))
        else g.ap (argOf ceil σ g pre R r c (seedN ceil σ g pre R r c p) (gam ceil σ g pre R r c p 0))
      | _ => g.ap (combine g pre c p (r.nat 0))) = _
    rw [hd]
    simp only [hl]
    rfl
  by_cases hsc : startCut ceil σ g pre R r c p = true
  · exact Or.inl (hcar _ _ (by rw [e0, if_pos ⟨rfl, hsc⟩]))
  have hsc' : startCut ceil σ g pre R r c p = false := by simpa using hsc
  have hsN : seedN ceil σ g pre R r c p = p := by simp [seedN, hsc']
  rw [e0, if_neg (fun h => hsc h.2), hsN] at hcar
  by_cases hk : canonK σ g pre R = true
  · exact Or.inl (hcar c _ (by unfold argOf; rw [if_pos hk]))
  have hk' : canonK σ g pre R = false := by simpa using hk
  by_cases ho : outsideMode ceil σ g pre R = true
  · exact Or.inl (hcar c _ (by unfold argOf; rw [if_neg hk, if_pos ho]))
  have ho' : outsideMode ceil σ g pre R = false := by simpa using ho
  by_cases hres : (∃ m, σ = .K m) ∨ seedOut g = false
  · exact Or.inr ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, Or.inl ⟨rfl, hsc', hk', ho', hres⟩⟩
  · have hσ : ∀ m, σ ≠ .K m := fun m e => hres (Or.inl ⟨m, e⟩)
    have hso : seedOut g = true := by
      cases h' : seedOut g
      · exact absurd (Or.inr h') hres
      · rfl
    have hg0 : gam ceil σ g pre R r c p 0 = .zero := by
      simp only [gam, hk', ho', Bool.false_eq_true, if_false]
      cases σ with
      | K m => exact absurd rfl (hσ m)
      | _ => simp [hso]
    exact Or.inl (hcar c (r.big .zero) (by
      unfold argOf
      simp only [hk', ho', hg0, hso, Bool.false_eq_true, if_false, Bool.true_and, beq_self_eq_true, if_true]))

/-- 目標 `Ξ_j(q)`（`q` は後者、`1` でない）・引数 `q + 1` の前線は `Ξ_j(q - 1)` の前線に入る -/
theorem fr_R_xi_pred {m j : Nat} {q : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero (.Xi j q) (succT q)))
    (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m)) (hqs : isSucc q = true) (hq1 : q ≠ .one) :
    ∀ f, f ∈ fr (.K m) (.Psi .zero (.Xi j q) (succT q)) → f ∈ fr (.K m) (.Xi j (pred q)) := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  have hxF := wnf_xi_pred_of hπF hqs hq1
  have hxK : ¬ Lt (.Xi j (pred q)) (.K m) := not_lt_K_of_lev hm hxF (by simpa [lev] using hlR)
  intro f hf
  have hfq := fr_R_xi hRK hπK hf
  rw [← succT_pred hqF hqs, fr_succT] at hfq
  exact (mem_fr_xi_K hxK).mpr hfq

/-- 葉：`LostFrPsiRest17` で、対角化は種を運ばないかもしれない型（`DiagRes`）だけが残る -/
def LostFrPsiRest18 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagRes π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagRes π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        DiagRes π x (info (.Psi .zero π X)).seq) →
    KeptOr m π X

theorem rest17_of_rest18 (h : LostFrPsiRest18) : LostFrPsiRest17 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6
  -- 後者・有効
  by_cases hB : isSucc X = true ∧ validR π (pred X) = true ∧ ∃ z, WNF (.Psi z π (pred X)) ∧
      Carries m (.Psi z π (pred X)) (info (.Psi .zero π X)).seq
  · obtain ⟨hs, -, z, hzF, hc⟩ := hB
    exact Or.inl <| keptFr_of_carries hd hR0 hc (fr_sub_seed hm hRF hs hRK hzF)
  -- 後者・無効・Ξ
  by_cases hCx : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j q, π = .Xi j q ∧ q ≠ .one ∧
      isSucc q = true ∧ Carries m (.Xi j (pred q)) (info (.Psi .zero π X)).seq
  · obtain ⟨hs, hv, j, q, rfl, hq1, hqs, hc⟩ := hCx
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    exact Or.inl <| keptFr_of_carries hd hR0 hc (fr_R_xi_pred hm hRF hRK hqs hq1)
  -- 後者・無効・Ξ_j(1)：前線が空
  by_cases hC1 : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j, π = .Xi j .one
  · obtain ⟨hs, hv, j, rfl⟩ := hC1
    have hpe : pred X = .one := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT .one := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hπF := hRF.psi.piF
    have hlR : m < lev (.Psi .zero (.Xi j .one) (succT .one)) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hπK : ¬ Lt (.Xi j .one) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
    refine Or.inl fun f hf => ?_
    have := fr_R_xi hRK hπK hf
    simp [fr] at this
  -- 後者・無効・Ψ
  by_cases hCp : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ ζ κ γ, π = .Psi ζ κ γ ∧ ∃ x, WNF x ∧
      ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
      Carries m x (info (.Psi .zero π X)).seq
  · obtain ⟨hs, hv, ζ, κ, γ, rfl, x, hxF, hx, hc⟩ := hCp
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    exact Or.inl <| keptFr_of_carries hd hR0 hc (fr_R_psi_bound hRF hRK hm hxF hx)
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 ?_ ?_ ?_
  · intro hs hv
    obtain ⟨z, hzF, hD⟩ := h4 hs hv
    rcases diag_carries_or (m := m) hD with hc | hc
    · exact absurd ⟨hs, hv, z, hzF, hc⟩ hB
    · exact ⟨z, hzF, hc⟩
  · intro hs hv j q e
    rcases h5 hs hv j q e with h' | hD
    · exact Or.inl h'
    rcases diag_carries_or (m := m) hD with hc | hc
    · by_cases hq1 : q = .one
      · subst hq1; exact absurd ⟨hs, hv, j, e⟩ hC1
      by_cases hqs : isSucc q = true
      · exact absurd ⟨hs, hv, j, q, e, hq1, hqs, hc⟩ hCx
      · exact Or.inl ⟨hq1, hqs⟩
    · exact Or.inr hc
  · intro hs hv ζ κ γ e
    rcases h6 hs hv ζ κ γ e with h' | ⟨x, hxF, hx, hD⟩
    · exact Or.inl h'
    rcases diag_carries_or (m := m) hD with hc | hc
    · exact absurd ⟨hs, hv, ζ, κ, γ, e, x, hxF, hx, hc⟩ hCp
    · exact Or.inr ⟨x, hxF, hx, hc⟩

theorem ladderLB_of_leaves129 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest18) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves128 hI hD hS hSA hSD hSI hFL (rest17_of_rest18 hLP) hFM

end RTKA.Fund
