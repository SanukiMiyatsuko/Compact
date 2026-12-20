import Compact.FS.LadKeepFr25

/-! 対角化（`DiagRes`）で共終数が `K_n` の場合：0 番目は `g.ap (pre ⊕ (c, _, R[p]))` で、
`BigKeepKAt` により種 `p` の前線は `R[p]` に運ばれる（`R` が正規で、列が `R` 自身の列のとき）。 -/

namespace RTKA.Fund

open Tm W

/-- `DiagRes` から、種を運ぶ場合を除いた残り：正準な K の塔のずらしで、塔の始点が種そのもの（列は `R` 自身の列） -/
def DiagRes2 (ceil p : Tm) (s : SeqD) : Prop :=
  ∃ g pre R r c σ, r.dom = .big σ ∧ ltB σ ceil = false ∧ (r = (info R).seq ∧ WNF R) ∧
    s = .shift (.app ceil g pre R r p c) ∧ canonK σ g pre R = true ∧
      startCut ceil σ g pre R r c p = true ∧ gam ceil σ g pre R r c p 0 = p ∧
      ∃ τ, g.tgt? = some τ ∧ WNF τ ∧ Chain ceil τ ∧
        ∃ X rest, WNF X ∧ summands X = pre ++ R :: rest ∧ inC X X τ = true

theorem fr_combine_x {R x f : Tm} (g : Gen) (pre : List Tm) (c P : Tm) (h : f ∈ fr R x) :
    f ∈ fr R (combine g pre c P x) := by
  unfold combine
  split
  · exact fr_oadd_right' (fr_nsum_left' (fr_oadd_right' h))
  · exact fr_oadd_right' (fr_nsum_left' (fr_oadd_right' h))
  · exact fr_oadd_right' (fr_nsum_right' (fr_nsum_right' h))

/-- 共終数 `K_n` の対角化（素の近似の型）は種を運ぶ -/
theorem diagK_carries {m n : Nat} {ceil p R c : Tm} {g : Gen} {pre : List Tm} (hm : 1 ≤ m)
    (hBK : ∀ L, BigKeepKAt L) (hRF : WNF R) (hd : dom R = .big (.K n)) (hl : ltB (.K n) ceil = false)
    (hcut : startCut ceil (.K n) g pre R (info R).seq c p = false) (hcK : canonK (.K n) g pre R = false)
    (hout : outsideMode ceil (.K n) g pre R = false) (hceilF : WNF ceil) (hKc : Lt (.K m) ceil)
    (hpF : WNF p) (hpK : Lt p (.K n)) : Carries m p (.app ceil g pre R (info R).seq p c) := by
  have hd' : (info R).seq.dom = .big (.K n) := hd
  have hKnF : WNF (.K n) := dom_big_wnf hRF hd
  have hKF : WNF (.K m) := WNF.K' hm
  have hKmn : Lt (.K m) (.K n) :=
    lt_of_lt_of_leY hKF hceilF hKnF hKc
      (le_of_not_ltY hKnF hceilF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hg : gam ceil (.K n) g pre R (info R).seq c p 0 = p := by
    unfold gam; rw [hcK, hout]; simp
  have e0 : ∃ Y, (SeqD.app ceil g pre R (info R).seq p c).nat 0 =
      g.ap (combine g pre c Y ((info R).seq.big p)) := by
    rw [app_nat_big hd' hl 0 (Or.inl hcut), hg]
    unfold argOf
    rw [hcK, hout]
    exact ⟨_, rfl⟩
  obtain ⟨Y, e0⟩ := e0
  have hdA : (SeqD.app ceil g pre R (info R).seq p c).dom = .omega := by
    simp [SeqD.dom, hd', hl]
  intro hK f hf
  rw [first_of_nat hdA, e0] at hK ⊢
  exact fr_ap g hK (fr_combine_x g pre c Y (hBK R m n p hm hRF hd hKmn hpF hpK f (Or.inr hf)))

/-- 正準な塔のずらしは、1 番目の近似の種が `p` なら種を運ぶ -/
theorem shift_carries {m : Nat} {ceil p R c σ : Tm} {g : Gen} {pre : List Tm} {r : SeqD}
    (hd : r.dom = .big σ) (hl : ltB σ ceil = false) (hcK : canonK σ g pre R = true)
    (hseed : seedN ceil σ g pre R r c p = p) : Carries m p (.shift (.app ceil g pre R r p c)) := by
  intro hK f hf
  have hdA : (SeqD.shift (.app ceil g pre R r p c)).dom = .omega := by simp [SeqD.dom, hd, hl]
  have e : (SeqD.shift (.app ceil g pre R r p c)).nat 0 = (SeqD.app ceil g pre R r p c).nat 1 := rfl
  rw [first_of_nat hdA, e, app_nat_bigS hd hl 1 (Or.inr (by decide)), hseed] at hK ⊢
  unfold argOf at hK ⊢
  rw [if_pos hcK] at hK ⊢
  exact fr_ap g hK (fr_combine_P g pre c _ hf)

theorem diag_carries_or2 {m : Nat} {ceil p : Tm} {s : SeqD} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hceilF : WNF ceil) (hKc : Lt (.K m) ceil) (hpF : WNF p)
    (hpK : ∀ n, 1 ≤ n → Le ceil (.K n) → Lt p (.K n)) (h : DiagRes ceil p s) :
    Carries m p s ∨ DiagRes2 ceil p s := by
  obtain ⟨g, pre, R, r, c, σ, hd, hl, ⟨rfl, hRF⟩, hS, e⟩ := h
  rcases e with ⟨e, hcut, hcK, hout, hσ⟩ | e
  · by_cases hk : ∃ n, σ = .K n
    · obtain ⟨n, rfl⟩ := hk
      subst e
      have hKnF : WNF (.K n) := dom_big_wnf hRF hd
      have hle : Le ceil (.K n) :=
        le_of_not_ltY hKnF hceilF fun h => by rw [ltB_iff.mpr h] at hl; cases hl
      exact Or.inl (diagK_carries hm hBK hRF hd hl hcut hcK hout hceilF hKc hpF (hpK n hKnF.k hle))
    · exfalso
      have hso : seedOut g = false := by
        rcases hσ with h' | h'
        · exact absurd h' hk
        · exact h'
      have hg : g.tgt? = none := by
        cases g <;> simp [seedOut, Gen.tgt?] at hso ⊢
      rcases outside_false_cases hg hout with rfl | h'
      · have hσs := (seqI_dom_big hRF hd).1.hσs
        have h1 := size_le_of_mem_subs hσs
        rcases hS hso with rfl | h2
        · cases hd
        · omega
      · exact hk h'
  · obtain ⟨e, hcK, hτX⟩ := e
    subst e
    by_cases hs : seedN ceil σ g pre R (info R).seq c p = p
    · exact Or.inl (shift_carries hd hl hcK hs)
    · have h2 : startCut ceil σ g pre R (info R).seq c p = true ∧ gam ceil σ g pre R (info R).seq c p 0 = p := by
        unfold seedN at hs
        cases h1 : startCut ceil σ g pre R (info R).seq c p with
        | false => rw [h1] at hs; simp at hs
        | true =>
          cases h3 : (gam ceil σ g pre R (info R).seq c p 0 == p) with
          | false => rw [h1, h3] at hs; simp at hs
          | true => exact ⟨rfl, beq_iff_eq.mp h3⟩
      exact Or.inr ⟨g, pre, R, _, c, σ, hd, hl, ⟨rfl, hRF⟩, rfl, hcK, h2.1, h2.2, hτX⟩

/-- 葉：`LostFrPsiRest33` で、対角化は塔の始点が種そのものの正準なずらしだけ -/
def LostFrPsiRest34 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagRes2 π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagRes2 π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        DiagRes2 π x (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          splitGtD p (info ζ).sums = none)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        ((p = lastT (info X).sums ∧ ∀ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') →
          idxOK π p = true ∨ dom R' ≠ .omega ∨ mkApp π (.psi0 π) pre' R' r' p .zero = none) ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    KeptOr m π X


theorem rest33_of_rest34 (hBK : BigKeepKRest) (h : LostFrPsiRest34) : LostFrPsiRest33 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hB := bigKeepK_all hBK
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hKc : Lt (.K m) π :=
    lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have viaLt : ∀ p, WNF p → Lt p π → ∀ n, 1 ≤ n → Le π (.K n) → Lt p (.K n) :=
    fun p hpF hpπ n hn hle => lt_of_lt_of_leY hpF hπF (WNF.K' hn) hpπ hle
  by_cases hk : KeptOr m π X
  · exact hk
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 ?_ ?_ ?_ h7 h8 h9 h10
  · intro hs hv
    obtain ⟨z, hzF, hD⟩ := h4 hs hv
    rcases diag_carries_or2 hm hB hπF hKc hzF (viaLt _ hzF (lt_psi_targetY hzF)) hD with hc | hc
    · exact absurd (Or.inl (keptFr_of_carries hd hR0 hc (fr_sub_seed hm hRF hs hRK hzF))) hk
    · exact ⟨z, hzF, hc⟩
  · intro hs hv j q e
    rcases h5 hs hv j q e with h' | hD
    · exact Or.inl h'
    by_cases hq1 : q = .one
    · subst hq1; subst e
      have hpe : pred X = .one := pred_eq_arg hRF hs hv rfl
      have hXe : X = succT .one := by rw [← hpe, succT_pred hRF.psi.aF hs]
      subst hXe
      have hπK : ¬ Lt (.Xi j .one) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
      refine absurd (Or.inl fun f hf => ?_) hk
      have := fr_R_xi hRK hπK hf
      simp [fr] at this
    by_cases hqs : isSucc q = true
    · subst e
      have hρF := hπF
      have hpF : WNF (.Xi j (pred q)) := wnf_xi_pred_of hρF hqs hq1
      rcases diag_carries_or2 hm hB hπF hKc hpF (viaLt _ hpF (xi_pred_lt_xi hρF hqs hq1)) hD with hc | hc
      · have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
        have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
        subst hXe
        exact absurd (Or.inl (keptFr_of_carries hd hR0 hc (fr_R_xi_pred hm hRF hRK hqs hq1))) hk
      · exact Or.inr hc
    · exact Or.inl ⟨hq1, hqs⟩
  · intro hs hv ζ κ γ e
    rcases h6 hs hv ζ κ γ e with h' | ⟨x, hxF, hx, hD⟩
    · exact Or.inl h'
    subst e
    have hlx : lev x = lev (.Psi ζ κ γ) := by
      rcases hx with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
    have hxK : ∀ n, 1 ≤ n → Le (.Psi ζ κ γ) (.K n) → Lt x (.K n) := by
      intro n hn hle
      rcases hle with e' | hlt
      · cases e'
      · exact (lt_K_iffY hxF hn).mpr (hlx ▸ (lt_K_iffY hπF hn).mp hlt)
    rcases diag_carries_or2 hm hB hπF hKc hxF hxK hD with hc | hc
    · have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
      have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
      subst hXe
      exact absurd (Or.inl (keptFr_of_carries hd hR0 hc (fr_R_psi_bound hRF hRK hm hxF hx))) hk
    · exact Or.inr ⟨x, hxF, hx, hc⟩

theorem ladderLB_of_leaves146 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest34) (hB : BigKeepRest3) (hBK : BigKeepKRest)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves145 hI hD hS hSA hSD hSI hFL (rest33_of_rest34 hBK hLP) hB hBK hFM

end RTKA.Fund
