import Compact.FS.LadKeepFr19

/-! 極限の引数で種 `p` が最後の加数そのもの：種より大きい加数で分けた `mkApp` が成功すれば、種つきの近似
（後ろの加数は全て `p`）になる。 -/

namespace RTKA.Fund

open Tm W

/-- 葉：`LostFrPsiRest28` で、種が最後の加数そのもので分割の `mkApp` が成功する種の挿入を除く -/
def LostFrPsiRest29 : Prop :=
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
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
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

theorem rest28_of_rest29 (h : LostFrPsiRest29) : LostFrPsiRest28 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 (fun hs => ?_) h10
  rcases h9 hs with hb | ⟨p, hP, hl, hdω, hpL, hor⟩
  · exact Or.inl hb
  refine Or.inr ⟨p, hP, hl, hdω, hpL, ?_⟩
  rcases hor with hpe | hor
  · by_cases hfe : ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = p
    · exact Or.inr (Or.inl hfe)
    refine Or.inl ⟨hpe, fun pre' R' r' hsplit => ?_⟩
    apply Classical.byContradiction
    intro hn
    have hidx : idxOK π p = false := by
      cases e : idxOK π p with
      | false => rfl
      | true => exact absurd (Or.inl e) hn
    have hRd : dom R' = .omega := Classical.byContradiction fun e => hn (Or.inr (Or.inl e))
    obtain ⟨s, hmk⟩ : ∃ s, mkApp π (.psi0 π) pre' R' r' p .zero = some s := by
      cases e : mkApp π (.psi0 π) pre' R' r' p .zero with
      | none => exact absurd (Or.inr (Or.inr e)) hn
      | some s => exact ⟨s, rfl⟩
    have hXF := hRF.psi.aF
    have hπF := hRF.psi.piF
    have hKF : WNF (.K m) := WNF.K' hm
    have hπK : ¬ Lt π (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
    have hpX : p ∈ fr π X := by have := maxL_mem hP; rwa [frB_eq_fr] at this
    have hpF : WNF p := WNF.of_mem_subs hXF (fr_spec hpX).1
    have hsum : summands X = preT (info X).sums ++ [p] := by rw [hpe]; exact summands_pre_last hX
    have hXN : NFL (preT (info X).sums ++ [p]) := by rw [← hsum]; exact nfl_summands hXF
    -- 分割の形
    obtain ⟨L0, restD, hys, hL0, hRlt, -, hrst⟩ := splitGtD_spec hsplit
    have hr' := (splitGtD_sums hXF ⟨[], by simp⟩ hsplit).1
    have hsumR : summands X = pre' ++ R' :: restD.map Prod.fst := by
      rw [← info_sums_fst X, hys, ← hL0]; simp
    have hRm : R' ∈ summands X := by rw [hsumR]; simp
    obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
    have hR'1 : R' ≠ .one := fun e => by rw [e] at hRd; cases hRd
    have hpR' : Lt p R' := ltB_iff.mp hRlt
    -- 後ろの加数は全て p
    have hge : ∀ x, x ∈ summands X → Le p x := by
      intro x hx
      rw [hsum] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact le_of_ne_gtY hpF (summands_WNF _ hXF x (by rw [hsum]; simp [hx])).1
          (le_of_nfl_append (rest := []) hXN x hx)
      · rw [List.mem_singleton] at hx; rw [hx]; exact Le.refl _
    have hrestp : ∀ x, x ∈ restD.map Prod.fst → x = p := by
      intro x hx
      have hxX : x ∈ summands X := by rw [hsumR]; simp [hx]
      have hxF := (summands_WNF _ hXF x hxX).1
      cases hrd : restD with
      | nil => rw [hrd] at hx; cases hx
      | cons q tl =>
        have hq := hrst q tl hrd
        have hqX : q.1 ∈ summands X := by rw [hsumR, hrd]; simp
        have hqF := (summands_WNF _ hXF q.1 hqX).1
        have hqp : Le q.1 p := le_of_not_ltY hpF hqF fun h' => by rw [ltB_iff.mpr h'] at hq; cases hq
        have hxq : Le x q.1 := by
          rw [hrd] at hx
          rcases List.mem_cons.mp hx with e | hx
          · rw [e]; exact Le.refl _
          · have hNq : NFL (q.1 :: tl.map Prod.fst) := by
              have := nfl_summands hXF
              rw [hsumR, hrd] at this
              exact nfl_append_right (L := pre' ++ [R']) (by simpa using this)
            exact le_of_ne_gtY hxF hqF (le_head_of_nfl hNq x hx)
        exact le_antisymmY hxF hpF (le_transY hxF hqF hpF hxq hqp) (hge x hxX)
    -- 列は種つきの近似
    have e : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
      rw [info_seq_psi0, cs_lim hRF hX hs]
    unfold limitSeq at e
    dsimp only at e
    have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
    rw [hmo, hP] at e
    dsimp only at e
    rw [if_neg hl, if_neg hfe] at e
    unfold insertAtL at e
    rw [hsplit] at e
    dsimp only at e
    have hpp : ltB p (lastT (info X).sums) = false := by
      rw [← hpe]; cases h' : ltB p p with
      | false => rfl
      | true => exact absurd (ltB_iff.mp h') (Lt.irrefl _)
    rw [hpp, hidx] at e
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at e
    rw [hmk] at e
    dsimp only at e
    rw [hr'] at hmk
    have hrd : (info R').seq.dom = .omega := hRd
    obtain ⟨c, hsc, hc⟩ := mkApp_omega_seed hπF hR'F hrd hmk
    rw [hsc] at e
    obtain ⟨hcF, hcL, hcπ⟩ : WNF c ∧ Lt c R' ∧ ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π := by
      rcases hc with rfl | ⟨q, rt, hq, hsq, hrtF, hrtL, hc⟩
      · exact ⟨WNF.zero, zero_lt (fun e => by rw [e] at hRd; cases hRd), fun f hf => by simp [fr] at hf⟩
      · exact adj_props hπF hπK hR'F hR'p hR'1 hq hsq hrtF hrtL hc
    have hpXK : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) X := by
      intro f hf
      by_cases hpK : Lt p (.K m)
      · have hfp : f = p := by
          have := hf
          rcases fr_shape hpX with ⟨j, a, rfl⟩ | ⟨a, b, c', rfl⟩
          · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
          · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
        subst hfp
        exact fr_of_fr hπF hKF (le_of_not_ltY hπF hKF hπK) hXF hpX hpK
      · exact fr_trans_K hm hπF (le_of_not_ltY hπF hKF hπK) hXF hpX hf
    exact h10 pre' R' (restD.map Prod.fst) c p hsumR
      (fun x hx f hf => by rw [hrestp x hx] at hf; exact hf) hRd hcF hpF hcL hpR' hcπ hpXK e
  · exact Or.inr hor

theorem ladderLB_of_leaves141 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest29) (hB : BigKeepRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves140 hI hD hS hSA hSD hSI hFL (rest28_of_rest29 hLP) hB hFM

end RTKA.Fund
