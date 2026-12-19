import Compact.FS.LadKeepFr21

/-! 目標 Ξ の極限の段の種の挿入で、種より大きい加数がない（`q` の加数が全て種）なら、列は塔で前線は保たれる。
種より大きい加数で分ければ `mkApp` は必ず成功する。 -/

namespace RTKA.Fund

open Tm W

/-- 種 `p`（最後の加数以下）より大きい加数がなければ、加数は全て `p` -/
theorem split_none_all_p {q p : Tm} (hqF : WNF q) (hq0 : q ≠ .zero) (hpF : WNF p) (hpL : Le p (lastT (info q).sums))
    (hsplit : splitGtD p (info q).sums = none) : ∀ s, s ∈ summands q → s = p := by
  have hsum := summands_pre_last hq0
  have hXN : NFL (preT (info q).sums ++ [lastT (info q).sums]) := by rw [← hsum]; exact nfl_summands hqF
  have hLm : lastT (info q).sums ∈ summands q := by rw [hsum]; simp
  have hLF := (summands_WNF _ hqF _ hLm).1
  have hge : ∀ x, x ∈ summands q → Le p x := by
    intro x hx
    have hxF := (summands_WNF _ hqF x hx).1
    rw [hsum] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact le_transY hpF hLF hxF hpL (le_of_ne_gtY hLF hxF (le_of_nfl_append (rest := []) hXN x hx))
    · rw [List.mem_singleton] at hx; rw [hx]; exact hpL
  intro s hs
  have hsF := (summands_WNF _ hqF s hs).1
  cases hq : (info q).sums with
  | nil =>
    have := info_sums_fst q
    rw [hq] at this
    exact absurd this.symm (summands_ne_nil hq0)
  | cons x tl =>
    have hx := splitGtD_none_head (by rw [← hq]; exact hsplit)
    have hsq : summands q = x.1 :: tl.map Prod.fst := by rw [← info_sums_fst q, hq]; simp
    have hxX : x.1 ∈ summands q := by rw [hsq]; simp
    have hxF := (summands_WNF _ hqF x.1 hxX).1
    have hxp : Le x.1 p := le_of_not_ltY hpF hxF fun h' => by rw [ltB_iff.mpr h'] at hx; cases hx
    have hsx : Le s x.1 := by
      rw [hsq] at hs
      rcases List.mem_cons.mp hs with e | hs
      · rw [e]; exact Le.refl _
      · have hN := nfl_summands hqF
        rw [hsq] at hN
        exact le_of_ne_gtY hsF hxF (le_head_of_nfl hN s hs)
    exact le_antisymmY hsF hpF (le_transY hsF hxF hpF hsx hxp) (hge s hs)

/-- 葉：`LostFrPsiRest30` で、目標 Ξ の極限の段の種の挿入の残りを、分割の加数の共終数が ω でない場合に絞る -/
def LostFrPsiRest31 : Prop :=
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
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        ((SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∨
          ∃ pre' R' r', splitGtD p (info q).sums = some (pre', R', r') ∧ dom R' ≠ .omega)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          ∀ pre' R' r', splitGtD p (info ζ).sums = some (pre', R', r') →
            dom R' ≠ .omega ∨ mkApp π (.idx κ γ) pre' R' r' p .zero = none)) →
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

theorem rest30_of_rest31 (h : LostFrPsiRest31) : LostFrPsiRest30 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  by_cases hct : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ j q p, π = .Xi j q ∧ q ≠ .one ∧
      ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      ¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧ splitGtD p (info q).sums = none
  · obtain ⟨hs, hv, j, q, p, rfl, hq1, hqs, hP, hl, hfe, hpL, hsplit⟩ := hct
    have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
    subst hXe
    have hqF : WNF q := hπF.xi.2.1
    have hq0 : q ≠ .zero := hπF.xi.2.2.1
    have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hπK : ¬ Lt (.Xi j q) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
    have hmj : m < j := by simp only [lev] at hlR; exact hlR
    have hKjF : WNF (.K j) := WNF.K' (by omega)
    have hLm : lastT (info q).sums ∈ summands q := by rw [summands_pre_last hq0]; simp
    have hLF := (summands_WNF _ hqF _ hLm).1
    have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
    have hpF : WNF p := WNF.of_mem_subs hqF (fr_spec hpq).1
    have hall := split_none_all_p hqF hq0 hpF (le_last_of_fr hKjF hLF hpF hpL) hsplit
    have e : (info (.Psi .zero (.Xi j q) (succT q))).seq = .tower p := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_xi]
      unfold famSeq
      unfold mahloVK
      rw [if_neg hq1, if_neg hqs, hP]
      dsimp only
      rw [if_neg hl, if_neg hfe, hsplit]
    refine Or.inl (keptFr_of_carries hd hR0 (by rw [e]; exact carries_tower) fun f hf => ?_)
    have hfq := fr_R_xi hRK hπK hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hqF).mp hfq
    rw [hall s hs'] at hfs
    exact hfs
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 ?_ h8 h9 h10
  intro hs hv j q e hq1 hqs
  rcases h7 hs hv j q e hq1 hqs with hb | ⟨p, hP, hl, hdω, hpL, hor⟩
  · exact Or.inl hb
  refine Or.inr ⟨p, hP, hl, hdω, hpL, ?_⟩
  rcases hor with hfe | hor
  · exact Or.inl hfe
  by_cases hfe : (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p
  · exact Or.inl hfe
  right
  cases hsp : splitGtD p (info q).sums with
  | none => exact absurd ⟨hs, hv, j, q, p, e, hq1, hqs, hP, hl, hfe, hpL, hsp⟩ hct
  | some t =>
    obtain ⟨pre', R', r'⟩ := t
    refine ⟨pre', R', r', rfl, fun hRd => ?_⟩
    rcases hor pre' R' r' hsp with h' | h'
    · exact h' hRd
    · -- 目標のない生成の mkApp は分割の加数が種より大きければ成功する
      have hlt : ltB p R' = true := by
        obtain ⟨-, -, -, -, hR, -, -⟩ := splitGtD_spec hsp
        exact hR
      unfold mkApp at h'
      rw [if_neg (by simp [hlt])] at h'
      cases h'

theorem ladderLB_of_leaves143 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest31) (hB : BigKeepRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves142 hI hD hS hSA hSD hSI hFL (rest30_of_rest31 hLP) hB hFM

end RTKA.Fund
