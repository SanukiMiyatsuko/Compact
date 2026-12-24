import Compact.FS.LadKeepFr78

/-!
# 前線の保存（79）：目標 Ξ の床で、種が最後の加数の前線になければ基本列の 0 番目より小さい（後者の引数の第 1 形を狭める）
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 前線の分解：`σ ≤ k` なら `fr σ a` の元は `fr k a` のある元の `σ` についての前線にある -/
theorem fr_split {σ k : Tm} (hσ : WNF σ) (hk : WNF k) (hσk : Le σ k) :
    ∀ {a f : Tm}, WNF a → f ∈ fr σ a → ∃ w, w ∈ fr k a ∧ f ∈ fr σ w
  | .zero, _, _, h | .one, _, _, h | .K _, _, _, h => by simp [fr] at h
  | .plus a b, f, ha, h => by
    obtain ⟨h1, h2, -, -⟩ := ha.plus
    rw [fr, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w, hw, hf⟩ := fr_split hσ hk hσk h1 h
      exact ⟨w, by rw [fr, List.mem_append]; exact Or.inl hw, hf⟩
    · obtain ⟨w, hw, hf⟩ := fr_split hσ hk hσk h2 h
      exact ⟨w, by rw [fr, List.mem_append]; exact Or.inr hw, hf⟩
  | .Om a, f, ha, h => by
    rw [fr] at h
    obtain ⟨w, hw, hf⟩ := fr_split hσ hk hσk ha.om.1 h
    exact ⟨w, by rw [fr]; exact hw, hf⟩
  | .Xi m a, f, ha, h => by
    by_cases h1 : Lt (.Xi m a) k
    · exact ⟨_, by rw [fr]; simp [h1], h⟩
    · have h2 : ¬ Lt (.Xi m a) σ := fun h' => h1 (lt_of_lt_of_leY ha hσ hk h' hσk)
      rw [fr] at h
      simp only [h2, ↓reduceIte] at h
      obtain ⟨w, hw, hf⟩ := fr_split hσ hk hσk ha.xi.2.1 h
      exact ⟨w, by rw [fr]; simp only [h1, ↓reduceIte]; exact hw, hf⟩
  | .Psi s p a, f, ha, h => by
    by_cases h1 : Lt (.Psi s p a) k
    · exact ⟨_, by rw [fr]; simp [h1], h⟩
    · have h2 : ¬ Lt (.Psi s p a) σ := fun h' => h1 (lt_of_lt_of_leY ha hσ hk h' hσk)
      rw [fr] at h
      simp only [h2, ↓reduceIte, List.mem_append] at h
      have hP := ha.psi
      rcases h with (h | h) | h
      · obtain ⟨w, hw, hf⟩ := fr_split hσ hk hσk hP.xiF h
        exact ⟨w, by rw [fr]; simp only [h1, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inl hw), hf⟩
      · obtain ⟨w, hw, hf⟩ := fr_split hσ hk hσk hP.piF h
        exact ⟨w, by rw [fr]; simp only [h1, ↓reduceIte, List.mem_append]; exact Or.inl (Or.inr hw), hf⟩
      · obtain ⟨w, hw, hf⟩ := fr_split hσ hk hσk hP.aF h
        exact ⟨w, by rw [fr]; simp only [h1, ↓reduceIte, List.mem_append]; exact Or.inr hw, hf⟩

/-- `Ξ_j(q)` の自身についての前線の元は `q` の `K_j` についての前線の元 -/
theorem fr_xi_self_K {j : Nat} {q p : Tm} (hρ : WNF (.Xi j q)) (hp : p ∈ fr (.Xi j q) (.Xi j q)) :
    p ∈ fr (.K j) q := by
  have hj := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF : WNF (.K j) := WNF.K' hj
  have hρK : Lt (.Xi j q) (.K j) := (lt_K_iffY hρ hj).mpr (Nat.le_refl _)
  rw [fr, if_neg (Lt.irrefl _)] at hp
  obtain ⟨w, hw, hpw⟩ := fr_split hρ hKF (Or.inr hρK) hqF hp
  have hwπ : Lt w (.Xi j q) := FWOrder.k2x hρ w hw
  rcases fr_shape hw with ⟨m, a, rfl⟩ | ⟨s, τ, a, rfl⟩
  · rw [fr, if_pos hwπ] at hpw; simp at hpw; subst hpw; exact hw
  · rw [fr, if_pos hwπ] at hpw; simp at hpw; subst hpw; exact hw

/-- 床 `Ψ^0_{Ξ_j(q)}(q+1)`（`q` 極限）で、`Ξ_j(q)` の前線の元が最後の加数の `K_j` についての前線になければ、
    基本列の 0 番目より小さい -/
theorem xi_pre_lt_first {j : Nat} {q p : Tm} (ht : WNF (.Psi .zero (.Xi j q) (sc q))) (hs : ¬ isSucc q = true)
    (hp : p ∈ fr (.Xi j q) (.Xi j q)) (hpL : p ∉ fr (.K j) (lastT (info q).sums)) :
    Lt p (s0X (.Xi j q) j q).first := by
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hq0 := hρ.xi.2.2.1
  have hc : Chain (.Xi j q) (.Xi j q) := .refl _
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Xi j q) (sc q)) → u ≠ .Psi .zero (.Xi j q) (sc q) → SeqI u (info u).seq :=
    fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIH hc
  obtain ⟨pre, R, hsum, hR1, -, hRe, -, o0⟩ := s0x_out ht hc hS hqs hqσ hq0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hx₀R, -, -, -, -, -⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by
    rcases hP₀ with h | h <;> exact h
  subst e0
  have hpK := fr_xi_self_K hρ hp
  obtain ⟨s, hs', hps⟩ := (mem_fr_iff hqF).mp hpK
  rw [hsum] at hs'
  have hRm : R ∈ summands q := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hqF R hRm
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hXN : NFL (pre ++ [R]) := by rw [← hsum]; exact nfl_summands hqF
    have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
    have hyF : WNF (nsum .one (nsum .zero x₀)) := wnf_nsum WNF.one (wnf_nsum WNF.zero hx₀F)
    have h1R : Lt .one R := one_lt_of_prin hRF hRp hR1
    have hyR : Lt (nsum .one (nsum .zero x₀)) R := by
      rw [zero_nsum _ hx₀F]
      exact nsum_lt_prin WNF.one hx₀F hRp h1R hx₀R
    have hkeep := keep_of_lt hqF hsum hRF hyF hyR
    have hpre' : p ∈ fr (.K j) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    rw [hz₀]
    rw [hz₀] at hfF
    exact FWOrder.k2x hfF p (fr_oadd_of_left hpreF hyF hkeep hpre')
  · rw [List.mem_singleton] at hs'
    subst hs'
    exact absurd (hRe ▸ hps) hpL

/-- 床の引数：目標 `Ξ_j(q)` で `validR` が偽なら `X = q + 1` -/
theorem floor_eq_succ_xi {j : Nat} {q X : Tm} (ht : WNF (.Psi .zero (.Xi j q) X)) (hs : isSucc X = true)
    (hv : validR (.Xi j q) (pred X) = false) : X = succT q := by
  have hP := ht.psi
  have hXF := hP.aF
  have hqF : WNF q := hP.piF.xi.2.1
  have hqX : Lt q X := by
    rcases inC_xi_iff.mp hP.Cpi with h | ⟨-, h⟩
    · exact absurd h (Lt.irrefl _)
    · exact h
  have hpF : WNF (pred X) := wnf_pred hXF
  have e := succT_pred hXF hs
  have h1 : Le q (pred X) := le_of_lt_succT hqF hpF (by rw [e]; exact hqX)
  have h2 : ¬ Lt q (pred X) := fun h => by
    have : validR (.Xi j q) (pred X) = true := validR_of (fun q' hq => by cases hq; exact h)
    rw [this] at hv; cases hv
  rcases h1 with h | h
  · rw [← e, ← h]
  · exact absurd h h2

/-- 後者の引数の残りの形（`SuccResid7c` の第 1 形で、種が最後の加数の `K_j` についての前線にあるもの） -/
def SuccResid7d (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ (isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid14Or` で、残りの形を `SuccResid7d` に狭めたもの -/
def SuccResid15Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsBigNot π X → InsBigKNot π X → SuccResid7d m π X →
    KeptOr m π X

theorem succResid14Or_of (h : SuccResid15Or) : SuccResid14Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik hr
  apply h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbig, he, hcar, hnc⟩ | h2 | h3 | h4
  · by_cases hpL : p ∈ fr (.K j) (lastT (info q).sums)
    · exact Or.inl ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbig, hpL, he, hcar, hnc⟩
    · exfalso
      have hX := floor_eq_succ_xi hRF hs hv
      subst hX
      have hp := (maxL_frt hRF hP).2.1
      exact hl (ltB_iff.mpr (xi_pre_lt_first hRF hqs hp hpL))
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves195 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid15Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves194 hI hD hS hSA hSD hSI hFL (succResid14Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
