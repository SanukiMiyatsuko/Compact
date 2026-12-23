import Compact.FS.LadKeepFr58

/-!
# 前線の保存（59）：種を運ばないかもしれない対角化のうち、共終数が K の素の近似

`DiagRes` の素の近似の型（`startCut`・`canonK`・外に足す型でない）で共終数が `K_n` なら、
生成は種を外に足さない型（`Ξ`・添字）で、0 番目は `g.ap(pre ⊕ (c # R[p]))`。`BigKeepKAt R`（`ξ = p`）で種の前線を運ぶ。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- `DiagRes` から共終数 `K` の素の近似を除いたもの -/
def DiagResB (ceil p : Tm) (s : SeqD) : Prop :=
  ∃ g pre R r c σ, r.dom = .big σ ∧ ltB σ ceil = false ∧ (r = (info R).seq ∧ WNF R) ∧
    (seedOut g = false → R = .one ∨ R.size < ceil.size) ∧
    ((s = .app ceil g pre R r p c ∧ startCut ceil σ g pre R r c p = false ∧ canonK σ g pre R = false ∧
        outsideMode ceil σ g pre R = false ∧ seedOut g = false ∧ ∀ n, σ ≠ .K n) ∨
      (s = .shift (.app ceil g pre R r p c) ∧ canonK σ g pre R = true ∧
        ∃ τ, g.tgt? = some τ ∧ WNF τ ∧ Chain ceil τ ∧
          ∃ X rest, WNF X ∧ summands X = pre ++ R :: rest ∧ inC X X τ = true))

theorem diagResB_of {m : Nat} {ceil p : Tm} {s : SeqD} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hcF : WNF ceil) (hpF : WNF p) (hpc : Lt p ceil) (hKc : Lt (.K m) ceil) (h : DiagRes ceil p s) :
    Carries m p s ∨ DiagResB ceil p s := by
  obtain ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, e⟩ := h
  rcases e with ⟨rfl, hsc, hk, ho, hres⟩ | e
  · by_cases hK : ∃ n, σ = .K n
    · obtain ⟨n, rfl⟩ := hK
      have hso : seedOut g = false := by
        cases g with
        | psi0 π' =>
          exfalso
          simp only [canonK, outsideMode] at hk ho
          rw [ho] at hk; cases hk
        | mahlo ζ π' =>
          exfalso
          simp only [canonK, outsideMode] at hk ho
          rw [ho] at hk; cases hk
        | xi j => rfl
        | idx κ γ => rfl
      obtain ⟨rfl, hRF⟩ := hR
      have hdR : dom R = .big (.K n) := hd
      have hσF := dom_big_wnf hRF hdR
      have hle : Le ceil (.K n) := le_of_not_ltY hσF hcF fun h' => by rw [ltB_iff.mpr h'] at hl; cases hl
      have hKmn : Lt (.K m) (.K n) := lt_of_lt_of_leY (WNF.K' hm) hcF hσF hKc hle
      have hpK : Lt p (.K n) := lt_of_lt_of_leY hpF hcF hσF hpc hle
      have hdA : (SeqD.app ceil g pre R (info R).seq p c).dom = .omega := by simp [SeqD.dom, hd, hl]
      have hsN : seedN ceil (.K n) g pre R (info R).seq c p = p := by simp [seedN, hsc]
      have hg0 : gam ceil (.K n) g pre R (info R).seq c p 0 = p := by
        simp only [gam, hk, ho, Bool.false_eq_true, if_false]
      have hnat : (SeqD.app ceil g pre R (info R).seq p c).nat 0 =
          g.ap (combine g pre c .zero ((info R).seq.big p)) := by
        rw [app_nat_bigS hd hl 0 (Or.inl hsc), hsN, hg0]
        unfold argOf
        simp only [hk, ho, hso, Bool.false_eq_true, if_false, Bool.false_and]
      left
      intro hK f hf
      rw [first_of_nat hdA, hnat] at hK ⊢
      exact fr_ap g hK (fr_combine_x g pre c .zero (hBK R m n p hm hRF hdR hKmn hpF hpK f (Or.inr hf)))
    · have hso : seedOut g = false := by
        rcases hres with ⟨n, e⟩ | h'
        · exact absurd ⟨n, e⟩ hK
        · exact h'
      exact Or.inr ⟨g, pre, R, r, c, σ, hd, hl, hR, hS,
        Or.inl ⟨rfl, hsc, hk, ho, hso, fun n e => hK ⟨n, e⟩⟩⟩
  · exact Or.inr ⟨g, pre, R, r, c, σ, hd, hl, hR, hS, Or.inr e⟩

/-- `LimResid5` の対角の形を `DiagResB` に狭めたもの -/
def LimResid6 (m : Nat) (π X : Tm) : Prop :=
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagResB π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ p s, maxL (frB π X) = some p ∧ idxOK π p = true ∧ DeadInfo π X p ∧
      mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s ∧
      (info (.Psi .zero π X)).seq = s ∧
      ¬ (∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p))

/-- 葉：極限の引数で `LimResid6` の形では前線が保たれる -/
def LimResid6Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid6 m π X → KeptFr m (.Psi .zero π X)

theorem limResid5Kept_of (hBK : ∀ L, BigKeepKAt L) (h : LimResid6Kept) : LimResid5Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  rcases hr with ⟨p, hp, hfi, he, hdg, hnc⟩ | hr | hr
  · have hXF := hRF.psi.aF
    have hπF := hRF.psi.piF
    have hKF : WNF (.K m) := WNF.K' hm
    have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
    have hpF : WNF p := WNF.of_mem_subs hXF (fr_spec hpX).1
    have hKπ : Lt (.K m) π :=
      lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
    rcases diag_carries_or (m := m) hdg with hc | hdr
    · exact absurd hc hnc
    rcases diagResB_of hm hBK hπF hpF (fr_spec hpX).2 hKπ hdr with hc | hdr
    · exact absurd hc hnc
    · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inl ⟨p, hp, hfi, he, hdr, hnc⟩)
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inr (Or.inl hr))
  · exact h m π X hm hRF hd hX hs hRK hR0 (Or.inr (Or.inr hr))

theorem ladderLB_of_leaves179 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid2Kept) (hLR : LimResid6Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves178 hI hD hS hSA hSD hSI hFL hLS (limResid5Kept_of (bigKeepK_of_21 hBK) hLR) hB hBK hFM

/-- 目標 `Ξ_j(q)`（`q` 極限）の族の列に種 `p` を入れたものは種を運ぶか、対角化 -/
theorem xi_fam_carries_or (m : Nat) {j : Nat} {q p : Tm} (hρ : WNF (.Xi j q)) (hq1 : q ≠ .one) (hqs : ¬ isSucc q = true)
    (hl : ¬ ltB p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
      .zero .one).first = true)
    (hne : ¬ (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
      .zero .one).first = p) :
    Carries m p (famSeq (info (.Xi j q)).fam (.Xi j q) (some p)) ∨
      DiagSeed (.Xi j q) p (famSeq (info (.Xi j q)).fam (.Xi j q) (some p)) := by
  have hqF : WNF q := hρ.xi.2.1
  rw [info_fam_xi]
  have e1 : ∀ P, famSeq (.xi j q (info q).sums) (.Xi j q) P = mahloVK j q (info q).sums (.Xi j q) P :=
    fun P => by unfold famSeq; rfl
  rw [e1]
  unfold mahloVK
  rw [if_neg hq1, if_neg hqs]
  dsimp only
  rw [if_neg hl, if_neg hne]
  cases hsp : splitGtD p (info q).sums with
  | none => exact Or.inl carries_tower
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    dsimp only
    obtain ⟨hr, ⟨rest, hsum⟩, -⟩ := splitGtD_sums hqF ⟨[], by simp⟩ hsp
    have hRm : R ∈ summands q := by rw [hsum]; simp
    have hRF := (summands_WNF _ hqF R hRm).1
    cases hmk : mkApp (.Xi j q) (.xi j) pre R r p .zero with
    | none => exact Or.inl carries_tower
    | some s =>
      dsimp only
      refine mkApp_carries_or hmk ⟨hr, hRF⟩ (fun _ => Or.inr ?_) (fun τ h => by cases h)
      have h1 := size_le_of_mem_subs (mem_subs_of_mem_summands hRm)
      simp only [Tm.size]
      omega

/-- `SuccResid2` の Ξ の形を、対角化（`DiagResB`）と前線が種に入らない場合に分けたもの -/
def SuccResid3 (m : Nat) (π X : Tm) : Prop :=
  (∃ j q p, π = .Xi j q ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagResB π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ j q p, π = .Xi j q ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：後者の引数で `SuccResid3` の形では前線が保たれる -/
def SuccResid3Kept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccResid3 m π X →
    KeptFr m (.Psi .zero π X)

theorem succResid2Kept_of (hBK : ∀ L, BigKeepKAt L) (h : SuccResid3Kept) : SuccResid2Kept := by
  intro m π X hm hRF hd hs hRK hR0 hr
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, he, hnc⟩ | hr
  · by_cases hc : Carries m p (info (.Psi .zero (.Xi j q) X)).seq
    · exact h m _ X hm hRF hd hs hRK hR0 (Or.inr (Or.inl ⟨j, q, p, rfl, hP, he, hc, fun hsub => hnc ⟨hc, hsub⟩⟩))
    · have hρ := hRF.psi.piF
      have hKF : WNF (.K m) := WNF.K' hm
      have hpm := (maxL_frt hRF hP).2.1
      have hpF : WNF p := hρ.of_mem_subs (fr_spec hpm).1
      have hKπ : Lt (.K m) (.Xi j q) :=
        lt_of_le_of_ltY hKF hRF hρ (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
      have hne := fun e => sx1_false hρ hqs hP e
      rcases xi_fam_carries_or m hρ hq1 hqs hl hne with hc' | hdg
      · rw [← he] at hc'; exact absurd hc' hc
      rw [← he] at hdg
      rcases diag_carries_or (m := m) hdg with hc' | hdr
      · exact absurd hc' hc
      rcases diagResB_of hm hBK hρ hpF (fr_spec hpm).2 hKπ hdr with hc' | hdr
      · exact absurd hc' hc
      · exact h m _ X hm hRF hd hs hRK hR0 (Or.inl ⟨j, q, p, rfl, hP, he, hdr, hc⟩)
  · exact h m π X hm hRF hd hs hRK hR0 (Or.inr (Or.inr hr))

theorem ladderLB_of_leaves180 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid3Kept) (hLR : LimResid6Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves179 hI hD hS hSA hSD hSI hFL (succResid2Kept_of (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
