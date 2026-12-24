import Compact.FS.LadKeepFr88

/-!
# 崩壊の性質による、目標 `κ` と引数 `γ` の大きさ

床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ+1)`（`ζ` 極限）で、種 `p` が基本列の 0 番目 `Ψ^A_κ(γ)` 以上なら、
* `m(κ) < κ` は起きない：`m(κ) ∈ C(γ, Ψ^A_κ(γ))` なので崩壊の性質で `m(κ) < Ψ^A_κ(γ) ≤ p ≤ ζ < m(κ)`。
* `γ < κ` は起きない：`γ ∈ C(γ, Ψ^A_κ(γ))` なので `γ < Ψ^A_κ(γ) ≤ p ≤ ζ ≤ γ`。

したがって後者の引数の葉の第 3 形で、γ が後者の塞がった挿入の枝では、添字の生成の条件の最初の 2 つは成り立ち、
残るのは `validR κ (γ - 1)` が偽の場合だけ。
-/

namespace RTKA.Fund
open RTKA RTKA.W Tm

/-- `m(κ) < κ` なら `m(κ) < Ψ^A_κ(γ)`（崩壊の性質） -/
theorem mi_lt_psi {A κ γ : Tm} (hfF : WNF (.Psi A κ γ)) (hlt : Lt (mi κ) κ) : Lt (mi κ) (.Psi A κ γ) := by
  have hP := hfF.psi
  have hC : inC κ γ (.Psi A κ γ) = true := inC_tgt_of_k2t hfF (FWOrder.k2t hfF)
  have hκF := hP.piF
  have hnl : ¬ Lt κ (.Psi A κ γ) := Lt.asymmY hfF hκF (lt_psi_targetY hfF)
  rcases hP.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ', κ', b, rfl, -⟩
  · exact coll_psiY hfF _ WNF.one (inC_one _ _) hlt
  · rcases inC_xi_iff.mp hC with h | ⟨hq, -⟩
    · exact absurd h hnl
    · exact coll_psiY hfF q hκF.xi.2.1 hq hlt
  · rcases inC_psi_iff.mp hC with h | ⟨-, hs, -, -⟩
    · exact absurd h hnl
    · exact coll_psiY hfF ζ' hκF.psi.xiF hs hlt

/-- `γ < κ` なら `γ < Ψ^A_κ(γ)`（崩壊の性質） -/
theorem arg_lt_psiC {A κ γ : Tm} (hfF : WNF (.Psi A κ γ)) (hlt : Lt γ κ) : Lt γ (.Psi A κ γ) :=
  coll_psiY hfF γ hfF.psi.aF (inC_arg_of_k2 hfF (FWOrder.k2 hfF)) hlt

/-- 床で種が 0 番目以上なら、`κ ≤ m(κ)` かつ `κ ≤ γ` -/
theorem floor_ge_tgt {ζ κ γ X p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hζ0 : ζ ≠ .zero)
    (hs : ¬ isSucc ζ = true) (hpF : WNF p) (hpζ : Le p ζ)
    (hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true) :
    ¬ Lt (mi κ) κ ∧ ¬ Lt γ κ := by
  obtain ⟨A, hfe, hfF, -⟩ := psi_key ht hζ0 hs hge
  have hρ := ht.psi.piF
  have hP := hρ.psi
  have hζF := hP.xiF
  have hγF := hP.aF
  have hκF := hP.piF
  rw [hfe] at hge
  have hfp : Le (.Psi A κ γ) p := le_of_not_ltY hpF hfF (fun h => hge (ltB_iff.mpr h))
  have hfζ : Le (.Psi A κ γ) ζ := le_transY hfF hpF hζF hfp hpζ
  have hmF : WNF (mi κ) := by
    rcases hP.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ', κ', b, rfl, -⟩
    · exact WNF.one
    · exact hκF.xi.2.1
    · exact hκF.psi.xiF
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := mi_lt_psi hfF h
    have h2 : Lt (mi κ) ζ := lt_of_lt_of_leY hmF hfF hζF h1 hfζ
    exact Lt.asymmY hmF hζF h2 hP.mlt
  · have h1 := arg_lt_psiC hfF h
    have h2 : Lt γ ζ := lt_of_lt_of_leY hγF hfF hζF h1 hfζ
    exact not_lt_of_leY hζF hγF (le_of_ne_gtY hζF hγF hP.le) h2

/-- 後者の引数の残りの形（`SuccResid7l` の第 3 形で、γ が後者の塞がった挿入の枝は `validR κ (γ - 1)` が偽） -/
def SuccResid7m (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      ¬ lev p < j ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ lev p < lev κ ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
        mkApp π (.psi0 κ) pre R r p .zero ≠ none) ∧
      (¬ ltB p (lastT (info γ).sums) = true → (lastS (info γ).sums).dom ≠ .one →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠ none) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega → ∀ c,
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero c)) ∧
      ¬ (isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom = .one → (leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = true → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        ∀ σ, dom (lastT (info γ).sums) = .big σ → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom ≠ .one → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom = .one → validR κ (pred γ) = false) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid24Or` で、残りの形を `SuccResid7m` に狭めたもの -/
def SuccResid25Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7m m π X → KeptOr m π X

theorem succResid24Or_of (h : SuccResid25Or) : SuccResid24Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hNo, hmk, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · apply h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
    refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hNo, ?_, hmk, he, hcar, hnc⟩))
    intro t hsg hlt hok hd1
    cases hvv : validR κ (pred γ) with
    | false => rfl
    | true =>
      exfalso
      have hPρ := hRF.psi.piF.psi
      have hκF := hPρ.piF
      have hζF := hPρ.xiF
      have hγF := hPρ.aF
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
      have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
      have hpζ : Le p ζ := le_transY hpF hLζF hζF (le_last_of_fr hκF hLζF hpF hpL) (summand_le hζF hζL)
      have hge0 : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by
        unfold s0Of; rw [mkApp_idx_zero]; exact hl
      obtain ⟨hmk', hγk⟩ := floor_ge_tgt hRF hζ0 hzs hpF hpζ hge0
      have hmF : WNF (mi κ) := by
        rcases hPρ.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ', κ', b, rfl, -⟩
        · exact WNF.one
        · exact hκF.xi.2.1
        · exact hκF.psi.xiF
      have h1 : leB κ (mOfT κ) = true := by
        rw [mOfT_tgt hPρ.tgt]; exact le_leB (le_of_not_ltY hmF hκF hmk')
      -- γ は後者
      have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
      have hLm : lastT (info γ).sums ∈ summands γ := by rw [summands_pre_last hγ0]; simp
      obtain ⟨hLF, hLp⟩ := summands_WNF _ hγF _ hLm
      have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
      have hdL : dom (lastT (info γ).sums) = .one := by rw [hlast] at hd1; exact hd1
      have hL1 : lastT (info γ).sums = .one := by
        have := (dom_eq_one_iff hLF).mp hdL
        rw [isSucc_principal hLp] at this
        simpa using this
      have hγs : isSucc γ = true := by
        unfold isSucc; rw [summands_pre_last hγ0, hL1]; simp
      have hpγF := wnf_pred hγF
      have e := succT_pred hγF hγs
      have hκ1 : κ ≠ .one := by
        rcases hPρ.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ', κ', b, rfl, -⟩ <;> intro e' <;> cases e'
      have h2 : leB κ (pred γ) = true := by
        apply le_leB
        rcases le_of_not_ltY hγF hκF hγk with e' | h'
        · exact absurd (e'.trans e.symm).symm (succT_ne_principal (pred γ) hPρ.tgt.principal hκ1)
        · rw [← e] at h'
          exact le_of_lt_succT hκF hpγF h'
      exact hD1 t hsg hlt hok hd1 (by rw [h1, h2, hvv]; rfl)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr (Or.inr h4)))

theorem ladderLB_of_leaves205 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid25Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves204 hI hD hS hSA hSD hSI hFL (succResid24Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
