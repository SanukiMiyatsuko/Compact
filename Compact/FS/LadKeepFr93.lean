import Compact.FS.LadKeepFr92

/-!
# 後者の引数の葉の第 3 形は全て処理済み

第 3 形（目標 Ψ、`ζ` の加数が全て種）では、γ への挿入は `p < L` の素の挿入だけが残り（塞がる枝・ずらしは除いた）、
その `mkApp` の結果は調整 `c`（`AdjHyp`）つきの `app`。`L` の共終数が `ω`・大きい（`K_n` 以外）・`K_n` の
それぞれは `InsCNot`・`InsBigNot`・`InsBigKNot` で除かれるので、第 3 形は起きない。
-/

namespace RTKA.Fund
open RTKA RTKA.W Tm

/-- 後者の引数の残りの形（`SuccResid7p` から第 3 形を除いたもの） -/
def SuccResid7q (m : Nat) (π X : Tm) : Prop :=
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
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid28Or` で、残りの形を `SuccResid7q` に狭めたもの -/
def SuccResid29Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7q m π X → KeptOr m π X

theorem succResid28Or_of (h : SuccResid29Or) : SuccResid28Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hNo, hVf, hIdx, hLt, hSh, hmk, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · exfalso
    obtain ⟨⟨pre, R, r⟩, hsg⟩ := hsome
    by_cases hlt : ltB p (lastT (info γ).sums) = true
    · have hρ := hRF.psi.piF
      have hPρ := hρ.psi
      have hκF := hPρ.piF
      have hζF := hPρ.xiF
      have hγF : WNF γ := hPρ.aF
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
      have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
      have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
      obtain ⟨hsγ, hr⟩ := split_last_of_lt hγF hγ0 hpF hsg (ltB_iff.mp hlt)
      subst hr
      obtain ⟨-, -, -, -, hpR, -, -⟩ := splitGtD_spec hsg
      have hpRl : Lt p R := ltB_iff.mp hpR
      have hRm : R ∈ summands γ := by rw [hsγ]; simp
      obtain ⟨hRF', hRp⟩ := summands_WNF _ hγF R hRm
      have hpp : isPrincipal p = true := by
        rcases fr_shape hpL with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩ <;> rfl
      have hp1 : p ≠ .one := by
        rcases fr_shape hpL with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩ <;> intro e <;> cases e
      have hR1 : R ≠ .one := fun e => by
        subst e
        exact Lt.asymmY WNF.one hpF (one_lt_of_prin hpF hpp hp1) hpRl
      have hR0' : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
      obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRF' hRp hR1
      obtain ⟨hx0F, hx0R⟩ := first_good (seqI_all R hRF') hd0 hd1
      have hw0 : WNF (.Psi .zero κ γ) := (mctx_chain (X := sc γ) (wnf_base_psi hρ hζ0) (.refl _)).hw0
      have hpκ : Lt p κ := (fr_spec hpL).2
      have hps : ¬ isSucc p = true := by rw [isSucc_principal hpp]; simpa using hp1
      have S : SeedHyp κ γ p R := ⟨hpF, hpRl, hpκ, hps⟩
      have hk : AdjHyp κ R (kAdj κ (.Psi ζ κ γ) (.psi0 κ) pre R (info R).seq) :=
        kAdj_spec hκF hR0' hRF' fun σ hσ => ⟨dom_big_wnf hRF' hσ, (seqI_dom_big hRF' hσ).1.hσle⟩
      obtain ⟨s, hm'⟩ := Option.ne_none_iff_exists'.mp (hins _ _ _ hsg hlt)
      obtain ⟨c, hAd, -, -, hs' | ⟨hs', -⟩⟩ := mkApp_psi (Or.inl ⟨rfl, rfl⟩) hw0 hsγ S hR1 hx0F hx0R hk hm'
      · obtain ⟨hs', -⟩ := hs'
        subst hs'
        cases hdR : dom R with
        | zero => exact hd0 hdR
        | one => exact hd1 hdR
        | omega => exact hic ζ κ γ p rfl hz1 hzs hP hl hsn hpL he _ _ _ hsg hlt hdR c hm'
        | big σ =>
          by_cases hK : ∃ n, σ = .K n
          · obtain ⟨n, rfl⟩ := hK
            exact hik ζ κ γ p rfl hz1 hzs hP hl hsn hpL he _ _ _ hsg hlt n hdR c hAd.hF hAd.hR hm'
          · exact hib ζ κ γ p rfl hz1 hzs hP hl hsn hpL he _ _ _ hsg hlt σ hdR (fun n e => hK ⟨n, e⟩) c
              hAd.hF hAd.hR hm'
      · subst hs'
        exact hSh _ _ _ hsg hlt c hm'
    · exact hLt _ hsg hlt
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves209 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid29Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves208 hI hD hS hSA hSD hSI hFL (succResid28Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
