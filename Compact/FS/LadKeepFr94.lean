import Compact.FS.LadKeepFr93

/-!
# 前線の保存（94）：添字の生成で `ζ` の分割の加数 `R'`（共終数 ω）に種 `p` を足す段
`R[k] = Ψ^{pre ⊕ (p # R'[k])}_κ(γ)` で落ちる種の前線の性質
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 添字の生成の `app`（`r` の共終数 ω）の各項 -/
theorem nat_app_idx_om {τ κ Y R P c : Tm} {pre : List Tm} {r : SeqD} (hd : r.dom = .omega) (k : Nat) :
    (SeqD.app τ (.idx κ Y) pre R r P c).nat k = .Psi (oadd (ofSummands pre) (nsum c (nsum P (r.nat k)))) κ Y := by
  show (match r.dom with
    | .big σ => _
    | _ => Gen.ap (.idx κ Y) (combine (.idx κ Y) pre c P (r.nat k))) = _
  rw [hd]; rfl

/-- 目標 `Ψ^ζ_κ(γ)`、引数 `γ + 1` で、種 `p`（`ζ` の最後の加数の前線の点）の閉包が `ζ` の分割の加数 `R'`
    （共終数 ω）に `p` を足す添字の生成になるなら、落ちる種について前線の性質 -/
theorem keptOr_idxSplit {m : Nat} {ζ κ γ p R' : Tm} {pre' : List Tm} {r' s : SeqD} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m)) (hz1 : ζ ≠ .one) (hzs : ¬ isSucc ζ = true)
    (hl : ¬ ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).first = true)
    (hfe : ¬ (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).first = p)
    (hpL : p ∈ fr κ (lastT (info ζ).sums)) (hsplit : splitGtD p (info ζ).sums = some (pre', R', r'))
    (hRd : dom R' = .omega) (hmk : mkApp (.Psi ζ κ γ) (.idx κ γ) pre' R' r' p .zero = some s)
    (hseq : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p)) :
    KeptOr m (.Psi ζ κ γ) (succT γ) := by
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hRI := (seqI_dom_nat hRF hd).1.good
  have hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k) (.K m) := fun k =>
    not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
  have hπK' : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hζF : WNF ζ := hπF.psi.xiF
  have hκF : WNF κ := hπF.psi.piF
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have hKκ : Lt (.K m) κ := lt_transY hKF hπF hκF
    (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)) (lt_psi_targetY hπF)
  have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLF := (summands_WNF _ hζF _ hLm).1
  have hpζ : p ∈ fr κ ζ := (mem_fr_iff hζF).mpr ⟨_, hLm, hpL⟩
  have hpF : WNF p := WNF.of_mem_subs hζF (fr_spec hpζ).1
  obtain ⟨restL, hsumR, hrestp, hpR', hr'⟩ := split_rest_p hζF hζ0 hpF (le_last_of_fr hκF hLF hpF hpL) hsplit
  have hsc := mkApp_notgt rfl hmk
  rw [hr'] at hsc
  have e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = s := by
    rw [hseq, info_fam_psi]
    unfold famSeq
    unfold mahloSeq
    rw [if_neg hz1, if_neg hzs]
    dsimp only
    rw [mkApp_idx_zero]
    simp only [Option.getD_some]
    rw [if_neg hl, if_neg hfe, hsplit]
    dsimp only
    rw [hmk]
  rw [hsc] at e
  have hRm : R' ∈ summands ζ := by rw [hsumR]; simp
  obtain ⟨hR'F, -⟩ := summands_WNF _ hζF R' hRm
  have hnb : ∀ σ, (info R').seq.dom ≠ .big σ := fun σ e' => by
    have : (info R').seq.dom = .omega := hRd
    rw [this] at e'; cases e'
  refine Or.inr fun n ih hn p' hp' hpR hp0 => ?_
  have hsz : sizeOf R' ≤ n := by
    have := sizeOf_summand R' ζ hRm
    simp only [Tm.Psi.sizeOf_spec] at hn; omega
  have hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k =
      .Psi (oadd (ofSummands pre') (nsum p ((info R').seq.nat k))) κ γ := fun k => by
    rw [e, app_nat_of_not_big hnb k]
    show Tm.Psi (oadd (ofSummands pre') (nsum .zero (nsum p ((info R').seq.nat k)))) κ γ = _
    rw [zero_nsum _ (wnf_nsum hpF ((seqI_dom_nat hR'F hRd).1.good k).1)]
  have hPζ : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) ζ := fun f hf => by
    by_cases hpK : Lt p (.K m)
    · have hfp : f = p := by
        have := hf
        rcases fr_shape hpζ with ⟨a, b, rfl⟩ | ⟨a, b, c', rfl⟩
        · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
        · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
      subst hfp
      exact fr_of_fr hκF hKF (Or.inr hKκ) hζF hpζ hpK
    · exact fr_trans_K hm hκF (Or.inr hKκ) hζF hpζ hf
  exact frConcl_istepP ih hsz hm hRK hKk hπK' hζF (fun f hf => by rw [fr_succT] at hf; exact hf) hsumR hRd
    (fun x hx f hf => by rw [hrestp x hx] at hf; exact hf) hpF hpR' hPζ hst hp' hp0

/-- `SuccResid7q` の第 2 形から、`ζ` の分割の加数（共終数 ω）への添字の生成の場合を除いたもの -/
def SuccResid7r (m : Nat) (π X : Tm) : Prop :=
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
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∧
      ¬ (¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ pre' R' r' s, splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .omega ∧
          mkApp π (.idx κ γ) pre' R' r' p .zero = some s)) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid29Or` で、残りの形を `SuccResid7r` に狭めたもの -/
def SuccResid30Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7r m π X → KeptOr m π X

theorem succResid29Or_of (h : SuccResid30Or) : SuccResid29Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbg, hsn, hpL, hlev, hsg, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · by_cases hc : ¬ (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
        (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ pre' R' r' s, splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .omega ∧
          mkApp (.Psi ζ κ γ) (.idx κ γ) pre' R' r' p .zero = some s
    · obtain ⟨hfe, pre', R', r', s, hsplit, hRd, hmk⟩ := hc
      have hXe := floor_eq_succ_psi hRF hs hv
      subst hXe
      exact keptOr_idxSplit hm hRF hd hRK hz1 hzs hl hfe hpL hsplit hRd hmk he
    · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
        (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbg, hsn, hpL, hlev, hsg, he, hcar, hnc, hc⟩))
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves210 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid30Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves209 hI hD hS hSA hSD hSI hFL (succResid29Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
