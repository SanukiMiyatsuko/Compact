import Compact.FS.LadKeepFr82

/-!
# 前線の保存（83）：γ の最後の加数（共終数 ω）への調整つきの挿入では落ちる種の性質が成り立つ（葉 SuccResid19Or）
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 共終数 `ω` の加数への `Ψ^0_κ` の生成の挿入（調整 0 から）の結果の `app` の調整は 0 か、`κ` の引数の下限の残りからの `adjC` -/
theorem mkApp_psi0_omega_c {ceil κ P c : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .omega)
    (h : mkApp ceil (.psi0 κ) pre R r P .zero = some (.app ceil (.psi0 κ) pre R r P c)) :
    c = .zero ∨ ∃ rr, tailRaw (argR? κ) pre = some rr ∧ ¬ leB R rr = true ∧
      c = oadd (adjC κ (fun c => combine (.psi0 κ) pre c P r.first) rr) .zero := by
  have hk : kAdj κ ceil (.psi0 κ) pre R r = .zero := by unfold kAdj; rw [hd]
  unfold mkApp at h
  simp only [Gen.tgt?] at h
  rw [hk] at h
  split at h
  · cases h
  · split at h
    · cases h; exact Or.inl rfl
    · rename_i rt hrt
      split at h
      · cases h
      · rename_i hle
        split at h
        · cases h; exact Or.inl rfl
        · split at h
          · cases h
          · cases h
            exact Or.inr ⟨rt, hrt, hle, rfl⟩

/-- 目標の引数の下限の前線は目標の前線 -/
theorem fr_argR_subK {m : Nat} {κ q : Tm} (hq : argR? κ = some q) (hκK : ¬ Lt κ (.K m)) :
    ∀ f, f ∈ fr (.K m) q → f ∈ fr (.K m) κ := by
  intro f hf
  cases κ with
  | Xi n a => cases hq; exact (mem_fr_xi_K hκK).mpr hf
  | Psi s k a => cases hq; exact (mem_fr_psi_K hκK).mpr (Or.inr (Or.inr hf))
  | _ => cases hq

/-- 挿入の調整 `c` の性質：整形、`R` 未満、前線は目標の前線 -/
theorem ins_c_facts {m : Nat} {ceil κ P c : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hκF : WNF κ)
    (hκK : ¬ Lt κ (.K m)) (hRF : WNF R) (hRp : isPrincipal R = true) (hR1 : R ≠ .one) (hd : r.dom = .omega)
    (h : mkApp ceil (.psi0 κ) pre R r P .zero = some (.app ceil (.psi0 κ) pre R r P c)) :
    WNF c ∧ Lt c R ∧ ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) κ := by
  have hR0 : R ≠ .zero := fun e => by subst e; cases hRp
  rcases mkApp_psi0_omega_c hd h with rfl | ⟨rt, hrt, hle, rfl⟩
  · exact ⟨WNF.zero, zero_lt hR0, fun f hf => by simp [fr] at hf⟩
  obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hκF hrt
  have hrtR : Lt rt R := by
    rcases triY hrtF hRF with h' | h' | h'
    · exact h'
    · exact absurd (le_leB (Or.inl h'.symm)) hle
    · exact absurd (le_leB (Or.inr h')) hle
  have hrte : ofSummands (summands rt) = rt := ofSummands_summands rt hrtF
  generalize ha : adjC κ (fun c => combine (.psi0 κ) pre c P r.first) rt = a
  have hca : (∃ k, a = ofSummands ((summands rt).take k)) ∨ a = succT (ofSummands (summands rt)) := by
    rcases adjC_spec κ (fun c => combine (.psi0 κ) pre c P r.first) rt with ⟨k, hk, -⟩ | hk
    · exact Or.inl ⟨k, ha ▸ hk⟩
    · right; rw [← ha, hk, hrte]; rfl
  obtain ⟨haF, -, -⟩ := adjc_facts hκF hq hsq hca
  rw [oadd_zero]
  refine ⟨haF, ?_, fun f hf => fr_argR_subK hq hκK f (fr_adjc (wnf_of_argR hκF hq) hsq hca f hf)⟩
  rcases hca with ⟨k, hk⟩ | hk
  · have hN : NFL (summands rt) := nfl_summands hrtF
    have hle' := (ofSummands_take_le hN k).2
    rw [hrte] at hle'
    rw [hk]
    exact lt_of_le_of_ltY (wnf_ofSummands (ofSummands_take_le hN k).1) hrtF hRF hle' hrtR
  · rw [hk, hrte]
    rcases succT_leY hrtF hRF hrtR with e | h'
    · exact absurd e (succT_ne_principal rt hRp hR1)
    · exact h'

theorem lostOK_insSplitC {m : Nat} {ζ κ γ p c R : Tm} {pre : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega) (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hζ0 : ζ ≠ .zero) (hall : ∀ s, s ∈ summands ζ → s = p) (hs : summands γ = pre ++ [R]) (hpL : Lt p R)
    (hLd : dom R = .omega) (hcF : WNF c) (hcR : Lt c R) (hcκ : ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) κ)
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.psi0 κ) pre R (info R).seq p c) :
    ∀ n, LostOK n m (.Psi ζ κ γ) (succT γ) := by
  intro n ih hn q hq _ hq0
  have hπF := hRF.psi.piF
  have hPπ := hπF.psi
  have hγF : WNF γ := hPπ.aF
  have hζF : WNF ζ := hPπ.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hLm : R ∈ summands γ := by rw [hs]; simp
  have hLF : WNF (R) := (summands_WNF _ hγF _ hLm).1
  have hpm : p ∈ summands ζ := by
    have h := summands_pre_last hζ0
    have hm' : lastT (info ζ).sums ∈ summands ζ := by rw [h]; simp
    rw [← hall _ hm']; exact hm'
  have hpF : WNF p := hζF.of_mem_subs (mem_subs_of_mem_summands hpm)
  have hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k =
      .Psi .zero κ (oadd (ofSummands (pre)) (nsum (oadd c ((info (R)).seq.nat k)) p)) := by
    intro k; rw [he]; exact nat_app_psi0 hLd k
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hRI := (seqI_dom_nat hRF hd).1.good
  have hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k) (.K m) := fun k =>
    not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hsz : sizeOf (R) ≤ n := by
    have := sizeOf_summand _ γ hLm
    simp only [Tm.Psi.sizeOf_spec] at hn; omega
  have hπR : ∀ f, f ∈ fr (.K m) (.Psi ζ κ γ) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) (succT γ)) :=
    fun f h => (mem_fr_psi0_K hRK).mpr (Or.inl h)
  have hfrp : ∀ f, f ∈ fr (.K m) ζ ↔ f ∈ fr (.K m) p := fr_iff_of_all_eq hζF hζ0 hall
  refine frConcl_gstepT (τ := κ) (W := γ) (c := c) (P := p) ih hsz hm hKk hγF hs hLd hcF hpF hcR hpL
    hcκ
    (fun f h => hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inl h))))
    (fun f h => hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inr h))))
    (fun f h => hπR f ((mem_fr_psi_K hπK).mpr (Or.inl ((hfrp f).mpr h)))) ?_ hst hq hq0
  intro f hf
  rcases (mem_fr_psi0_K hRK).mp hf with h | h
  · rcases (mem_fr_psi_K hπK).mp h with h | h | h
    · exact Or.inr (Or.inr ((hfrp f).mp h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [fr_succT] at h; exact Or.inr (Or.inl h)


/-- `γ` の最後の加数（共終数 `ω`）への挿入の枝（調整つき）に入らないという仮定 -/
def InsCNot (π X : Tm) : Prop :=
  ∀ ζ κ γ p, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true → maxL (frB π π) = some p →
    ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true →
    splitGtD p (info ζ).sums = none → p ∈ fr κ (lastT (info ζ).sums) →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) →
    ∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
    dom R = .omega → ∀ c, mkApp π (.psi0 κ) pre R r p .zero = some (.app π (.psi0 κ) pre R r p c) → False

/-- 葉：`SuccResid18Or` に、調整つきの挿入の枝に入らないという仮定を足したもの -/
def SuccResid19Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7g m π X → KeptOr m π X

theorem succResid18Or_of (h : SuccResid19Or) : SuccResid18Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hib hik hr
  by_cases hic : InsCNot π X
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  right
  simp only [InsCNot, Classical.not_forall, Classical.not_imp] at hic
  obtain ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, he, pre, R, r, hsg, hlt, hRd, c, hm', -⟩ := hic
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have ht := wnf_base_psi hρ hζ0
  have hne : (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p :=
    floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hzs p (maxL_frt ht hP).2.1
  have hge' : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).getD .none).first = true := by
    rw [mkApp_idx_zero]; exact hl
  have hc : (!ltB p (lastT (info γ).sums) && idxOK κ p) = false := by rw [hlt]; rfl
  have hfam := famSeq_psi_ins hz1 hzs hge' hne hsn hsg hc hm'
  have hX := floor_eq_succ_psi hRF hs hv
  subst hX
  have hγF : WNF γ := hPρ.aF
  have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
  have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
  have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
  obtain ⟨hsγ, hr⟩ := split_last_of_lt hγF hγ0 hpF hsg (ltB_iff.mp hlt)
  subst hr
  obtain ⟨-, -, -, -, hpR, -, -⟩ := splitGtD_spec hsg
  have hRm : R ∈ summands γ := by rw [hsγ]; simp
  obtain ⟨hRF', hRp⟩ := summands_WNF _ hγF R hRm
  have hR1 : R ≠ .one := fun e => by subst e; simp [dom, info, SeqD.dom] at hRd
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hρ hKF (lt_psi_targetY hRF) h)
  have hκK : ¬ Lt κ (.K m) := fun h => hπK (lt_transY hρ hκF hKF (lt_psi_targetY hρ) h)
  obtain ⟨hcF, hcR, hcκ⟩ := ins_c_facts (m := m) hκF hκK hRF' hRp hR1 hRd hm'
  exact lostOK_insSplitC hm hRF hd hRK hζ0 hall hsγ (ltB_iff.mp hpR) hRd hcF hcR hcκ (he.trans hfam)

theorem ladderLB_of_leaves199 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid19Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves198 hI hD hS hSA hSD hSI hFL (succResid18Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
