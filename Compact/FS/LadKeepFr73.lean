import Compact.FS.LadKeepFr72

/-!
# 前線の保存（73）：γ の最後の加数（分割の結果）への種の素の挿入の枝（葉 SuccResid10Or）
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 種 `p` が最後の加数未満なら、`p` での分割は最後の加数で起こる -/
theorem split_last_of_lt {γ p : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hγF : WNF γ) (hγ0 : γ ≠ .zero) (hpF : WNF p)
    (hsp : splitGtD p (info γ).sums = some (pre, R, r)) (hpL : Lt p (lastT (info γ).sums)) :
    summands γ = pre ++ [R] ∧ r = (info R).seq := by
  obtain ⟨L, rest, hys, hmap, -, -, hrest⟩ := splitGtD_spec hsp
  have hr : r = (info R).seq := coh_sums γ (R, r) (by rw [hys]; simp)
  refine ⟨?_, hr⟩
  have hsum := summands_pre_last hγ0
  cases hre : rest with
  | nil =>
    rw [hre] at hys
    rw [← info_sums_fst, hys]
    simp [hmap]
  | cons q tl =>
    exfalso
    have h1 := hrest q tl hre
    have hqm : q.1 ∈ summands γ := by
      rw [← info_sums_fst, hys, hre]; simp
    have hqF : WNF q.1 := hγF.of_mem_subs (mem_subs_of_mem_summands hqm)
    have hLF : WNF (lastT (info γ).sums) := hγF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsum]; simp))
    have hle : Le (lastT (info γ).sums) q.1 := summand_ge_last hγF hsum (by rw [← hsum]; exact hqm)
    have hlt : Lt p q.1 := lt_of_lt_of_leY hpF hLF hqF hpL hle
    rw [ltB_iff.mpr hlt] at h1
    cases h1

/-- 目標 `Ψ^ζ_κ(γ)` の床で、列が `γ` の最後の加数（分割の結果）への種 `p` の素の挿入 -/
def InsSplitForm (π X : Tm) : Prop :=
  ∃ ζ κ γ p pre R, π = .Psi ζ κ γ ∧ X = succT γ ∧ ζ ≠ .zero ∧ (∀ s, s ∈ summands ζ → s = p) ∧
    summands γ = pre ++ [R] ∧ Lt p R ∧ dom R = .omega ∧
    (info (.Psi .zero π X)).seq = .app π (.psi0 κ) pre R (info R).seq p .zero

theorem lostOK_insSplit {m : Nat} {π X : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hF : InsSplitForm π X) :
    ∀ n, LostOK n m π X := by
  obtain ⟨ζ, κ, γ, p, pre, R, rfl, rfl, hζ0, hall, hs, hpL, hLd, he⟩ := hF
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
      .Psi .zero κ (oadd (ofSummands (pre)) (nsum (oadd .zero ((info (R)).seq.nat k)) p)) := by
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
  have hL0' : Lt .zero (R) := lt_of_le_of_ltY WNF.zero hpF hLF (zero_le _) hpL
  refine frConcl_gstepT (τ := κ) (W := γ) (c := .zero) (P := p) ih hsz hm hKk hγF hs hLd WNF.zero hpF hL0' hpL
    (fun f h => by simp [fr] at h)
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


/-- `γ` の最後の加数への素の挿入の枝に入らないという仮定 -/
def InsNot (π X : Tm) : Prop :=
  ∀ ζ κ γ p, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true → maxL (frB π π) = some p →
    ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true →
    splitGtD p (info ζ).sums = none → p ∈ fr κ (lastT (info ζ).sums) →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) →
    ∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
    dom R = .omega → mkApp π (.psi0 κ) pre R r p .zero = some (.app π (.psi0 κ) pre R r p .zero) → False

/-- 葉：`SuccResid9Or` に、素の挿入の枝に入らないという仮定を足したもの -/
def SuccResid10Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → SuccResid7 m π X → KeptOr m π X

theorem succResid9Or_of (h : SuccResid10Or) : SuccResid9Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo _ hr
  by_cases hin : InsNot π X
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hr
  right
  simp only [InsNot, Classical.not_forall, Classical.not_imp] at hin
  obtain ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, he, pre, R, r, hsg, hlt, hRd, hm', -⟩ := hin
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
  exact lostOK_insSplit hm hRF hd hRK ⟨ζ, κ, γ, p, pre, R, rfl, rfl, hζ0, hall, hsγ, ltB_iff.mp hpR, hRd,
    he.trans hfam⟩

theorem ladderLB_of_leaves190 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid10Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves189 hI hD hS hSA hSD hSI hFL (succResid9Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
