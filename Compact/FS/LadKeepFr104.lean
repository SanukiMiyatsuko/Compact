import Compact.FS.LadKeepFr103

/-!
# 前線の保存（104）：極限の引数で族の閉包になる形（`LimResid9`）は起きない。
引数の加数は、種そのものか、`π` の引数の下限の加数で、その前線は `π` の前線を通って種の前線に入る
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 共通の前置きのあとで `R ≤ rt`、かつ `a < X` なら、`rt` の先頭の加数は `R` -/
theorem head_eq_of_le_tail {X a rt R : Tm} {pre L : List Tm} (hXF : WNF X) (haF : WNF a) (hRF : WNF R)
    (hrtF : WNF rt) (hRp : isPrincipal R = true) (hX : summands X = pre ++ R :: L)
    (ha : summands a = pre ++ summands rt) (hle : Le R rt) (hlt : Lt a X) : ∃ t, summands rt = R :: t := by
  have hsR : summands R = [R] := summands_principal hRp
  cases hrt : summands rt with
  | nil =>
    exfalso
    rcases hle with e | h
    · rw [← e, hsR] at hrt; cases hrt
    · unfold Lt at h
      rw [cmp_eq, hsR, hrt] at h
      simp [cmpList] at h
  | cons h t =>
    refine ⟨t, ?_⟩
    rcases hle with e | hl
    · rw [← e, hsR] at hrt
      cases hrt
      rfl
    · have hl' := hl
      unfold Lt at hl'
      rw [cmp_eq, hsR, hrt] at hl'
      have hhm : h ∈ summands rt := by rw [hrt]; simp
      obtain ⟨hhF, hhp⟩ := summands_WNF _ hrtF h hhm
      cases e : cmpP R h with
      | eq =>
        have hc : cmp R h = .eq := by rw [cmp_principal hRp hhp]; exact e
        rw [FWOrder.eq hRF hhF hc]
      | lt =>
        exfalso
        have hXa : Lt X a := by
          unfold Lt
          rw [cmp_eq, hX, ha, hrt, cmpList_append_same, cmpList_cons_cons_ne _ _ (by rw [e]; decide), e]
        exact Lt.asymmY haF hXF hlt hXa
      | gt =>
        exfalso
        rw [cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at hl'
        cases hl'

/-- 葉 `LimResid9Kept` は成り立つ（`LimResid9` の形では、引数の前線は種の前線に入るので仮定に反する） -/
theorem limResid9Kept_holds : LimResid9Kept := by
  intro m π X hm hRF hd hX hs hRK hR0 hr
  obtain ⟨p, hp, hdi, -, -, -, hnc⟩ := hr
  exfalso
  apply hnc
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := hXF.of_mem_subs (fr_spec hpX).1
  have hpπ : Lt p π := (fr_spec hpX).2
  have hlR : m < lev π := by
    have : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    simpa only [lev] using this
  obtain ⟨A, hyF, hmin, hyp⟩ := fam_minOver hRF hX hs hp hdi
  have hsub := fr_pi_sub_seed' hm hpF (fr_shape hpX) hyF hmin hyp hpπ hlR
  have hπK : ¬ Lt π (.K m) := fun h => by have := (lt_K_iffY hπF hm).mp h; omega
  have hlast := (famInfo_last hRF hX hs hp hdi).1
  have hpL : Le p (lastT (info X).sums) := Or.inl hlast.symm
  intro f hf
  obtain ⟨s, hsX, hfs⟩ := (mem_fr_iff hXF).mp hf
  rcases hdi.2.2 with hsn | hmk | ⟨pre', R', r', hsp, hmk, -⟩
  · rw [split_none_all_p hXF hX hpF hpL hsn s hsX] at hfs
    exact hfs
  · exact absurd hmk (mkApp_mahlo_ne_none hXF hX hRF.psi π p (lastS (info X).sums))
  · obtain ⟨restL, hsum, hrest, hpR, -⟩ := split_rest_p hXF hX hpF hpL hsp
    have hRm : R' ∈ summands X := by rw [hsum]; simp
    obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
    obtain ⟨a, rt, ha, hsa, hrtF, hle⟩ := mkApp_none_arg hπF rfl hpR hR'F hmk
    have haF := wnf_argR hπF ha
    have hlt := lt_argR hRF.psi ha
    obtain ⟨t, ht⟩ := head_eq_of_le_tail hXF haF hR'F hrtF hR'p hsum hsa hle hlt
    rw [hsum] at hsX
    rcases List.mem_append.mp hsX with hs1 | hs2
    · have hsa' : s ∈ summands a := by rw [hsa]; exact List.mem_append_left _ hs1
      exact hsub f (fr_argR_sub ha hπK f ((mem_fr_iff haF).mpr ⟨s, hsa', hfs⟩))
    · rcases List.mem_cons.mp hs2 with e | hs3
      · have hsa' : s ∈ summands a := by rw [hsa, ht, e]; simp
        exact hsub f (fr_argR_sub ha hπK f ((mem_fr_iff haF).mpr ⟨s, hsa', hfs⟩))
      · rw [hrest s hs3] at hfs
        exact hfs

/-- `LadderLB` への帰着（葉 220）：極限の引数の族の閉包の葉は片づいた -/
theorem ladderLB_of_leaves220 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves219 hI hD hS hSA hSD hSI hFL limResid9Kept_holds hB hBK hFM

end RTKA.Fund
