import Compact.FS.LadVTailKsp

/-! `FloorXiLimRest8` の形の分類：種 `p` は `q` の最後の加数 `R` 自身か、`R` の前線（`K_m` について）の元の中にある。
後者で `R` が `K_m`・`K_m⁺`・`K_m` を底にした背骨なら `R[0]` も同じ前線の元を持つので矛盾。 -/

namespace RTKA.Fund

open Tm W

/-- 前線の持ち上げ：`R ≤ R'` なら `R` についての前線の元は `R'` についての前線の元か、その中にある -/
theorem fr_lift {R R' : Tm} :
    ∀ x, (∀ v, v ∈ subs x → Lt v R → Lt v R') →
      ∀ w, w ∈ fr R x → ∃ u, u ∈ fr R' x ∧ (w = u ∨ (¬ Lt u R ∧ w ∈ subs u)) := by
  intro x
  induction x with
  | zero | one | K _ => intro _ w h; simp [fr] at h
  | plus a b iha ihb =>
    intro hRR w h
    have iha := iha (fun v hv => hRR v (subs_plus_l hv))
    have ihb := ihb (fun v hv => hRR v (subs_plus_r hv))
    rw [fr, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨u, hu, e⟩ := iha w h
      exact ⟨u, by rw [fr, List.mem_append]; exact Or.inl hu, e⟩
    · obtain ⟨u, hu, e⟩ := ihb w h
      exact ⟨u, by rw [fr, List.mem_append]; exact Or.inr hu, e⟩
  | Om a iha =>
    intro hRR w h
    have iha := iha (fun v hv => hRR v (subs_om hv))
    rw [fr] at h
    obtain ⟨u, hu, e⟩ := iha w h
    exact ⟨u, by rw [fr]; exact hu, e⟩
  | Xi n a iha =>
    intro hRR w h
    have iha := iha (fun v hv => hRR v (subs_xi hv))
    by_cases h1 : Lt (.Xi n a) R
    · rw [fr, if_pos h1, List.mem_singleton] at h
      exact ⟨_, by rw [fr, if_pos (hRR _ (self_mem_subs _) h1)]; exact List.mem_singleton.mpr rfl, Or.inl h⟩
    · rw [fr, if_neg h1] at h
      by_cases h2 : Lt (.Xi n a) R'
      · exact ⟨_, by rw [fr, if_pos h2]; exact List.mem_singleton.mpr rfl,
          Or.inr ⟨h1, subs_xi (fr_spec h).1⟩⟩
      · obtain ⟨u, hu, e⟩ := iha w h
        exact ⟨u, by rw [fr, if_neg h2]; exact hu, e⟩
  | Psi s p a ihs ihp iha =>
    intro hRR w h
    have ihs := ihs (fun v hv => hRR v (subs_psi_s hv))
    have ihp := ihp (fun v hv => hRR v (subs_psi_p hv))
    have iha := iha (fun v hv => hRR v (subs_psi_a hv))
    by_cases h1 : Lt (.Psi s p a) R
    · rw [fr, if_pos h1, List.mem_singleton] at h
      exact ⟨_, by rw [fr, if_pos (hRR _ (self_mem_subs _) h1)]; exact List.mem_singleton.mpr rfl, Or.inl h⟩
    · rw [fr, if_neg h1] at h
      have hws : w ∈ subs (.Psi s p a) := by
        simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · exact subs_psi_s (fr_spec h).1
        · exact subs_psi_p (fr_spec h).1
        · exact subs_psi_a (fr_spec h).1
      by_cases h2 : Lt (.Psi s p a) R'
      · exact ⟨_, by rw [fr, if_pos h2]; exact List.mem_singleton.mpr rfl, Or.inr ⟨h1, hws⟩⟩
      · simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · obtain ⟨u, hu, e⟩ := ihs w h
          exact ⟨u, by rw [fr, if_neg h2]; simp only [List.mem_append]; exact Or.inl (Or.inl hu), e⟩
        · obtain ⟨u, hu, e⟩ := ihp w h
          exact ⟨u, by rw [fr, if_neg h2]; simp only [List.mem_append]; exact Or.inl (Or.inr hu), e⟩
        · obtain ⟨u, hu, e⟩ := iha w h
          exact ⟨u, by rw [fr, if_neg h2]; simp only [List.mem_append]; exact Or.inr hu, e⟩

/-- 底の場合で、最後でない加数の前線の元は最初の近似 `Ξ_m(q[0]+1)` 未満 -/
theorem floor_pre_fr_lt {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {s f : Tm} (hsm : s ∈ pre)
    (hf : f ∈ fr (.K m) s) : Lt f (.Xi m (succT (fund q .zero))) := by
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  obtain ⟨-, hsF1⟩ := s0_first_xi hρ hs
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hR0F : WNF (fund R .zero) := fund_wnf hRF WNF.zero
  have hq0 : fund q .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hqF hsum
  have hR0 : Lt (fund R .zero) R := fund_zero_lt hRF (by
    intro e
    have := (summands_WNF _ hqF R hRm).2
    rw [e] at this
    simp [isPrincipal] at this)
  refine FWOrder.k2x hsF1 f ?_
  rw [fr_succT, hq0]
  refine fr_oadd_of_left hpreF hR0F (fun s' hd r hs' hr => ?_)
    ((mem_fr_iff hpreF).mpr ⟨s, by rw [summands_ofSummands _ (nfl_principal hpreN)]; exact hsm, hf⟩)
  rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
  have hdm : hd ∈ summands (fund R .zero) := by rw [hr]; exact List.mem_cons_self
  have hdF := (summands_WNF _ hR0F hd hdm).1
  have hs'F := (hpreN.1 s' hs').1
  have hRs : Le R s' := le_of_ne_gtY hRF hs'F (le_of_nfl_append (rest := []) hN s' hs')
  exact leB_iff.mpr (cmp_ne_gt_of_le (le_transY hdF hRF hs'F
    (Or.inr (lt_of_le_of_ltY hdF hR0F hRF (summand_le hR0F hdm) hR0)) hRs))

/-- 底の種の挿入の種 `p` の分類：`p` は最後の加数 `R` 自身か、`R` は `K_m`・`K_m⁺`・`K_m` を底にした背骨のいずれでもなく、
    `R` の前線（`K_m` について）に最初の近似 `Ξ_m(q[0]+1)` 以上の元がある -/
theorem floor_ins_classify {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {p : Tm}
    (hp : maxL (frB (.Xi m q) (.Xi m q)) = some p) (hlt : Lt (s0X (.Xi m q) m q).first p) :
    (p = R ∧ p ∉ pre) ∨ (p ≠ R ∧ R ≠ .K m ∧ R ≠ succK m ∧ ¬ PSpine (.K m) R ∧
      ∃ u, u ∈ fr (.K m) R ∧ ¬ Lt u (s0X (.Xi m q) m q).first ∧
        (p = u ∨ (¬ Lt u (.Xi m q) ∧ p ∈ subs u))) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hqF := hρ.xi.2.1
  have hKF := WNF.K' hm
  have hρK : Lt (.Xi m q) (.K m) := (lt_K_iffY hρ hm).mpr (Nat.le_refl _)
  obtain ⟨hfirst, hsF1⟩ := s0_first_xi hρ hs
  rw [hfirst] at hlt ⊢
  have hpm : p ∈ fr (.Xi m q) q := by
    have := maxL_mem hp
    rw [frB_eq_fr, fr, if_neg (Lt.irrefl _)] at this
    exact this
  have hpF : WNF p := hqF.of_mem_subs (fr_spec hpm).1
  have hpq : Lt p (.Xi m q) := (fr_spec hpm).2
  obtain ⟨u, hu, hpu⟩ := fr_lift q (fun v hv h => lt_transY (hqF.of_mem_subs hv) hρ hKF h hρK) p hpm
  have huF : WNF u := hqF.of_mem_subs (fr_spec hu).1
  have hnu : ¬ Lt u (.Xi m (succT (fund q .zero))) := by
    intro h
    rcases hpu with e | ⟨h1, -⟩
    · subst e
      exact Lt.asymmY hsF1 hpF hlt h
    · exact h1 (lt_transY huF hsF1 hρ h (lt_transY hsF1 hpF hρ hlt hpq))
  -- `q[0]` の前線の元は最初の近似未満
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hR0F : WNF (fund R .zero) := fund_wnf hRF WNF.zero
  have hq0 : fund q .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hqF hsum
  have hgap0 : ∀ f, f ∈ fr (.K m) (fund q .zero) → Lt f (.Xi m (succT (fund q .zero))) := fun f hf =>
    FWOrder.k2x hsF1 f (by rw [fr_succT]; exact hf)
  have hfrR0 : ∀ f, f ∈ fr (.K m) (fund R .zero) → Lt f (.Xi m (succT (fund q .zero))) := fun f hf =>
    hgap0 f (by rw [hq0]; exact fr_oadd_of_right hpreF hR0F hf)
  obtain ⟨s, hsm, hus⟩ := (mem_fr_iff hqF).mp hu
  rw [hsum, List.mem_append, List.mem_singleton] at hsm
  rcases hsm with hsm | rfl
  · exact absurd (floor_pre_fr_lt ht hs hsum hsm hus) hnu
  · by_cases hpR : p = s
    · refine Or.inl ⟨hpR, fun hpp => Lt.asymmY hsF1 hpF hlt (floor_pre_fr_lt ht hs hsum hpp
        (mem_fr_self (fr_node hpm) (lt_transY hpF hρ hKF hpq hρK)))⟩
    refine Or.inr ⟨hpR, ?_, ?_, ?_, u, hus, hnu, hpu⟩
    · rintro rfl
      simp [fr] at hus
    · rintro rfl
      simp [succK, fr] at hus
    · intro hsp
      have hd := hsp.domBigK
      have h0 : fund s .zero = (info s).seq.big .zero := fund_big hd (zero_lt (by intro e; cases e))
      have := spine_fr_subK hKF (Or.inl rfl) WNF.zero (zero_lt (by intro e; cases e)) s hsp hRF u hus
      rw [← h0] at this
      exact hnu (hfrR0 u this)

/-- `q` の加数の並びが `pre ++ [R]` のとき、`R` 以上の加数は `pre` の元と `R` -/
theorem summand_ge_last {q : Tm} (hqF : WNF q) {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R])
    {x : Tm} (hx : x ∈ pre ++ [R]) : Le R x := by
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsum]; simp))
  rcases List.mem_append.mp hx with hx | hx
  · have hxF := (nfl_append_left hN).1 x hx |>.1
    exact le_of_ne_gtY hRF hxF (le_of_nfl_append (rest := []) hN x hx)
  · rw [List.mem_singleton] at hx
    exact Or.inl hx.symm

/-- 種が最後の加数より小さいとき、分割は最後の加数で行われる -/
theorem floor_split_lt {q p : Tm} (hqF : WNF q) {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R])
    {pre₂ : List Tm} {R₂ : Tm} {r₂ : SeqD} (hsp : splitGtD p (info q).sums = some (pre₂, R₂, r₂))
    (hpF : WNF p) (hpR : Lt p R) : R₂ = R ∧ pre₂ = pre := by
  obtain ⟨L, rest, hys, hL, -, -, hrest⟩ := splitGtD_spec hsp
  have hmap := congrArg (List.map Prod.fst) hys
  rw [info_sums_fst, List.map_append, List.map_cons, hL, hsum] at hmap
  cases rest with
  | nil =>
    obtain ⟨h1, h2⟩ := List.append_inj' hmap rfl
    simp at h2
    exact ⟨h2.symm, h1.symm⟩
  | cons x tl =>
    exfalso
    have hx : x.1 ∈ pre ++ [R] := by rw [hmap]; simp
    have hxF : WNF x.1 := hqF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsum]; exact hx))
    have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsum]; simp))
    have := hrest x tl rfl
    rw [ltB_iff.mpr (lt_of_lt_of_leY hpF hRF hxF hpR (summand_ge_last hqF hsum hx))] at this
    exact Bool.noConfusion this

/-- 種が最後の加数そのもの（重複なし）のとき、加数の並びは `pre₂ ++ [R₂, p]` -/
theorem floor_split_eq {q p : Tm} (hqF : WNF q) {pre : List Tm} (hsum : summands q = pre ++ [p])
    {pre₂ : List Tm} {R₂ : Tm} {r₂ : SeqD} (hsp : splitGtD p (info q).sums = some (pre₂, R₂, r₂))
    (hpp : p ∉ pre) : summands q = pre₂ ++ [R₂, p] := by
  obtain ⟨L, rest, hys, hL, hpR₂, -, hrest⟩ := splitGtD_spec hsp
  have hmap := congrArg (List.map Prod.fst) hys
  rw [info_sums_fst, List.map_append, List.map_cons, hL, hsum] at hmap
  cases rest with
  | nil =>
    exfalso
    obtain ⟨-, h2⟩ := List.append_inj' hmap rfl
    simp at h2
    rw [← h2] at hpR₂
    exact Lt.irrefl _ (ltB_iff.mp hpR₂)
  | cons x tl =>
    cases tl with
    | nil =>
      have hmap' : pre ++ [p] = (pre₂ ++ [R₂]) ++ [x.1] := by rw [hmap]; simp
      obtain ⟨-, h2⟩ := List.append_inj' hmap' rfl
      simp at h2
      rw [hsum, hmap, h2]
      simp
    | cons y tl' =>
      exfalso
      have hd := congrArg List.dropLast hmap
      rw [List.dropLast_concat] at hd
      have hx : x.1 ∈ pre := by
        rw [hd]
        simp [List.dropLast_append_of_ne_nil]
      have hxF : WNF x.1 := hqF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsum]; simp [hx]))
      have hpF : WNF p := hqF.of_mem_subs (mem_subs_of_mem_summands (by rw [hsum]; simp))
      have hle := summand_ge_last hqF hsum (List.mem_append_left _ hx)
      have hlt : Lt p x.1 := by
        rcases hle with e | h
        · exact absurd (e ▸ hx) hpp
        · exact h
      have := hrest x (y :: tl') rfl
      rw [ltB_iff.mpr hlt] at this
      exact Bool.noConfusion this

/-- 底の場合（`q` 極限）の残り：種 `p` が最後の加数そのもの（形の制限つき）か、最後の加数の奥にある -/
def FloorXiLimRest9 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p pre₂ R₂ r₂, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre₂, R₂, r₂) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      ((p = R ∧ summands q = pre₂ ++ [R₂, p] ∧
          (dom R₂ = .omega ∨ R₂ = .K m ∨ R₂ = succK m ∨ PSpine (.K m) R₂) ∧
          ¬ (∃ V, p = .Xi m V ∧ (dom R₂ = .omega ∨ R₂ = .K m ∨ (PSpine (.K m) R₂ ∧ Tm.Xi m V ∉ subs R₂)))) ∨
        (p ≠ R ∧ R ≠ .K m ∧ R ≠ succK m ∧ ¬ PSpine (.K m) R ∧
          ∃ u, u ∈ fr (.K m) R ∧ ¬ Lt u (s0X (.Xi m q) m q).first ∧
            (p = u ∨ (¬ Lt u (.Xi m q) ∧ p ∈ subs u)))) →
      LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest8_of (h : FloorXiLimRest9) : FloorXiLimRest8 := by
  intro m q pre R ht hs hsum hIH hd ⟨p, pre₂, R₂, r₂, hp, hlt, hsp, he, hx⟩
  refine h m q pre R ht hs hsum hIH hd p pre₂ R₂ r₂ hp hlt hsp he ?_
  rcases floor_ins_classify ht hs hsum hp hlt with ⟨rfl, hpp⟩ | hB
  · have hρ := ht.psi.piF
    have hqF := hρ.xi.2.1
    have hsum2 := floor_split_eq hqF hsum hsp hpp
    have hr₂ : r₂ = (info R₂).seq := by
      obtain ⟨L, rest, hys, -, -, -, -⟩ := splitGtD_spec hsp
      exact coh_sums q (R₂, r₂) (by rw [hys]; simp)
    subst hr₂
    obtain ⟨-, -, hpR₂, -, -⟩ := (splitGtD_spec hsp).choose_spec.choose_spec
    have hR₂m : R₂ ∈ summands q := by rw [hsum2]; simp
    have hR₂P := summands_WNF _ hqF R₂ hR₂m
    have hv : vTail (.Xi m q) m q p = .app (.Xi m q) (.xi m) pre₂ R₂ (info R₂).seq p .zero := by
      unfold vTail
      rw [hsp]
      dsimp only
      rw [mkApp_xi (Or.inr hpR₂)]
    have hdR : dom R₂ = .omega ∨ R₂ = .K m ∨ R₂ = succK m ∨ PSpine (.K m) R₂ := by
      by_cases hK : R₂ = .K m
      · exact Or.inr (Or.inl hK)
      by_cases hS : R₂ = succK m
      · exact Or.inr (Or.inr (Or.inl hS))
      cases e : dom R₂ with
      | zero =>
        rw [(dom_eq_zero_iff hR₂P.1).mp e] at hR₂P
        simp [isPrincipal] at hR₂P
      | one =>
        exfalso
        have h1 := (dom_eq_one_iff hR₂P.1).mp e
        rw [isSucc_principal hR₂P.2] at h1
        have : R₂ = .one := by simpa using h1
        exact hs (isSucc_of_one_mem hqF (this ▸ hR₂m))
      | omega => exact Or.inl rfl
      | big σ =>
        cases hl : ltB σ (.Xi m q) with
        | true =>
          exfalso
          rw [he, hv, app_dom_big_lt (show (info R₂).seq.dom = .big σ from e) hl] at hd
          cases hd
        | false =>
          exact Or.inr (Or.inr (Or.inr (ksp_of_summand hρ hR₂m hK hS e hl).2))
    refine Or.inl ⟨rfl, hsum2, hdR, ?_⟩
    rintro ⟨V, hpV, hc⟩
    exact hx ⟨V, hpV, hpV ▸ hsum2, hc⟩
  · exact Or.inr hB

/-- 全体の帰着（`FloorXiLimRest8` を種の位置で分けた後の 8 個の葉） -/
theorem ladderLB_of_leaves92 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest9) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves91 hI hD hS hSA hSD hSI (floorXiLimRest8_of hFL) hFM

end RTKA.Fund
