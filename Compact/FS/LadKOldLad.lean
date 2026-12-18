import Compact.FS.LadXiLev

/-! 旧方式の K の対角化（`kOld`：近似が `K_m⁺` 以上）の一般形。`R` の列は `K_m` に共終で、旧方式の塔に沿った内側の梯子を
持つ（`KOldLad`）。背骨（`PSpine`、前線は `Ξ_m(K_m⁺)` 未満）の場合（`kOldLad_psp`）と、背骨の上の `Ξ` 型の段
（`R = Ψ^0_{Ξ_n(q)}(q+1)`、`q = Q ⊕ R'`、`R[ζ] = Ξ_n(Q ⊕ (R'[ζ] + 1))`）の場合（`kOldLad_xi`）を示す。

* `KOld.tower_facts`：塔の元の形（`Ξ_m(K_m⁺)` か `virtK`）と底の梯子。
* `KOld.spine_lad`：任意の背骨の塔に沿った内側の梯子（`psp_facts` の一般化）。
* `lbi_diag_Kold_lad`・`lbi_seed_Kold_lad`・`lbi_seedM_Kold_lad`：`LadKOldP` の三つの定理の `KOldLad` 版。 -/

namespace RTKA.Fund

open Tm W

/-- 旧方式の K の塔に沿った内側の梯子と、列の項の形 -/
def KOldLad (m : Nat) (R : Tm) : Prop :=
  (∀ (X c P : Tm) (pre rest : List Tm), KOld m X c P pre rest R (info R).seq → ∀ k,
    LBI ((info R).seq.big (oT m pre (info R).seq c P k)) ((info R).seq.big (oT m pre (info R).seq c P (k + 1)))) ∧
  (∀ ζ, WNF ζ → isPrincipal ((info (.K m)).seq.big ζ) = true → isPrincipal ((info R).seq.big ζ) = true) ∧
  ((info R).seq.big .zero = .zero ∨ isPrincipal ((info R).seq.big .zero) = true) ∧
  (∀ s p a, Lt (.Psi s p a) (.K m) → (info R).seq.big .zero ≠ .Psi s p a)

namespace KOld

variable {m : Nat} {X c P : Tm} {pre rest : List Tm} {R : Tm}

/-- 旧方式の塔の元の形と底の梯子 -/
theorem tower_facts (H : KOld m X c P pre rest R (info R).seq) :
    (∀ k, (info (.K m)).seq.big (oT m pre (info R).seq c P (k + 1)) = oT m pre (info R).seq c P (k + 1)) ∧
    (∀ k, isPrincipal (oT m pre (info R).seq c P (k + 1)) = true) ∧
    (∀ k, ∃ B, oT m pre (info R).seq c P (k + 1) = .Xi m B) ∧
    (∀ k, LBI ((info (.K m)).seq.big (oT m pre (info R).seq c P k))
      ((info (.K m)).seq.big (oT m pre (info R).seq c P (k + 1)))) ∧
    (∀ k, (info (.K m)).seq.big (oT m pre (info R).seq c P k) = .zero ∨
      (isPrincipal ((info (.K m)).seq.big (oT m pre (info R).seq c P k)) = true ∧
        (info (.K m)).seq.big (oT m pre (info R).seq c P k) ≠ .one)) := by
  have hm := H.hm
  have hγF : ∀ k, WNF (oT m pre (info R).seq c P k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq c P k) (.K m) := fun k => (H.tower k).2
  have hγ1 : ∀ k, oT m pre (info R).seq c P (k + 1) = .Xi m (succK m) ∨
      oT m pre (info R).seq c P (k + 1) = virtK m k := by
    intro k
    rcases H.form (hγF k) (hγK k) with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hbx : ∀ k, (info (.K m)).seq.big (oT m pre (info R).seq c P (k + 1)) =
      oT m pre (info R).seq c P (k + 1) := by
    intro k
    show oadd (base (.K m)) _ = _
    rcases hγ1 k with e | e <;> rw [e]
    · exact oadd_base_xi (wnf_xiS hm)
    · exact oadd_base_xi (wnf_virtK hm k)
  have hp : ∀ k, isPrincipal (oT m pre (info R).seq c P (k + 1)) = true := by
    intro k
    rcases hγ1 k with e | e <;> rw [e] <;> rfl
  have hsh : ∀ k, ∃ B, oT m pre (info R).seq c P (k + 1) = .Xi m B := by
    intro k
    rcases hγ1 k with e | e
    · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  have e0 : (info (.K m)).seq.big (oT m pre (info R).seq c P 0) = base (.K m) := by
    show oadd (base (.K m)) .zero = base (.K m)
    exact oadd_zero _
  refine ⟨hbx, hp, hsh, fun k => ?_, fun k => ?_⟩
  · rw [hbx k]
    rcases k with _ | k
    · rw [e0]
      exact lbi_baseK hm (hγF 1) (hγK 1)
    · rw [hbx k, H.form2 k]
      rcases hγ1 k with e | e <;> rw [e]
      · exact lbi_xi_top_K hm (wnf_virtK hm (k + 1)) (virtK_lt_K hm (k + 1))
      · exact lbi_virtK hm k
  · cases k with
    | zero => rw [e0]; exact base_K_cases m
    | succ j =>
      obtain ⟨B, e⟩ := hsh j
      exact xi_big_cases (hbx j) e

/-- 任意の背骨（前線は `Ξ_m(K_m⁺)` 未満）の、旧方式の塔に沿った内側の梯子 -/
theorem spine_lad (H : KOld m X c P pre rest R (info R).seq) {R'' : Tm} (hsp : PSpine (.K m) R'') (hR''F : WNF R'')
    (hfr : ∀ f, f ∈ fr (.K m) R'' → Lt f (.Xi m (succK m))) :
    ∀ k, LBI ((info R'').seq.big (oT m pre (info R).seq c P k))
      ((info R'').seq.big (oT m pre (info R).seq c P (k + 1))) := by
  have hm := H.hm
  have hKF : WNF (.K m) := WNF.K' hm
  have hγF : ∀ k, WNF (oT m pre (info R).seq c P k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq c P k) (.K m) := fun k => (H.tower k).2
  obtain ⟨hbx, -, hsh, hL0, hξx⟩ := H.tower_facts
  intro k
  refine spine_lbiK (fun _ => True) (fun _ _ _ _ => trivial) hm (hγF k) (hγF (k + 1)) (H.mono k) (hγK (k + 1))
    (hbx k) (hsh k) (hL0 k) (hξx k) ?_ R'' hsp trivial hR''F fun f hf =>
      lt_of_lt_of_leY (hR''F.of_mem_subs (fr_spec hf).1) (wnf_xiS hm) (hγF (k + 1)) (hfr f hf) (H.xiS_le k)
  intro τ Y hsp' _ hRF'
  have hdom' := hsp'.domBigK
  obtain ⟨-, -, hKy, hyF, -, hRG'⟩ := psi_level_loK hRF' hdom' (hγF k) (hγK k)
  obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_loK hRF' hdom' (hγF (k + 1)) (hγK (k + 1))
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (oT m pre (info R).seq c P k))
    (tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | hρ
  · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
    exact Lt.asymmY hyF hρF h1 (hRG' _ (hγF k) (hγK k) ρ hρ hρR.ne hρR)
  · exact Lt.asymmY hyF hρF h1 (lt_transY hρF hKF hyF (H.xm_lt_K k ρ hρ hreg) hKy)

end KOld

/-- 背骨（前線は `Ξ_m(K_m⁺)` 未満）は旧方式の塔に沿った内側の梯子を持つ -/
theorem kOldLad_psp {m : Nat} {R : Tm} (hsp : PSpine (.K m) R) (hRF : WNF R)
    (hfr : ∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) : KOldLad m R :=
  ⟨fun _ _ _ _ _ H => H.spine_lad hsp hRF hfr, fun _ hW h => hsp.prin h hW, (psp_zero_facts hsp hRF).1,
    (psp_zero_facts hsp hRF).2⟩

/-- 旧方式の K の対角化（調整なし）で `R` が `K_m` に共終で旧方式の塔に沿った内側の梯子を持つ（`KOldLad`）ときの列の区間の下界 -/
theorem lbi_diag_Kold_lad {π X : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} {R : Tm} (hsum : summands X = pre ++ [R]) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hL : KOldLad m R) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hXF := ht.psi.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))).2
  have H : KOld m X .zero .zero pre [] R (info R).seq :=
    ⟨hm, hXF, hsum, hB, WNF.zero, WNF.zero,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq .zero .zero k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq .zero .zero k) (.K m) := fun k => (H.tower k).2
  have hLx := hL.1 _ _ _ _ _ H
  -- 共終性
  have hRC : SeqC R (info R).seq := seqC_all R hRF
  unfold SeqC at hRC
  rw [hrd] at hRC
  have hcof : ∀ c, WNF c → Lt c R → ∃ k, Lt c ((info R).seq.big (oT m pre (info R).seq .zero .zero k)) := by
    intro c hcF hcR
    obtain ⟨N, hN'⟩ := virt_bound hm (fr (.K m) c) fun f hf =>
      ⟨hcF.of_mem_subs (fr_spec hf).1, (fr_spec hf).2⟩
    refine ⟨N + 1 + 1, ?_⟩
    have e := H.form2 N
    refine hRC c _ hcF hcR (hγF _) (hγK _) (by rw [e]; exact Cl.of_xi (wnf_virtK hm _)) fun f hf => ?_
    rw [e]
    exact lt_transY (hcF.of_mem_subs (fr_spec hf).1) (wnf_virtK hm N) (wnf_virtK hm _) (hN' f hf)
      (virtK_mono hm N)
  -- 列の項は `Ψ^0_π(pre ⊕ R[γ_{n+i}])`
  have hval : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) ((info R).seq.big (oT m pre (info R).seq .zero .zero (n + i)))) := by
    intro n
    rw [he, shiftN_nat, app_shiftN_nat j (n + i) hrd hlt, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)),
      gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
    rw [zero_oadd (H.x_F _), nsum_zero _ (H.x_F _)]
  have hXe : X = oadd (ofSummands pre) R := eq_oadd_of_sum hXF hsum
  intro n
  refine lbi_psi_of_tside ht hd n (hval n) fun c hcF h1 h2 _ => ?_
  rw [hXe] at h2
  obtain ⟨c', hc'F, hxc', hc'R, hce, hge⟩ :=
    between_pre hN (H.x_F (n + i)) (H.hxR (hγF _) (hγK _)) hcF (Or.inr h1) h2
  have hxc : Lt ((info R).seq.big (oT m pre (info R).seq .zero .zero (n + i))) c' := by
    rcases hxc' with e | h
    · rw [hce, ← e] at h1
      exact absurd h1 (Lt.irrefl _)
    · exact h
  have hD := desc_of_tower (x := fun k => (info R).seq.big (oT m pre (info R).seq .zero .zero k))
    H.x_F H.x_mono hLx hcof (n + i) c' hc'F hxc hc'R
  rw [hce]
  exact desc_oadd_pre hpreN hD hc'F hge

/-- 後者の種つきの旧方式の K の対角化で `R` が `K_m` に共終で旧方式の塔に沿った内側の梯子を持つ（`KOldLad`）ときの列の区間の下界 -/
theorem lbi_seed_Kold_lad {π X : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X)))
    (hmi : mi π = .one) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hL : KOldLad m R)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero)
    (hgt : ∀ n, Lt (.Psi .zero π (pred X))
      ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [R]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hYF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hKR : Le (.K m) R := hRU.hσle
  have hPK : Lt (.Psi .zero π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hPR : Lt (.Psi .zero π (pred X)) R := lt_of_lt_of_leY hP hKF hRF hPK hKR
  have hπR : Le π R := Or.inr (lt_of_lt_of_leY hπF hKF hRF hπK hKR)
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN0.1 R (List.mem_append_right _ List.mem_cons_self)).2
  have H : KOld m (pred X) .zero (.Psi .zero π (pred X)) pre rest R (info R).seq :=
    ⟨hm, hYF, hsumY, hB, WNF.zero, hP,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) k) (.K m) := fun k => (H.tower k).2
  obtain ⟨hbx, hγp, -⟩ := H.tower_facts
  have hLx := hL.1 _ _ _ _ _ H
  have hxF := H.x_F
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  have hSY : Lt (succK m) (pred X) :=
    lt_of_lt_of_leY (WNF.succK hm) (wnf_oadd hpreF hRF) hYF H.hTgt hX'le
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) (.Psi .zero π (pred X)))) := by
    intro n
    rw [he, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)), gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi .zero π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psi hP hpreF hHC
  -- 列の項は `C(pred X, P)` に入るので、前線は種未満
  have hRC : inC R (pred X) (.Psi .zero π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hY0 : Lt .zero (pred X) := lt_of_le_of_ltY WNF.zero (WNF.succK hm) hYF (zero_le _) hSY
  have hγC : ∀ k, inC (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) k) (pred X)
      (.Psi .zero π (pred X)) = true := by
    intro k
    cases k with
    | zero => exact inC_zero _ _
    | succ k => exact H.inC_step hYF k hSY
  have hC : ∀ n, inC ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) (pred X)
      (.Psi .zero π (pred X)) = true := fun n =>
    hB.1.ub _ _ _ hYF hP (hγF n) (hγK n) hY0 (bigOK_none rfl) hRC (hγC n)
  have hfrx : ∀ n f, f ∈ fr π ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
      Lt f (.Psi .zero π (pred X)) := fun n => fr_lt_of_inC_psi hP (hxF n) (hC n)
  -- 加数の均質性
  have hr'p : ∀ n, isPrincipal ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1))) =
      true := fun n => hL.2.1 _ (hγF (n + 1)) (by rw [hbx n]; exact hγp n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
      Lt (.Psi .zero π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) →
        Lt u (.Psi .zero π (pred X)) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := (⟨hL.2.2.1, hL.2.2.2⟩ : _ ∧ _)
      exact split_single (hxF 0) hP h1 (h2 _ _ _ hPK)
    | succ n =>
      exact split_single (hxF _) hP (Or.inr (hr'p n)) fun e => by
        have := hgt n
        rw [e] at this
        exact Lt.irrefl _ this
  -- 降下列の仮定
  have hD : ∀ n W₁, WNF W₁ → Lt ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) W₁ →
      Le W₁ (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
        (.Psi .zero π (pred X))) →
      DescT ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hr'F := hxF (n + 1)
    have hPr' := hgt n
    have hns : nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
        (.Psi .zero π (pred X)) =
        oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1))) (.Psi .zero π (pred X)) := by
      rw [nsum_comm hr'F hP]
      exact nsum_eq_oadd_of_lt hP hr'F (hr'p n) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]; exact hPr'
    rw [hns] at h2
    have hLrP : LBI ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) n))
        (oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
          (.Psi .zero π (pred X))) := by
      intro w hw hw1 hw2
      by_cases hwr : Le w ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))
      · exact hLx n w hw hw1 hwr
      · have h3 := lbi_oadd hr'F (hr'p n) WNF.zero hP (fun s hs => by
            rw [summands_principal rfl, List.mem_singleton] at hs
            rw [hs]; exact Or.inr hPr') (lbi_zero _) w hw (by
              rw [oadd_zero]
              exact (le_of_not_ltY hw hr'F fun h => hwr (Or.inr h)).resolve_left fun e => hwr (Or.inl e.symm)) hw2
        rw [oadd_zero] at h3
        exact le_transY (hxF n) hr'F (fund_wnf hw WNF.zero) (Or.inr (H.x_mono n)) h3
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (wnf_oadd hr'F hP) hLrP h2)
  -- 本体
  have hI := seqI_dom_nat ht hd
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy']
  refine lbi_seed_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hgt n)) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPR hπR hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmi
  intro u hu hup h1 h2
  exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-- Mahlo 型の種つきの旧方式の K の対角化で `R` が `K_m` に共終で旧方式の塔に沿った内側の梯子を持つ（`KOldLad`）ときの列の区間の下界 -/
theorem lbi_seedM_Kold_lad {π X ξ : Tm} {m : Nat} {pre rest : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hP : WNF (.Psi ξ π (pred X)))
    (hξ0 : ξ ≠ .zero) (hmiξ : mi π = succT ξ) (hξπ : Lt ξ π) (hπ : ∀ c, π ≠ .Om c) (hsumY : summands (pred X) = pre ++ R :: rest) (hdR : dom R = .big (.K m))
    (hlt : ltB (.K m) π = false) (hold : kOld m pre R = true) (hL : KOldLad m R)
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero)
    (hgt : ∀ n, Lt (.Psi ξ π (pred X))
      ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hN0 : NFL (pre ++ R :: rest) := hsumY ▸ nfl_summands hYF
  have hN : NFL (pre ++ [R]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [R]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands (pred X) := by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hYF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hrd : (info R).seq.dom = .big (.K m) := hdR
  obtain ⟨hRU, -⟩ := seqI_dom_big hRF hdR
  have hKF : WNF (.K m) := hRU.hσF
  have hm : 1 ≤ m := hKF.k
  have hπK : Lt π (.K m) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt m)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hKR : Le (.K m) R := hRU.hσle
  have hPK : Lt (.Psi ξ π (pred X)) (.K m) := lt_transY hP hπF hKF (lt_psi_targetY hP) hπK
  have hPR : Lt (.Psi ξ π (pred X)) R := lt_of_lt_of_leY hP hKF hRF hPK hKR
  have hπR : Le π R := Or.inr (lt_of_lt_of_leY hπF hKF hRF hπK hKR)
  have hB : BigInv R (.K m) (info R).seq := by
    refine ⟨hRU, ?_⟩
    have h := seqI_all R hRF
    unfold SeqI at h
    rw [hrd] at h
    exact h.2.1 (hN0.1 R (List.mem_append_right _ List.mem_cons_self)).2
  have H : KOld m (pred X) .zero (.Psi ξ π (pred X)) pre rest R (info R).seq :=
    ⟨hm, hYF, hsumY, hB, WNF.zero, hP,
      le_of_ne_gtY (WNF.succK hm) (wnf_oadd hpreF hRF) (leB_iff.mp hold), dom_ne_succK hrd⟩
  have hγF : ∀ k, WNF (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) (.K m) := fun k => (H.tower k).2
  obtain ⟨hbx, hγp, -⟩ := H.tower_facts
  have hLx := hL.1 _ _ _ _ _ H
  have hxF := H.x_F
  have hX'le : Le (oadd (ofSummands pre) R) (pred X) := top_le hYF hsumY
  have hSY : Lt (succK m) (pred X) :=
    lt_of_lt_of_leY (WNF.succK hm) (wnf_oadd hpreF hRF) hYF H.hTgt hX'le
  -- 列の項
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre)
        (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X)))) := by
    intro n
    rw [he, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)), gam_old (Or.inl ⟨rfl, rfl⟩) hold, argOf_old (Or.inl ⟨rfl, rfl⟩) hold]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd .zero _) _)) = _
    rw [zero_oadd (hxF _)]
  -- `pre` の前線は種未満
  have hCY := inC_arg_psi hP
  have hHC : inC (ofSummands pre) (pred X) (.Psi ξ π (pred X)) = true :=
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hfrH := fr_lt_of_inC_psiG hP hpreF hHC
  -- 列の項は `C(pred X, P)` に入るので、前線は種未満
  have hRC : inC R (pred X) (.Psi ξ π (pred X)) = true := inC_of_mem_summands hYF hCY hRm
  have hY0 : Lt .zero (pred X) := lt_of_le_of_ltY WNF.zero (WNF.succK hm) hYF (zero_le _) hSY
  have hγC : ∀ k, inC (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) k) (pred X)
      (.Psi ξ π (pred X)) = true := by
    intro k
    cases k with
    | zero => exact inC_zero _ _
    | succ k => exact H.inC_step hYF k hSY
  have hC : ∀ n, inC ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (pred X)
      (.Psi ξ π (pred X)) = true := fun n =>
    hB.1.ub _ _ _ hYF hP (hγF n) (hγK n) hY0 (bigOK_none rfl) hRC (hγC n)
  have hfrx : ∀ n f, f ∈ fr π ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
      Lt f (.Psi ξ π (pred X)) := fun n => fr_lt_of_inC_psiG hP (hxF n) (hC n)
  -- 加数の均質性
  have hr'p : ∀ n, isPrincipal ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1))) =
      true := fun n => hL.2.1 _ (hγF (n + 1)) (by rw [hbx n]; exact hγp n)
  have hsplit : ∀ n, (∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
      Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) →
        Lt u (.Psi ξ π (pred X)) := by
    intro n
    cases n with
    | zero =>
      obtain ⟨h1, h2⟩ := (⟨hL.2.2.1, hL.2.2.2⟩ : _ ∧ _)
      exact split_single (hxF 0) hP h1 (h2 _ _ _ hPK)
    | succ n =>
      exact split_single (hxF _) hP (Or.inr (hr'p n)) fun e => by
        have := hgt n
        rw [e] at this
        exact Lt.irrefl _ this
  -- 降下列の仮定
  have hD : ∀ n W₁, WNF W₁ → Lt ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) W₁ →
      Le W₁ (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
        (.Psi ξ π (pred X))) →
      DescT ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hr'F := hxF (n + 1)
    have hPr' := hgt n
    have hns : nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
        (.Psi ξ π (pred X)) =
        oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1))) (.Psi ξ π (pred X)) := by
      rw [nsum_comm hr'F hP]
      exact nsum_eq_oadd_of_lt hP hr'F (hr'p n) fun u hu => by
        rw [summands_principal rfl, List.mem_singleton] at hu
        rw [hu]; exact hPr'
    rw [hns] at h2
    have hLrP : LBI ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n))
        (oadd ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
          (.Psi ξ π (pred X))) := by
      intro w hw hw1 hw2
      by_cases hwr : Le w ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))
      · exact hLx n w hw hw1 hwr
      · have h3 := lbi_oadd hr'F (hr'p n) WNF.zero hP (fun s hs => by
            rw [summands_principal rfl, List.mem_singleton] at hs
            rw [hs]; exact Or.inr hPr') (lbi_zero _) w hw (by
              rw [oadd_zero]
              exact (le_of_not_ltY hw hr'F fun h => hwr (Or.inr h)).resolve_left fun e => hwr (Or.inl e.symm)) hw2
        rw [oadd_zero] at h3
        exact le_transY (hxF n) hr'F (fund_wnf hw WNF.zero) (Or.inr (H.x_mono n)) h3
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1) (LBI.mono hW₁F (wnf_oadd hr'F hP) hLrP h2)
  -- 本体
  have hI := seqI_dom_nat ht hd
  have hXF' := ht.psi.aF
  have hc4 := idxC4_of_lt hP hξπ
  have hmiP := mi_lt_seed hP hξπ hmiξ
  have hfrP : fr π (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, lt_psi_targetY hP]
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy'] at hR
  have hxP := wnf_nsum (hxF n) hP
  have hfrA : ∀ f, f ∈ fr π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X)))) →
      Le f (.Psi ξ π (pred X)) := by
    intro f hf
    rcases mem_fr_oadd hpreF hxP hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF n) hP hf with hf | hf
      · exact Or.inr (hfrx n f hf)
      · rw [hfrP, List.mem_singleton] at hf
        exact Or.inl hf
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero π (oadd (ofSummands pre)
      (nsum ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) n)) (.Psi ξ π (pred X))))) :=
    FWOrder.k2 hyF _ (fr_oadd_of_right hpreF hxP (fr_nsum_of_right (hxF n) hP
      (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hP))))
  have hO := other_of_hMZ ht hd hπ n hy fun ζ c hk hζ hyk hAc hcX hfrc =>
    seedM_hM hP hyF hξπ hmiξ hfrA hPy ζ c hk hζ hyk hAc (by rwa [succT_pred hXF' hs]) hfrc
  rw [hy'] at hO
  rw [hy, hy']
  refine lbi_seedM_gen hP hN (hxF n) (hxF (n + 1)) (ne_zero_of_lt (hgt n)) (H.hxR (hγF n) (hγK n))
    (H.hxR (hγF (n + 1)) (hγK (n + 1))) hPR hπR hX'le hfrH (hfrx n)
    (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F ?_ hmiP hR hO
  intro u hu hup h1 h2
  exact seed_return_M ht hs hP hξ0 hmiξ hπ hc4 u hu hup h1 (lt_transY hu hyF ht h2 hyt)

/-! ### 葉の帰着 -/

/-! ### `Ξ` 型の段 -/

/-- 背骨の列の項の、上の `K_n`（`m < n`）についての前線：`R` の前線が `y` 未満で `η < y` なら `R[η]` の前線も `y` 未満
    （段の列の項が `K_n` 未満なら段そのものが `K_n` 未満。`K_n` より上の目標への崩壊は `K_n` より上） -/
theorem spine_fr_Kup {m n : Nat} {η y : Tm} (hm : 1 ≤ m) (hmn : m < n) (hηF : WNF η) (hηK : Lt η (.K m))
    (hyF : WNF y) (hηy : Lt η y) :
    ∀ R, PSpine (.K m) R → WNF R → (∀ f, f ∈ fr (.K n) R → Lt f y) →
      ∀ f, f ∈ fr (.K n) ((info R).seq.big η) → Lt f y := by
  have hn : 1 ≤ n := by omega
  have hKnF : WNF (.K n) := WNF.K' hn
  have hKF : WNF (.K m) := WNF.K' hm
  intro R hR
  induction hR with
  | base =>
    intro _ _ f hf
    rw [info_K_big] at hf
    rcases mem_fr_oadd (wnf_base_K m) hηF hf with h | h
    · rw [fr_base_K] at h
      cases h
    · exact lt_of_le_of_ltY (hηF.of_mem_subs (fr_spec h).1) hηF hyF (fr_leY hKnF hηF h) hηy
  | @psi τ Y R' Q hsum hπτ hdom hbig hR' ih =>
    intro hRF hfrR f hf
    have hYF := hRF.psi.aF
    have hτF := hRF.psi.piF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hx'F := (hR'U.good.1 η hηF hηK).1
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_loK hRF hdom hηF hηK
    rw [hbig η (by assumption)] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) ((info R').seq.big η))) (.K n)
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRK : Lt (.Psi .zero τ Y) (.K n) := by
        rcases triY hRF hKnF with h | h | h
        · exact h
        · exact absurd h (fun e => by cases e)
        · exfalso
          have hKτ : Lt (.K n) τ := lt_transY hKnF hRF hτF h (lt_psi_targetY hRF)
          exact Lt.asymmY hRηF hKnF hlt (coll_psiY hRηF _ hKnF (inC_K n _ _) hKτ)
      have hfR : Tm.Psi .zero τ Y ∈ fr (.K n) (.Psi .zero τ Y) := by
        simp only [fr, hRK, ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) (.K n) := fun h => hlt (lt_transY hRηF hRF hKnF hRηR h)
      have hfrY : ∀ f, f ∈ fr (.K n) Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrR f (by
          simp only [fr, hnR, ↓reduceIte, List.mem_append]
          exact Or.inl (Or.inr hf))
      · rcases mem_fr_oadd hQF hx'F hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · exact ih hR'F (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf
  | @om c c' Qc hsum hdom hbig hc ih =>
    intro hRF hfrR f hf
    have hcF := hRF.om.1
    have hN : NFL (Qc ++ [c']) := hsum ▸ nfl_summands hcF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hc'm : c' ∈ summands c := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hc'F : WNF c' := hcF.of_mem_subs (mem_subs_of_mem_summands hc'm)
    obtain ⟨hcU, -⟩ := seqI_dom_big hc'F hc.domBigK
    have hx'F := (hcU.good.1 η hηF hηK).1
    rw [hbig η] at hf
    have hf1 : f ∈ fr (.K n) (oadd (ofSummands Qc) ((info c').seq.big η)) := by
      have h : f ∈ fr (.K n) (succT (oadd (ofSummands Qc) ((info c').seq.big η))) := by simpa [fr, sc] using hf
      rwa [fr_succT] at h
    have hfrc : ∀ f, f ∈ fr (.K n) c → Lt f y := fun f hf' => hfrR f (by simpa [fr] using hf')
    rcases mem_fr_oadd hQF hx'F hf1 with hf | hf
    · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
      rw [summands_ofSummands Qc (nfl_principal hQN)] at hs
      exact hfrc f ((mem_fr_iff hcF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
    · exact ih hc'F (fun f hf' => hfrc f ((mem_fr_iff hcF).mpr ⟨_, hc'm, hf'⟩)) f hf
  | @psiA τ Y R' ca r Q T hsum hπτ hdom hr hrT hca hbig hR' ih =>
    intro hRF hfrR f hf
    have hYF := hRF.psi.aF
    have hτF := hRF.psi.piF
    have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hYF
    have hQN := nfl_append_left hN
    have hQF := wnf_ofSummands hQN
    have hR'm : R' ∈ summands Y := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    have hR'F : WNF R' := hYF.of_mem_subs (mem_subs_of_mem_summands hR'm)
    obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hR'.domBigK
    have hx'F := (hR'U.good.1 η hηF hηK).1
    obtain ⟨hcF, -, -⟩ := adjc_facts hτF hr hrT hca
    have hrF := wnf_of_argR hτF hr
    obtain ⟨-, -, -, hRηF, hRηR, -⟩ := psi_level_loK hRF hdom hηF hηK
    rw [hbig η] at hf hRηF hRηR
    by_cases hlt : Lt (.Psi .zero τ (oadd (ofSummands Q) (oadd ca ((info R').seq.big η)))) (.K n)
    · simp only [fr, hlt, ↓reduceIte, List.mem_singleton] at hf
      subst hf
      have hRK : Lt (.Psi .zero τ Y) (.K n) := by
        rcases triY hRF hKnF with h | h | h
        · exact h
        · exact absurd h (fun e => by cases e)
        · exfalso
          have hKτ : Lt (.K n) τ := lt_transY hKnF hRF hτF h (lt_psi_targetY hRF)
          exact Lt.asymmY hRηF hKnF hlt (coll_psiY hRηF _ hKnF (inC_K n _ _) hKτ)
      have hfR : Tm.Psi .zero τ Y ∈ fr (.K n) (.Psi .zero τ Y) := by
        simp only [fr, hRK, ↓reduceIte, List.mem_singleton]
      exact lt_transY hRηF hRF hyF hRηR (hfrR _ hfR)
    · have hnR : ¬ Lt (.Psi .zero τ Y) (.K n) := fun h => hlt (lt_transY hRηF hRF hKnF hRηR h)
      have hfrY : ∀ f, f ∈ fr (.K n) Y → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inr hf')
      have hfrτ : ∀ f, f ∈ fr (.K n) τ → Lt f y := fun f hf' => hfrR f (by
        simp only [fr, hnR, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inr hf'))
      simp only [fr, hlt, ↓reduceIte, List.mem_append] at hf
      rcases hf with (hf | hf) | hf
      · simp at hf
      · exact hfrτ f hf
      · rcases mem_fr_oadd hQF (wnf_oadd hcF hx'F) hf with hf | hf
        · obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hQF).mp hf
          rw [summands_ofSummands Q (nfl_principal hQN)] at hs
          exact hfrY f ((mem_fr_iff hYF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hs, hfs⟩)
        · rcases mem_fr_oadd hcF hx'F hf with hf | hf
          · have hτn : ¬ Lt τ (.K n) := fun h => hlt (lt_transY hRηF hτF hKnF (lt_psi_targetY hRηF) h)
            exact hfrτ f (fr_argR_sub hr hτn f (fr_adjc hrF hrT hca f hf))
          · exact ih hR'F (fun f hf' => hfrY f ((mem_fr_iff hYF).mpr ⟨R', hR'm, hf'⟩)) f hf

/-- 背骨の上の `Ξ` 型の段 `R = Ψ^0_{Ξ_n(q)}(q+1)`（`q = Q ⊕ R'`、`R[ζ] = Ξ_n(Q ⊕ (R'[ζ] + 1))`）は旧方式の塔に沿った
    内側の梯子を持つ（`lbi_xi_level`。前線は `Ξ_n(B)` の標準形の条件と `R` の隙間、正則項の性質は目標の不変量） -/
theorem kOldLad_xi {m n : Nat} {q R' : Tm} {Q : List Tm} (hRF : WNF (.Psi .zero (.Xi n q) (sc q)))
    (hdR : dom (.Psi .zero (.Xi n q) (sc q)) = .big (.K m)) (hsum : summands q = Q ++ [R'])
    (hseq : (info (.Psi .zero (.Xi n q) (sc q))).seq = .app (.Xi n q) (.xi n) Q R' (info R').seq .zero .one)
    (hsp : PSpine (.K m) R') (hfr : ∀ f, f ∈ fr (.K m) R' → Lt f (.Xi m (succK m))) :
    KOldLad m (.Psi .zero (.Xi n q) (sc q)) := by
  have hρF := hRF.psi.piF
  have hqF := hρF.xi.2.1
  have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hqF
  have hQN := nfl_append_left hN
  have hQF := wnf_ofSummands hQN
  have hR'm : R' ∈ summands q := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hR'F : WNF R' := hqF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  have hrd : (info R').seq.dom = .big (.K m) := hsp.domBigK
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hrd
  have hKF : WNF (.K m) := hR'U.hσF
  have hm : 1 ≤ m := hKF.k
  have hbig : ∀ ζ, WNF ζ → Lt ζ (.K m) → (info (.Psi .zero (.Xi n q) (sc q))).seq.big ζ =
      .Xi n (oadd (ofSummands Q) (succT ((info R').seq.big ζ))) := by
    intro ζ hζF hζK
    have hxF := (hR'U.good.1 ζ hζF hζK).1
    rw [hseq]
    show Tm.Xi n (oadd (ofSummands Q) (nsum .one (nsum .zero ((info R').seq.big ζ)))) = _
    rw [zero_nsum _ hxF, nsum_one_left hxF]
  refine ⟨fun X c P pre rest H k => ?_, fun ζ _ _ => by rw [hseq]; rfl, Or.inr (by rw [hseq]; rfl),
    fun s p a _ e => by rw [hseq] at e; simp only [SeqD.big, Gen.ap] at e; cases e⟩
  -- 塔
  have hγF : ∀ k, WNF (oT m pre (info (Tm.Psi .zero (.Xi n q) (sc q))).seq c P k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info (Tm.Psi .zero (.Xi n q) (sc q))).seq c P k) (.K m) := fun k => (H.tower k).2
  have hmono := H.mono
  have hxmK := H.xm_lt_K
  obtain ⟨hbx, hγp, hsh, -, -⟩ := H.tower_facts
  have hLR' := H.spine_lad hsp hR'F hfr
  obtain ⟨γ, hγe⟩ : ∃ γ : Nat → Tm, γ = oT m pre (info (Tm.Psi .zero (.Xi n q) (sc q))).seq c P := ⟨_, rfl⟩
  rw [← hγe] at hγF hγK hbx hγp hsh hLR' hmono hxmK ⊢
  have hxF := (hR'U.good.1 _ (hγF k) (hγK k)).1
  have hx'F := (hR'U.good.1 _ (hγF (k + 1)) (hγK (k + 1))).1
  have hx'R := (hR'U.good.1 _ (hγF (k + 1)) (hγK (k + 1))).2
  have hxR := (hR'U.good.1 _ (hγF k) (hγK k)).2
  have hxx' := hR'U.good.2 _ _ (hγF k) (hγF (k + 1)) (hmono k) (hγK (k + 1))
  have hx'p : isPrincipal ((info R').seq.big (γ (k + 1))) = true := hsp.prin (hζ := hγF (k + 1)) (by rw [hbx k]; exact hγp k)
  obtain ⟨hKR, -, hKy0, hyF0, -, hRG⟩ := psi_level_loK hRF hdR (hγF k) (hγK k)
  obtain ⟨-, -, -, hy'F0, hy'R, -⟩ := psi_level_loK hRF hdR (hγF (k + 1)) (hγK (k + 1))
  have hKy := hKy0
  have hyF := hyF0
  have hy'F := hy'F0
  rw [hbig _ (hγF k) (hγK k)] at hKy hyF
  rw [hbig _ (hγF (k + 1)) (hγK (k + 1))] at hy'F
  -- `m < n`
  have hρK : Lt (.K m) (.Xi n q) := lt_transY hKF hRF hρF hKR (lt_psi_targetY hRF)
  have hmn : m < n := by
    have h1 : ¬ (lev (.Xi n q) ≤ m) := fun h => Lt.asymmY hKF hρF hρK ((lt_K_iffY hρF hm).mpr h)
    simp only [lev] at h1
    omega
  have hn : 1 ≤ n := by omega
  have hKnF : WNF (.K n) := WNF.K' hn
  have hge := ge_of_last hN hR'F hx'F hx'R
  have hgex := ge_of_last hN hR'F hxF hxR
  have hN' : NFL (Q ++ [(info R').seq.big (γ (k + 1))]) :=
    nfl_append hQN (nfl_of_wnf_principal hx'F hx'p) fun a b ha hb => by
      have hb' : b = (info R').seq.big (γ (k + 1)) := by simpa using hb.symm
      subst hb'
      exact ne_gt_of_le (hge a (List.mem_of_getLast? ha) _
        (by rw [summands_principal hx'p]; exact List.mem_singleton.mpr rfl))
  -- `R` の `K_n` についての前線は `R[γ_k]` 未満
  have hfrR : ∀ f, f ∈ fr (.K n) R' → Lt f (.Xi n (oadd (ofSummands Q) (succT ((info R').seq.big (γ k))))) := by
    intro f hf
    have hfq : f ∈ fr (.K n) q := (mem_fr_iff hqF).mpr ⟨R', hR'm, hf⟩
    have hfρ : Lt f (.Xi n q) := FWOrder.k2x hρF f hfq
    have hfq' : f ∈ fr (.Xi n q) q :=
      fr_of_fr hKnF hρF (Or.inr ((lt_K_iffY hρF hn).mpr (by simp only [lev]; exact Nat.le_refl _))) hqF hfq hfρ
    have hfs : f ∈ fr (.Xi n q) (sc q) := by
      rw [show sc q = succT q from rfl, fr_succT]
      exact hfq'
    have hfR : Lt f (.Psi .zero (.Xi n q) (sc q)) := FWOrder.k2 hRF f hfs
    have hfsub : f ∈ subs (.Psi .zero (.Xi n q) (sc q)) := subs_psi_a (fr_spec hfs).1
    have := hRG _ (hγF k) (hγK k) f hfsub hfR.ne hfR
    rwa [hbig _ (hγF k) (hγK k)] at this
  rw [hbig _ (hγF k) (hγK k), hbig _ (hγF (k + 1)) (hγK (k + 1))]
  refine lbi_xi_level hyF hy'F hN' hxF hxx'
    (fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv hx'F (hLR' k) h2)) (fun f hf => ?_) ?_
  · -- 前線
    rcases mem_fr_oadd hQF (succT_WNF hx'F) hf with h | h
    · have hgs : ∀ s, s ∈ Q → ∀ u, u ∈ summands (succT ((info R').seq.big (γ k))) → Le u s := by
        intro s hs u hu
        rw [summands_succT] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hgex s hs u hu
        · rw [List.mem_singleton.mp hu]
          by_cases e : s = .one
          · exact Or.inl e.symm
          · exact Or.inr (one_lt_of_prin (hQN.1 s hs).1 (hQN.1 s hs).2 e)
      exact Or.inr (FWOrder.k2x hyF f (fr_oadd_of_pre hQN (succT_WNF hxF) hgs h))
    · rw [fr_succT] at h
      have hηy : Lt (γ (k + 1)) (.Xi n (oadd (ofSummands Q) (succT ((info R').seq.big (γ k))))) :=
        lt_transY (hγF (k + 1)) hKF hyF (hγK (k + 1)) hKy
      exact Or.inr (spine_fr_Kup hm hmn (hγF (k + 1)) (hγK (k + 1)) hyF hηy R' hsp hR'F hfrR f h)
  · -- 正則項の性質
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero (.Xi n q) (sc q)) ∨ ρ ∈ subs (γ k))
      (by rw [← hbig _ (hγF k) (hγK k)]; exact tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
    rw [← hbig _ (hγF k) (hγK k)] at h1
    rw [← hbig _ (hγF (k + 1)) (hγK (k + 1))] at h2
    rcases hρ with hρ | hρ
    · have hρR : Lt ρ (.Psi .zero (.Xi n q) (sc q)) := lt_of_le_of_ltY hρF hy'F0 hRF h2 hy'R
      exact Lt.asymmY hyF0 hρF h1 (hRG _ (hγF k) (hγK k) ρ hρ hρR.ne hρR)
    · exact Lt.asymmY hyF0 hρF h1 (lt_transY hρF hKF hyF0 (hxmK k ρ hρ hreg) hKy0)

/-! ### 添字型の段 -/

theorem mi_mem_subs {τ : Tm} (hτt : IsTgt τ) (h1 : mi τ ≠ .one) : mi τ ∈ subs τ := by
  rcases hτt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
  · exact absurd rfl h1
  · exact subs_xi (self_mem_subs q)
  · exact subs_psi_s (self_mem_subs ζ)

/-- 目標の Mahlo 添字の上限が目標未満なら、崩壊 `Ψ^0_τ(Y)` 未満 -/
theorem mi_lt_psi0 {τ Y : Tm} (hRF : WNF (.Psi .zero τ Y)) (hμτ : Lt (mi τ) τ) (hμ1 : mi τ ≠ .one) :
    Lt (mi τ) (.Psi .zero τ Y) := by
  have hτF := hRF.psi.piF
  have hYF := hRF.psi.aF
  have hμF : WNF (mi τ) := hτF.of_mem_subs (mi_mem_subs hRF.psi.tgt hμ1)
  have hC : inC (mi τ) Y (.Psi .zero τ Y) = true :=
    inC_of_fr_lt hμF hτF hRF hYF hYF (WFY.inC_of_ltY Y hμF hτF hμτ) (Or.inr (lt_psi_targetY hRF)) (Or.inl rfl)
      fun w hw => FWOrder.k2t hRF w (fr_mi_sub hRF.psi.tgt hw)
  exact coll_psiY hRF _ hμF hC hμτ

/-- 背骨の上の添字型の段 `R = Ψ^0_τ(Y)`（`m(τ) = Q ⊕ R'`、`R[ζ] = Ψ^{Q ⊕ R'[ζ]}_τ(Y')`、`m(τ) < τ`）は旧方式の塔に沿った
    内側の梯子を持つ（`lbi_idx`。添字は `m(τ)` 未満なので `R[γ_k]` 未満、正則項の性質は目標の不変量） -/
theorem kOldLad_idx {m : Nat} {τ Y Y' R' : Tm} {Q : List Tm} (hRF : WNF (.Psi .zero τ Y))
    (hdR : dom (.Psi .zero τ Y) = .big (.K m)) (hsum : summands (mi τ) = Q ++ [R'])
    (hseq : (info (.Psi .zero τ Y)).seq = .app τ (.idx τ Y') Q R' (info R').seq .zero .zero)
    (hμτ : Lt (mi τ) τ)
    (hsp : PSpine (.K m) R') (hfr : ∀ f, f ∈ fr (.K m) R' → Lt f (.Xi m (succK m))) :
    KOldLad m (.Psi .zero τ Y) := by
  have hτF := hRF.psi.piF
  have hτt := hRF.psi.tgt
  have hR'1 : R' ≠ .one := fun e => by
    rw [e] at hsp
    have h := hsp.domBigK
    simp [dom, info, SeqD.dom] at h
  have hμ1 : mi τ ≠ .one := fun e => by
    have hR'm : R' ∈ summands (mi τ) := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
    rw [e] at hR'm
    exact hR'1 (by simpa [summands] using hR'm)
  have hμs := mi_mem_subs hτt hμ1
  have hμF : WNF (mi τ) := hτF.of_mem_subs hμs
  have hN : NFL (Q ++ [R']) := hsum ▸ nfl_summands hμF
  have hQN := nfl_append_left hN
  have hQF := wnf_ofSummands hQN
  have hR'm : R' ∈ summands (mi τ) := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hR'F : WNF R' := hμF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  have hrd : (info R').seq.dom = .big (.K m) := hsp.domBigK
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hrd
  have hKF : WNF (.K m) := hR'U.hσF
  have hπ : ∀ c, τ ≠ .Om c := fun c e => by
    subst e
    exact hμ1 rfl
  have hbig : ∀ ζ, WNF ζ → Lt ζ (.K m) → (info (.Psi .zero τ Y)).seq.big ζ =
      .Psi (oadd (ofSummands Q) ((info R').seq.big ζ)) τ Y' := by
    intro ζ hζF hζK
    have hxF := (hR'U.good.1 ζ hζF hζK).1
    rw [hseq]
    show Tm.Psi (oadd (ofSummands Q) (nsum .zero (nsum .zero ((info R').seq.big ζ)))) τ Y' = _
    rw [zero_nsum _ hxF, zero_nsum _ hxF]
  have hμR := mi_lt_psi0 hRF hμτ hμ1
  have hL3 : ∀ s p a, Lt (.Psi s p a) (.K m) → (info (.Psi .zero τ Y)).seq.big .zero ≠ .Psi s p a := by
    intro s p a hlt e
    obtain ⟨-, -, hKy, hy0F, -, -⟩ := psi_level_loK hRF hdR WNF.zero (zero_lt (by intro h; cases h))
    rw [e] at hKy hy0F
    exact Lt.asymmY hKF hy0F hKy hlt
  refine ⟨fun X c P pre rest H k => ?_, fun ζ _ _ => by rw [hseq]; rfl, Or.inr (by rw [hseq]; rfl), hL3⟩
  -- 塔
  have hγF : ∀ k, WNF (oT m pre (info (Tm.Psi .zero τ Y)).seq c P k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (oT m pre (info (Tm.Psi .zero τ Y)).seq c P k) (.K m) := fun k => (H.tower k).2
  have hmono := H.mono
  have hxmK := H.xm_lt_K
  have hLR' := H.spine_lad hsp hR'F hfr
  obtain ⟨γ, hγe⟩ : ∃ γ : Nat → Tm, γ = oT m pre (info (Tm.Psi .zero τ Y)).seq c P := ⟨_, rfl⟩
  rw [← hγe] at hγF hγK hLR' hmono hxmK ⊢
  have hxF := (hR'U.good.1 _ (hγF k) (hγK k)).1
  have hx'F := (hR'U.good.1 _ (hγF (k + 1)) (hγK (k + 1))).1
  have hx'R := (hR'U.good.1 _ (hγF (k + 1)) (hγK (k + 1))).2
  have hxx' := hR'U.good.2 _ _ (hγF k) (hγF (k + 1)) (hmono k) (hγK (k + 1))
  obtain ⟨-, -, hKy0, hyF0, -, hRG⟩ := psi_level_loK hRF hdR (hγF k) (hγK k)
  obtain ⟨-, -, -, hy'F0, hy'R, -⟩ := psi_level_loK hRF hdR (hγF (k + 1)) (hγK (k + 1))
  have hyF := hyF0
  have hy'F := hy'F0
  rw [hbig _ (hγF k) (hγK k)] at hyF
  rw [hbig _ (hγF (k + 1)) (hγK (k + 1))] at hy'F
  have hz'F := wnf_oadd hQF hx'F
  have hzz' := oadd_lt_oadd hQF hxF hx'F hxx'
  have hz'μ : Lt (oadd (ofSummands Q) ((info R').seq.big (γ (k + 1)))) (mi τ) := hy'F.psi.mlt
  have hz'τ := lt_transY hz'F hμF hτF hz'μ hμτ
  -- `m(τ) < R[γ_k]`
  have hμy : Lt (mi τ) ((info (.Psi .zero τ Y)).seq.big (γ k)) :=
    hRG _ (hγF k) (hγK k) _ (subs_psi_p hμs) hμR.ne hμR
  rw [hbig _ (hγF k) (hγK k)] at hμy
  rw [hbig _ (hγF k) (hγK k), hbig _ (hγF (k + 1)) (hγK (k + 1))]
  refine lbi_idx hyF hy'F hπ hzz' hz'τ ?_ (fun d hdF hyd => WFY.inC_of_ltY Y' hz'F hdF
      (lt_transY hz'F hμF hdF hz'μ (lt_transY hμF hyF hdF hμy hyd)))
    (lbi_oadd_pre hQN hxF hx'F (Or.inr hxx') (ge_of_last hN hR'F hx'F hx'R) (hLR' k))
  -- 正則項の性質
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs (γ k))
    (by rw [← hbig _ (hγF k) (hγK k)]; exact tgtInv_big _ _) fun ρ hρ hρF hreg h1 h2 => ?_
  rw [← hbig _ (hγF k) (hγK k)] at h1
  rw [← hbig _ (hγF (k + 1)) (hγK (k + 1))] at h2
  rcases hρ with hρ | hρ
  · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F0 hRF h2 hy'R
    exact Lt.asymmY hyF0 hρF h1 (hRG _ (hγF k) (hγK k) ρ hρ hρR.ne hρR)
  · exact Lt.asymmY hyF0 hρF h1 (lt_transY hρF hKF hyF0 (hxmK k ρ hρ hreg) hKy0)

end RTKA.Fund
