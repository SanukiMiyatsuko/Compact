import Compact.FS.LadSeedCore

/-! 種つきの近似の列（目標 `Ω_c`）の場合 `SeedCaseOm` の組み立て。

最後の加数 `R` が ω 型なら `lbi_seed_om` に大域的な仮定を渡す：

* 後者の種 `P = Ψ^0(X - 1)`：`X - 1 ∈ C(X - 1, P)` から `H`・`R[m]` の前線は `P` 未満、`H ⊕ R ≤ X - 1`。
* 極限の種 `P`（最大の前線）で `R` の後に加数がある場合：素の近似の 0 番目 `Ψ^0(V) < P` を使う。
  `X[0] ∈ C(V, Ψ^0(V))` から `H`・`R[m]` の前線は `Ψ^0(V)` 未満、`P` は最後の加数で、
  `P` の隙間から `V ≤ V_p`（`P = Ψ^0(V_p)`）。
* 極限の種で `R` が最後の加数の場合（`X = H ⊕ R`）の `H ⊕ R ≤ V_p` と `R[m]` の前線の評価は
  仮定 `SeedLim0Om` として受け取る。

`R` が big 型で共終数が `Ω_c` 未満なら列は big 型で自明。`Ω_c` 以上は仮定 `SeedBigCaseOm`。 -/

namespace RTKA.Fund

open Tm W

/-- 素の近似の 0 番目は `Ψ^0(V)` の形で、`X[0] ≤ V`・`X[0] ∈ C(V, Ψ^0(V))`・`V < X` -/
theorem plainOm_V {c X : Tm} (hw : WNF (.Psi .zero (.Om c) X)) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true) :
    ∃ V, (plainOm c X).first = .Psi .zero (.Om c) V ∧ WNF (.Psi .zero (.Om c) V) ∧
      Le (fund X .zero) V ∧ inC (fund X .zero) V (.Psi .zero (.Om c) V) = true ∧ Lt V X := by
  have hWF := hw.psi.aF
  have hπ := hw.psi.piF
  obtain ⟨pre, hpre_def⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R, R = lastT (info X).sums := ⟨_, rfl⟩
  have hr : lastS (info X).sums = (info R).seq := by rw [hR_def]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [R] := by rw [hpre_def, hR_def]; exact summands_pre_last hX0
  have hNs : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hWF
  have hRN := hNs.1 R (List.mem_append_right _ List.mem_cons_self)
  have hpreN := nfl_append_left hNs
  have hpreF := wnf_ofSummands hpreN
  have hR1 : R ≠ .one := by
    intro e
    apply hs
    show (summands X).getLast? == some one
    rw [hsum, e]
    simp
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  have hR0 : R ≠ .zero := fun e => by rw [e] at hRN; cases hRN.2
  have hk0 := kAdj_spec (ceil := .Om c) (g := .psi0 (.Om c)) (pre := pre) (r := (info R).seq) hπ hR0 hRN.1
    fun σ hd => ⟨(seqI_dom_big hRN.1 hd).1.hσF, (seqI_dom_big hRN.1 hd).1.hσle⟩
  generalize hk0e : kAdj (.Om c) (.Om c) (.psi0 (.Om c)) pre R (info R).seq = k0 at hk0
  obtain ⟨k', x, hx, hk', hxd⟩ := first_app_psi0 (.Om c) (.Om c) pre R (info R).seq .zero k0
  obtain ⟨hxF, hRx, hxC⟩ := first_x_spec hRN.1 hd0 hd1 hk0.hF WNF.zero hxd
  have hk'0 := first_adj_om hRN.1 hk0.hF hk'
  have hk'F : WNF k' := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hF
    · exact WNF.zero
  have hk'R : Lt k' R := by
    rcases hk'0 with rfl | rfl
    · exact hk0.hR
    · exact zero_lt hR0
  have hplain : plainOm c X = .app (.Om c) (.psi0 (.Om c)) pre R (info R).seq .zero k0 := by
    unfold plainOm
    rw [hr, ← hpre_def, ← hR_def, mkApp_om_plain, hk0e]
    rfl
  have hqF : WNF (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) := by
    obtain ⟨hfw, -⟩ := plain_first_wnf hw hX0 hs (mkApp_om_plain _ _ _ _ _)
    have e : (SeqD.app (.Om c) (.psi0 (.Om c)) (preT (info X).sums) (lastT (info X).sums)
        (lastS (info X).sums) .zero (kAdj (.Om c) (.Om c) (.psi0 (.Om c)) (preT (info X).sums)
          (lastT (info X).sums) (lastS (info X).sums))) = .app (.Om c) (.psi0 (.Om c)) pre R (info R).seq .zero k0 := by
      rw [hr, ← hpre_def, ← hR_def, hk0e]
    rw [e, hx] at hfw
    exact hfw
  have hkx : WNF (oadd k' x) := wnf_oadd hk'F hxF
  have hVe : combine (.psi0 (.Om c)) pre k' .zero x = oadd (ofSummands pre) (oadd k' x) := by
    show oadd (ofSummands pre) (nsum (oadd k' x) .zero) = _
    rw [nsum_zero _ hkx]
  -- `x < R`
  have hxR : Lt x R := first_x_lt hRN.1 hd0 hd1 hk0.hF WNF.zero hxd
  have hkxR : Lt (oadd k' x) R := oadd_lt_prin hk'F hxF hRN.2 hk'R hxR
  have hW0e := fund_of_summands_last pre hWF hsum
  have hfRF := fund_wnf hRN.1 WNF.zero
  -- `X[0] ≤ V` と `X[0] ∈ C(V, q)`
  have hle : Le (fund X .zero) (combine (.psi0 (.Om c)) pre k' .zero x) := by
    rw [hW0e, hVe]
    exact oadd_le_oadd hpreF hfRF hkx (le_transY hfRF hxF hkx hRx (le_oadd_right hk'F hxF))
  have hC : inC (fund X .zero) (combine (.psi0 (.Om c)) pre k' .zero x)
      (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) = true := by
    have hV := inC_arg_psi hqF
    have hV' : inC (oadd (ofSummands pre) (oadd k' x)) (combine (.psi0 (.Om c)) pre k' .zero x)
        (.Psi .zero (.Om c) (combine (.psi0 (.Om c)) pre k' .zero x)) = true := by
      rw [← hVe]; exact hV
    obtain ⟨h1, h2⟩ := inC_oadd_parts hNs hkx hkxR hV'
    have h3 : inC x _ _ = true := (inC_iff_summands hxF).mpr fun s hs => by
      refine inC_of_mem_summands hkx h2 ?_
      cases hsx : summands x with
      | nil => rw [hsx] at hs; cases hs
      | cons h t =>
        rw [summands_oadd hsx (nfl_principal (nfl_summands hk'F)) (nfl_principal (nfl_summands hxF))]
        exact List.mem_append_right _ (hsx ▸ hs)
    rw [hW0e]
    exact inC_oadd hpreF hfRF h1 (hxC _ _ hqF.psi.aF hqF h3)
  have hVW : Lt (combine (.psi0 (.Om c)) pre k' .zero x) X := by
    rw [hVe, eq_oadd_last hWF hsum]
    exact oadd_lt_oadd hpreF hkx hRN.1 hkxR
  exact ⟨_, by rw [hplain]; exact hx, hqF, hle, hC, hVW⟩

/-- `X = pre ⊕ λ` で `X[0] ∈ C(g, d)` なら `pre` の加数は `C(g, d)` に入る -/
theorem pre_inC {X g d lam : Tm} {pre : List Tm} (hXF : WNF X) (hsum : summands X = pre ++ [lam])
    (hC : inC (fund X .zero) g d = true) : ∀ s, s ∈ pre → inC s g d = true := by
  have hN : NFL (pre ++ lam :: []) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hlamN := hN.1 lam (List.mem_append_right _ List.mem_cons_self)
  have hlam0 : lam ≠ .zero := fun e => by rw [e] at hlamN; cases hlamN.2
  have hfl := fund_zero_lt hlamN.1 hlam0
  rw [fund_of_summands_last pre hXF hsum] at hC
  have h1 := (inC_oadd_parts hN (fund_wnf hlamN.1 WNF.zero) hfl hC).1
  intro s hs
  exact (inC_iff_summands hpreF).mp h1 s (by rw [summands_ofSummands _ (nfl_principal hpreN)]; exact hs)

/-- 極限の種で `R` が最後の加数の場合（`X = H ⊕ R`）の仮定：`H ⊕ R ≤ V_p` と `R[m]` の前線は種未満 -/
def SeedLim0Om : Prop :=
  ∀ c X H R Vp, WNF (.Psi .zero (.Om c) X) → ¬ isSucc X = true → summands X = H ++ [R] →
    maxL (frB (.Om c) X) = some (.Psi .zero (.Om c) Vp) →
    Lt (plainOm c X).first (.Psi .zero (.Om c) Vp) → Lt (.Psi .zero (.Om c) Vp) R → dom R = .omega →
    Le (oadd (ofSummands H) R) Vp ∧
      ∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) Vp)

/-- 種つきの対角化（最後の加数 `R` の共終数が `Ω_c` 以上）の場合の仮定 -/
def SeedBigCaseOm : Prop :=
  ∀ c X Y H R L P k σ, WNF (.Psi .zero (.Om c) X) →
    ((isSucc X = true ∧ Y = pred X ∧ P = .Psi .zero (.Om c) (pred X)) ∨
      (¬ isSucc X = true ∧ Y = X ∧ maxL (frB (.Om c) X) = some P ∧
        Lt (plainOm c X).first P)) →
    summands Y = H ++ R :: L → Lt P R → (∀ s, s ∈ L → Le s P) →
    dom R = .big σ → ltB σ (.Om c) = false →
    k = kAdj (.Om c) (.Om c) (.psi0 (.Om c)) H R (info R).seq →
    cs (.Om c) X = .app (.Om c) (.psi0 (.Om c)) H R (info R).seq P k →
    (∀ u, u ∈ subs (.Psi .zero (.Om c) X) → u ≠ .Psi .zero (.Om c) X → LadL (info u).seq) →
    LadL (cs (.Om c) X)

/-- 後者の種の大域的な仮定 -/
theorem seed_global_succ {c X R : Tm} {H L : List Tm} (ht : WNF (.Psi .zero (.Om c) X))
    (hs : isSucc X = true) (hsumY : summands (pred X) = H ++ R :: L) (hdR : dom R = .omega) :
    WNF (.Psi .zero (.Om c) (pred X)) ∧ summands X = H ++ R :: (L ++ [.one]) ∧
    Le (oadd (ofSummands H) R) (pred X) ∧
    (∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) (pred X))) ∧
    (∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) (pred X))) := by
  have hXF := ht.psi.aF
  have hq := wnf_psi_om_pred ht hs
  have hYF := wnf_pred hXF
  have hN : NFL (H ++ R :: L) := hsumY ▸ nfl_summands hYF
  have hN2 : NFL ((H ++ [R]) ++ L) := by simpa using hN
  have hHR : NFL (H ++ [R]) := nfl_append_left hN2
  have hLN : NFL L := nfl_append_right hN2
  have hHN : NFL H := nfl_append_left hHR
  have hHF := wnf_ofSummands hHN
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hCY := inC_arg_psi hq
  have hHC : inC (ofSummands H) (pred X) (.Psi .zero (.Om c) (pred X)) = true :=
    (inC_iff_summands hHF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hHN)] at hs'
      exact inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_left _ hs')
  have hRC : inC R (pred X) (.Psi .zero (.Om c) (pred X)) = true :=
    inC_of_mem_summands hYF hCY (by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self)
  refine ⟨hq, ?_, ?_, fr_lt_of_inC_psi hq hHF hHC, fun m => seq_fr_lt hq hRN.1 hdR hRC m⟩
  · have h1 := summands_eq_dropLast_one hs
    have h2 : summands (pred X) = (summands X).dropLast := by
      rw [summands_pred_sums hXF, List.map_dropLast, info_sums_fst]
    rw [h1, ← h2, hsumY]
    simp
  · have e1 := eq_oadd_of_summands hYF (show summands (pred X) = (H ++ [R]) ++ L by rw [hsumY]; simp)
    have e2 : ofSummands (H ++ [R]) = oadd (ofSummands H) R :=
      eq_oadd_last (wnf_ofSummands hHR) (summands_ofSummands _ (nfl_principal hHR))
    rw [e1, e2]
    exact le_oadd_left (wnf_oadd hHF hRN.1) (wnf_ofSummands hLN)

/-- 極限の種で `X = H ⊕ R` の場合の `H` の前線は種未満 -/
theorem seed_lim0_frH {c X R Vp : Tm} {H : List Tm} (ht : WNF (.Psi .zero (.Om c) X)) (hs : ¬ isSucc X = true)
    (hsumX : summands X = H ++ [R]) (hq : WNF (.Psi .zero (.Om c) Vp))
    (hfirst : Lt (plainOm c X).first (.Psi .zero (.Om c) Vp)) :
    ∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp) := by
  have hXF := ht.psi.aF
  have hX0 : X ≠ .zero := fun e => by rw [e] at hsumX; simp [summands] at hsumX
  obtain ⟨V, hVe, hqV, -, hCV, -⟩ := plainOm_V ht hX0 hs
  rw [hVe] at hfirst
  have hN : NFL (H ++ R :: []) := hsumX ▸ nfl_summands hXF
  have hHN : NFL H := nfl_append_left hN
  have hHF := wnf_ofSummands hHN
  have hCs := pre_inC hXF hsumX hCV
  have hHC : inC (ofSummands H) V (.Psi .zero (.Om c) V) = true :=
    (inC_iff_summands hHF).mpr fun s hs' => hCs s
      (by rw [summands_ofSummands _ (nfl_principal hHN)] at hs'; exact hs')
  intro f hf
  exact lt_transY (hHF.of_mem_subs (fr_spec hf).1) hqV hq (fr_lt_of_inC_psi hqV hHF hHC f hf) hfirst

/-- 極限の種（`R` の後に加数がある場合）の大域的な仮定 -/
theorem seed_global_lim {c X R Vp : Tm} {H L : List Tm} (ht : WNF (.Psi .zero (.Om c) X))
    (hs : ¬ isSucc X = true) (hsumX : summands X = H ++ R :: L) (hL0 : L ≠ []) (hdR : dom R = .omega)
    (hpm : Tm.Psi .zero (.Om c) Vp ∈ fr (.Om c) X) (hLP : ∀ s, s ∈ L → Le s (.Psi .zero (.Om c) Vp))
    (hfirst : Lt (plainOm c X).first (.Psi .zero (.Om c) Vp)) :
    Le (oadd (ofSummands H) R) Vp ∧
    (∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp)) ∧
    (∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) Vp)) := by
  have hXF := ht.psi.aF
  have hπ := ht.psi.piF
  have hcs : isSucc c = true := (WNF.psiOm ht).2.2.1
  have hX0 : X ≠ .zero := fun e => by rw [e] at hsumX; simp [summands] at hsumX
  obtain ⟨V, hVe, hqV, hX0V, hCV, hVX⟩ := plainOm_V ht hX0 hs
  rw [hVe] at hfirst
  have hVF := hqV.psi.aF
  have hq : WNF (.Psi .zero (.Om c) Vp) := hXF.of_mem_subs (fr_spec hpm).1
  have hVpF := hq.psi.aF
  -- `L = L₀ ++ [λ]`
  obtain ⟨L₀, lam, hLe⟩ : ∃ L₀ lam, L = L₀ ++ [lam] := by
    rcases List.eq_nil_or_concat L with h | ⟨l, b, h⟩
    · exact absurd h hL0
    · exact ⟨l, b, by rw [h, List.concat_eq_append]⟩
  have hsum2 : summands X = (H ++ R :: L₀) ++ [lam] := by rw [hsumX, hLe]; simp
  have hN : NFL ((H ++ R :: L₀) ++ lam :: []) := hsum2 ▸ nfl_summands hXF
  have hpreN : NFL (H ++ R :: L₀) := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hlamN := hN.1 lam (List.mem_append_right _ List.mem_cons_self)
  have hCs := pre_inC hXF hsum2 hCV
  have hHN : NFL H := nfl_append_left hpreN
  have hHF := wnf_ofSummands hHN
  have hRN := hpreN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hHC : inC (ofSummands H) V (.Psi .zero (.Om c) V) = true :=
    (inC_iff_summands hHF).mpr fun s hs' => hCs s (List.mem_append_left _
      (by rw [summands_ofSummands _ (nfl_principal hHN)] at hs'; exact hs'))
  have hRC : inC R V (.Psi .zero (.Om c) V) = true := hCs R (List.mem_append_right _ List.mem_cons_self)
  have hfrH : ∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp) := fun f hf =>
    lt_transY (hHF.of_mem_subs (fr_spec hf).1) hqV hq (fr_lt_of_inC_psi hqV hHF hHC f hf) hfirst
  have hfrR : ∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) Vp) := fun m f hf =>
    lt_transY ((((seqI_dom_nat hRN.1 hdR).1.good m).1).of_mem_subs (fr_spec hf).1) hqV hq
      (seq_fr_lt hqV hRN.1 hdR hRC m f hf) hfirst
  refine ⟨?_, hfrH, hfrR⟩
  -- 種は最後の加数
  have hPlam : Tm.Psi .zero (.Om c) Vp = lam := by
    obtain ⟨s, hsm, hPs⟩ := (mem_fr_iff hXF).mp hpm
    rw [hsum2, List.mem_append] at hsm
    rcases hsm with hsm | hsm
    · exfalso
      have hsN := hpreN.1 s hsm
      have h1 := fr_lt_of_inC_psi hqV hsN.1 (hCs s hsm) _ hPs
      exact Lt.asymmY hqV hq hfirst h1
    · rw [List.mem_singleton] at hsm
      rw [hsm] at hPs
      exact le_antisymmY hq hlamN.1 (fr_leY hπ hlamN.1 hPs) (hLP lam (by rw [hLe]; simp))
  -- `V = pre ⊕ δ`、`λ[0] ≤ δ < λ`
  have hXe : X = oadd (ofSummands (H ++ R :: L₀)) lam := eq_oadd_last hXF hsum2
  have hlam0 : lam ≠ .zero := fun e => by rw [e] at hlamN; cases hlamN.2
  have hfl := fund_zero_lt hlamN.1 hlam0
  have hflF := fund_wnf hlamN.1 WNF.zero
  rw [fund_of_summands_last _ hXF hsum2] at hX0V
  rw [hXe] at hVX
  obtain ⟨δ, hδF, hlδ, hδl, hVδ, -⟩ := between_pre hN hflF hfl hVF hX0V hVX
  -- `V ≤ V_p`：さもなくば `V_p` の前線 `g ≥ Ψ^0(V)` があり、隙間から `g < λ[0] ≤ δ` で `δ` の前線に押さえられる
  have hVVp : Le V Vp := by
    refine le_of_not_ltY hVpF hVF fun hlt => ?_
    obtain ⟨g, hg, hVg⟩ := psi_front_ge hq hqV hlt hfirst
    have hgF : WNF g := hVpF.of_mem_subs (fr_spec hg).1
    have hgP : Lt g (.Psi .zero (.Om c) Vp) := FWOrder.k2 hq g hg
    have hgs : g ∈ subs (.Psi .zero (.Om c) Vp) := subs_psi_a (fr_spec hg).1
    have hgne : g ≠ .Psi .zero (.Om c) Vp := fun e => by rw [e] at hgP; exact Lt.irrefl _ hgP
    obtain ⟨hPd0, hPd1⟩ := dom_ne_of_principal hq rfl (fun e => by cases e)
    have hg0 := gap_first hq rfl hPd0 hPd1 hgs hgne hgP
    rw [hPlam] at hg0
    have hgδ : Le g δ := Or.inr (lt_of_lt_of_leY hgF hflF hδF hg0 hlδ)
    have hδΩ : Lt δ (.Om c) := by
      have : Lt δ (.Psi .zero (.Om c) Vp) := by rw [hPlam]; exact hδl
      exact lt_transY hδF hq hπ this (lt_psi_targetY hq)
    have hgp : isPrincipal g = true := by
      rcases fr_node hg with ⟨m, a, rfl⟩ | ⟨s', q', a, rfl⟩ <;> rfl
    obtain ⟨Vg, rfl⟩ := band_om_prin hπ hcs hgF hgp
      (lt_of_lt_of_leY (omBase_wnf hπ hcs).1 hqV hgF (omBase_lt_psi hqV) hVg) (fr_spec hg).2
    obtain ⟨f', hf', hgf'⟩ := front_of_ge hgF hδF hδΩ hgδ
    have hf'V : f' ∈ fr (.Om c) V := by rw [hVδ]; exact fr_oadd_of_right hpreF hδF hf'
    have hf'F : WNF f' := hδF.of_mem_subs (fr_spec hf').1
    have h1 := FWOrder.k2 hqV f' hf'V
    exact not_lt_of_leY hqV hf'F (le_transY hqV hgF hf'F hVg hgf') h1
  -- `H ⊕ R ≤ ofSummands (H ++ R :: L₀) ≤ X[0] ≤ V ≤ V_p`
  have hN3 : NFL ((H ++ [R]) ++ L₀) := by simpa using hpreN
  have hHR : NFL (H ++ [R]) := nfl_append_left hN3
  have hL₀N : NFL L₀ := nfl_append_right hN3
  have e1 : ofSummands (H ++ R :: L₀) = oadd (ofSummands (H ++ [R])) (ofSummands L₀) :=
    eq_oadd_of_summands hpreF (by rw [summands_ofSummands _ (nfl_principal hpreN)]; simp)
  have e2 : ofSummands (H ++ [R]) = oadd (ofSummands H) R :=
    eq_oadd_last (wnf_ofSummands hHR) (summands_ofSummands _ (nfl_principal hHR))
  have hHRF := wnf_oadd hHF hRN.1
  have h1 : Le (oadd (ofSummands H) R) (ofSummands (H ++ R :: L₀)) := by
    rw [e1, e2]
    exact le_oadd_left hHRF (wnf_ofSummands hL₀N)
  have h2 : Le (ofSummands (H ++ R :: L₀)) V :=
    le_transY hpreF (wnf_oadd hpreF hflF) hVF (le_oadd_left hpreF hflF) hX0V
  exact le_transY hHRF hpreF hVpF h1 (le_transY hpreF hVF hVpF h2 hVVp)

/-- 種つきの近似の列の場合（極限で `X = H ⊕ R` の評価と、種つきの対角化を仮定して） -/
theorem seedCaseOm_of (h0 : SeedLim0Om) (hB : SeedBigCaseOm) : SeedCaseOm := by
  intro c X Y H R L P k ht hcase hsumY hPR hL hk he hIH
  have hXF := ht.psi.aF
  have hπ := ht.psi.piF
  have hcs : isSucc c = true := (WNF.psiOm ht).2.2.1
  have hYF : WNF Y := by
    rcases hcase with ⟨-, hYe, -⟩ | ⟨-, hYe, -⟩
    · rw [hYe]; exact wnf_pred hXF
    · rw [hYe]; exact hXF
  have hN : NFL (H ++ R :: L) := hsumY ▸ nfl_summands hYF
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  -- 種は `0` でない
  have hPF0 : WNF P ∧ P ≠ .zero := by
    rcases hcase with ⟨hs, -, hPe⟩ | ⟨-, -, hm, -⟩
    · rw [hPe]; exact ⟨wnf_psi_om_pred ht hs, fun e => by cases e⟩
    · have hpm : P ∈ fr (.Om c) X := by
        have := maxL_mem hm
        rwa [frB_eq_fr] at this
      refine ⟨hXF.of_mem_subs (fr_spec hpm).1, fun e => ?_⟩
      rw [e] at hpm
      rcases fr_node hpm with ⟨m, a, e'⟩ | ⟨s, q, a, e'⟩ <;> cases e'
  have hR1 : R ≠ .one := fun e => by
    rw [e] at hPR
    exact hPF0.2 (lt_oneY hPF0.1 hPR)
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hRN.1 hRN.2 hR1
  -- `R` は `X` の加数
  have hRmX : R ∈ summands X := by
    rcases hcase with ⟨-, hYe, -⟩ | ⟨-, hYe, -⟩
    · have h2 : summands (pred X) = (summands X).dropLast := by
        rw [summands_pred_sums hXF, List.map_dropLast, info_sums_fst]
      have : R ∈ summands (pred X) := by
        rw [← hYe, hsumY]; exact List.mem_append_right _ List.mem_cons_self
      rw [h2] at this
      exact List.dropLast_subset _ this
    · rw [← hYe, hsumY]; exact List.mem_append_right _ List.mem_cons_self
  have hRs : R ∈ subs (.Psi .zero (.Om c) X) := subs_psi_a (mem_subs_of_mem_summands hRmX)
  have hRne : R ≠ .Psi .zero (.Om c) X := ne_of_size_lt (by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hRmX)
    simp only [Tm.size]; omega)
  have hLR := hIH R hRs hRne
  cases hdR : dom R with
  | zero => exact absurd hdR hd0
  | one => exact absurd hdR hd1
  | big σ =>
    cases hl : ltB σ (.Om c) with
    | true =>
      refine ladL_of_not_omega ?_
      rw [he, app_dom_big_lt (r := (info R).seq) hdR hl]
      intro e; cases e
    | false => exact hB c X Y H R L P k σ ht hcase hsumY hPR hL hdR hl hk he hIH
  | omega =>
    have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
      rw [show (info R).seq.dom = dom R from rfl, hdR] at e; cases e
    have hk0 : k = .zero := hk.trans (kAdj_nat hnb)
    subst hk0
    -- 大域的な仮定
    obtain ⟨Vp, L', hPe, hq, hsumX, hVp, hfrH, hfrR⟩ : ∃ Vp L', P = .Psi .zero (.Om c) Vp ∧
        WNF (.Psi .zero (.Om c) Vp) ∧ summands X = H ++ R :: L' ∧ Le (oadd (ofSummands H) R) Vp ∧
        (∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp)) ∧
        (∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) Vp)) := by
      rcases hcase with ⟨hs, hYe, hPe⟩ | ⟨hs, hYX, hm, hfirst⟩
      · rw [hYe] at hsumY
        obtain ⟨hq, hsX, hVp, hfrH, hfrR⟩ := seed_global_succ ht hs hsumY hdR
        exact ⟨pred X, L ++ [.one], hPe, hq, hsX, hVp, hfrH, hfrR⟩
      · have hsumX' : summands X = H ++ R :: L := hYX ▸ hsumY
        have hpm : P ∈ fr (.Om c) X := by
          have := maxL_mem hm
          rwa [frB_eq_fr] at this
        have hX0 : X ≠ .zero := fun e => by rw [e] at hsumX'; simp [summands] at hsumX'
        obtain ⟨V, hVe, hqV, -, -, -⟩ := plainOm_V ht hX0 hs
        have hVP : Lt (.Psi .zero (.Om c) V) P := hVe ▸ hfirst
        have hpp : isPrincipal P = true := by
          rcases fr_node hpm with ⟨m, a, e⟩ | ⟨s', q, a, e⟩ <;> rw [e] <;> rfl
        obtain ⟨Vp, hPe⟩ := band_om_prin hπ hcs hPF0.1 hpp
          (lt_transY (omBase_wnf hπ hcs).1 hqV hPF0.1 (omBase_lt_psi hqV) hVP) (fr_spec hpm).2
        rw [hPe] at hm hfirst hL hpm hPR
        have hq : WNF (.Psi .zero (.Om c) Vp) := hPe ▸ hPF0.1
        refine ⟨Vp, L, hPe, hq, hsumX', ?_⟩
        by_cases hL0 : L = []
        · subst hL0
          obtain ⟨hVp, hfrR⟩ := h0 c X H R Vp ht hs hsumX' hm hfirst hPR hdR
          exact ⟨hVp, seed_lim0_frH ht hs hsumX' hq hfirst, hfrR⟩
        · exact seed_global_lim ht hs hsumX' hL0 hdR hpm hL hfirst
    subst hPe
    refine ladL_of_nat fun hdt n => ?_
    have hdt' : dom (.Psi .zero (.Om c) X) = .omega := hdt
    have hseq : ∀ m, (info (.Psi .zero (.Om c) X)).seq.nat m =
        .Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat m) (.Psi .zero (.Om c) Vp))) := by
      intro m
      show (cs (.Om c) X).nat m = _
      rw [he, app_nat_of_not_big hnb m]
      have hxF := ((seqI_dom_nat hRN.1 hdR).1.good m).1
      show Tm.Psi .zero (.Om c) (oadd (ofSummands H) (nsum (oadd .zero _) _)) = _
      rw [zero_oadd hxF]
    exact lbi_seed_om ht hsumX hdR (hLR.nat hdR) hq hPR hVp hfrH hfrR hdt' hseq n

end RTKA.Fund
