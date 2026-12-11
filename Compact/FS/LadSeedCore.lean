import Compact.FS.LadSeedTool2

/-! 種つきの近似の列（目標 `Ω_c`、最後の加数 `R` は ω 型）の隣り合う項の区間の下界の本体。

`t[n] = Ψ^0(A)`、`A = H ⊕ (r # P)`（`r = R[n]`、種 `P = Ψ^0(V_p)`）、`B = H ⊕ r`、`t[n+1] = Ψ^0(A')`。
区間の崩壊 `w = Ψ^0(W)`（前線は全て `t[n]` 未満）について：

* 基本性質（`seed_basics`）：`A < W ≤ A'`、`W < H ⊕ R`、`W` のある前線は `P` 以上（保護）、`B ∈ D(W)`。
* `W` が後者なら `le_psi_om_seed`。極限なら z 側の場合分け（`zcase_om_lim`）と `r` の均質性で場合を分ける。 -/

namespace RTKA.Fund

open Tm W

/-- 区間の崩壊の基本性質 -/
theorem seed_basics {c X Vp R : Tm} {H L : List Tm} (n : Nat)
    (ht : WNF (.Psi .zero (.Om c) X)) (hsumX : summands X = H ++ R :: L)
    (hdR : dom R = .omega) (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (hq : WNF (.Psi .zero (.Om c) Vp)) (hPR : Lt (.Psi .zero (.Om c) Vp) R)
    (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp))
    (hfrR : ∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) Vp))
    (hy : WNF (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)))))
    (hy' : WNF (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp)))))
    (hgapX : ∀ f, f ∈ fr (.Om c) X →
      Lt f (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)))))
    (hy't : Lt (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp))))
      (.Psi .zero (.Om c) X))
    {W : Tm} (hw : WNF (.Psi .zero (.Om c) W))
    (h1 : Lt (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))))
      (.Psi .zero (.Om c) W))
    (h2 : Le (.Psi .zero (.Om c) W)
      (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp)))))
    (hfr : ∀ f, f ∈ fr (.Om c) W →
      Lt f (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))))) :
    Lt (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))) W ∧
    Le W (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp))) ∧
    (∃ f, f ∈ fr (.Om c) W ∧ Le (.Psi .zero (.Om c) Vp) f) ∧
    ∃ W', WNF W' ∧ W = oadd (ofSummands H) W' ∧ Lt (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)) W' ∧
      Lt W' R ∧ (∀ s, s ∈ H → ∀ u, u ∈ summands W' → Le u s) ∧ DescT ((info R).seq.nat n) W' := by
  -- 記号
  have hXF := ht.psi.aF
  have hWF := hw.psi.aF
  have hπ := ht.psi.piF
  have hN : NFL (H ++ R :: L) := hsumX ▸ nfl_summands hXF
  have hHR : NFL (H ++ [R]) := by
    have : NFL ((H ++ [R]) ++ L) := by simpa using hN
    exact nfl_append_left this
  have hHN := nfl_append_left hHR
  have hHF := wnf_ofSummands hHN
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hrF := (hU.good n).1
  have hrR := (hU.good n).2.1
  have hr'F := (hU.good (n + 1)).1
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi .zero (.Om c) Vp) = true := rfl
  have hrPF := wnf_nsum hrF hPF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hrPR : Lt (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)) R := nsum_lt_prin hrF hPF hRN.2 hrR hPR
  -- `P < y < w`
  have hPfrA : Tm.Psi .zero (.Om c) Vp ∈ fr (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hq)))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  -- `A < W`
  have hAW : Lt (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfr) (Lt.asymmY hy hw h1)
  -- `W < X`
  have hwt := lt_of_le_of_ltY hw hy' ht h2 hy't
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at hwt; exact absurd hwt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hy hw
        (hgapX f hf) h1) (Lt.asymmY hw ht hwt)
  -- `A'` の前線は `w` 未満
  have hfrA' : ∀ f, f ∈ fr (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp))) →
      Lt f (.Psi .zero (.Om c) W) := by
    intro f hf
    have hfF := hA'F.of_mem_subs (fr_spec hf).1
    have hfP : Le f (.Psi .zero (.Om c) Vp) := by
      rcases mem_fr_oadd hHF (wnf_nsum hr'F hPF) hf with hf | hf
      · exact Or.inr (hfrH f hf)
      · rcases mem_fr_nsum hr'F hPF hf with hf | hf
        · exact Or.inr (hfrR (n + 1) f hf)
        · have : fr (.Om c) (.Psi .zero (.Om c) Vp) = [.Psi .zero (.Om c) Vp] := by
            simp [fr, lt_psi_targetY hq]
          rw [this, List.mem_singleton] at hf
          exact Or.inl hf
    exact lt_of_le_of_ltY hfF hPF hw hfP hPw
  -- `W ≤ A'`
  have hWA' : Le W (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp))) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    exact not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h hfrA')
  -- `W < H ⊕ R`
  have hWHR : Lt W (oadd (ofSummands H) R) := by
    refine Classical.byContradiction fun hn => ?_
    have hge := le_of_not_ltY hWF (wnf_oadd hHF hRN.1) hn
    have h3 := seed_lt_w_of_ge hw hN hdR hPw hPF hPR (by rw [← hsumX, ofSummands_summands X hXF]; exact hWX)
      hge (n + 1) hy'
    exact not_lt_of_leY hw hy' h2 h3
  -- 保護
  have hprot : ∃ f, f ∈ fr (.Om c) W ∧ Le (.Psi .zero (.Om c) Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP : ∀ f, f ∈ fr (.Om c) W → Lt f (.Psi .zero (.Om c) Vp) := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    have h3 := psi_lt_psi_of_arg hw hq (lt_of_lt_of_leY hWF (wnf_oadd hHF hRN.1) hq.psi.aF hWHR hVp) hfrP
    exact Lt.asymmY hPF hw hPw h3
  -- `W = H ⊕ W'`
  obtain ⟨W', hW'F, hrW', hW'R, hWe, hge⟩ := between_pre hHR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW' : Lt (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)) W' := by
    rcases hrW' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hP0 : Tm.Psi .zero (.Om c) Vp ≠ .zero := fun e => by cases e
  have hrW : Lt ((info R).seq.nat n) W' :=
    lt_transY hrF hrPF hW'F (lt_nsum_left hrF hPF hP0) hrPW'
  -- `r ∈ D(W')`
  have hC := seqC_all R hRN.1
  unfold SeqC at hC
  rw [show (info R).seq.dom = dom R from rfl, hdR] at hC
  obtain ⟨M, hM⟩ := hC W' hW'F hW'R
  have hmM : n < M := by
    rcases Nat.lt_or_ge n M with h | h
    · exact h
    · exact absurd (lt_transY hrF hW'F hrF hrW (lt_of_lt_of_leY hW'F (hU.good M).1 hrF hM
        (nat_mono_le hRN.1 hdR h))) (Lt.irrefl _)
  obtain ⟨j, rfl⟩ : ∃ j, M = n + j + 1 := ⟨M - n - 1, by omega⟩
  have hL : LBI ((info R).seq.nat n) W' := fun z hz hz1 hz2 =>
    lbi_chain hRN.1 hdR hLR hz j n hz1 (Or.inr (lt_of_le_of_ltY hz hW'F (hU.good _).1 hz2 hM))
  have hD := descT_of_LBI ⟨W', hW'F⟩ (Or.inr hrW) hL
  exact ⟨hAW, hWA', hprot, W', hW'F, hWe, hrPW', hW'R, hge, hD⟩

/-- 最後の一歩：`A = B # P ≤ V`、`P < Ψ^0(V)`、`B ∈ D(W[0])`、`W[0] ≤ V`・`W[0] ∈ C(V, Ψ^0(V))`
    （`V = W[0]` か `V` は後者でない）、`V < V_p` なら `Ψ^0(A) ≤ Ψ^0(V)` -/
theorem seed_le_of_V {c B P V U : Tm} (hy : WNF (.Psi .zero (.Om c) (nsum B P))) (hBF : WNF B) (hPF : WNF P)
    (hqV : WNF (.Psi .zero (.Om c) V)) (hAV : Le (nsum B P) V)
    (hPV : Lt P (.Psi .zero (.Om c) V)) (hfrV : ∃ f, f ∈ fr (.Om c) V ∧ Le P f)
    (hUF : WNF U) (hD : DescT B U) (hUV : Le U V) (hC : inC U V (.Psi .zero (.Om c) V) = true)
    (hVd : V = U ∨ ¬ isSucc V = true) :
    Le (.Psi .zero (.Om c) (nsum B P)) (.Psi .zero (.Om c) V) := by
  have hVF := hqV.psi.aF
  rcases hVd with e | hVs
  · subst e
    exact le_psi_om_seed hy hBF hPF ⟨V, hVF⟩ hqV hD hAV hfrV
  · have hAF := wnf_nsum hBF hPF
    have hV0 : Lt .zero V := zero_lt fun e => by
      obtain ⟨f, hf, -⟩ := hfrV
      rw [e] at hf
      simp [fr] at hf
    have hBC : inC B V (.Psi .zero (.Om c) V) = true :=
      inC_of_descT hVF hqV hV0 hD hUF (fun u σ hu _ _ hdu => bigOK_of_ns (seqI_dom_big hu hdu).1.hσF hVF hVs) hC
    have hPC : inC P V (.Psi .zero (.Om c) V) = true := WFY.inC_of_ltY _ hPF hqV hPV
    exact le_psi_of_inC hy hqV hAV (inC_nsum hBF hPF hBC hPC)

/-! ### 補助 -/

/-- 加数が全て主要項 `a`（`a < z`、`z` は主要項）以下なら `z` 未満 -/
theorem lt_prin_of_summands_le {x a z : Tm} (hx : WNF x) (haF : WNF a) (hap : isPrincipal a = true)
    (hzF : WNF z) (hzp : isPrincipal z = true) (haz : Lt a z) (h : ∀ u, u ∈ summands x → Le u a) : Lt x z :=
  lt_transY hx (wnf_mulNat haF hap _) hzF (lt_mulNat_of_le hx hap h) (mulNat_lt_prin hap hzp haz _)

/-- 加数の並びの分解：`summands W = pre ++ rest` なら `W = pre ⊕ rest` -/
theorem eq_oadd_of_summands {W : Tm} {pre rest : List Tm} (hW : WNF W) (hs : summands W = pre ++ rest) :
    W = oadd (ofSummands pre) (ofSummands rest) := by
  have hN : NFL (pre ++ rest) := hs ▸ nfl_summands hW
  have hpre := nfl_append_left hN
  have hrest := nfl_append_right hN
  have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
    intro s hs' u hu
    rw [summands_ofSummands _ (nfl_principal hrest)] at hu
    obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hu
    have h' : NFL (pre ++ L1 ++ u :: L2) := by simpa [List.append_assoc] using hN
    exact le_of_ne_gtY (hrest.1 u hu).1 (hpre.1 s hs').1 (le_of_nfl_append h' s (List.mem_append_left _ hs'))
  refine nf_eq_of_perm hW (wnf_oadd (wnf_ofSummands hpre) (wnf_ofSummands hrest)) ?_
  rw [summands_oadd_le hpre (wnf_ofSummands hrest) hge, summands_ofSummands _ (nfl_principal hrest), hs]

/-- 接頭辞の打ち消し -/
theorem le_of_oadd_le {x y z : Tm} (hx : WNF x) (hy : WNF y) (hz : WNF z) (h : Le (oadd x y) (oadd x z)) : Le y z :=
  le_of_not_ltY hz hy fun h' => not_lt_of_leY (wnf_oadd hx hy) (wnf_oadd hx hz) h (oadd_lt_oadd hx hz hy h')

theorem lt_of_oadd_lt {x y z : Tm} (hx : WNF x) (hy : WNF y) (hz : WNF z) (h : Lt (oadd x y) (oadd x z)) : Lt y z :=
  Classical.byContradiction fun h' =>
    not_lt_of_leY (wnf_oadd hx hz) (wnf_oadd hx hy) (oadd_le_oadd hx hz hy (le_of_not_ltY hy hz h')) h

/-- `R[n]` の加数は全て種より大きいか、全て種より小さい -/
theorem seed_split {c R Vp : Tm} (hR : WNF R) (hRp : isPrincipal R = true) (hdR : dom R = .omega) (n : Nat)
    (hq : WNF (.Psi .zero (.Om c) Vp))
    (hfrR : ∀ f, f ∈ fr (.Om c) ((info R).seq.nat n) → Lt f (.Psi .zero (.Om c) Vp)) :
    (∀ u, u ∈ summands ((info R).seq.nat n) → Lt (.Psi .zero (.Om c) Vp) u) ∨
      ∀ u, u ∈ summands ((info R).seq.nat n) → Lt u (.Psi .zero (.Om c) Vp) := by
  have hrF := ((seqI_dom_nat hR hdR).1.good n).1
  obtain ⟨B, k, hBp, e⟩ := homog_nat hR hRp hdR n
  rw [e] at hfrR hrF ⊢
  cases k with
  | zero => left; intro u hu; rw [summands_mulNat hBp] at hu; simp at hu
  | succ k =>
    have hBm : B ∈ summands (mulNat B (k + 1)) := by
      rw [summands_mulNat hBp]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    have hBF := (summands_WNF _ hrF B hBm).1
    rcases triY hBF hq with h | h | h
    · right; intro u hu; rw [summands_mulNat hBp] at hu; rw [List.eq_of_mem_replicate hu]; exact h
    · exfalso
      have hPfr : B ∈ fr (.Om c) (mulNat B (k + 1)) :=
        (mem_fr_iff hrF).mpr ⟨B, hBm, mem_fr_self (Or.inr ⟨_, _, _, h⟩) (by rw [h]; exact lt_psi_targetY hq)⟩
      have := hfrR B hPfr
      rw [h] at this
      exact Lt.irrefl _ this
    · left; intro u hu; rw [summands_mulNat hBp] at hu; rw [List.eq_of_mem_replicate hu]; exact h

/-- 種より大きく、前線が種未満の項の加数は `Ω_c` 以上 -/
theorem summand_ge_om {c B Vp u : Tm} (hBF : WNF B) (hq : WNF (.Psi .zero (.Om c) Vp))
    (hfrB : ∀ f, f ∈ fr (.Om c) B → Lt f (.Psi .zero (.Om c) Vp))
    (hu : u ∈ summands B) (hPu : Lt (.Psi .zero (.Om c) Vp) u) : Le (.Om c) u := by
  have huN := summands_WNF B hBF u hu
  have hπ := hq.psi.piF
  have hcs : isSucc c = true := (WNF.psiOm hq).2.2.1
  refine le_of_not_ltY huN.1 hπ fun h => ?_
  obtain ⟨V, rfl⟩ := band_om_prin hπ hcs huN.1 huN.2
    (lt_transY (omBase_wnf hπ hcs).1 hq huN.1 (omBase_lt_psi hq) hPu) h
  have hfr : Tm.Psi .zero (.Om c) V ∈ fr (.Om c) B :=
    (mem_fr_iff hBF).mpr ⟨_, hu, mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) h⟩
  exact Lt.asymmY hq huN.1 hPu (hfrB _ hfr)

/-- 種より大きい加数だけの場合（`A = B + P`）：素の近似の 0 番目の引数 `V` は `A` 以上 -/
theorem seed_gt_plain {c B Vp V : Tm} (hBF : WNF B) (hq : WNF (.Psi .zero (.Om c) Vp))
    (hBP : ∀ u, u ∈ summands B → Lt (.Psi .zero (.Om c) Vp) u)
    (hfrB : ∀ f, f ∈ fr (.Om c) B → Lt f (.Psi .zero (.Om c) Vp))
    (hqV : WNF (.Psi .zero (.Om c) V)) (hVVp : Lt V Vp)
    (hPV : Lt (.Psi .zero (.Om c) Vp) (.Psi .zero (.Om c) V)) (hBV : Le B V) :
    Le (nsum B (.Psi .zero (.Om c) Vp)) V := by
  have hVF := hqV.psi.aF
  have hPF := hq
  have hBN := nfl_summands hBF
  have hN : NFL (summands B ++ [.Psi .zero (.Om c) Vp]) :=
    nfl_append hBN (nfl_of_wnf_principal hq rfl) fun a b ha hb => by
      have hb' : b = .Psi .zero (.Om c) Vp := by simpa using hb.symm
      have ha' : a ∈ summands B := List.mem_of_getLast? ha
      rw [hb']
      exact ne_gt_of_le (Or.inr (hBP a ha'))
  have hns : nsum B (.Psi .zero (.Om c) Vp) = oadd (ofSummands (summands B)) (.Psi .zero (.Om c) Vp) := by
    have h1 := nsum_insert (hi := summands B) (lo := []) (P := .Psi .zero (.Om c) Vp) hN
    rw [List.append_nil, ofSummands_summands B hBF] at h1
    rw [h1]
    exact eq_oadd_last (wnf_ofSummands hN) (summands_ofSummands _ (nfl_principal hN))
  refine le_of_not_ltY hVF (wnf_nsum hBF hPF) fun hlt => ?_
  rw [hns] at hlt
  obtain ⟨δ, hδF, -, hδP, hVe, -⟩ := between_pre hN WNF.zero (zero_lt (fun e => by cases e)) hVF
    (by rw [oadd_zero, ofSummands_summands B hBF]; exact hBV) hlt
  have hfrV : ∀ f, f ∈ fr (.Om c) V → Lt f (.Psi .zero (.Om c) Vp) := by
    intro f hf
    rw [hVe] at hf
    rcases mem_fr_oadd (wnf_ofSummands hBN) hδF hf with hf | hf
    · rw [ofSummands_summands B hBF] at hf
      exact hfrB f hf
    · exact lt_of_le_of_ltY (hδF.of_mem_subs (fr_spec hf).1) hδF hPF (fr_leY hq.psi.piF hδF hf) hδP
  exact Lt.asymmY hq hqV hPV (psi_lt_psi_of_arg hqV hq hVVp hfrV)

/-- 加数が全て `P` 未満なら `x # P = P ⊕ x` -/
theorem nsum_eq_oadd_of_lt {x P : Tm} (hx : WNF x) (hP : WNF P) (hPp : isPrincipal P = true)
    (h : ∀ u, u ∈ summands x → Lt u P) : nsum x P = oadd P x := by
  refine nf_eq_of_perm (wnf_nsum hx hP) (wnf_oadd hP hx) ?_
  rw [summands_nsum hx hP, summands_principal hPp]
  have e2 : summands (oadd (ofSummands [P]) x) = [P] ++ summands x :=
    summands_oadd_le (nfl_of_wnf_principal hP hPp) hx
      (fun s hs u hu => by rw [List.mem_singleton] at hs; rw [hs]; exact Or.inr (h u hu))
  rw [show ofSummands [P] = P from rfl] at e2
  rw [e2]
  exact (merge_perm _ _).trans List.perm_append_comm

/-- 加数が全て `P` 未満なら `x < P` -/
theorem lt_of_summands_lt {x P : Tm} (hx : WNF x) (hP : WNF P) (hPp : isPrincipal P = true)
    (h : ∀ u, u ∈ summands x → Lt u P) : Lt x P := by
  have hN := nfl_summands hx
  cases hs : summands x with
  | nil =>
    rw [eq_zero_of_summands_nil hs]
    exact zero_lt fun e => by rw [e] at hPp; cases hPp
  | cons a l =>
    rw [hs] at hN
    have haN := hN.1 a List.mem_cons_self
    exact lt_prin_of_summands_le hx haN.1 haN.2 hP hPp (h a (by rw [hs]; exact List.mem_cons_self))
      fun u hu => le_head_mem hN (hs ▸ hu)

/-- 種より小さい加数だけの場合（`A = H ⊕ P ⊕ r`）：跳び越しはない（`A ≤ W[0]`） -/
theorem seed_lt_noskip {c Vp W W₁ r r' : Tm} {H : List Tm}
    (hHN : NFL H) (hrF : WNF r) (hr'F : WNF r') (hq : WNF (.Psi .zero (.Om c) Vp))
    (hlo : ∀ u, u ∈ summands r → Lt u (.Psi .zero (.Om c) Vp))
    (hr'split : (∀ u, u ∈ summands r' → Lt (.Psi .zero (.Om c) Vp) u) ∨
      ∀ u, u ∈ summands r' → Lt u (.Psi .zero (.Om c) Vp))
    (hr'0 : r' ≠ .zero) (hLBI : LBI r r')
    (hy : WNF (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum r (.Psi .zero (.Om c) Vp)))))
    (hAVp : Lt (oadd (ofSummands H) (nsum r (.Psi .zero (.Om c) Vp))) Vp)
    (hfrA : ∀ f, f ∈ fr (.Om c) (oadd (ofSummands H) (nsum r (.Psi .zero (.Om c) Vp))) →
      Le f (.Psi .zero (.Om c) Vp))
    (hfrH : ∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp))
    (hw : WNF (.Psi .zero (.Om c) W))
    (hfr : ∀ f, f ∈ fr (.Om c) W →
      Lt f (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum r (.Psi .zero (.Om c) Vp)))))
    (hprot : ∃ f, f ∈ fr (.Om c) W ∧ Le (.Psi .zero (.Om c) Vp) f)
    (hW₁F : WNF W₁) (hWe : W = oadd (ofSummands H) W₁) (hrW₁ : Lt (nsum r (.Psi .zero (.Om c) Vp)) W₁)
    (hge : ∀ s, s ∈ H → ∀ u, u ∈ summands W₁ → Le u s)
    (hW₁le : Le W₁ (nsum r' (.Psi .zero (.Om c) Vp))) :
    Le (oadd (ofSummands H) (nsum r (.Psi .zero (.Om c) Vp))) (fund W .zero) := by
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi .zero (.Om c) Vp) = true := rfl
  have hπ := hq.psi.piF
  have hcs : isSucc c = true := (WNF.psiOm hq).2.2.1
  have hHF := wnf_ofSummands hHN
  have hns := nsum_eq_oadd_of_lt hrF hPF hPp hlo
  have hrP := lt_of_summands_lt hrF hPF hPp hlo
  have hW₁0 : W₁ ≠ .zero := ne_zero_of_lt hrW₁
  rw [hWe, fund_oadd_pre hHN hW₁F hW₁0 hge]
  refine oadd_le_oadd hHF (wnf_nsum hrF hPF) (fund_wnf hW₁F WNF.zero) ?_
  rw [hns]
  -- 先頭の加数 `ν`
  obtain ⟨ν, rest, hsW₁⟩ : ∃ ν rest, summands W₁ = ν :: rest := by
    cases h : summands W₁ with
    | nil => exact absurd (eq_zero_of_summands_nil h) hW₁0
    | cons a l => exact ⟨a, l, rfl⟩
  have hW₁N := nfl_summands hW₁F
  rw [hsW₁] at hW₁N
  have hνN := hW₁N.1 ν List.mem_cons_self
  have hνle : ∀ u, u ∈ summands W₁ → Le u ν := fun u hu => le_head_mem hW₁N (hsW₁ ▸ hu)
  have hrestN := nfl_tail hW₁N
  have hW₂F := wnf_ofSummands hrestN
  have hW₁e : W₁ = oadd ν (ofSummands rest) :=
    eq_oadd_of_summands hW₁F (show summands W₁ = [ν] ++ rest from hsW₁)
  have hgeν : ∀ s, s ∈ [ν] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
    intro s hs u hu
    rw [List.mem_singleton] at hs
    rw [summands_ofSummands _ (nfl_principal hrestN)] at hu
    rw [hs]
    exact hνle u (by rw [hsW₁]; exact List.mem_cons_of_mem _ hu)
  rcases triY hνN.1 hPF with hνP | hνP | hνP
  · -- `ν < P` は起こらない
    exfalso
    have h1 := lt_prin_of_summands_le hW₁F hνN.1 hνN.2 hPF hPp hνP hνle
    rw [hns] at hrW₁
    exact not_lt_of_leY hPF (wnf_oadd hPF hrF) (le_oadd_left hPF hrF)
      (lt_transY (wnf_oadd hPF hrF) hW₁F hPF hrW₁ h1)
  · -- `ν = P`：`W₁ = P ⊕ W₂`、`r < W₂ ≤ r'`
    subst hνP
    have hrW₂ : Lt r (ofSummands rest) := by
      rw [hW₁e, hns] at hrW₁
      exact lt_of_oadd_lt hPF hrF hW₂F hrW₁
    have hW₂0 : ofSummands rest ≠ .zero := ne_zero_of_lt hrW₂
    have hW₂r' : Le (ofSummands rest) r' := by
      rcases hr'split with hgt | hlt
      · obtain ⟨b, l, hsr'⟩ : ∃ b l, summands r' = b :: l := by
          cases h : summands r' with
          | nil => exact absurd (eq_zero_of_summands_nil h) hr'0
          | cons a l => exact ⟨a, l, rfl⟩
        have hbm : b ∈ summands r' := by rw [hsr']; exact List.mem_cons_self
        have hbN := (nfl_summands hr'F).1 b hbm
        have h1 : Lt (ofSummands rest) b := lt_prin_of_summands_le hW₂F hPF hPp hbN.1 hbN.2 (hgt b hbm)
          fun u hu => hgeν _ (List.mem_singleton.mpr rfl) u hu
        exact Or.inr (lt_of_lt_of_leY hW₂F hbN.1 hr'F h1 (summand_le hr'F hbm))
      · rw [hW₁e, nsum_eq_oadd_of_lt hr'F hPF hPp hlt] at hW₁le
        exact le_of_oadd_le hPF hW₂F hr'F hW₁le
    have h1 := hLBI (ofSummands rest) hW₂F hrW₂ hW₂r'
    rw [hW₁e, show oadd (Tm.Psi .zero (.Om c) Vp) (ofSummands rest) =
        oadd (ofSummands [.Psi .zero (.Om c) Vp]) (ofSummands rest) from rfl,
      fund_oadd_pre (nfl_of_wnf_principal hPF hPp) hW₂F hW₂0 hgeν]
    exact oadd_le_oadd hPF hrF (fund_wnf hW₂F WNF.zero) h1
  · -- `ν > P`
    have hν1 : ν ≠ .one := fun e => by
      rw [e] at hνP
      exact absurd (lt_oneY hPF hνP) (by intro e'; cases e')
    by_cases hrest : rest = []
    · subst hrest
      have hW₁ν : W₁ = ν := by rw [hW₁e]; rfl
      have hPν0 : Lt (.Psi .zero (.Om c) Vp) (fund ν .zero) := by
        by_cases hνΩ : Lt ν (.Om c)
        · obtain ⟨Vν, rfl⟩ := band_om_prin hπ hcs hνN.1 hνN.2
            (lt_transY (omBase_wnf hπ hcs).1 hPF hνN.1 (omBase_lt_psi hq) hνP) hνΩ
          have hνfr : Tm.Psi .zero (.Om c) Vν ∈ fr (.Om c) W := by
            rw [hWe, hW₁ν]
            exact fr_oadd_of_right hHF hνN.1 (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hνΩ)
          obtain ⟨hVνA, f, hf, hPf⟩ := built_over hq hy hνN.1 hAVp hfrA hνP (hfr _ hνfr)
          have hVν0 : Vν ≠ .zero := fun e => by rw [e] at hf; simp [fr] at hf
          exact seed_lt_first hνN.1 hq hVν0 (lt_transY hνN.1.psi.aF hy.psi.aF hq.psi.aF hVνA hAVp) hf hPf
        · obtain ⟨f, hf, hPf⟩ := hprot
          have hfF := hw.psi.aF.of_mem_subs (fr_spec hf).1
          rw [hWe] at hf
          rcases mem_fr_oadd hHF hW₁F hf with hf | hf
          · exact absurd (hfrH f hf) (not_lt_of_leY hPF hfF hPf)
          · rw [hW₁ν] at hf
            have hfΩ := (fr_spec hf).2
            have hfν : Lt f ν := lt_of_lt_of_leY hfF hπ hνN.1 hfΩ (le_of_not_ltY hνN.1 hπ hνΩ)
            have hfne : f ≠ ν := fun e => by rw [e] at hfν; exact Lt.irrefl _ hfν
            obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hνN.1 hνN.2 hν1
            exact lt_of_le_of_ltY hPF hfF (fund_wnf hνN.1 WNF.zero) hPf
              (gap_first hνN.1 hνN.2 hd0 hd1 (fr_spec hf).1 hfne hfν)
      rw [hW₁ν]
      exact Or.inr (homog_gt (homog_first hνN.1 hνN.2) (fund_wnf hνN.1 WNF.zero) hPF hPp hrF hrP hPν0)
    · have hW₂0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hrest (nfl_principal hrestN)
      rw [hW₁e, show oadd ν (ofSummands rest) = oadd (ofSummands [ν]) (ofSummands rest) from rfl,
        fund_oadd_pre (nfl_of_wnf_principal hνN.1 hνN.2) hW₂F hW₂0 hgeν]
      refine Or.inr (lt_of_lt_of_leY (wnf_oadd hPF hrF) hνN.1 (wnf_oadd hνN.1 (fund_wnf hW₂F WNF.zero)) ?_
        (le_oadd_left hνN.1 (fund_wnf hW₂F WNF.zero)))
      exact oadd_lt_prin hPF hrF hνN.2 hνP (lt_transY hrF hPF hνN.1 hrP hνP)

/-! ### 挿入の場合 -/

/-- 大きい順の並びの前半の元は後半の元以上 -/
theorem nfl_split_ge {pre rest : List Tm} (hN : NFL (pre ++ rest)) : ∀ s, s ∈ pre → ∀ u, u ∈ rest → Le u s := by
  intro s hs u hu
  have hpre := nfl_append_left hN
  have hrest := nfl_append_right hN
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hu
  have h' : NFL (pre ++ L1 ++ u :: L2) := by simpa [List.append_assoc] using hN
  exact le_of_ne_gtY (hrest.1 u hu).1 (hpre.1 s hs).1 (le_of_nfl_append h' s (List.mem_append_left _ hs))

/-- `P ≤ x < Ω_c`（`P` は帯の節点）なら `x` は `P` 以上の前線を持つ -/
theorem front_of_ge {c Vp x : Tm} (hq : WNF (.Psi .zero (.Om c) Vp)) (hx : WNF x) (hxΩ : Lt x (.Om c))
    (hPx : Le (.Psi .zero (.Om c) Vp) x) : ∃ f, f ∈ fr (.Om c) x ∧ Le (.Psi .zero (.Om c) Vp) f := by
  have hπ := hq.psi.piF
  have hcs : isSucc c = true := (WNF.psiOm hq).2.2.1
  have hPp : isPrincipal (Tm.Psi .zero (.Om c) Vp) = true := rfl
  have hN := nfl_summands hx
  have hx0 : x ≠ .zero := fun e => by
    rw [e] at hPx
    rcases hPx with e' | h
    · cases e'
    · exact not_lt_zero _ h
  obtain ⟨h, l, hs⟩ : ∃ h l, summands x = h :: l := by
    cases e : summands x with
    | nil => exact absurd (eq_zero_of_summands_nil e) hx0
    | cons a l => exact ⟨a, l, rfl⟩
  have hhm : h ∈ summands x := by rw [hs]; exact List.mem_cons_self
  have hhN := hN.1 h hhm
  rw [hs] at hN
  have hPh : Le (.Psi .zero (.Om c) Vp) h := by
    refine le_of_not_ltY hhN.1 hq fun hlt => ?_
    have h1 := lt_prin_of_summands_le hx hhN.1 hhN.2 hq hPp hlt fun u hu => le_head_mem hN (hs ▸ hu)
    exact not_lt_of_leY hq hx hPx h1
  have hhΩ : Lt h (.Om c) := lt_of_le_of_ltY hhN.1 hx hπ (summand_le hx hhm) hxΩ
  obtain ⟨V, hV⟩ := band_om_prin hπ hcs hhN.1 hhN.2
    (lt_of_lt_of_leY (omBase_wnf hπ hcs).1 hq hhN.1 (omBase_lt_psi hq) hPh) hhΩ
  refine ⟨h, (mem_fr_iff hx).mpr ⟨h, hhm, ?_⟩, hPh⟩
  exact mem_fr_self (Or.inr ⟨_, _, _, hV⟩) hhΩ

/-- 挿入の場合（`A < W_hi`）：`Ψ^0(A) ≤ w[0]` -/
theorem seed_ins_lt {c W B P p k x RW : Tm} {HW LW : List Tm}
    (hw : WNF (.Psi .zero (.Om c) W)) (hBF : WNF B) (hPF : WNF P) (hpF : WNF p) (hpp : isPrincipal p = true)
    (hp1 : p ≠ .one) (hy : WNF (.Psi .zero (.Om c) (nsum B P))) (hDW : DescT B W)
    (hsum : summands W = HW ++ RW :: LW) (hpR : Lt p RW)
    (hins : fund (.Psi .zero (.Om c) W) .zero = .Psi .zero (.Om c) (oadd (ofSummands HW) (nsum (oadd k x) p)))
    (hk : WNF k) (hkn : NodeOrZero k) (hx : WNF x) (hRx : Le (fund RW .zero) x) (hkxR : Lt (oadd k x) RW)
    (hxC : ∀ g d, WNF g → WNF d → inC x g d = true → inC (fund RW .zero) g d = true) (hxs : ¬ isSucc x = true)
    (hPp : Le P p) (hpw : Lt p (fund (.Psi .zero (.Om c) W) .zero))
    (hlt : Lt (nsum B P) (ofSummands (HW ++ [RW]))) :
    Le (.Psi .zero (.Om c) (nsum B P)) (fund (.Psi .zero (.Om c) W) .zero) := by
  have hWF := hw.psi.aF
  have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
  have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
  have hHRN := nfl_append_left hN2
  have hLWN := nfl_append_right hN2
  have hHWN := nfl_append_left hHRN
  have hHWF := wnf_ofSummands hHWN
  have hRN := hN.1 RW (List.mem_append_right _ List.mem_cons_self)
  have hhiF := wnf_ofSummands hHRN
  have hkx := wnf_oadd hk hx
  have hAF := wnf_nsum hBF hPF
  -- `W = W_hi ⊕ L`、`W_hi ∈ D(W)`
  have hWe : W = oadd (ofSummands (HW ++ [RW])) (ofSummands LW) :=
    eq_oadd_of_summands hWF (by rw [hsum]; simp)
  have hDhi : DescT (ofSummands (HW ++ [RW])) W := by
    rw [hWe]
    exact desc_prefix hHRN (wnf_ofSummands hLWN) fun s hs u hu => by
      rw [summands_ofSummands _ (nfl_principal hLWN)] at hu
      exact nfl_split_ge hN2 s hs u hu
  -- `B ∈ D(W_hi[0])`
  have hBlt : Lt B (ofSummands (HW ++ [RW])) := lt_of_le_of_ltY hBF hAF hhiF (le_nsum_left hBF hPF) hlt
  have hDB := desc_lin hhiF hBlt hDhi hWF hDW
  have hDB0 := hDB.of_ne (fun e => by rw [e] at hBlt; exact Lt.irrefl _ hBlt)
  have hsHR : summands (ofSummands (HW ++ [RW])) = HW ++ [RW] := summands_ofSummands _ (nfl_principal hHRN)
  have hfhi : fund (ofSummands (HW ++ [RW])) .zero = oadd (ofSummands HW) (fund RW .zero) :=
    fund_of_summands_last HW hhiF hsHR
  have hR0F := fund_wnf hRN.1 WNF.zero
  have hhi0F := fund_wnf hhiF WNF.zero
  have hle1 : Le (fund (ofSummands (HW ++ [RW])) .zero) (oadd (ofSummands HW) (oadd k x)) := by
    rw [hfhi]
    exact oadd_le_oadd hHWF hR0F hkx (le_transY hR0F hx hkx hRx (le_oadd_right hk hx))
  have hBle := DescT.le hBF hhi0F hDB0
  -- `A ≤ V_ins`
  have hgeH : ∀ s, s ∈ HW → ∀ u, u ∈ summands (oadd k x) → Le u s := fun s hs u hu => by
    have hsN := hHWN.1 s hs
    have hRs : Le RW s := le_of_ne_gtY hRN.1 hsN.1 (le_of_nfl_append hN s hs)
    exact summands_le_of_le hsN.1 hsN.2 hRN.1 hkx (fun v hv => by
      rw [summands_principal hRN.2, List.mem_singleton] at hv; rw [hv]; exact hRs) (Or.inr hkxR) u hu
  have hpH : ∀ s, s ∈ HW → Le p s := fun s hs => by
    have hsN := hHWN.1 s hs
    exact le_transY hpF hRN.1 hsN.1 (Or.inr hpR) (le_of_ne_gtY hRN.1 hsN.1 (le_of_nfl_append hN s hs))
  have hAle : Le (nsum B P) (oadd (ofSummands HW) (nsum (oadd k x) p)) := by
    have h1 := nsum_mono hBF (wnf_oadd hHWF hkx) hPF hpF
      (le_transY hBF hhi0F (wnf_oadd hHWF hkx) hBle hle1) hPp
    rwa [nsum_oadd_pre hHWN hkx hpF hpp hgeH hpH] at h1
  -- `V_ins` の閉包
  have hqI : WNF (.Psi .zero (.Om c) (oadd (ofSummands HW) (nsum (oadd k x) p))) := hins ▸ fund_wnf hw WNF.zero
  have hVF := hqI.psi.aF
  have hzF := wnf_nsum hkx hpF
  have hp0 : p ≠ .zero := fun e => by rw [e] at hpp; cases hpp
  have hz0 : nsum (oadd k x) p ≠ .zero := fun e => by
    have h1 := le_nsum_right hkx hpF
    rw [e] at h1
    rcases h1 with e' | h'
    · exact hp0 e'
    · exact not_lt_zero _ h'
  have hkxs : ¬ isSucc (oadd k x) = true := by
    by_cases hx0 : x = .zero
    · rw [hx0, oadd_zero]; exact hkn.ns
    · exact not_succ_oadd hk hx hx0 hxs
  have hps : ¬ isSucc p = true := by
    rw [isSucc_principal hpp]
    simpa using hp1
  have hzs := not_succ_nsum hkx hpF hkxs hps
  have hVs : ¬ isSucc (oadd (ofSummands HW) (nsum (oadd k x) p)) = true := not_succ_oadd hHWF hzF hz0 hzs
  have hV0 : Lt .zero (oadd (ofSummands HW) (nsum (oadd k x) p)) := zero_lt fun e => by
    have h1 := le_oadd_right hHWF hzF
    rw [e] at h1
    rcases h1 with e' | h'
    · exact hz0 e'
    · exact not_lt_zero _ h'
  have hCI := inC_arg_psi hqI
  obtain ⟨hHC, hzC⟩ := inC_oadd_parts hN hzF (nsum_lt_prin hkx hpF hRN.2 hkxR hpR) hCI
  have hkxC := inC_nsum_left hkx hpF hzC
  have hxC' : inC x (oadd (ofSummands HW) (nsum (oadd k x) p))
      (.Psi .zero (.Om c) (oadd (ofSummands HW) (nsum (oadd k x) p))) = true :=
    (inC_iff_summands hx).mpr fun s hs => by
      refine inC_of_mem_summands hkx hkxC ?_
      cases hsx : summands x with
      | nil => rw [hsx] at hs; cases hs
      | cons h t =>
        rw [summands_oadd hsx (nfl_principal (nfl_summands hk)) (nfl_principal (nfl_summands hx))]
        exact List.mem_append_right _ (hsx ▸ hs)
  have hR0C := hxC _ _ hVF hqI hxC'
  have hhi0C : inC (fund (ofSummands (HW ++ [RW])) .zero) (oadd (ofSummands HW) (nsum (oadd k x) p))
      (.Psi .zero (.Om c) (oadd (ofSummands HW) (nsum (oadd k x) p))) = true := by
    rw [hfhi]
    exact inC_oadd hHWF hR0F hHC hR0C
  have hBC := inC_of_descT hVF hqI hV0 hDB0 hhi0F
    (fun u σ hu _ _ hdu => bigOK_of_ns (seqI_dom_big hu hdu).1.hσF hVF hVs) hhi0C
  have hPlt : Lt P (.Psi .zero (.Om c) (oadd (ofSummands HW) (nsum (oadd k x) p))) :=
    lt_of_le_of_ltY hPF hpF hqI hPp (hins ▸ hpw)
  have hPC : inC P (oadd (ofSummands HW) (nsum (oadd k x) p))
      (.Psi .zero (.Om c) (oadd (ofSummands HW) (nsum (oadd k x) p))) = true := WFY.inC_of_ltY _ hPF hqI hPlt
  rw [hins]
  exact le_psi_of_inC hy hqI hAle (inC_nsum hBF hPF hBC hPC)

/-- 素の近似の 0 番目による矛盾：`A ≤ W[0]` で `W[0]` が `P` 以上の前線を持てば、`y ≤ Ψ^0(V)`。
    挿入（`Ψ^0(V) < p`、`p` は `W` の前線で `y` 未満）とは両立しない -/
theorem seed_plain_contra {c B P Vp V W p : Tm} (hy : WNF (.Psi .zero (.Om c) (nsum B P)))
    (hBF : WNF B) (hq : WNF (.Psi .zero (.Om c) Vp)) (hPe : P = .Psi .zero (.Om c) Vp)
    (hw : WNF (.Psi .zero (.Om c) W)) (hWVp : Lt W Vp)
    (hqV : WNF (.Psi .zero (.Om c) V)) (hW0V : Le (fund W .zero) V)
    (hC : inC (fund W .zero) V (.Psi .zero (.Om c) V) = true) (hVd : V = fund W .zero ∨ ¬ isSucc V = true)
    (hVW : Lt V W) (hqp : Lt (.Psi .zero (.Om c) V) p) (hpm : p ∈ fr (.Om c) W)
    (hfr : ∀ f, f ∈ fr (.Om c) W → Lt f (.Psi .zero (.Om c) (nsum B P)))
    (hDW0 : DescT B (fund W .zero)) (hAW0 : Le (nsum B P) (fund W .zero))
    (hfr0 : ∃ f, f ∈ fr (.Om c) (fund W .zero) ∧ Le P f) : False := by
  subst hPe
  have hWF := hw.psi.aF
  have hW0F := fund_wnf hWF WNF.zero
  have hPF := hq
  obtain ⟨f, hf, hPf⟩ := hfr0
  have hfV := fr_lt_of_inC_psi hqV hW0F hC f hf
  have hfF := hW0F.of_mem_subs (fr_spec hf).1
  have hPV : Lt (.Psi .zero (.Om c) Vp) (.Psi .zero (.Om c) V) := lt_of_le_of_ltY hPF hfF hqV hPf hfV
  have hfrV := psi_front_ge hqV hq (lt_transY hqV.psi.aF hWF hq.psi.aF hVW hWVp) hPV
  have h1 := seed_le_of_V hy hBF hPF hqV (le_transY (wnf_nsum hBF hPF) hW0F hqV.psi.aF hAW0 hW0V) hPV hfrV
    hW0F hDW0 hW0V hC hVd
  have hpF := hWF.of_mem_subs (fr_spec hpm).1
  have h2 := hfr p hpm
  exact not_lt_of_leY hy hqV h1 (lt_transY hqV hpF hy hqp h2)

/-! ### 挿入で `A ≥ W_hi` の場合の加数の並び -/

/-- 並び `l ++ [a] = m ++ [b]` なら `a = b`・`l = m` -/
theorem append_singleton_inj {l m : List Tm} {a b : Tm} (h : l ++ [a] = m ++ [b]) : l = m ∧ a = b := by
  have h1 := List.append_inj' h rfl
  exact ⟨h1.1, by simpa using h1.2⟩

/-- 種より大きい加数だけの場合、挿入で `A ≥ W_hi` なら `W = B ⊕ L`（`L` の加数は `p` 以下）で `P < L` -/
theorem seed_gt_ins_split {W B P p RW : Tm} {HW LW : List Tm}
    (hWF : WNF W) (hBF : WNF B) (hPF : WNF P) (hpF : WNF p)
    (hBbig : ∀ u, u ∈ summands B → Lt p u) (hBP : NFL (summands B ++ [P]))
    (hsum : summands W = HW ++ RW :: LW) (hpR : Lt p RW) (hLW : ∀ s, s ∈ LW → Le s p) (hPple : Le P p)
    (hAW : Lt (oadd B P) W) (hge : ¬ Lt (oadd B P) (ofSummands (HW ++ [RW]))) :
    W = oadd B (ofSummands LW) ∧ Lt P (ofSummands LW) := by
  have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
  have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
  have hHRN := nfl_append_left hN2
  have hLWN := nfl_append_right hN2
  have hRN := hN.1 RW (List.mem_append_right _ List.mem_cons_self)
  have hAeq : oadd B P = ofSummands (summands B ++ [P]) := by
    rw [eq_oadd_last (wnf_ofSummands hBP) (summands_ofSummands _ (nfl_principal hBP)), ofSummands_summands B hBF]
  have hAF : WNF (oadd B P) := wnf_oadd hBF hPF
  have hsA : summands (oadd B P) = summands B ++ [P] := by
    rw [hAeq]; exact summands_ofSummands _ (nfl_principal hBP)
  have hhiF := wnf_ofSummands hHRN
  have hle : Le (ofSummands (HW ++ [RW])) (oadd B P) := le_of_not_ltY hAF hhiF hge
  -- 加数の並びの接頭辞
  obtain ⟨V', hV'⟩ := prefix_of_between (pre := HW ++ [RW]) (Y := []) (Z := LW) (by simpa using hHRN)
    (nfl_summands hAF)
    (by
      have := ne_gt_of_le hle
      rw [cmp_eq, summands_ofSummands _ (nfl_principal hHRN)] at this
      simpa using this)
    (by
      have := hAW
      unfold Lt at this
      rw [cmp_eq, hsum] at this
      simpa using this)
  have hV'lt : cmpList V' LW = .lt := by
    have := hAW
    unfold Lt at this
    rw [cmp_eq, hsum, hV'] at this
    rw [show HW ++ RW :: LW = (HW ++ [RW]) ++ LW by simp, cmpList_append_same] at this
    exact this
  have hPR : Lt P RW := lt_of_le_of_ltY hPF hpF hRN.1 hPple hpR
  -- `V'` は空でない
  obtain ⟨v₀, V'', rfl⟩ : ∃ v₀ V'', V' = v₀ :: V'' := by
    cases V' with
    | nil =>
      exfalso
      rw [List.append_nil, hsA] at hV'
      obtain ⟨-, e⟩ := append_singleton_inj hV'
      rw [e] at hPR
      exact Lt.irrefl _ hPR
    | cons v l => exact ⟨v, l, rfl⟩
  obtain ⟨l₀, LW'', hLWe⟩ : ∃ l₀ LW'', LW = l₀ :: LW'' := by
    cases LW with
    | nil => rw [cmpList_cons_nil] at hV'lt; cases hV'lt
    | cons a l => exact ⟨a, l, rfl⟩
  have hV'N : NFL (v₀ :: V'') := nfl_append_right (hV' ▸ nfl_summands hAF)
  have hv₀N := hV'N.1 v₀ List.mem_cons_self
  have hl₀m : l₀ ∈ LW := by rw [hLWe]; exact List.mem_cons_self
  have hl₀N := hLWN.1 l₀ hl₀m
  have hv₀l₀ : Le v₀ l₀ := by
    rw [hLWe] at hV'lt
    rcases cmpList_lt_cases hV'lt with h | ⟨h, -⟩
    · exact Or.inr (by unfold Lt; rw [cmp_principal hv₀N.2 hl₀N.2]; exact h)
    · exact Or.inl (eq_of_cmpP_eqY hv₀N.1 hl₀N.1 hv₀N.2 hl₀N.2 h)
  have hv₀p : Le v₀ p := le_transY hv₀N.1 hl₀N.1 hpF hv₀l₀ (hLW l₀ hl₀m)
  -- 並びの同定：`HW ++ [RW] = summands B`
  have hBe : HW ++ [RW] = summands B := by
    rw [hsA] at hV'
    rcases List.append_eq_append_iff.mp hV' with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · cases a' with
      | nil => simpa using h1
      | cons z zs => simp at h2
    · cases c' with
      | nil => simpa using h1.symm
      | cons z zs =>
        exfalso
        have hz : v₀ = z := by simpa using (List.cons.inj h2).1
        have hzB : z ∈ summands B := by rw [h1]; simp
        rw [← hz] at hzB
        exact not_lt_of_leY hv₀N.1 hpF hv₀p (hBbig v₀ hzB)
  have hWe : W = oadd B (ofSummands LW) := by
    have := eq_oadd_of_summands hWF (show summands W = summands B ++ LW by rw [hsum, ← hBe]; simp)
    rwa [ofSummands_summands B hBF] at this
  refine ⟨hWe, ?_⟩
  rw [hWe] at hAW
  exact lt_of_oadd_lt hBF hPF (wnf_ofSummands hLWN) hAW

/-- 種より小さい加数だけの場合：`W = H ⊕ W₁` の `W₁` の先頭 `ν` が `Ω_c` 以上なら、挿入の `W_hi` は `H ⊕ ν` 以上 -/
theorem seed_lt_ins_big {c W A ν p RW : Tm} {H HW LW rest : List Tm} (hWF : WNF W) (hπF : WNF (.Om c))
    (hsum : summands W = HW ++ RW :: LW) (hLW : ∀ s, s ∈ LW → Le s p) (hpF : WNF p) (hpΩ : Lt p (.Om c))
    (hsW : summands W = H ++ ν :: rest) (hνΩ : Le (.Om c) ν) (hAν : Lt A (ofSummands (H ++ [ν]))) (hAF : WNF A) :
    Lt A (ofSummands (HW ++ [RW])) := by
  have hN : NFL (HW ++ RW :: LW) := hsum ▸ nfl_summands hWF
  have hN2 : NFL ((HW ++ [RW]) ++ LW) := by simpa using hN
  have hHRN := nfl_append_left hN2
  have hNν : NFL ((H ++ [ν]) ++ rest) := by simpa using (hsW ▸ nfl_summands hWF)
  have hHνN := nfl_append_left hNν
  have e : (H ++ [ν]) ++ rest = (HW ++ [RW]) ++ LW := by
    simp only [List.append_assoc, List.singleton_append]
    rw [← hsW, hsum]
  rcases List.append_eq_append_iff.mp e with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
  · -- `HW ++ [RW] = (H ++ [ν]) ++ a'`
    have hle : Le (ofSummands (H ++ [ν])) (ofSummands (HW ++ [RW])) := by
      rw [h1] at hHRN ⊢
      rw [eq_oadd_of_summands (wnf_ofSummands hHRN) (summands_ofSummands _ (nfl_principal hHRN))]
      exact le_oadd_left (wnf_ofSummands hHνN) (wnf_ofSummands (nfl_append_right hHRN))
    exact lt_of_lt_of_leY hAF (wnf_ofSummands hHνN) (wnf_ofSummands hHRN) hAν hle
  · cases c' with
    | nil =>
      simp at h1
      rw [h1.1, h1.2] at hAν
      exact hAν
    | cons z zs =>
      exfalso
      obtain ⟨zs', z', hzs⟩ : ∃ zs' z', z :: zs = zs' ++ [z'] := by
        rcases List.eq_nil_or_concat (z :: zs) with h | ⟨l, b, h⟩
        · cases h
        · exact ⟨l, b, by rw [h, List.concat_eq_append]⟩
      rw [hzs, ← List.append_assoc] at h1
      obtain ⟨-, hν⟩ := append_singleton_inj h1
      have hz'm : z' ∈ LW := by rw [h2, hzs]; simp
      rw [← hν] at hz'm
      have hνF := (hNν.1 ν (by simp)).1
      exact not_lt_of_leY hνF hpF (hLW ν hz'm) (lt_of_lt_of_leY hpF hπF hνF hpΩ hνΩ)

/-! ### 組み立て -/

/-- 種つきの近似の列（最後の加数 `R` は ω 型）：区間の崩壊の 0 番目は `t[n]` 以上 -/
theorem zle_seed {c X Vp R : Tm} {H L : List Tm} (n : Nat)
    (ht : WNF (.Psi .zero (.Om c) X)) (hsumX : summands X = H ++ R :: L)
    (hdR : dom R = .omega) (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (hq : WNF (.Psi .zero (.Om c) Vp)) (hPR : Lt (.Psi .zero (.Om c) Vp) R)
    (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp))
    (hfrR : ∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) Vp))
    (hy : WNF (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)))))
    (hy' : WNF (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp)))))
    (hgapX : ∀ f, f ∈ fr (.Om c) X →
      Lt f (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)))))
    (hy't : Lt (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp))))
      (.Psi .zero (.Om c) X))
    {W : Tm} (hw : WNF (.Psi .zero (.Om c) W))
    (h1 : Lt (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))))
      (.Psi .zero (.Om c) W))
    (h2 : Le (.Psi .zero (.Om c) W)
      (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp)))))
    (hfr : ∀ f, f ∈ fr (.Om c) W →
      Lt f (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))))) :
    Le (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))))
      (fund (.Psi .zero (.Om c) W) .zero) := by
  -- 記号
  have hXF := ht.psi.aF
  have hWF := hw.psi.aF
  have hπ : WNF (.Om c) := ht.psi.piF
  have hN : NFL (H ++ R :: L) := hsumX ▸ nfl_summands hXF
  have hHR : NFL (H ++ [R]) := by
    have : NFL ((H ++ [R]) ++ L) := by simpa using hN
    exact nfl_append_left this
  have hHN := nfl_append_left hHR
  have hHF := wnf_ofSummands hHN
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hrF := (hU.good n).1
  have hrR := (hU.good n).2.1
  have hr'F := (hU.good (n + 1)).1
  have hPF := hq
  have hPp : isPrincipal (Tm.Psi .zero (.Om c) Vp) = true := rfl
  obtain ⟨hAW, hWA', ⟨f₀, hf₀, hPf₀⟩, W₁, hW₁F, hWe, hrW₁, hW₁R, hge, hDr⟩ :=
    seed_basics n ht hsumX hdR hLR hq hPR hVp hfrH hfrR hy hy' hgapX hy't hw h1 h2 hfr
  have hf₀F := hWF.of_mem_subs (fr_spec hf₀).1
  -- `B = H ⊕ r`、`A = B # P`
  have hRs : ∀ s, s ∈ H → Le R s := fun s hs =>
    le_of_ne_gtY hRN.1 (hHN.1 s hs).1 (le_of_nfl_append (rest := []) hHR s hs)
  have hgeR : ∀ s, s ∈ H → ∀ u, u ∈ summands ((info R).seq.nat n) → Le u s := fun s hs u hu =>
    summands_le_of_le (hHN.1 s hs).1 (hHN.1 s hs).2 hRN.1 hrF (fun v hv => by
      rw [summands_principal hRN.2, List.mem_singleton] at hv; rw [hv]; exact hRs s hs) (Or.inr hrR) u hu
  have hPH : ∀ s, s ∈ H → Le (.Psi .zero (.Om c) Vp) s := fun s hs =>
    le_transY hPF hRN.1 (hHN.1 s hs).1 (Or.inr hPR) (hRs s hs)
  have hBF := wnf_oadd hHF hrF
  have hNs : nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp) =
      oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)) :=
    nsum_oadd_pre hHN hrF hPF hPp hgeR hPH
  have hyB := hNs ▸ hy
  have hfrB' := hNs ▸ hfr
  have hAF := wnf_nsum hBF hPF
  have hAWB : Lt (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp)) W := hNs ▸ hAW
  have hDB : DescT (oadd (ofSummands H) ((info R).seq.nat n)) W := by
    rw [hWe]; exact desc_oadd_pre hHN hDr hW₁F hge
  have hBW : Lt (oadd (ofSummands H) ((info R).seq.nat n)) W :=
    lt_of_le_of_ltY hBF hAF hWF (le_nsum_left hBF hPF) hAWB
  have hDB0 := hDB.of_ne (fun e => by rw [e] at hBW; exact Lt.irrefl _ hBW)
  have hW0F := fund_wnf hWF WNF.zero
  have hw0F := fund_wnf hw WNF.zero
  have hWHR : Lt W (oadd (ofSummands H) R) := by rw [hWe]; exact oadd_lt_oadd hHF hW₁F hRN.1 hW₁R
  have hWVp : Lt W Vp := lt_of_lt_of_leY hWF (wnf_oadd hHF hRN.1) hq.psi.aF hWHR hVp
  have hAVp := lt_transY hAF hWF hq.psi.aF hAWB hWVp
  have hfrP : fr (.Om c) (.Psi .zero (.Om c) Vp) = [.Psi .zero (.Om c) Vp] := by simp [fr, lt_psi_targetY hq]
  have hfrA : ∀ f, f ∈ fr (.Om c) (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp)) →
      Le f (.Psi .zero (.Om c) Vp) := by
    intro f hf
    rcases mem_fr_nsum hBF hPF hf with hf | hf
    · rcases mem_fr_oadd hHF hrF hf with hf | hf
      · exact Or.inr (hfrH f hf)
      · exact Or.inr (hfrR n f hf)
    · rw [hfrP, List.mem_singleton] at hf
      exact Or.inl hf
  have hW0 : W ≠ .zero := ne_zero_of_lt hAWB
  by_cases hs : isSucc W = true
  · -- 後者の引数
    have hq' := wnf_psi_om_pred hw hs
    have hlt := zside_om_succ hw hs
    have hW0e : fund W .zero = pred W := by rw [fund_eq, (dom_eq_one_iff hWF).mpr hs]
    have hDp : DescT (oadd (ofSummands H) ((info R).seq.nat n)) (pred W) := hW0e ▸ hDB0
    have hAp : Le (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp)) (pred W) :=
      le_of_lt_succT hAF (wnf_pred hWF) (by rw [succT_pred hWF hs]; exact hAWB)
    have hfrp : ∃ f, f ∈ fr (.Om c) (pred W) ∧ Le (.Psi .zero (.Om c) Vp) f := by
      refine ⟨f₀, ?_, hPf₀⟩
      rw [← fr_succT (.Om c) (pred W), succT_pred hWF hs]
      exact hf₀
    have h3 := le_psi_om_seed hyB hBF hPF ⟨pred W, wnf_pred hWF⟩ hq' hDp hAp hfrp
    rw [← hNs]
    exact le_transY hyB hq' hw0F h3 (Or.inr hlt)
  -- 極限の引数
  obtain ⟨V, hqV, hW0V, hC, hVd, hVW, hcase⟩ := zcase_om_lim hw hW0 hs
  have hVVp : Lt V Vp := lt_transY hqV.psi.aF hWF hq.psi.aF hVW hWVp
  have hPV_of : (∀ f, f ∈ fr (.Om c) W → Le f (.Psi .zero (.Om c) V)) →
      Lt (.Psi .zero (.Om c) Vp) (.Psi .zero (.Om c) V) := fun hfrV => by
    rcases le_transY hPF hf₀F hqV hPf₀ (hfrV f₀ hf₀) with e | h
    · exfalso
      cases e
      exact Lt.irrefl _ hVVp
    · exact h
  rw [← hNs]
  rcases seed_split hRN.1 hRN.2 hdR n hq (hfrR n) with hgt | hlo
  · -- 種より大きい加数だけ（`A = B + P`）
    have hsB : summands (oadd (ofSummands H) ((info R).seq.nat n)) = H ++ summands ((info R).seq.nat n) :=
      summands_oadd_le hHN hrF hgeR
    have hBbig : ∀ u, u ∈ summands (oadd (ofSummands H) ((info R).seq.nat n)) → Lt (.Psi .zero (.Om c) Vp) u := by
      intro u hu
      rw [hsB] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact lt_of_lt_of_leY hPF hRN.1 (hHN.1 u hu).1 hPR (hRs u hu)
      · exact hgt u hu
    have hfrB : ∀ f, f ∈ fr (.Om c) (oadd (ofSummands H) ((info R).seq.nat n)) → Lt f (.Psi .zero (.Om c) Vp) := by
      intro f hf
      rcases mem_fr_oadd hHF hrF hf with hf | hf
      · exact hfrH f hf
      · exact hfrR n f hf
    have hBΩ : ∀ u, u ∈ summands (oadd (ofSummands H) ((info R).seq.nat n)) → Le (.Om c) u := fun u hu =>
      summand_ge_om hBF hq hfrB hu (hBbig u hu)
    have hBPN : NFL (summands (oadd (ofSummands H) ((info R).seq.nat n)) ++ [.Psi .zero (.Om c) Vp]) :=
      nfl_append (nfl_summands hBF) (nfl_of_wnf_principal hq rfl) fun a b ha hb => by
        have hb' : b = .Psi .zero (.Om c) Vp := by simpa using hb.symm
        rw [hb']
        exact ne_gt_of_le (Or.inr (hBbig a (List.mem_of_getLast? ha)))
    have hBPe : nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp) =
        oadd (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp) := by
      have h1 := nsum_insert (lo := []) (P := .Psi .zero (.Om c) Vp) hBPN
      rw [List.append_nil, ofSummands_summands _ hBF] at h1
      rw [h1, eq_oadd_last (wnf_ofSummands hBPN) (summands_ofSummands _ (nfl_principal hBPN)),
        ofSummands_summands _ hBF]
    rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
    · -- 素の近似
      have hPV := hPV_of hfrV
      have hBV : Le (oadd (ofSummands H) ((info R).seq.nat n)) V :=
        le_transY hBF hW0F hqV.psi.aF (DescT.le hBF hW0F hDB0) hW0V
      have hAV := seed_gt_plain hBF hq hBbig hfrB hqV hVVp hPV hBV
      have hfrV' := psi_front_ge hqV hq hVVp hPV
      exact le_transY hyB hqV hw0F (seed_le_of_V hyB hBF hPF hqV hAV hPV hfrV' hW0F hDB0 hW0V hC hVd) hle
    · -- 種の挿入
      have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
      have hpn := fr_node hpm
      have hpp : isPrincipal p = true := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
      have hp1 : p ≠ .one := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> intro e <;> cases e
      have hPple : Le (.Psi .zero (.Om c) Vp) p := le_transY hPF hf₀F hpF hPf₀ (hfp f₀ hf₀)
      have hpΩ : Lt p (.Om c) := (fr_spec hpm).2
      rcases hins with ⟨hall, -⟩ | ⟨HW, RW, LW, k, x, hsum, hpR, hLW, hins, hk, hkn, hx, hRx, hkxR, hxC, hxs⟩
      · -- 全ての加数が `p` 以下：起こらない
        exfalso
        have hr0 := hU.pos n
        obtain ⟨b, bs, hsb⟩ : ∃ b bs, summands (oadd (ofSummands H) ((info R).seq.nat n)) = b :: bs := by
          cases e : summands (oadd (ofSummands H) ((info R).seq.nat n)) with
          | nil =>
            exfalso
            have := le_oadd_right hHF hrF
            rw [eq_zero_of_summands_nil e] at this
            rcases this with e' | h'
            · exact hr0 e'
            · exact not_lt_zero _ h'
          | cons a l => exact ⟨a, l, rfl⟩
        have hbm : b ∈ summands (oadd (ofSummands H) ((info R).seq.nat n)) := by rw [hsb]; exact List.mem_cons_self
        have hbN := (nfl_summands hBF).1 b hbm
        have hWb : Lt W b := lt_prin_of_summands_le hWF hpF hpp hbN.1 hbN.2
          (lt_of_lt_of_leY hpF hπ hbN.1 hpΩ (hBΩ b hbm)) hall
        exact Lt.asymmY hBF hWF hBW (lt_of_lt_of_leY hWF hbN.1 hBF hWb (summand_le hBF hbm))
      · by_cases hlt : Lt (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp))
            (ofSummands (HW ++ [RW]))
        · exact seed_ins_lt hw hBF hPF hpF hpp hp1 hyB hDB hsum hpR hins hk hkn hx hRx hkxR hxC hxs hPple hpw hlt
        · exfalso
          rw [hBPe] at hlt
          obtain ⟨hWe2, hPL⟩ := seed_gt_ins_split hWF hBF hPF hpF
            (fun u hu => lt_of_lt_of_leY hpF hπ (summands_WNF _ hBF u hu).1 hpΩ (hBΩ u hu)) hBPN hsum hpR hLW hPple
            (hBPe ▸ hAWB) hlt
          have hLWN : NFL LW :=
            nfl_append_right (show NFL ((HW ++ [RW]) ++ LW) by simpa using (hsum ▸ nfl_summands hWF))
          have hLF := wnf_ofSummands hLWN
          have hsL : summands (ofSummands LW) = LW := summands_ofSummands _ (nfl_principal hLWN)
          have hL0 : ofSummands LW ≠ .zero := ne_zero_of_lt hPL
          have hgeBL : ∀ s, s ∈ summands (oadd (ofSummands H) ((info R).seq.nat n)) →
              ∀ u, u ∈ summands (ofSummands LW) → Le u s := fun s hs u hu => by
            rw [hsL] at hu
            have hsF := (summands_WNF _ hBF s hs).1
            exact Or.inr (lt_of_le_of_ltY (hLWN.1 u hu).1 hpF hsF (hLW u hu)
              (lt_of_lt_of_leY hpF hπ hsF hpΩ (hBΩ s hs)))
          have hW0e : fund W .zero = oadd (oadd (ofSummands H) ((info R).seq.nat n)) (fund (ofSummands LW) .zero) := by
            have := fund_oadd_pre (nfl_summands hBF) hLF hL0 hgeBL
            rw [ofSummands_summands _ hBF] at this
            rw [hWe2]
            exact this
          -- `P ≤ L[0]`
          have hcs : isSucc c = true := (WNF.psiOm hq).2.2.1
          obtain ⟨μ, rest, hLWe⟩ : ∃ μ rest, LW = μ :: rest := by
            cases LW with
            | nil => exact absurd rfl hL0
            | cons a l => exact ⟨a, l, rfl⟩
          have hμm : μ ∈ LW := by rw [hLWe]; exact List.mem_cons_self
          have hμN := hLWN.1 μ hμm
          have hLWN' : NFL (μ :: rest) := hLWe ▸ hLWN
          have hμle : ∀ u, u ∈ summands (ofSummands LW) → Le u μ := fun u hu => by
            rw [hsL, hLWe] at hu
            exact le_head_mem hLWN' hu
          have hPμ : Le (.Psi .zero (.Om c) Vp) μ := by
            refine le_of_not_ltY hμN.1 hPF fun hμP => ?_
            have := lt_prin_of_summands_le hLF hμN.1 hμN.2 hPF hPp hμP hμle
            exact Lt.asymmY hPF hLF hPL this
          have hμΩ : Lt μ (.Om c) := lt_of_le_of_ltY hμN.1 hpF hπ (hLW μ hμm) hpΩ
          have hPL0 : Le (.Psi .zero (.Om c) Vp) (fund (ofSummands LW) .zero) := by
            by_cases hrest : rest = []
            · subst hrest
              rw [hLWe]
              have hLμ : ofSummands [μ] = μ := rfl
              rw [hLWe, hLμ] at hPL
              obtain ⟨Vμ, hVμe⟩ := band_om_prin hπ hcs hμN.1 hμN.2
                (lt_transY (omBase_wnf hπ hcs).1 hPF hμN.1 (omBase_lt_psi hq) hPL) hμΩ
              have hμW : μ ∈ summands W := by rw [hsum, hLWe]; simp
              have hμfr : μ ∈ fr (.Om c) W := (mem_fr_iff hWF).mpr ⟨μ, hμW, mem_fr_self (Or.inr ⟨_, _, _, hVμe⟩) hμΩ⟩
              rw [hVμe] at hμN hPL hμfr ⊢
              obtain ⟨hVμA, f, hf, hPf⟩ := built_over hq hyB hμN.1 hAVp hfrA hPL (hfrB' _ hμfr)
              have hVμ0 : Vμ ≠ .zero := fun e => by rw [e] at hf; simp [fr] at hf
              exact Or.inr (seed_lt_first hμN.1 hq hVμ0 (lt_transY hμN.1.psi.aF hAF hq.psi.aF hVμA hAVp) hf hPf)
            · have hrN := nfl_tail hLWN'
              have hRF := wnf_ofSummands hrN
              have hR0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hrest (nfl_principal hrN)
              have hLe : ofSummands LW = oadd μ (ofSummands rest) := by
                rw [hLWe]
                exact eq_oadd_of_summands (pre := [μ]) (rest := rest) (wnf_ofSummands hLWN') (by
                  rw [summands_ofSummands _ (nfl_principal hLWN')]; rfl)
              have hgeμ : ∀ s, s ∈ [μ] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
                intro s hs u hu
                rw [List.mem_singleton] at hs
                rw [summands_ofSummands _ (nfl_principal hrN)] at hu
                rw [hs]
                exact le_head_mem hLWN' (List.mem_cons_of_mem _ hu)
              rw [hLe, show oadd μ (ofSummands rest) = oadd (ofSummands [μ]) (ofSummands rest) from rfl,
                fund_oadd_pre (nfl_of_wnf_principal hμN.1 hμN.2) hRF hR0 hgeμ]
              exact le_transY hPF hμN.1 (wnf_oadd hμN.1 (fund_wnf hRF WNF.zero)) hPμ
                (le_oadd_left hμN.1 (fund_wnf hRF WNF.zero))
          -- `L[0]` は `P` 以上の前線を持つ
          have hLΩ : Lt (ofSummands LW) (.Om c) :=
            lt_prin_of_summands_le hLF hpF hpp hπ rfl hpΩ fun u hu => by rw [hsL] at hu; exact hLW u hu
          have hL0F := fund_wnf hLF WNF.zero
          have hL0Ω : Lt (fund (ofSummands LW) .zero) (.Om c) :=
            lt_of_le_of_ltY hL0F hLF hπ (fund_zero_le hLF) hLΩ
          obtain ⟨f, hf, hPf⟩ := front_of_ge hq hL0F hL0Ω hPL0
          have hfW0 : f ∈ fr (.Om c) (fund W .zero) := by
            rw [hW0e]
            exact fr_oadd_of_right hBF hL0F hf
          have hAW0 : Le (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp)) (fund W .zero) := by
            rw [hW0e, hBPe]
            exact oadd_le_oadd hBF hPF hL0F hPL0
          exact seed_plain_contra hyB hBF hq rfl hw hWVp hqV hW0V hC hVd hVW hqp hpm hfrB' hDB0 hAW0 ⟨f, hfW0, hPf⟩
  · -- 種より小さい加数だけ（`A = H ⊕ P ⊕ r`）
    have hns := nsum_eq_oadd_of_lt hrF hPF hPp hlo
    have hrP := lt_of_summands_lt hrF hPF hPp hlo
    have hW₁le : Le W₁ (nsum ((info R).seq.nat (n + 1)) (.Psi .zero (.Om c) Vp)) := by
      rw [hWe] at hWA'
      exact le_of_oadd_le hHF hW₁F (wnf_nsum hr'F hPF) hWA'
    have hfrA₀ : ∀ f, f ∈ fr (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))) →
        Le f (.Psi .zero (.Om c) Vp) := hNs ▸ hfrA
    have hAVp₀ : Lt (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp))) Vp := hNs ▸ hAVp
    have hnoskip := seed_lt_noskip hHN hrF hr'F hq hlo (seed_split hRN.1 hRN.2 hdR (n + 1) hq (hfrR (n + 1)))
      (hU.pos (n + 1)) (hLR n) hy hAVp₀ hfrA₀ hfrH hw hfr ⟨f₀, hf₀, hPf₀⟩ hW₁F hWe hrW₁ hge hW₁le
    have hAW0 : Le (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp)) (fund W .zero) :=
      hNs ▸ hnoskip
    rcases hcase with ⟨hle, hfrV⟩ | ⟨p, hpm, hfp, hqp, hpw, hins⟩
    · -- 素の近似
      have hPV := hPV_of hfrV
      have hfrV' := psi_front_ge hqV hq hVVp hPV
      exact le_transY hyB hqV hw0F (seed_le_of_V hyB hBF hPF hqV
        (le_transY hAF hW0F hqV.psi.aF hAW0 hW0V) hPV hfrV' hW0F hDB0 hW0V hC hVd) hle
    · -- 種の挿入
      have hpF : WNF p := hWF.of_mem_subs (fr_spec hpm).1
      have hpn := fr_node hpm
      have hpp : isPrincipal p = true := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
      have hp1 : p ≠ .one := by rcases hpn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> intro e <;> cases e
      have hPple : Le (.Psi .zero (.Om c) Vp) p := le_transY hPF hf₀F hpF hPf₀ (hfp f₀ hf₀)
      have hpΩ : Lt p (.Om c) := (fr_spec hpm).2
      rcases hins with ⟨hall, -⟩ | ⟨HW, RW, LW, k, x, hsum, hpR, hLW, hins, hk, hkn, hx, hRx, hkxR, hxC, hxs⟩
      · -- 全ての加数が `p` 以下
        exfalso
        have hWΩ : Lt W (.Om c) := lt_prin_of_summands_le hWF hpF hpp hπ rfl hpΩ hall
        have hW0Ω := lt_of_le_of_ltY hW0F hWF hπ (fund_zero_le hWF) hWΩ
        have hPW0 : Le (.Psi .zero (.Om c) Vp) (fund W .zero) :=
          le_transY hPF hAF hW0F (le_nsum_right hBF hPF) hAW0
        obtain ⟨f, hf, hPf⟩ := front_of_ge hq hW0F hW0Ω hPW0
        exact seed_plain_contra hyB hBF hq rfl hw hWVp hqV hW0V hC hVd hVW hqp hpm hfrB' hDB0 hAW0 ⟨f, hf, hPf⟩
      · by_cases hlt : Lt (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp))
            (ofSummands (HW ++ [RW]))
        · exact seed_ins_lt hw hBF hPF hpF hpp hp1 hyB hDB hsum hpR hins hk hkn hx hRx hkxR hxC hxs hPple hpw hlt
        · exfalso
          have hW₁0 : W₁ ≠ .zero := ne_zero_of_lt hrW₁
          obtain ⟨ν, rest, hsW₁⟩ : ∃ ν rest, summands W₁ = ν :: rest := by
            cases h : summands W₁ with
            | nil => exact absurd (eq_zero_of_summands_nil h) hW₁0
            | cons a l => exact ⟨a, l, rfl⟩
          have hW₁N := nfl_summands hW₁F
          rw [hsW₁] at hW₁N
          have hνN := hW₁N.1 ν List.mem_cons_self
          have hsW : summands W = H ++ ν :: rest := by rw [hWe, summands_oadd_le hHN hW₁F hge, hsW₁]
          by_cases hνΩ : Le (.Om c) ν
          · -- `W_hi ≥ H ⊕ ν > A`
            have hPν : Lt (.Psi .zero (.Om c) Vp) ν := lt_of_lt_of_leY hPF hπ hνN.1 (lt_psi_targetY hq) hνΩ
            have hHνN : NFL (H ++ [ν]) := by
              have : NFL ((H ++ [ν]) ++ rest) := by simpa using (hsW ▸ nfl_summands hWF)
              exact nfl_append_left this
            have hAν : Lt (nsum (oadd (ofSummands H) ((info R).seq.nat n)) (.Psi .zero (.Om c) Vp))
                (ofSummands (H ++ [ν])) := by
              rw [hNs, hns, eq_oadd_last (wnf_ofSummands hHνN) (summands_ofSummands _ (nfl_principal hHνN))]
              exact oadd_lt_oadd hHF (wnf_oadd hPF hrF) hνN.1
                (oadd_lt_prin hPF hrF hνN.2 hPν (lt_transY hrF hPF hνN.1 hrP hPν))
            exact hlt (seed_lt_ins_big hWF hπ hsum hLW hpF hpΩ hsW hνΩ hAν hAF)
          · -- `ν < Ω_c`：`W₁ < Ω_c`
            have hνΩ' : Lt ν (.Om c) := by
              rcases triY hνN.1 hπ with h | h | h
              · exact h
              · exact absurd (Or.inl h.symm) hνΩ
              · exact absurd (Or.inr h) hνΩ
            have hW₁Ω : Lt W₁ (.Om c) := lt_prin_of_summands_le hW₁F hνN.1 hνN.2 hπ rfl hνΩ'
              fun u hu => le_head_mem hW₁N (hsW₁ ▸ hu)
            have hW₁0F := fund_wnf hW₁F WNF.zero
            have hW₁0Ω := lt_of_le_of_ltY hW₁0F hW₁F hπ (fund_zero_le hW₁F) hW₁Ω
            have hW0e : fund W .zero = oadd (ofSummands H) (fund W₁ .zero) := by
              rw [hWe]
              exact fund_oadd_pre hHN hW₁F hW₁0 hge
            have h3 : Le (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)) (fund W₁ .zero) := by
              rw [hW0e] at hnoskip
              exact le_of_oadd_le hHF (wnf_nsum hrF hPF) hW₁0F hnoskip
            have hPW₁0 : Le (.Psi .zero (.Om c) Vp) (fund W₁ .zero) :=
              le_transY hPF (wnf_nsum hrF hPF) hW₁0F (le_nsum_right hrF hPF) h3
            obtain ⟨f, hf, hPf⟩ := front_of_ge hq hW₁0F hW₁0Ω hPW₁0
            have hfW0 : f ∈ fr (.Om c) (fund W .zero) := by
              rw [hW0e]
              exact fr_oadd_of_right hHF hW₁0F hf
            exact seed_plain_contra hyB hBF hq rfl hw hWVp hqV hW0V hC hVd hVW hqp hpm hfrB' hDB0 hAW0
              ⟨f, hfW0, hPf⟩

/-- 種つきの近似の列（最後の加数 `R` は ω 型）の隣り合う項の区間の下界 -/
theorem lbi_seed_om {c X Vp R : Tm} {H L : List Tm}
    (ht : WNF (.Psi .zero (.Om c) X)) (hsumX : summands X = H ++ R :: L)
    (hdR : dom R = .omega) (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (hq : WNF (.Psi .zero (.Om c) Vp)) (hPR : Lt (.Psi .zero (.Om c) Vp) R)
    (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr (.Om c) (ofSummands H) → Lt f (.Psi .zero (.Om c) Vp))
    (hfrR : ∀ m f, f ∈ fr (.Om c) ((info R).seq.nat m) → Lt f (.Psi .zero (.Om c) Vp))
    (hd : dom (.Psi .zero (.Om c) X) = .omega)
    (hseq : ∀ m, (info (.Psi .zero (.Om c) X)).seq.nat m =
      .Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat m) (.Psi .zero (.Om c) Vp))))
    (n : Nat) :
    LBI ((info (.Psi .zero (.Om c) X)).seq.nat n) ((info (.Psi .zero (.Om c) X)).seq.nat (n + 1)) := by
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hy := hseq n ▸ (hG n).1
  have hy' := hseq (n + 1) ▸ (hG (n + 1)).1
  have hy't := hseq (n + 1) ▸ (hG (n + 1)).2.1
  have hπ := ht.psi.piF
  have hgapX : ∀ f, f ∈ fr (.Om c) X →
      Lt f (.Psi .zero (.Om c) (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi .zero (.Om c) Vp)))) := by
    intro f hf
    have hfs : f ∈ subs (.Psi .zero (.Om c) X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero (.Om c) X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero (.Om c) X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hseq n] at this
  rw [hseq n, hseq (n + 1)]
  refine lbi_om_of_zle hy hy' (lt_transY hy' ht hπ hy't (lt_psi_targetY ht)) fun W hw h1 h2 hfr => ?_
  exact zle_seed n ht hsumX hdR hLR hq hPR hVp hfrH hfrR hy hy' hgapX hy't hw h1 h2 hfr

end RTKA.Fund
