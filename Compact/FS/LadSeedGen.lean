import Compact.FS.LadSucc

/-! 種つきの列（一般の目標）の道具。

* `front_ge_of_between`：種 `P`（節点）より大きく目標 `π` 未満の主要項には `P` 以上の前線がある（`Ω_c` の帯の分類
  `band_om_prin` の置き換え）。`Ω_e` が `(P, π)` に入るなら `P ≤ e`、`K_n < π` なら `K_n ≤ P` を仮定する。
* `summand_ge_gen`：前線が全て `P` 未満の項の、`P` より大きい加数は `π` 以上。 -/

namespace RTKA.Fund

open Tm W

/-- 種 `P` より大きく `π` 未満の主要項には `P` 以上の前線がある -/
theorem front_ge_of_between {π P : Tm} (hπF : WNF π) (hPF : WNF P)
    (hPn : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPπ : Lt P π)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) π → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) π → Le (.K n) P) :
    ∀ u, WNF u → isPrincipal u = true → Lt P u → Lt u π → ∃ f, f ∈ fr π u ∧ Le P f := by
  intro u
  induction hsz : u.size using Nat.strongRecOn generalizing u with
  | ind N ih =>
  intro hu hup h1 h2
  cases u with
  | zero => exact absurd h1 (not_lt_zero _)
  | one =>
    exfalso
    have h0 := lt_oneY hPF h1
    rcases hPn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases h0
  | plus a b => cases hup
  | K n => exact absurd h1 (not_lt_of_leY hu hPF (hK n hu h2))
  | Xi m a => exact ⟨_, mem_fr_self (Or.inl ⟨m, a, rfl⟩) h2, Or.inr h1⟩
  | Psi s q a => exact ⟨_, mem_fr_self (Or.inr ⟨s, q, a, rfl⟩) h2, Or.inr h1⟩
  | Om e =>
    have heF := hu.om.1
    have heO : Lt e (.Om e) := hu.om.2.2
    have hPe := hΩ e hu h1 h2
    have hPp : isPrincipal P = true := by rcases hPn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> rfl
    have he0 : e ≠ .zero := by
      intro e0
      rw [e0] at hPe
      rcases hPe with h | h
      · rcases hPn with ⟨m, a, rfl⟩ | ⟨s, q, a, rfl⟩ <;> cases h
      · exact not_lt_zero _ h
    obtain ⟨h, rest, hs⟩ : ∃ h rest, summands e = h :: rest := by
      cases hse : summands e with
      | nil => exact absurd (eq_zero_of_summands_nil hse) he0
      | cons h rest => exact ⟨h, rest, rfl⟩
    have hhm : h ∈ summands e := by rw [hs]; exact List.mem_cons_self
    have hhN := (nfl_summands heF).1 h hhm
    have hPh : Le P h := by
      rcases hPe with e1 | hlt
      · subst e1
        rw [summands_principal hPp, List.cons.injEq] at hs
        exact Or.inl hs.1
      · exact le_head_of_prin_lt hPF hPp heF hs hlt
    have hhe : Le h e := by
      have := le_ofSummands_of_mem (nfl_summands heF) hhm
      rwa [ofSummands_summands e heF] at this
    have hhπ : Lt h π := lt_of_le_of_ltY hhN.1 heF hπF hhe (lt_transY heF hu hπF heO h2)
    have hsub : ∀ f, f ∈ fr π h → f ∈ fr π (.Om e) := fun f hf =>
      (show f ∈ fr π e from (mem_fr_iff heF).mpr ⟨h, hhm, hf⟩)
    rcases hPh with e1 | hlt
    · subst e1
      exact ⟨P, hsub P (mem_fr_self hPn hPπ), Or.inl rfl⟩
    · have hsz' : h.size < N := by
        have := size_le_of_mem_summands e h hhm
        rw [← hsz]
        simp only [Tm.size]
        omega
      obtain ⟨f, hf, hPf⟩ := ih h.size hsz' h rfl hhN.1 hhN.2 hlt hhπ
      exact ⟨f, hsub f hf, hPf⟩

/-- 前線が全て `P` 未満の項の、`P` より大きい加数は `π` 以上 -/
theorem summand_ge_gen {π P B u : Tm} (hπF : WNF π) (hPF : WNF P) (hBF : WNF B)
    (hPn : (∃ m a, P = .Xi m a) ∨ ∃ s q a, P = .Psi s q a) (hPπ : Lt P π)
    (hΩ : ∀ e, WNF (.Om e) → Lt P (.Om e) → Lt (.Om e) π → Le P e)
    (hK : ∀ n, WNF (.K n) → Lt (.K n) π → Le (.K n) P)
    (hfrB : ∀ f, f ∈ fr π B → Lt f P) (hu : u ∈ summands B) (hPu : Lt P u) : Le π u := by
  have huN := summands_WNF B hBF u hu
  refine le_of_not_ltY huN.1 hπF fun h => ?_
  obtain ⟨f, hf, hPf⟩ := front_ge_of_between hπF hPF hPn hPπ hΩ hK u huN.1 huN.2 hPu h
  have hfB : f ∈ fr π B := (mem_fr_iff hBF).mpr ⟨u, hu, hf⟩
  exact not_lt_of_leY hPF (hBF.of_mem_subs (fr_spec hfB).1) hPf (hfrB f hfB)

/-- 種が `π` への崩壊なら、`(P, π)` に入る `Ω_e` は `P ≤ e`（`e < P` なら `Ω_e ∈ C(V, P)` で崩壊の性質に反する） -/
theorem seed_hΩ {ξ π V : Tm} (hP : WNF (.Psi ξ π V)) :
    ∀ e, WNF (.Om e) → Lt (.Psi ξ π V) (.Om e) → Lt (.Om e) π → Le (.Psi ξ π V) e := by
  intro e hO h1 h2
  refine le_of_not_ltY hO.om.1 hP fun h => ?_
  have hC : inC (.Om e) V (.Psi ξ π V) = true := by
    rw [inC_om]
    exact W.WFY.inC_of_ltY _ hO.om.1 hP h
  exact Lt.asymmY hP hO h1 (coll_psiY hP _ hO hC h2)

/-- 種が `π` への崩壊なら、`π` 未満の `K_n` は種以下 -/
theorem seed_hK {ξ π V : Tm} (hP : WNF (.Psi ξ π V)) :
    ∀ n, WNF (.K n) → Lt (.K n) π → Le (.K n) (.Psi ξ π V) := fun _ hK h =>
  Or.inr (coll_psiY hP _ hK (inC_K _ _ _) h)

/-- `Ψ^0_τ(a) < Ψ^σ_τ(b)`：`a < b` で、`a` の前線が `Ψ^σ_τ(b)` 未満なら -/
theorem psi0_lt_psi_of_arg {σ τ a b : Tm} (ha : WNF (.Psi .zero τ a)) (hb : WNF (.Psi σ τ b)) (hab : Lt a b)
    (hfr : ∀ w, w ∈ fr τ a → Lt w (.Psi σ τ b)) : Lt (.Psi .zero τ a) (.Psi σ τ b) := by
  have hPa := ha.psi
  have hPb := hb.psi
  have hne : Tm.Psi .zero τ a ≠ .Psi σ τ b := fun e => by cases e; exact Lt.irrefl _ hab
  rw [lt_psi_psiY rfl hne]
  have hbτ : Lt (.Psi σ τ b) τ := lt_psi_targetY hb
  have hleτ : Le (.Psi σ τ b) τ := Or.inr hbτ
  refine Or.inr ⟨hbτ, lt_psi_targetY ha, Or.inl ⟨hab, ?_, inC_zero _ _, ?_⟩⟩
  · exact inC_of_fr_lt hPa.aF hPa.piF hb hPa.aF hPb.aF hPa.Ca hleτ (Or.inr hab) hfr
  · exact inC_of_fr_lt hPb.piF hPb.piF hb hPb.aF hPb.aF hPb.Cpi hleτ (Or.inl rfl)
      (fun w hw => FWOrder.k2t hb w hw)

/-- 種つきの列（一般の目標）：`H ⊕ R ≤ W < X`（`X` の加数は `H ++ R :: L'`）なら、全ての近似 `Ψ^0(H ⊕ (R[m] # P))` は `w` 未満 -/
theorem seed_lt_w_of_ge_gen {π W : Tm} {H : List Tm} {R P : Tm} {L' : List Tm}
    (hw : WNF (.Psi .zero π W)) (hN : NFL (H ++ R :: L')) (hdR : dom R = .omega)
    (hPw : Lt P (.Psi .zero π W)) (hPF : WNF P) (hPR : Lt P R)
    (hWX : Lt W (ofSummands (H ++ R :: L')))
    (hge : Le (oadd (ofSummands H) R) W) (m : Nat)
    (hym : WNF (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat m) P)))) :
    Lt (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat m) P))) (.Psi .zero π W) := by
  have hWF := hw.psi.aF
  have hHN : NFL H := nfl_append_left hN
  have hRN := hN.1 R (List.mem_append_right _ List.mem_cons_self)
  have hHR : NFL (H ++ [R]) := by
    have : NFL ((H ++ [R]) ++ L') := by simpa using hN
    exact nfl_append_left this
  -- `W` の加数は `H ++ [R]` で始まる
  have hsHR : summands (oadd (ofSummands H) R) = H ++ [R] := by
    rw [← eq_oadd_last (wnf_ofSummands hHR) (summands_ofSummands _ (nfl_principal hHR))]
    exact summands_ofSummands _ (nfl_principal hHR)
  have hc1 : cmpList ((H ++ [R]) ++ []) (summands W) ≠ .gt := by
    rw [List.append_nil, ← hsHR, ← cmp_eq]
    exact ne_gt_of_le hge
  have hc2 : cmpList (summands W) ((H ++ [R]) ++ L') = .lt := by
    have := hWX
    unfold Lt at this
    rw [cmp_eq, summands_ofSummands _ (nfl_principal hN)] at this
    simpa using this
  obtain ⟨V', hV'⟩ := prefix_of_between (by simpa using hHR) (nfl_summands hWF) hc1 hc2
  have hWC := inC_arg_psi hw
  have hRC : inC R W (.Psi .zero π W) = true :=
    inC_of_mem_summands hWF hWC (by rw [hV']; simp)
  have hHC : inC (ofSummands H) W (.Psi .zero π W) = true := by
    rw [inC_ofSummands]
    intro s hs
    exact inC_of_mem_summands hWF hWC (by rw [hV']; simp [hs])
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hxF := (hU.good m).1
  have hxR := (hU.good m).2.1
  have hxC := hU.ub _ _ m hWF hw hRC
  have hPC : inC P W (.Psi .zero π W) = true := WFY.inC_of_ltY _ hPF hw hPw
  have hAC := inC_seedArg hHN hxF hPF hHC hxC hPC
  have hAW : Lt (oadd (ofSummands H) (nsum ((info R).seq.nat m) P)) W :=
    lt_of_lt_of_leY hym.psi.aF (wnf_oadd (wnf_ofSummands hHN) hRN.1) hWF
      (oadd_lt_oadd (wnf_ofSummands hHN) (wnf_nsum hxF hPF) hRN.1 (nsum_lt_prin hxF hPF hRN.2 hxR hPR)) hge
  exact coll_psiY hw _ hym (inC_psi_iff.mpr (Or.inr ⟨inC_tgt_of_k2t hw fun u hu => FWOrder.k2t hw u hu,
    inC_zero _ _, hAC, hAW⟩)) (lt_psi_targetY hym)

theorem seed_basics_gen {π ξ X Vp R : Tm} {H L : List Tm} (n : Nat)
    (ht : WNF (.Psi .zero π X)) (hsumX : summands X = H ++ R :: L)
    (hdR : dom R = .omega) (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1)))
    (hq : WNF (.Psi ξ π Vp)) (hPR : Lt (.Psi ξ π Vp) R)
    (hVp : Le (oadd (ofSummands H) R) Vp)
    (hfrH : ∀ f, f ∈ fr π (ofSummands H) → Lt f (.Psi ξ π Vp))
    (hfrR : ∀ m f, f ∈ fr π ((info R).seq.nat m) → Lt f (.Psi ξ π Vp))
    (hy : WNF (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π Vp)))))
    (hy' : WNF (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi ξ π Vp)))))
    (hgapX : ∀ f, f ∈ fr π X →
      Lt f (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π Vp)))))
    (hy't : Lt (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi ξ π Vp))))
      (.Psi .zero π X))
    {W : Tm} (hw : WNF (.Psi .zero π W))
    (h1 : Lt (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π Vp))))
      (.Psi .zero π W))
    (h2 : Le (.Psi .zero π W)
      (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi ξ π Vp)))))
    (hfr : ∀ f, f ∈ fr π W →
      Lt f (.Psi .zero π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π Vp))))) :
    Lt (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π Vp))) W ∧
    Le W (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi ξ π Vp))) ∧
    (∃ f, f ∈ fr π W ∧ Le (.Psi ξ π Vp) f) ∧
    ∃ W', WNF W' ∧ W = oadd (ofSummands H) W' ∧ Lt (nsum ((info R).seq.nat n) (.Psi ξ π Vp)) W' ∧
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
  have hPp : isPrincipal (Tm.Psi ξ π Vp) = true := rfl
  have hrPF := wnf_nsum hrF hPF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hrPR : Lt (nsum ((info R).seq.nat n) (.Psi ξ π Vp)) R := nsum_lt_prin hrF hPF hRN.2 hrR hPR
  -- `P < y < w`
  have hPfrA : Tm.Psi ξ π Vp ∈ fr π (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π Vp))) :=
    fr_oadd_of_right hHF hrPF (fr_nsum_of_right hrF hPF (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) (lt_psi_targetY hq)))
  have hPy := FWOrder.k2 hy _ hPfrA
  have hPw := lt_transY hPF hy hw hPy h1
  -- `A < W`
  have hAW : Lt (oadd (ofSummands H) (nsum ((info R).seq.nat n) (.Psi ξ π Vp))) W := by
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
  have hfrA' : ∀ f, f ∈ fr π (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi ξ π Vp))) →
      Lt f (.Psi .zero π W) := by
    intro f hf
    have hfF := hA'F.of_mem_subs (fr_spec hf).1
    have hfP : Le f (.Psi ξ π Vp) := by
      rcases mem_fr_oadd hHF (wnf_nsum hr'F hPF) hf with hf | hf
      · exact Or.inr (hfrH f hf)
      · rcases mem_fr_nsum hr'F hPF hf with hf | hf
        · exact Or.inr (hfrR (n + 1) f hf)
        · have : fr π (.Psi ξ π Vp) = [.Psi ξ π Vp] := by
            simp [fr, lt_psi_targetY hq]
          rw [this, List.mem_singleton] at hf
          exact Or.inl hf
    exact lt_of_le_of_ltY hfF hPF hw hfP hPw
  -- `W ≤ A'`
  have hWA' : Le W (oadd (ofSummands H) (nsum ((info R).seq.nat (n + 1)) (.Psi ξ π Vp))) := by
    refine le_of_not_ltY hA'F hWF fun h => ?_
    exact not_lt_of_leY hw hy' h2 (psi_lt_psi_of_arg hy' hw h hfrA')
  -- `W < H ⊕ R`
  have hWHR : Lt W (oadd (ofSummands H) R) := by
    refine Classical.byContradiction fun hn => ?_
    have hge := le_of_not_ltY hWF (wnf_oadd hHF hRN.1) hn
    have h3 := seed_lt_w_of_ge_gen hw hN hdR hPw hPF hPR (by rw [← hsumX, ofSummands_summands X hXF]; exact hWX)
      hge (n + 1) hy'
    exact not_lt_of_leY hw hy' h2 h3
  -- 保護
  have hprot : ∃ f, f ∈ fr π W ∧ Le (.Psi ξ π Vp) f := by
    refine Classical.byContradiction fun hn => ?_
    have hfrP : ∀ f, f ∈ fr π W → Lt f (.Psi ξ π Vp) := fun f hf =>
      Classical.byContradiction fun hn' => hn ⟨f, hf, le_of_not_ltY (hWF.of_mem_subs (fr_spec hf).1) hPF hn'⟩
    have h3 := psi0_lt_psi_of_arg hw hq (lt_of_lt_of_leY hWF (wnf_oadd hHF hRN.1) hq.psi.aF hWHR hVp) hfrP
    exact Lt.asymmY hPF hw hPw h3
  -- `W = H ⊕ W'`
  obtain ⟨W', hW'F, hrW', hW'R, hWe, hge⟩ := between_pre hHR hrPF hrPR hWF (Or.inr hAW) hWHR
  have hrPW' : Lt (nsum ((info R).seq.nat n) (.Psi ξ π Vp)) W' := by
    rcases hrW' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hP0 : Tm.Psi ξ π Vp ≠ .zero := fun e => by cases e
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

/-! ### 種つきの崩壊の比較 -/

/-- 後者の引数の崩壊の引数を一つ減らしたもの（有効なら標準形） -/
theorem wnf_psi_pred_gen {π X : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hr : ∀ r, argR? π = some r → Lt r (pred X)) : WNF (.Psi .zero π (pred X)) := by
  have hP := ht.psi
  exact wnf_psi0 hP.piF hP.tgt (wnf_pred hP.aF) (inC_pred_self hP.aF hs hP.Ca) hr

theorem le_psi_seed_gen {π B P : Tm} (hy : WNF (.Psi .zero π (nsum B P))) (hBF : WNF B) (hPF : WNF P)
    (V : NF) : WNF (.Psi .zero π V.1) → DescT B V.1 → Le (nsum B P) V.1 →
      (∃ f, f ∈ fr π V.1 ∧ Le P f) →
      Le (.Psi .zero π (nsum B P)) (.Psi .zero π V.1) := by
  refine WellFounded.induction (C := fun V : NF => WNF (.Psi .zero π V.1) → DescT B V.1 →
    Le (nsum B P) V.1 → (∃ f, f ∈ fr π V.1 ∧ Le P f) →
    Le (.Psi .zero π (nsum B P)) (.Psi .zero π V.1)) wellFounded_isNF V ?_
  intro V ih hq hD hle hfr
  have hAF := wnf_nsum hBF hPF
  rcases hle with e | hlt
  · rw [e]
    exact Or.inl rfl
  have hBV : B ≠ V.1 := fun e => by
    rw [← e] at hlt
    exact not_lt_of_leY hBF hAF (le_nsum_left hBF hPF) hlt
  by_cases hs : isSucc V.1 = true
  · have hpF := wnf_pred V.2
    have hD' : DescT B (pred V.1) := by
      have := hD.of_ne hBV
      rwa [fund_eq, (dom_eq_one_iff V.2).mpr hs] at this
    have hle' : Le (nsum B P) (pred V.1) :=
      le_of_lt_succT hAF hpF (by rw [succT_pred V.2 hs]; exact hlt)
    have hq' := wnf_psi_pred_gen hq hs fun r hr => lt_of_lt_of_leY (wnf_of_argR hq.psi.piF hr) hAF hpF (arg_lt_of_psi hy hr) hle'
    have hfr' : ∃ f, f ∈ fr π (pred V.1) ∧ Le P f := by
      obtain ⟨f, hf, hPf⟩ := hfr
      refine ⟨f, ?_, hPf⟩
      rw [← fr_succT π (pred V.1), succT_pred V.2 hs]
      exact hf
    have h1 := ih ⟨pred V.1, hpF⟩ (pred_lt V.2 hs) hq' hD' hle' hfr'
    exact le_transY hy hq' hq h1 (Or.inr (psi_pred_lt hq' hq hs))
  · have hV0 : Lt .zero V.1 := lt_of_le_of_ltY WNF.zero hAF V.2 (zero_le _) hlt
    have hBC : inC B V.1 (.Psi .zero π V.1) = true :=
      inC_of_descT V.2 hq hV0 hD V.2 (fun u σ hu _ _ hdu => bigOK_of_ns (seqI_dom_big hu hdu).1.hσF V.2 hs)
        (inC_arg_psi hq)
    obtain ⟨f, hf, hPf⟩ := hfr
    have hVF : WNF V.1 := V.2
    have hfF := hVF.of_mem_subs (fr_spec hf).1
    have hPq : Lt P (.Psi .zero π V.1) := lt_of_le_of_ltY hPF hfF hq hPf (FWOrder.k2 hq f hf)
    have hPC : inC P V.1 (.Psi .zero π V.1) = true := WFY.inC_of_ltY _ hPF hq hPq
    exact le_psi_of_inC hy hq (Or.inr hlt) (inC_nsum hBF hPF hBC hPC)

/-- 種つきの近似の引数の崩壊の下界（一般の目標）-/
theorem seed_le_of_V_gen {π B P V U : Tm} (hy : WNF (.Psi .zero π (nsum B P))) (hBF : WNF B) (hPF : WNF P)
    (hqV : WNF (.Psi .zero π V)) (hAV : Le (nsum B P) V)
    (hPV : Lt P (.Psi .zero π V)) (hfrV : ∃ f, f ∈ fr π V ∧ Le P f)
    (hUF : WNF U) (hD : DescT B U) (hUV : Le U V) (hC : inC U V (.Psi .zero π V) = true)
    (hVd : V = U ∨ ¬ isSucc V = true) :
    Le (.Psi .zero π (nsum B P)) (.Psi .zero π V) := by
  have hVF := hqV.psi.aF
  rcases hVd with e | hVs
  · subst e
    exact le_psi_seed_gen hy hBF hPF ⟨V, hVF⟩ hqV hD hAV hfrV
  · have hAF := wnf_nsum hBF hPF
    have hV0 : Lt .zero V := zero_lt fun e => by
      obtain ⟨f, hf, -⟩ := hfrV
      rw [e] at hf
      simp [fr] at hf
    have hBC : inC B V (.Psi .zero π V) = true :=
      inC_of_descT hVF hqV hV0 hD hUF (fun u σ hu _ _ hdu => bigOK_of_ns (seqI_dom_big hu hdu).1.hσF hVF hVs) hC
    have hPC : inC P V (.Psi .zero π V) = true := WFY.inC_of_ltY _ hPF hqV hPV
    exact le_psi_of_inC hy hqV hAV (inC_nsum hBF hPF hBC hPC)

/-- `R[n]` の加数は全て種より大きいか、全て種より小さい（一般の目標）-/
theorem seed_split_gen {π ξ R Vp : Tm} (hR : WNF R) (hRp : isPrincipal R = true) (hdR : dom R = .omega) (n : Nat)
    (hq : WNF (.Psi ξ π Vp))
    (hfrR : ∀ f, f ∈ fr π ((info R).seq.nat n) → Lt f (.Psi ξ π Vp)) :
    (∀ u, u ∈ summands ((info R).seq.nat n) → Lt (.Psi ξ π Vp) u) ∨
      ∀ u, u ∈ summands ((info R).seq.nat n) → Lt u (.Psi ξ π Vp) := by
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
      have hPfr : B ∈ fr π (mulNat B (k + 1)) :=
        (mem_fr_iff hrF).mpr ⟨B, hBm, mem_fr_self (Or.inr ⟨_, _, _, h⟩) (by rw [h]; exact lt_psi_targetY hq)⟩
      have := hfrR B hPfr
      rw [h] at this
      exact Lt.irrefl _ this
    · left; intro u hu; rw [summands_mulNat hBp] at hu; rw [List.eq_of_mem_replicate hu]; exact h


/-! ### 種つきの列の補助（一般の目標）-/

theorem seed_gt_plain_gen {π B Vp V : Tm} (hBF : WNF B) (hq : WNF (.Psi .zero π Vp))
    (hBP : ∀ u, u ∈ summands B → Lt (.Psi .zero π Vp) u)
    (hfrB : ∀ f, f ∈ fr π B → Lt f (.Psi .zero π Vp))
    (hqV : WNF (.Psi .zero π V)) (hVVp : Lt V Vp)
    (hPV : Lt (.Psi .zero π Vp) (.Psi .zero π V)) (hBV : Le B V) :
    Le (nsum B (.Psi .zero π Vp)) V := by
  have hVF := hqV.psi.aF
  have hPF := hq
  have hBN := nfl_summands hBF
  have hN : NFL (summands B ++ [.Psi .zero π Vp]) :=
    nfl_append hBN (nfl_of_wnf_principal hq rfl) fun a b ha hb => by
      have hb' : b = .Psi .zero π Vp := by simpa using hb.symm
      have ha' : a ∈ summands B := List.mem_of_getLast? ha
      rw [hb']
      exact ne_gt_of_le (Or.inr (hBP a ha'))
  have hns : nsum B (.Psi .zero π Vp) = oadd (ofSummands (summands B)) (.Psi .zero π Vp) := by
    have h1 := nsum_insert (hi := summands B) (lo := []) (P := .Psi .zero π Vp) hN
    rw [List.append_nil, ofSummands_summands B hBF] at h1
    rw [h1]
    exact eq_oadd_last (wnf_ofSummands hN) (summands_ofSummands _ (nfl_principal hN))
  refine le_of_not_ltY hVF (wnf_nsum hBF hPF) fun hlt => ?_
  rw [hns] at hlt
  obtain ⟨δ, hδF, -, hδP, hVe, -⟩ := between_pre hN WNF.zero (zero_lt (fun e => by cases e)) hVF
    (by rw [oadd_zero, ofSummands_summands B hBF]; exact hBV) hlt
  have hfrV : ∀ f, f ∈ fr π V → Lt f (.Psi .zero π Vp) := by
    intro f hf
    rw [hVe] at hf
    rcases mem_fr_oadd (wnf_ofSummands hBN) hδF hf with hf | hf
    · rw [ofSummands_summands B hBF] at hf
      exact hfrB f hf
    · exact lt_of_le_of_ltY (hδF.of_mem_subs (fr_spec hf).1) hδF hPF (fr_leY hq.psi.piF hδF hf) hδP
  exact Lt.asymmY hq hqV hPV (psi_lt_psi_of_arg hqV hq hVVp hfrV)


theorem seed_ins_lt_gen {π W B P p k x RW : Tm} {HW LW : List Tm}
    (hw : WNF (.Psi .zero π W)) (hBF : WNF B) (hPF : WNF P) (hpF : WNF p) (hpp : isPrincipal p = true)
    (hp1 : p ≠ .one) (hy : WNF (.Psi .zero π (nsum B P))) (hDW : DescT B W)
    (hsum : summands W = HW ++ RW :: LW) (hpR : Lt p RW)
    (hins : fund (.Psi .zero π W) .zero = .Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) p)))
    (hk : WNF k) (hkn : NodeOrZero k) (hx : WNF x) (hRx : Le (fund RW .zero) x) (hkxR : Lt (oadd k x) RW)
    (hxC : ∀ g d, WNF g → WNF d → inC x g d = true → inC (fund RW .zero) g d = true) (hxs : ¬ isSucc x = true)
    (hPp : Le P p) (hpw : Lt p (fund (.Psi .zero π W) .zero))
    (hlt : Lt (nsum B P) (ofSummands (HW ++ [RW]))) :
    Le (.Psi .zero π (nsum B P)) (fund (.Psi .zero π W) .zero) := by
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
  have hqI : WNF (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) p))) := hins ▸ fund_wnf hw WNF.zero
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
      (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) p))) = true :=
    (inC_iff_summands hx).mpr fun s hs => by
      refine inC_of_mem_summands hkx hkxC ?_
      cases hsx : summands x with
      | nil => rw [hsx] at hs; cases hs
      | cons h t =>
        rw [summands_oadd hsx (nfl_principal (nfl_summands hk)) (nfl_principal (nfl_summands hx))]
        exact List.mem_append_right _ (hsx ▸ hs)
  have hR0C := hxC _ _ hVF hqI hxC'
  have hhi0C : inC (fund (ofSummands (HW ++ [RW])) .zero) (oadd (ofSummands HW) (nsum (oadd k x) p))
      (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) p))) = true := by
    rw [hfhi]
    exact inC_oadd hHWF hR0F hHC hR0C
  have hBC := inC_of_descT hVF hqI hV0 hDB0 hhi0F
    (fun u σ hu _ _ hdu => bigOK_of_ns (seqI_dom_big hu hdu).1.hσF hVF hVs) hhi0C
  have hPlt : Lt P (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) p))) :=
    lt_of_le_of_ltY hPF hpF hqI hPp (hins ▸ hpw)
  have hPC : inC P (oadd (ofSummands HW) (nsum (oadd k x) p))
      (.Psi .zero π (oadd (ofSummands HW) (nsum (oadd k x) p))) = true := WFY.inC_of_ltY _ hPF hqI hPlt
  rw [hins]
  exact le_psi_of_inC hy hqI hAle (inC_nsum hBF hPF hBC hPC)


theorem seed_plain_contra_gen {π B P Vp V W p : Tm} (hy : WNF (.Psi .zero π (nsum B P)))
    (hBF : WNF B) (hq : WNF (.Psi .zero π Vp)) (hPe : P = .Psi .zero π Vp)
    (hw : WNF (.Psi .zero π W)) (hWVp : Lt W Vp)
    (hqV : WNF (.Psi .zero π V)) (hW0V : Le (fund W .zero) V)
    (hC : inC (fund W .zero) V (.Psi .zero π V) = true) (hVd : V = fund W .zero ∨ ¬ isSucc V = true)
    (hVW : Lt V W) (hqp : Lt (.Psi .zero π V) p) (hpm : p ∈ fr π W)
    (hfr : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π (nsum B P)))
    (hDW0 : DescT B (fund W .zero)) (hAW0 : Le (nsum B P) (fund W .zero))
    (hfr0 : ∃ f, f ∈ fr π (fund W .zero) ∧ Le P f) : False := by
  subst hPe
  have hWF := hw.psi.aF
  have hW0F := fund_wnf hWF WNF.zero
  have hPF := hq
  obtain ⟨f, hf, hPf⟩ := hfr0
  have hfV := fr_lt_of_inC_psi hqV hW0F hC f hf
  have hfF := hW0F.of_mem_subs (fr_spec hf).1
  have hPV : Lt (.Psi .zero π Vp) (.Psi .zero π V) := lt_of_le_of_ltY hPF hfF hqV hPf hfV
  have hfrV := psi_front_ge hqV hq (lt_transY hqV.psi.aF hWF hq.psi.aF hVW hWVp) hPV
  have h1 := seed_le_of_V_gen hy hBF hPF hqV (le_transY (wnf_nsum hBF hPF) hW0F hqV.psi.aF hAW0 hW0V) hPV hfrV
    hW0F hDW0 hW0V hC hVd
  have hpF := hWF.of_mem_subs (fr_spec hpm).1
  have h2 := hfr p hpm
  exact not_lt_of_leY hy hqV h1 (lt_transY hqV hpF hy hqp h2)


theorem seed_lt_ins_big_gen {π W A ν p RW : Tm} {H HW LW rest : List Tm} (hWF : WNF W) (hπF : WNF π)
    (hsum : summands W = HW ++ RW :: LW) (hLW : ∀ s, s ∈ LW → Le s p) (hpF : WNF p) (hpΩ : Lt p π)
    (hsW : summands W = H ++ ν :: rest) (hνΩ : Le π ν) (hAν : Lt A (ofSummands (H ++ [ν]))) (hAF : WNF A) :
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


theorem built_over_gen {π Vp A V : Tm} (hq : WNF (.Psi .zero π Vp)) (hy : WNF (.Psi .zero π A))
    (hl : WNF (.Psi .zero π V)) (hAVp : Lt A Vp)
    (hfrA : ∀ f, f ∈ fr π A → Le f (.Psi .zero π Vp))
    (h1 : Lt (.Psi .zero π Vp) (.Psi .zero π V)) (h2 : Lt (.Psi .zero π V) (.Psi .zero π A)) :
    Lt V A ∧ ∃ f, f ∈ fr π V ∧ Le (.Psi .zero π Vp) f := by
  have hVA : Lt V A := by
    rcases triY hl.psi.aF hy.psi.aF with h | h | h
    · exact h
    · rw [h] at h2; exact absurd h2 (Lt.irrefl _)
    · obtain ⟨f, hf, hlf⟩ := psi_front_ge hy hl h h2
      have hfF := hy.psi.aF.of_mem_subs (fr_spec hf).1
      exact absurd (lt_of_lt_of_leY hq hl hfF h1 hlf) (not_lt_of_leY hfF hq (hfrA f hf))
  exact ⟨hVA, psi_front_ge hl hq (lt_transY hl.psi.aF hy.psi.aF hq.psi.aF hVA hAVp) h1⟩



/-- `P ≤ x < π`（`P = Ψ^0_π(Vp)`）なら `x` に `P` 以上の前線がある -/
theorem front_of_ge_gen {π Vp x : Tm} (hq : WNF (.Psi .zero π Vp)) (hx : WNF x) (hxπ : Lt x π)
    (hPx : Le (.Psi .zero π Vp) x) : ∃ f, f ∈ fr π x ∧ Le (.Psi .zero π Vp) f := by
  have hπ := hq.psi.piF
  have hPp : isPrincipal (Tm.Psi .zero π Vp) = true := rfl
  have hPn : (∃ m a, Tm.Psi .zero π Vp = .Xi m a) ∨ ∃ s q a, Tm.Psi .zero π Vp = .Psi s q a :=
    Or.inr ⟨_, _, _, rfl⟩
  have hPπ : Lt (.Psi .zero π Vp) π := lt_psi_targetY hq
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
  have hPh : Le (.Psi .zero π Vp) h := by
    refine le_of_not_ltY hhN.1 hq fun hlt => ?_
    have h1 := lt_prin_of_summands_le hx hhN.1 hhN.2 hq hPp hlt fun u hu => le_head_mem hN (hs ▸ hu)
    exact not_lt_of_leY hq hx hPx h1
  have hhπ : Lt h π := lt_of_le_of_ltY hhN.1 hx hπ (summand_le hx hhm) hxπ
  rcases hPh with e | hlt
  · refine ⟨h, (mem_fr_iff hx).mpr ⟨h, hhm, ?_⟩, Or.inl e⟩
    rw [← e]
    exact mem_fr_self hPn hPπ
  · obtain ⟨f, hf, hPf⟩ := front_ge_of_between hπ hq hPn hPπ (seed_hΩ hq) (seed_hK hq) h hhN.1 hhN.2 hlt hhπ
    exact ⟨f, (mem_fr_iff hx).mpr ⟨h, hhm, hf⟩, hPf⟩

/-- `W` に種 `P` 以上の前線があれば `P < w[0]`（前線は `w[0]` 未満） -/
theorem seed_lt_first_gen {π W P f : Tm} (hw : WNF (.Psi .zero π W)) (hPF : WNF P)
    (hf : f ∈ fr π W) (hPf : Le P f) : Lt P (fund (.Psi .zero π W) .zero) :=
  lt_of_le_of_ltY hPF (hw.psi.aF.of_mem_subs (fr_spec hf).1) (fund_wnf hw WNF.zero) hPf (fr_lt_fund0 hw hf)

/-! ### Mahlo 添字のない目標の帯 -/

/-- Mahlo 添字のない目標（`mi π = 1`）では、目標の鎖は作れない（頂点 `Ψ^ζ_π(c)` は `ζ < mi π = 1`） -/
theorem chain_absurd {π A y τ c₀ : Tm} (hmi : mi π = .one) (h : MChain π A y τ c₀) (hτF : WNF τ) : False := by
  induction h with
  | top hζ _ _ =>
    have hlt := hτF.psi.mlt
    rw [hmi] at hlt
    exact hζ (lt_oneY hτF.psi.xiF hlt)
  | step _ _ _ ih => exact ih hτF.psi.piF

/-- Mahlo 添字のない目標：区間の極小な主要項は `π` への崩壊（`Ω_c` の帯の分類の一般化） -/
theorem min_band {π A w : Tm} (hy : WNF (.Psi .zero π A)) (hmi : mi π = .one) (hw : WNF w)
    (hwp : isPrincipal w = true) (h1 : Lt (.Psi .zero π A) w) (hwπ : Lt w π)
    (hmin : MinOver (.Psi .zero π A) w) : ∃ W, w = .Psi .zero π W := by
  rcases min_shape hy hw hwp h1 hwπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl⟩
  · exfalso
    obtain ⟨c₀, hc⟩ := chain_of_min hy _ _ (Nat.le_refl _) hw (Or.inr (Or.inl ⟨m, q, rfl⟩)) h1 hwπ hmin
    cases hc
  · exfalso
    obtain ⟨c₀, hc⟩ := chain_of_min hy _ _ (Nat.le_refl _) hw (Or.inr (Or.inr ⟨s, ρ, a, rfl, hs⟩)) h1 hwπ hmin
    exact chain_absurd hmi hc hw
  · by_cases hρ : ρ = π
    · exact ⟨a, by rw [hρ]⟩
    · exfalso
      obtain ⟨h1', h2', hmin'⟩ := min_tgt hy hw hρ h1 hwπ hmin
      obtain ⟨c₀, hc⟩ := chain_of_min hy _ _ (Nat.le_refl _) hw.psi.piF hw.psi.tgt h1' h2' hmin'
      exact chain_absurd hmi hc hw.psi.piF

/-- 種の厳密な戻り（Mahlo 添字のない目標）：後者の種 `P = Ψ^0_π(X - 1)` と `t = Ψ^0_π(X)` の間の主要項 `u` は
    `P < u[0]`。`u` に `[P, u)` の真の部分項があれば隙間で、なければ `min_band` で `u` は `π` への崩壊になり `t ≤ u` -/
theorem seed_return_mi1 {π X : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hP : WNF (.Psi .zero π (pred X))) (hmi : mi π = .one) :
    ∀ u, WNF u → isPrincipal u = true → Lt (.Psi .zero π (pred X)) u → Lt u (.Psi .zero π X) →
      Lt (.Psi .zero π (pred X)) (fund u .zero) := by
  intro u hu hup h1 h2
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hpF := wnf_pred hXF
  have hu1 : u ≠ .one := fun e => by
    rw [e] at h1
    have := lt_oneY hP h1
    cases this
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
  by_cases hmin : MinOver (.Psi .zero π (pred X)) u
  · exfalso
    have huπ : Lt u π := lt_transY hu ht hπF h2 (lt_psi_targetY ht)
    obtain ⟨W, rfl⟩ := min_band hP hmi hu hup h1 huπ hmin
    have hWF := hu.psi.aF
    have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π (pred X)) := fun f hf =>
      hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hu f hf)
    have hWp : Lt (pred X) W := by
      rcases triY hWF hpF with h | h | h
      · exact absurd (psi_lt_psi_of_arg hu hP h hfrW) (Lt.asymmY hP hu h1)
      · rw [h] at h1
        exact absurd h1 (Lt.irrefl _)
      · exact h
    have hXW : Le X W := by
      have := succT_le_of_lt hpF hWF hWp
      rwa [succT_pred hXF hs] at this
    have hXC : inC X W (.Psi .zero π W) = true := by
      refine inC_of_fr_lt hXF hπF hu hXF hWF ht.psi.Ca (Or.inr (lt_psi_targetY hu)) hXW fun f hf => ?_
      have hf' : f ∈ fr π (pred X) := by
        rw [← fr_succT π (pred X), succT_pred hXF hs]
        exact hf
      exact lt_transY (hpF.of_mem_subs (fr_spec hf').1) hP hu (FWOrder.k2 hP f hf') h1
    exact not_lt_of_leY ht hu (le_psi_of_inC ht hu hXW hXC) h2
  · obtain ⟨v, hv, hne, hlt, hPv⟩ : ∃ v, v ∈ subs u ∧ v ≠ u ∧ Lt v u ∧ ¬ Lt v (.Psi .zero π (pred X)) :=
      Classical.byContradiction fun hn => hmin fun v hv hne hlt =>
        Classical.byContradiction fun h' => hn ⟨v, hv, hne, hlt, h'⟩
    have hvF := hu.of_mem_subs hv
    exact lt_of_le_of_ltY hP hvF (fund_wnf hu WNF.zero) (le_of_not_ltY hvF hP hPv)
      (gap_first hu hup hd0 hd1 hv hne hlt)

/-- 引数の段の種の始まりの下界：`b = base π < P`（`P` は主要項）、`z < π` で、`(P, z]` の主要項 `u` が全て
    `P < u[0]` なら `LBI (P + b) z` -/
theorem lbi_seed_head {π P b z : Tm} (hπF : WNF π) (hπt : IsTgt π) (hPF : WNF P) (hPp : isPrincipal P = true)
    (hbe : b = base π) (hbP : Lt b P) (hzF : WNF z) (hzπ : Lt z π)
    (hret : ∀ u, WNF u → isPrincipal u = true → Lt P u → Le u z → Lt P (fund u .zero)) :
    LBI (oadd P b) z := by
  obtain ⟨B, hbe', hbF, -⟩ := base_psi_form hπF hπt
  have hbF' : WNF b := by rw [hbe, hbe']; exact hbF
  have hPbF := wnf_oadd hPF hbF'
  intro w hw h1 h2
  have hPPb : Le P (oadd P b) := le_oadd_left hPF hbF'
  have hPw : Lt P w := lt_of_le_of_ltY hPF hPbF hw hPPb h1
  have hwπ : Lt w π := lt_of_le_of_ltY hw hzF hπF h2 hzπ
  have hw0 : w ≠ .zero := ne_zero_of_lt hPw
  obtain ⟨h, rest, hs⟩ : ∃ h rest, summands w = h :: rest := by
    cases e : summands w with
    | nil => exact absurd (eq_zero_of_summands_nil e) hw0
    | cons a l => exact ⟨a, l, rfl⟩
  have hN := nfl_summands hw
  have hhm : h ∈ summands w := by rw [hs]; exact List.mem_cons_self
  have hhN := hN.1 h hhm
  have hPh : Le P h := le_head_of_prin_lt hPF hPp hw hs hPw
  have hwe : w = oadd (ofSummands [h]) (ofSummands rest) :=
    eq_oadd_of_summands (pre := [h]) (rest := rest) hw (by rw [hs]; rfl)
  have hrN : NFL rest := by
    rw [hs] at hN
    exact nfl_tail hN
  have hrF := wnf_ofSummands hrN
  have hge : ∀ s, s ∈ [h] → ∀ u, u ∈ summands (ofSummands rest) → Le u s := by
    intro s hs' u hu
    rw [List.mem_singleton] at hs'
    rw [summands_ofSummands _ (nfl_principal hrN)] at hu
    rw [hs']
    rw [hs] at hN
    exact le_head_mem hN (List.mem_cons_of_mem _ hu)
  have hw0F := fund_wnf hw WNF.zero
  rcases hPh with e | hlt
  · -- 先頭が `P`：`w = P ⊕ w₂`、`b < w₂`
    subst e
    have hw₂0 : ofSummands rest ≠ .zero := by
      intro e0
      rw [e0, oadd_zero] at hwe
      rw [hwe] at h1
      exact not_lt_of_leY hPF hPbF hPPb h1
    have hbw₂ : Lt b (ofSummands rest) := by
      rw [hwe] at h1
      exact lt_of_oadd_lt hhN.1 hbF' hrF h1
    have hw₂π : Lt (ofSummands rest) π :=
      lt_of_le_of_ltY hrF hw hπF (by rw [hwe]; exact le_oadd_right hhN.1 hrF) hwπ
    have hL := lbi_base hπF hπt hrF hw₂π
    rw [← hbe] at hL
    have hb0 := hL (ofSummands rest) hrF hbw₂ (Or.inl rfl)
    rw [hwe, fund_oadd_pre (nfl_of_wnf_principal hhN.1 hhN.2) hrF hw₂0 hge]
    exact oadd_le_oadd hhN.1 hbF' (fund_wnf hrF WNF.zero) hb0
  · -- 先頭が `P` より大きい
    have hPbh : Lt (oadd P b) h := oadd_lt_prin hPF hbF' hhN.2 hlt (lt_transY hbF' hPF hhN.1 hbP hlt)
    by_cases hr : rest = []
    · subst hr
      have hwh : w = h := by rw [hwe]; rfl
      rw [hwh] at hw h2 ⊢
      have hret' := hret h hhN.1 hhN.2 hlt h2
      exact Or.inr (homog_gt (homog_first hhN.1 hhN.2) (fund_wnf hhN.1 WNF.zero) hPF hPp hbF' hbP hret')
    · have hw₃0 : ofSummands rest ≠ .zero := ofSummands_ne_zero hr (nfl_principal hrN)
      rw [hwe, fund_oadd_pre (nfl_of_wnf_principal hhN.1 hhN.2) hrF hw₃0 hge]
      exact Or.inr (lt_of_lt_of_leY hPbF hhN.1 (wnf_oadd hhN.1 (fund_wnf hrF WNF.zero)) hPbh
        (le_oadd_left hhN.1 (fund_wnf hrF WNF.zero)))

end RTKA.Fund
