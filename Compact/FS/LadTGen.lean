import Compact.FS.LadGen

/-! 一般の目標の列の側：区間の崩壊 `w = Ψ^0_π(W)` の引数 `W` の 0 番目の降下列に `A` が現れること。

* `tside_gen`：`A = pre ⊕ x`（`x < R`、`X = pre ⊕ R`）。`(x, R)` の全ての元 `W'` に `x ∈ D(W')` があれば、
  区間の崩壊 `w`（`y < w < t`、`W` の前線は `y` 未満）は `A ∈ D(W[0])` を満たす。`W` は `A` と `X` の間にあり、
  接頭辞 `pre` を共有する。
* `desc_of_chain`：`ω` 型の `R` の隣り合う項の区間の下界の鎖と共終性から、`(R[m], R)` の元 `W'` は `R[m] ∈ D(W')`。 -/

namespace RTKA.Fund

open Tm W

/-- `ω` 型の `R` の下界の鎖：`(R[m], R)` の元 `W'` は `R[m] ∈ D(W')` -/
theorem desc_of_chain {R : Tm} (hR : WNF R) (hdR : dom R = .omega)
    (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1))) (m : Nat) :
    ∀ W', WNF W' → Lt ((info R).seq.nat m) W' → Lt W' R → DescT ((info R).seq.nat m) W' := by
  intro W' hW'F hxW hW'R
  have hU := (seqI_dom_nat hR hdR).1
  have hxF := (hU.good m).1
  have hC := seqC_all R hR
  unfold SeqC at hC
  rw [show (info R).seq.dom = dom R from rfl, hdR] at hC
  obtain ⟨M, hM⟩ := hC W' hW'F hW'R
  have hmM : m < M := by
    rcases Nat.lt_or_ge m M with h | h
    · exact h
    · exact absurd (lt_transY hxF hW'F hxF hxW (lt_of_lt_of_leY hW'F (hU.good M).1 hxF hM
        (nat_mono_le hR hdR h))) (Lt.irrefl _)
  obtain ⟨j, rfl⟩ : ∃ j, M = m + j + 1 := ⟨M - m - 1, by omega⟩
  have hL : LBI ((info R).seq.nat m) W' := fun z hz hz1 hz2 =>
    lbi_chain hR hdR hLR hz j m hz1 (Or.inr (lt_of_le_of_ltY hz hW'F (hU.good _).1 hz2 hM))
  exact descT_of_LBI ⟨W', hW'F⟩ (Or.inr hxW) hL

/-- 列の側の一般形 -/
theorem tside_gen {π X : Tm} (ht : WNF (.Psi .zero π X)) {pre : List Tm} {R x : Tm}
    (hsum : summands X = pre ++ [R]) (hxF : WNF x) (hxR : Lt x R)
    (hxD : ∀ W', WNF W' → Lt x W' → Lt W' R → DescT x W')
    (hy : WNF (.Psi .zero π (oadd (ofSummands pre) x)))
    (hgap : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π (oadd (ofSummands pre) x)))
    {W : Tm} (hw : WNF (.Psi .zero π W))
    (h1 : Lt (.Psi .zero π (oadd (ofSummands pre) x)) (.Psi .zero π W))
    (h2 : Lt (.Psi .zero π W) (.Psi .zero π X))
    (hfr : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π (oadd (ofSummands pre) x))) :
    DescT (oadd (ofSummands pre) x) (fund W .zero) := by
  have hXF := ht.psi.aF
  have hWF := hw.psi.aF
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hAF := hy.psi.aF
  have hXe := eq_oadd_last hXF hsum
  -- `A < W < X`
  have hAW : Lt (oadd (ofSummands pre) x) W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hy h hfr) (Lt.asymmY hy hw h1)
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at h2; exact absurd h2 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hy hw
        (hgap f hf) h1) (Lt.asymmY hw ht h2)
  rw [hXe] at hWX
  obtain ⟨W', hW'F, hxW', hW'R, hWe, hge⟩ := between_pre hN hxF hxR hWF (Or.inr hAW) hWX
  have hxW : Lt x W' := by
    rcases hxW' with e | h
    · rw [hWe, ← e] at hAW; exact absurd hAW (Lt.irrefl _)
    · exact h
  have hD := hxD W' hW'F hxW hW'R
  have hD' := hD.of_ne (fun e => by rw [e] at hxW; exact Lt.irrefl _ hxW)
  have hW'0 : W' ≠ .zero := ne_zero_of_lt hxW
  rw [hWe, fund_oadd_pre hpreN hW'F hW'0 hge]
  have hf0 := fund_wnf hW'F WNF.zero
  exact desc_oadd_pre hpreN hD' hf0 fun s hs u hu =>
    summands_le_of_le (hpreN.1 s hs).1 (hpreN.1 s hs).2 hW'F hf0 (hge s hs) (fund_zero_le hW'F) u hu

end RTKA.Fund
