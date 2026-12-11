import Compact.FS.LadSeedBelow

/-! 一般の目標の z 側：崩壊 `w = Ψ^0_π(W)` の 0 番目の下界（後者の引数と、まとめ）。

* `zside_succ_gen`：`W` が後者で `W - 1` が有効なら `Ψ^0_π(W - 1) ≤ w[0]`。列は `mahloSeq`（Mahlo 添字の上限 `m(π)`）で、
  その項は最初の近似 `mcanon` 以上（`mahlo_below`）、`mcanon` は `Ψ^0_π(W - 1)` 以上（`mcanon_ge`）。
* `zside_gen`：`W[0]` が有効なら、標準形の `q = Ψ^0_π(V) ≤ w[0]` で、`W[0] ≤ V`・`W[0] ∈ C(V, q)`・`V` は `W[0]` か
  後者でない、を満たすものがある（目標が `Ω_c` の `zside_om` の一般化）。 -/

namespace RTKA.Fund

open Tm W

/-- 共終数が `0`・後者でない項の列の 0 番目は列の項 -/
theorem inSeq_first {t : Tm} (ht : WNF t) (h0 : dom t ≠ .zero) (h1 : dom t ≠ .one) :
    InSeq (info t).seq (info t).seq.first := by
  cases hd : dom t with
  | zero => exact absurd hd h0
  | one => exact absurd hd h1
  | omega => exact Or.inl ⟨hd, 0, first_of_nat hd⟩
  | big σ =>
    have hreg := (seqI_dom_big ht hd).2
    exact Or.inr ⟨σ, .zero, hd, WNF.zero, zero_lt hreg.ne_zero, first_of_big hd⟩

/-- 後者の引数の崩壊の列 -/
theorem cs_succ {π W : Tm} (hw : WNF (.Psi .zero π W)) (hs : isSucc W = true)
    (hval : validR π (pred W) = true) :
    cs π W = mahloSeq π (info π).fam π (pred W) (info (pred W)).sums (mi π) (info (mi π)).sums none := by
  have hP := hw.psi
  have hX := hP.aF
  have hW0 : W ≠ .zero := fun e => by rw [e] at hs; simp [isSucc, summands] at hs
  unfold cs cseq
  rw [ite_eq_right hW0]
  have hd1 : (lastS (info W).sums).dom = .one := by
    rw [lastS_dom hX hW0]
    exact (dom_eq_one_iff hX).mpr hs
  rw [hd1]
  dsimp only
  rw [ite_eq_right (by simp [hval]), sums_pred hX, mOfT_tgt hP.tgt, fam_mdl hP.tgt]

/-- 後者の引数の z 側：`Ψ^0_π(W - 1) ≤ w[0]` -/
theorem zside_succ_gen {π W : Tm} (hw : WNF (.Psi .zero π W)) (hs : isSucc W = true)
    (hval : validR π (pred W) = true) :
    WNF (.Psi .zero π (pred W)) ∧ Le (.Psi .zero π (pred W)) (fund (.Psi .zero π W) .zero) := by
  have hP := hw.psi
  have hπF := hP.piF
  have hX := hP.aF
  have hIH : ∀ u, u ∈ subs (.Psi .zero π W) → u ≠ .Psi .zero π W → SeqI u (info u).seq := fun u hu _ =>
    seqI_all u (hw.of_mem_subs hu)
  have C := mctx_succ hw hs hval
  have hμ0 := mi_ne_zero hπF hP.tgt
  obtain ⟨hSμ, hμs⟩ := mi_parts hw hIH
  have hSY : ∀ u, u ∈ summands (pred W) → u ≠ .one → SeqI u (info u).seq := fun u hu _ =>
    seqI_all u ((wnf_pred hX).of_mem_subs (mem_subs_of_mem_summands hu))
  have M := mpar_chain hw hIH (.refl _) hP.tgt
  have h := mahlo_below (P := none) C M hμ0 hSY hSμ hμs (fun _ e => by cases e) (fun _ e => by cases e)
    fun p' S' hle' => fam_below_all hw hIH π (.refl _) p' (pred W) S' C.hw0 hle'
  have hd := dom_psi0_ne hw
  have hmem := inSeq_first hw hd.1 hd.2
  have e1 : (info (.Psi .zero π W)).seq = cs π W := by simp [info, cs]
  rw [e1, cs_succ hw hs hval] at hmem
  obtain ⟨hfF, hle, -⟩ := h _ hmem
  obtain ⟨hcF, hcle⟩ := mcanon_ge C hμ0 hSμ hμs
  refine ⟨C.hw0, ?_⟩
  rw [fund_psi0_first hw, cs_succ hw hs hval]
  exact le_transY C.hw0 hcF hfF hcle hle

/-- 一般の目標の z 側：`W[0]` が有効なら、標準形の `q = Ψ^0_π(V) ≤ w[0]` で `W[0] ≤ V`・`W[0] ∈ C(V, q)`・
    `V` は `W[0]` か後者でない、を満たすものがある -/
theorem zside_gen {π W : Tm} (hw : WNF (.Psi .zero π W)) (hW0 : W ≠ .zero)
    (hval : ∀ r, argR? π = some r → Lt r (fund W .zero)) :
    ∃ V, WNF (.Psi .zero π V) ∧ Le (.Psi .zero π V) (fund (.Psi .zero π W) .zero) ∧
      Le (fund W .zero) V ∧ inC (fund W .zero) V (.Psi .zero π V) = true ∧
      (V = fund W .zero ∨ ¬ isSucc V = true) := by
  by_cases hs : isSucc W = true
  · have hWF := hw.psi.aF
    have hfW : fund W .zero = pred W := by
      rw [fund_eq, (dom_eq_one_iff hWF).mpr hs]
    have hv : validR π (pred W) = true := by
      unfold validR
      cases hr : argR? π with
      | none => rfl
      | some r =>
        simp only
        rw [← hfW]
        exact ltB_iff.mpr (hval r hr)
    obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
    refine ⟨pred W, hq, hle, by rw [hfW]; exact Or.inl rfl, by rw [hfW]; exact inC_arg_psi hq, Or.inl hfW.symm⟩
  · exact zside_lim_gen hw hW0 hs hval

end RTKA.Fund
