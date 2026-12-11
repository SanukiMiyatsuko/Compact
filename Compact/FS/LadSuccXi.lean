import Compact.FS.LadVTail

/-! 後者の引数（目標 `Ξ_m(q)`、`q` 後者）の Ξ の族の閉包で Ξ の生成の近似になる場合（`SuccXiCase`）は起きない。

`Ψ^0_{Ξ_m(q)}(X)`（`X` 後者）の列は `mahloSeq` で、Mahlo 添字の上限 `q` が後者なので、`q - 1` の加数に `Ξ_m(q)`
以上のものがあれば（`splitPosD` が `some`）Mahlo 添字の生成 `idx` の近似になる（種 `Ψ^{q-1}_{Ξ_m(q)}(X-1)` は
`Ξ_m(q)` 未満なので塞がらない）。Ξ の生成の近似に着くのは `splitPosD` が `none` の場合だけだが、そのときは
`mahloVK` の同じ `splitPosD` も `none` で、`Ω` の塔になる。 -/

namespace RTKA.Fund

open Tm W

theorem succXiCase_holds : SuccXiCase := by
  intro m q X pre R r s ht hs hval hq1 hqs hsp hm he _
  exfalso
  have C := mctx_succ ht hs hval
  have hμF := C.hμF
  have h1 : mi (.Xi m q) ≠ .one := hq1
  have hμs : isSucc (mi (.Xi m q)) = true := hqs
  have hpμ : Lt (pred (mi (.Xi m q))) (mi (.Xi m q)) := pred_lt hμF hμs
  have hpF := wnf_pred hμF
  have hy₁ : WNF (.Psi (pred (mi (.Xi m q))) (.Xi m q) (pred X)) :=
    C.nfI hpF hpμ h1 (inC_pred_of hμF C.hμ1) (inC_pred_of hμF C.hμ2)
  -- `R ≥ Ξ_m(q)` なので種 `Ψ^{q-1}_{Ξ_m(q)}(X-1)` は `R` 未満
  obtain ⟨⟨rest, hsum⟩, -, hπR⟩ := split_pos hqs hsp
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF := ((nfl_summands hqF).1 R hRm).1
  have hπRle : Le (.Xi m q) R := le_of_ne_gtY hρ hRF (leB_iff.mp hπR)
  have hPR : ltB (.Psi (pred (mi (.Xi m q))) (.Xi m q) (pred X)) R = true :=
    ltB_iff.mpr (lt_of_lt_of_leY hy₁ hρ hRF (lt_psi_targetY hy₁) hπRle)
  -- 実際の列は Mahlo 添字の生成の近似
  have he0 : (info (.Psi .zero (.Xi m q) X)).seq =
      mahloSeq (.Xi m q) (info (.Xi m q)).fam (.Xi m q) (pred X) (info (pred X)).sums (mi (.Xi m q))
        (info (mi (.Xi m q))).sums none := by
    rw [info_seq_psi0]
    exact cs_succ ht hs hval
  unfold mahloSeq at he0
  rw [ite_eq_right h1, ite_eq_left hμs] at he0
  have hsp' : splitPosD (.Xi m q) (info (mi (.Xi m q))).sums.dropLast = some (pre, R, r) := hsp
  rw [hsp'] at he0
  dsimp only at he0
  rw [show maxO none (Tm.Psi (pred (mi (.Xi m q))) (.Xi m q) (pred X)) =
      .Psi (pred (mi (.Xi m q))) (.Xi m q) (pred X) from rfl, mkApp_idx (Or.inr hPR)] at he0
  dsimp only at he0
  -- 仮定の列は Ξ の生成の近似
  have hs' : s = .app (.Xi m q) (.xi m) pre R r
      (maxO (some (.Psi (pred q) (.Xi m q) (pred X))) (.Xi m (pred q))) .zero := by
    unfold mkApp at hm
    split at hm
    · cases hm
    · simp only [Gen.tgt?] at hm
      exact (Option.some.inj hm).symm
  rw [he, hs'] at he0
  cases he0

/-- 全体の帰着（`SuccXiCase` は起きない） -/
theorem ladderLB_of_leaves9 (hA : AdjCaseGen) (hD : DiagRestGen3) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest4) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves8 hA hD hS hSA hSD hSI succXiCase_holds hSM hFS hFL hFM

end RTKA.Fund
