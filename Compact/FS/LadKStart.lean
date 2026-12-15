import Compact.FS.LadXiLev

/-! 閉じた点から始まる `K_m` の正準な塔の最初の段。

塔の始点 `G = Ξ_m(B)` は塔の底 `T = pre ⊕ K_m` について閉じている（`B ≥ T`）。最初の段 `Ξ_m(pre ⊕ G)` の引数は
`pre ⊕ G < T ≤ B` なので、`lbi_xi_collF` の床の仮定は空になる。 -/

namespace RTKA.Fund

open Tm W

/-- 引数が小さくなる `Ξ` の段の区間の下界：`B' < B` で `B'` の前線が `Ξ_m(B)` 以下なら、正則項の下界だけで
    `LBI Ξ_m(B) Ξ_m(B')` -/
theorem lbi_xi_down {m : Nat} {B B' : Tm} (hy : WNF (.Xi m B)) (hy' : WNF (.Xi m B')) (hBB : Lt B' B)
    (hfr' : ∀ f, f ∈ fr (.K m) B' → Le f (.Xi m B)) (hR : RegLB (.Xi m B) (.Xi m B')) :
    LBI (.Xi m B) (.Xi m B') :=
  lbi_xi_collF hy hy' hfr' hR fun q hq hBq hqB' _ =>
    absurd (lt_of_lt_of_leY hy.xi.2.1 hq.xi.2.1 hy'.xi.2.1 hBq hqB') (Lt.asymmY hy'.xi.2.1 hy.xi.2.1 hBB)

/-- 閉じた点 `G = Ξ_m(B)` から始まる塔の最初の段：`pre ⊕ G < B`、`pre` の前線が `G` 以下なら、正則項の下界だけで
    `LBI G Ξ_m(pre ⊕ G)` -/
theorem lbi_kstart_xi {m : Nat} {B : Tm} {pre : List Tm} (hy : WNF (.Xi m B))
    (hy' : WNF (.Xi m (oadd (ofSummands pre) (.Xi m B)))) (hpreF : WNF (ofSummands pre))
    (hBB : Lt (oadd (ofSummands pre) (.Xi m B)) B)
    (hfrp : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Le f (.Xi m B))
    (hR : RegLB (.Xi m B) (.Xi m (oadd (ofSummands pre) (.Xi m B)))) :
    LBI (.Xi m B) (.Xi m (oadd (ofSummands pre) (.Xi m B))) := by
  have hm := hy.xi.1
  have hyK : Lt (.Xi m B) (.K m) := (lt_K_iffY hy hm).mpr (by simp only [lev]; exact Nat.le_refl _)
  refine lbi_xi_down hy hy' hBB (fun f hf => ?_) hR
  rcases mem_fr_oadd hpreF hy hf with h | h
  · exact hfrp f h
  · exact Or.inl (eq_of_mem_fr_node (Or.inl ⟨m, B, rfl⟩) hyK h)

end RTKA.Fund
