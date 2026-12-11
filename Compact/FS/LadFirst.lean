import Compact.FS.LadMin

/-! 列は種を越えて始まる：種 `p` を入れた列の 0 番目は `p` より大きい（z 側の下界に使う）。

* `ψ`・Mahlo 型の生成（`Ψ^ξ_τ(pre ⊕ ((c ⊕ x) # p))`）：`p` は引数の前線なので `k2`。
* Mahlo 添字に種を持つ生成（`Ψ^p_τ(A)`）：`p` は添字の前線なので `k2s`。
* 種の倍数 `p·2`、Ω の塔 `Ω_{G+1}`（`G ≥ p`）。 -/

namespace RTKA.Fund

open Tm W

/-- 種は自分の前線 -/
theorem self_fr_of_node {τ p : Tm} (hn : (∃ m a, p = .Xi m a) ∨ ∃ s q a, p = .Psi s q a) (hpτ : Lt p τ) :
    p ∈ fr τ p := mem_fr_self hn hpτ

/-- `ψ`・Mahlo 型の生成の近似は種を前線に持つ -/
theorem fr_combine_of_P {τ : Tm} {g : Gen} (hg : (∃ π, g = .psi0 π) ∨ ∃ ζ π, g = .mahlo ζ π)
    {pre : List Tm} {c P x w : Tm} (hpre : WNF (ofSummands pre)) (hc : WNF c) (hP : WNF P) (hx : WNF x)
    (h : w ∈ fr τ P) : w ∈ fr τ (combine g pre c P x) := by
  rcases hg with ⟨π, rfl⟩ | ⟨ζ, π, rfl⟩
  · exact fr_combine_psi0_of_P hpre hc hP hx h
  · exact fr_oadd_of_right hpre (wnf_nsum (wnf_oadd hc hx) hP) (fr_nsum_of_right (wnf_oadd hc hx) hP h)

/-- 種の倍数の 0 番目は種より大きい -/
theorem lt_mul_first {p : Tm} (hp : WNF p) (hpp : isPrincipal p = true) : Lt p (SeqD.mul p 2).first := by
  show Lt p (mulNat p (0 + 2))
  exact lt_plus_leftY (wnf_mulNat hp hpp 2)

/-- `Ω` の塔の 0 番目は始点より大きい -/
theorem lt_tower_first {G : Tm} (hG : WNF G) (h : WNF (SeqD.tower G).first) : Lt G (SeqD.tower G).first := by
  show Lt G (Tm.Om (sc G))
  have h' : WNF (Tm.Om (sc G)) := h
  have h1 : Lt (sc G) (.Om (sc G)) := h'.om.2.2
  exact lt_transY hG h'.om.1 h' (lt_succT G) h1

end RTKA.Fund
