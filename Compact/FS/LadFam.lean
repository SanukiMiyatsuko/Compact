import Compact.FS.LadDiagOut

/-! 族の閉包の列の区間の下界。

* `Ω` の塔 `tower G`（`[n] = Ω_{G+1}, Ω_{Ω_{G+1}+1}, …`）：`G` が `0` か `Ω` の不動点なら `LBI G Ω_{G+1}`（帯の分類
  `band_om_prin` と層の床 `lf_psi_om`）、あとは `Ω` の写し `lbi_om`（隣り合う項の間に不動点はない）。 -/

namespace RTKA.Fund

open Tm W

/-- `Ω_{x+1}` 以下で `x` より大きい項は `Ω` の不動点でない -/
theorem nofix_om_succ {x : Tm} (hx : WNF x) :
    ∀ z, WNF z → Lt x z → Le z (.Om (sc x)) → omHat z = .Om z := by
  intro z hz h1 h2
  have hz0 : z ≠ .zero := fun e => by rw [e] at h1; exact not_lt_zero _ h1
  refine omHat_of_not_fixed hz hz0 fun hfx => ?_
  exact not_lt_of_leY hz hx (fixed_lt_om_succ hx hz hfx h2) h1

/-- `G` が `0` か `Ω` の不動点なら `LBI G Ω_{G+1}` -/
theorem lbi_fixed_om {G : Tm} (hG : WNF G) (hfx : G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G) :
    LBI G (.Om (sc G)) := by
  rcases hfx with rfl | hfx
  · exact lbi_zero _
  have hGp : isPrincipal G = true := by
    rcases hfx with ⟨m, rfl⟩ | hO
    · rfl
    · exact hO.principal
  have hG0 : G ≠ .zero := by
    rcases hfx with ⟨m, rfl⟩ | hO
    · intro e
      cases e
    · rcases hO with ⟨n, a, rfl⟩ | ⟨ξ, π, a, rfl, -, -⟩ <;> (intro e; cases e)
  have hO : WNF (.Om (sc G)) := WNF.om_succT hG
  have hs : isSucc (sc G) = true := isSucc_succT G
  have hbase : omBase (sc G) = G := by
    have hp : pred (sc G) = G := pred_succT hG
    have h1 : sc G ≠ .one := fun e => by
      rw [e] at hp
      exact hG0 (by rw [← hp]; rfl)
    unfold omBase
    rw [ite_eq_right h1, hp, omHat_fixed hfx]
  refine lbi_of_min hG hGp fun w hw hwp h1 h2 _ => ?_
  rcases h2 with e | h2
  · subst e
    rw [fund_om_succ (c := sc G) hs]
    have hb := wnf_base_om hO hs
    have := omBase_lt_psi hb
    rw [hbase] at this
    exact Or.inr this
  · obtain ⟨V, rfl⟩ := band_om_prin hO hs hw hwp (by rw [hbase]; exact h1) h2
    have := lf_psi_om hw
    rwa [hbase] at this

theorem tower_wnf {G : Tm} (hG : WNF G) : ∀ k, WNF (tower G k)
  | 0 => hG
  | k + 1 => WNF.om_succT (tower_wnf hG k)

theorem tower_lt {G : Tm} (hG : WNF G) (k : Nat) : Lt (tower G k) (tower G (k + 1)) := by
  have hx := tower_wnf hG k
  have hOx : WNF (.Om (sc (tower G k))) := WNF.om_succT hx
  exact lt_transY hx (succT_WNF hx) hOx (lt_succT _) hOx.om.2.2

/-- `Ω` の塔の隣り合う項の区間の下界 -/
theorem lbi_tower {G : Tm} (hG : WNF G) (hfx : G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G) :
    ∀ k, LBI (tower G k) (tower G (k + 1))
  | 0 => lbi_fixed_om hG hfx
  | k + 1 => lbi_om (tower_wnf hG k) (tower_wnf hG (k + 1)) (tower_lt hG k) (lbi_tower hG hfx k)
      (fun z hz h1 h2 => nofix_om_succ (tower_wnf hG k) z hz h1 h2)

/-- `Ω` の塔の列（種 `G` は `0` か `Ω` の不動点） -/
theorem ladL_tower {G : Tm} (hG : WNF G) (hfx : G = .zero ∨ (∃ m, G = .K m) ∨ IsOF G) :
    LadL (.tower G) :=
  ladL_of_nat fun _ n => lbi_tower hG hfx (n + 1)

end RTKA.Fund
