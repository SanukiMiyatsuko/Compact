import Compact.FS.LadFloorRest13

/-! 種つきの Ξ の列の一般形を、種 `P` が `Ξ_m(V)` 以外（`Ψ` 型など）の場合にも使えるようにしたもの。
`t[n] = Ξ_m(pre ⊕ R[n] ⊕ P)`（`K_m < R < K_m⁺`、`R` は ω 型）。種についての仮定は `xiFB_seed_gen` と同じく
保護 `hprot`（`B'` 以下の `x` について）・前線の下界 `hfge`、と種の厳密な戻り `LBI P t[n]`。 -/

namespace RTKA.Fund

open Tm W

theorem lbi_xi_seed_nat_genP {t : Tm} {m : Nat} {P : Tm} (ht : WNF t) (hd : dom t = .omega)
    (hPF : WNF P) (hPp : isPrincipal P = true) (hPn : (∃ m' a, P = .Xi m' a) ∨ ∃ s q a, P = .Psi s q a)
    (hPK : Lt P (.K m)) (hm : 1 ≤ m)
    (hfge : ∀ x, WNF x → Le P x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le P f)
    {pre : List Tm} {R : Tm} (hpreN : NFL pre) (hRF : WNF R) (hRp : isPrincipal R = true)
    (hRle : ∀ s, s ∈ pre → Le R s) (hKR : Lt (.K m) R) (hRS : Lt R (succK m)) (hdR : dom R = .omega)
    (hLR : ∀ k, LBI ((info R).seq.nat k) ((info R).seq.nat (k + 1)))
    (hfrpre : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Lt f P)
    (hfrR : ∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f P)
    (hBS : ∀ k, Lt (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) P) (succK m))
    (hprot : ∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) P) →
      (∀ f, f ∈ fr (.K m) x → Lt f P) → Lt (.Xi m x) P)
    (hseq : ∀ n, (info t).seq.nat n = .Xi m (xA .zero pre P ((info R).seq.nat n)))
    (hSR0 : ∀ n, LBI P ((info t).seq.nat n)) (n : Nat) :
    LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hKF := WNF.K' hm
  have hpreF := wnf_ofSummands hpreN
  obtain ⟨-, hKs, hKne⟩ := between_K_succK hm hRF hRp hKR hRS
  have hI := seqI_dom_nat hRF hdR
  have hxF : ∀ k, WNF ((info R).seq.nat k) := fun k => (hI.1.good k).1
  have hxR : ∀ k, Lt ((info R).seq.nat k) R := fun k => (hI.1.good k).2.1
  have hKx : ∀ k, Lt (.K m) ((info R).seq.nat k) := fun k => hI.2 k (.K m) hKs hKne hKR
  have hxK : ∀ k, ∀ u, u ∈ summands ((info R).seq.nat k) → Le (.K m) u := by
    intro k u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    obtain ⟨B, j, hBp, hBe⟩ := homog_nat hRF hRp hdR k
    have hall : ∀ v, v ∈ summands ((info R).seq.nat k) → v = u := by
      intro v hv
      have hv' := hv
      have hu' := hu
      rw [hBe, summands_mulNat hBp] at hv' hu'
      exact (List.eq_of_mem_replicate hv').trans (List.eq_of_mem_replicate hu').symm
    refine le_of_not_ltY huF hKF fun huK => ?_
    have hlt := lt_of_summands_lt (hxF k) hKF rfl (fun v hv => by rw [hall v hv]; exact huK)
    exact Lt.asymmY hKF (hxF k) (hKx k) hlt
  have hxP : ∀ k, ∀ u, u ∈ summands ((info R).seq.nat k) → Lt P u := fun k u hu =>
    lt_of_lt_of_leY hPF hKF ((nfl_summands (hxF k)).1 u hu).1 hPK (hxK k u hu)
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat k) → Le u s := by
    intro k s hs u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact le_transY huF hRF (hpreN.1 s hs).1
      (le_transY huF (hxF k) hRF (summand_le (hxF k) hu) (Or.inr (hxR k))) (hRle s hs)
  have hpP : ∀ s, s ∈ pre → Lt P s := fun s hs =>
    lt_of_lt_of_leY hPF hRF (hpreN.1 s hs).1 (lt_transY hPF hKF hRF hPK hKR) (hRle s hs)
  have hform : ∀ k, (info t).seq.nat k =
      .Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) P) := fun k => by
    rw [hseq k, xA_seed_eq hpreN (hxF k) hPF hPp (hge k) (hxP k) hpP]
  have htF : ∀ k, WNF ((info t).seq.nat k) := fun k => ((seqI_dom_nat ht hd).1.good k).1
  have hyk : ∀ k, WNF (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) P)) := fun k => by
    rw [← hform k]
    exact htF k
  have hGF : ∀ k, WNF (oadd (ofSummands pre) ((info R).seq.nat k)) := fun k => wnf_oadd hpreF (hxF k)
  have hsG : ∀ k, summands (oadd (ofSummands pre) ((info R).seq.nat k)) = pre ++ summands ((info R).seq.nat k) :=
    fun k => summands_oadd_le hpreN (hxF k) (hge k)
  have hGK : ∀ k, ∀ u, u ∈ summands (oadd (ofSummands pre) ((info R).seq.nat k)) → Le (.K m) u := by
    intro k u hu
    rw [hsG k] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact le_transY hKF hRF (hpreN.1 u hu).1 (Or.inr hKR) (hRle u hu)
    · exact hxK k u hu
  have hGfr : ∀ k, ∀ f, f ∈ fr (.K m) (oadd (ofSummands pre) ((info R).seq.nat k)) → Lt f P := by
    intro k f hf
    rcases mem_fr_oadd hpreF (hxF k) hf with h | h
    · exact hfrpre f h
    · exact hfrR k f h
  have hxle : Le ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := Or.inr (hI.1.good n).2.2
  have hL := lbi_oadd_pre hpreN (hxF n) (hxF (n + 1)) hxle (hge (n + 1)) (hLR n)
  have hGG := oadd_le_oadd hpreF (hxF n) (hxF (n + 1)) hxle
  have hSR : LBI P (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) P)) := by
    have := hSR0 n
    rwa [hform n] at this
  have hB'F : WNF (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) P) := wnf_oadd (hGF (n + 1)) hPF
  have hFB := xiFB_seed_gen hPF hPp hPn hPK hm (succT_WNF hB'F)
    (succT_le_of_lt hB'F (WNF.succK hm) (hBS (n + 1)))
    (fun x hx hxV hfr => hprot (n + 1) x hx (le_of_lt_succT hx.xi.2.1 hB'F hxV) hfr) hfge (hyk n) (hyk (n + 1))
    (hGF n) (hGF (n + 1)) (hGK n) (hGK (n + 1)) (hGfr n) hL hGG (lt_succT _) hSR
  have hPfrP : P ∈ fr (.K m) P := mem_fr_self hPn hPK
  have hPy : Lt P (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) P)) :=
    FWOrder.k2x (hyk n) _ (fr_oadd_of_right (hGF n) hPF hPfrP)
  have hfr' : ∀ f, f ∈ fr (.K m) (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) P) →
      Le f (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) P)) := by
    intro f hf
    rcases mem_fr_oadd (hGF (n + 1)) hPF hf with h | h
    · exact Or.inr (lt_transY ((hGF (n + 1)).of_mem_subs (fr_spec h).1) hPF (hyk n) (hGfr (n + 1) f h) hPy)
    · rw [eq_of_mem_fr_node hPn hPK h]
      exact Or.inr hPy
  have hR : RegLB (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) P))
      (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) P)) := fun w hw hreg h1 h2 => by
    have := lt_base_of_interval ht hd n hw hreg (by rw [hform n]; exact h1) (by rw [hform (n + 1)]; exact h2)
    rwa [hform n] at this
  rw [hform n, hform (n + 1)]
  exact lbi_xi_fb (hyk n) (hyk (n + 1)) hfr' hR hFB

end RTKA.Fund
