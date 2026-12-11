import Compact.FS.LadSuccXi

/-! 種つきの Ξ の列（種 `P = Ξ_m(V)`、最後の加数 `R` は ω 型）の一般形と、底の列の種の挿入への適用。

* `lbi_xi_seed_nat_gen`：`t[n] = Ξ_m(pre ⊕ (P # R[n]))`（`K_m < R < K_m⁺`、`pre ⊕ R ≤ V`、`pre` の前線は `P` 未満、
  `R ∈ C(V, Ξ_m(V))`、種の厳密な戻り `LBI P t[n]`）なら `LBI t[n] t[n+1]`。
* `lbi_xi_seed_ret`：種 `Ξ_m(V)` の厳密な戻り（`V < K_m⁺` なら `Ξ_m(V+1)` まで、`V = K_m⁺` なら `K_m` まで）。 -/

namespace RTKA.Fund

open Tm W

theorem wnf_xi_succT {m : Nat} {V : Tm} (hP : WNF (.Xi m V)) (hVS : Lt V (succK m)) :
    WNF (.Xi m (succT V)) := by
  have hm := hP.xi.1
  have hVF := hP.xi.2.1
  refine wnf_xi_mk hm (succT_WNF hVF) (fun e => ?_) (ne_gt_of_le (succT_le_of_lt hVF (WNF.succK hm) hVS)) ?_
  · have := isSucc_succT V
    rw [e] at this
    simp [isSucc, summands] at this
  · exact inC_succT (WFY.inC_mono_g hVF hVF (succT_WNF hVF) (Or.inr (lt_succT V)) hP.xi.2.2.2.2)

/-- 種 `Ξ_m(V)` の厳密な戻り -/
theorem lbi_xi_seed_ret {m : Nat} {V y : Tm} (hP : WNF (.Xi m V)) (hyF : WNF y) (hyK : Lt y (.K m))
    (hle : Lt V (succK m) → Le y (.Xi m (succT V))) : LBI (.Xi m V) y := by
  have hm := hP.xi.1
  have hVF := hP.xi.2.1
  rcases le_of_ne_gtY hVF (WNF.succK hm) hP.xi.2.2.2.1 with e | hVS
  · rw [e]
    exact lbi_xi_top_K hm hyF hyK
  · have hz := wnf_xi_succT hP hVS
    exact LBI.mono hyF hz (lbi_xi_succ hP hz) (hle hVS)

/-- 種つきの Ξ の列（種 `Ξ_m(V)`、`R` は ω 型）の一般形 -/
theorem lbi_xi_seed_nat_gen {t : Tm} {m : Nat} {V : Tm} (ht : WNF t) (hd : dom t = .omega)
    (hy₁ : WNF (.Xi m V)) {pre : List Tm} {R : Tm} (hpreN : NFL pre) (hRF : WNF R) (hRp : isPrincipal R = true)
    (hRle : ∀ s, s ∈ pre → Le R s) (hKR : Lt (.K m) R) (hRS : Lt R (succK m)) (hdR : dom R = .omega)
    (hLR : ∀ k, LBI ((info R).seq.nat k) ((info R).seq.nat (k + 1)))
    (hfrpre : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Lt f (.Xi m V))
    (hRC : inC R V (.Xi m V) = true) (hpRV : Le (oadd (ofSummands pre) R) V)
    (hseq : ∀ n, (info t).seq.nat n = .Xi m (xA .zero pre (.Xi m V) ((info R).seq.nat n)))
    (hSR0 : ∀ n, LBI (.Xi m V) ((info t).seq.nat n)) (n : Nat) :
    LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hm := hy₁.xi.1
  have hKF := WNF.K' hm
  have hVF := hy₁.xi.2.1
  have hPK : Lt (.Xi m V) (.K m) := (lt_K_iffY hy₁ hm).mpr (Nat.le_refl _)
  have hPp : isPrincipal (Tm.Xi m V) = true := rfl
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
  have hxP : ∀ k, ∀ u, u ∈ summands ((info R).seq.nat k) → Lt (.Xi m V) u := fun k u hu =>
    lt_of_lt_of_leY hy₁ hKF ((nfl_summands (hxF k)).1 u hu).1 hPK (hxK k u hu)
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat k) → Le u s := by
    intro k s hs u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact le_transY huF hRF (hpreN.1 s hs).1
      (le_transY huF (hxF k) hRF (summand_le (hxF k) hu) (Or.inr (hxR k))) (hRle s hs)
  have hpP : ∀ s, s ∈ pre → Lt (.Xi m V) s := fun s hs =>
    lt_of_lt_of_leY hy₁ hRF (hpreN.1 s hs).1 (lt_transY hy₁ hKF hRF hPK hKR) (hRle s hs)
  -- 列の項は `Ξ_m(G_k ⊕ P)`、`G_k = pre ⊕ R[k]`
  have hform : ∀ k, (info t).seq.nat k =
      .Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) (.Xi m V)) := fun k => by
    rw [hseq k, xA_seed_eq hpreN (hxF k) hy₁ hPp (hge k) (hxP k) hpP]
  have htF : ∀ k, WNF ((info t).seq.nat k) := fun k => ((seqI_dom_nat ht hd).1.good k).1
  have hyk : ∀ k, WNF (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) (.Xi m V))) := fun k => by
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
  have hGfr : ∀ k, ∀ f, f ∈ fr (.K m) (oadd (ofSummands pre) ((info R).seq.nat k)) → Lt f (.Xi m V) := by
    intro k f hf
    rcases mem_fr_oadd hpreF (hxF k) hf with h | h
    · exact hfrpre f h
    · exact seq_fr_lt_xi hy₁ hRF hdR hRC k f h
  -- 種つきの床の下界
  have hxle : Le ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := Or.inr (hI.1.good n).2.2
  have hL := lbi_oadd_pre hpreN (hxF n) (hxF (n + 1)) hxle (hge (n + 1)) (hLR n)
  have hGG := oadd_le_oadd hpreF (hxF n) (hxF (n + 1)) hxle
  have hV : Lt (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) (.Xi m V)) V := by
    rw [← xA_seed_eq hpreN (hxF (n + 1)) hy₁ hPp (hge (n + 1)) (hxP (n + 1)) hpP]
    unfold xA
    rw [zero_nsum _ (wnf_nsum hy₁ (hxF (n + 1)))]
    have h2 : Lt (nsum (.Xi m V) ((info R).seq.nat (n + 1))) R := by
      rw [nsum_comm hy₁ (hxF (n + 1))]
      have e := nsum_oadd_pre (nfl_summands (hxF (n + 1))) WNF.zero hy₁ hPp (fun s _ u hu => by simp [summands] at hu)
        (fun s hs => Or.inr (hxP (n + 1) s hs))
      rw [ofSummands_summands _ (hxF (n + 1)), oadd_zero, zero_nsum _ hy₁] at e
      rw [e]
      exact oadd_lt_prin (hxF (n + 1)) hy₁ hRp (hxR (n + 1)) (lt_transY hy₁ hKF hRF hPK hKR)
    have h3 := oadd_lt_oadd hpreF (wnf_nsum hy₁ (hxF (n + 1))) hRF h2
    exact lt_of_lt_of_leY (wnf_oadd hpreF (wnf_nsum hy₁ (hxF (n + 1)))) (wnf_oadd hpreF hRF) hVF h3 hpRV
  have hSR : LBI (.Xi m V) (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m V))) := by
    have := hSR0 n
    rwa [hform n] at this
  have hFB := xiFB_seed hy₁ (hyk n) (hyk (n + 1)) (hGF n) (hGF (n + 1)) (hGK n) (hGK (n + 1)) (hGfr n)
    hL hGG hV hSR
  -- Ξ の写し
  have hPfrP : Tm.Xi m V ∈ fr (.K m) (.Xi m V) := mem_fr_self (Or.inl ⟨m, V, rfl⟩) hPK
  have hPy : Lt (.Xi m V) (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m V))) :=
    FWOrder.k2x (hyk n) _ (fr_oadd_of_right (hGF n) hy₁ hPfrP)
  have hfr' : ∀ f, f ∈ fr (.K m) (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) (.Xi m V)) →
      Le f (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m V))) := by
    intro f hf
    rcases mem_fr_oadd (hGF (n + 1)) hy₁ hf with h | h
    · exact Or.inr (lt_transY ((hGF (n + 1)).of_mem_subs (fr_spec h).1) hy₁ (hyk n) (hGfr (n + 1) f h) hPy)
    · rw [eq_of_mem_fr_node (Or.inl ⟨m, V, rfl⟩) hPK h]
      exact Or.inr hPy
  have hR : RegLB (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Xi m V)))
      (.Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) (.Xi m V))) := fun w hw hreg h1 h2 => by
    have := lt_base_of_interval ht hd n hw hreg (by rw [hform n]; exact h1) (by rw [hform (n + 1)]; exact h2)
    rwa [hform n] at this
  rw [hform n, hform (n + 1)]
  exact lbi_xi_fb (hyk n) (hyk (n + 1)) hfr' hR hFB

end RTKA.Fund
