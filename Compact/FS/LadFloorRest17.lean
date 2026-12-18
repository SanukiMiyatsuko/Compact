import Compact.FS.LadFloorRest16

/-! 場合 B の直接型：種が `Ξ_m(V)` のときの厳密な戻り `LBI p t[n]`。 -/

namespace RTKA.Fund

open Tm W

/-- 場合 B の列の形 `t[k] = Ξ_m(pre ⊕ R[k] ⊕ p)` -/
theorem floorB_form {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {p : Tm}
    (hsp : splitGtD p (info q).sums = some (pre, R, (info R).seq))
    (he : (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p)
    (hdR : dom R = .omega) (hpu : p ∈ fr (.K m) R) (hR0K : ¬ Lt (fund R .zero) (.K m)) :
    ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) := by
  have hρ := ht.psi.piF
  have hm := hρ.xi.1
  have hKF := WNF.K' hm
  have hqF := hρ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hqF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRp : isPrincipal R = true := (summands_WNF _ hqF R hRm).2
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt p (.K m) := (fr_spec hpu).2
  have hpn := fr_node hpu
  have hPp : isPrincipal p = true := by
    rcases hpn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hRle : ∀ s, s ∈ pre → Le R s := fun s hs' =>
    le_of_ne_gtY hRF (hpreN.1 s hs').1 (le_of_nfl_append (rest := []) hN s hs')
  have hR0F : WNF (fund R .zero) := fund_wnf hRF WNF.zero
  have hR0 : Lt (fund R .zero) R := fund_zero_lt hRF (by
    intro e
    rw [e] at hRp
    simp [isPrincipal] at hRp)
  have hKR : Lt (.K m) R := lt_of_le_of_ltY hKF hR0F hRF (le_of_not_ltY hR0F hKF hR0K) hR0
  have hRS : Lt R (succK m) := by
    have hqS : Le q (succK m) := le_of_ne_gtY hqF (WNF.succK hm) hρ.xi.2.2.2.1
    rcases le_transY hRF hqF (WNF.succK hm) (summand_le hqF hRm) hqS with e | h
    · rw [e] at hdR
      exact absurd hdR (by simp [dom, info, SeqD.dom, succK, isSucc, summands])
    · exact h
  obtain ⟨L₀, rest₀, -, -, hpR₂, -, -⟩ := splitGtD_spec hsp
  have hv : vTail (.Xi m q) m q p = .app (.Xi m q) (.xi m) pre R (info R).seq p .zero := by
    unfold vTail
    rw [hsp]
    dsimp only
    rw [mkApp_xi (Or.inr hpR₂)]
  have hnb : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
    rw [show (info R).seq.dom = dom R from rfl, hdR] at e
    cases e
  have hseq : ∀ k, (info (.Psi .zero (.Xi m q) (sc q))).seq.nat k =
      .Xi m (xA .zero pre p ((info R).seq.nat k)) := fun k => by
    rw [he, hv, app_nat_of_not_big hnb k]
    rfl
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
  have hxP : ∀ k, ∀ u, u ∈ summands ((info R).seq.nat k) → Lt p u := fun k u hu =>
    lt_of_lt_of_leY hpF hKF ((nfl_summands (hxF k)).1 u hu).1 hpK (hxK k u hu)
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat k) → Le u s := by
    intro k s hs u hu
    have huF := ((nfl_summands (hxF k)).1 u hu).1
    exact le_transY huF hRF (hpreN.1 s hs).1
      (le_transY huF (hxF k) hRF (summand_le (hxF k) hu) (Or.inr (hxR k))) (hRle s hs)
  have hpP : ∀ s, s ∈ pre → Lt p s := fun s hs =>
    lt_of_lt_of_leY hpF hRF (hpreN.1 s hs).1 (lt_transY hpF hKF hRF hpK hKR) (hRle s hs)
  intro k
  rw [hseq k, xA_seed_eq hpreN (hxF k) hpF hPp (hge k) (hxP k) hpP]

/-- 直接型・種 `Ξ_m(V)` の厳密な戻り -/
theorem floorB_sr0_xi {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {V : Tm}
    (hsp : splitGtD (.Xi m V) (info q).sums = some (pre, R, (info R).seq))
    (he : (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q (.Xi m V))
    (hd : (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega) (hRd : dom R = .omega)
    (hpu : .Xi m V ∈ fr (.K m) R) (hR0K : ¬ Lt (fund R .zero) (.K m))
    (hfp : Lt (s0X (.Xi m q) m q).first (.Xi m V))
    (hdir : FloorBDirect R (.Xi m V)) (hRK : ¬ Lt R (.K m)) (hpR0 : Lt (.Xi m V) (fund R .zero))
    (hfrR : ∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f (.Xi m V)) :
    ∀ n, LBI (.Xi m V) ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) := by
  obtain ⟨π, X, H, hR, hX, hseq, hpd⟩ := hdir
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF (.Xi m V) := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt (.Xi m V) (.K m) := (fr_spec hpu).2
  have hm := hpF.xi.1
  have hVF := hpF.xi.2.1
  have hY := floorB_lt_U ht hsum hR hX hseq hpd hRd hpR0 hVF (subs_xi (self_mem_subs V))
      (floorB_q0_lt_U ht hs hsum hR hX hseq hpd hRd hRK hpu hpF (subs_xi (self_mem_subs V)) hfp
        fun w hw => FWOrder.k2x hpF w hw)
  have hform := floorB_form ht hsum hsp he hRd hpu hR0K
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  obtain ⟨hfe, hsF1⟩ := s0_first_xi hρ hs
  have hfp' := hfp
  rw [hfe] at hfp'
  have hfrpre : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Lt f (.Xi m V) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    have h1 := floor_pre_fr_lt ht hs hsum hs' hfs
    exact lt_transY (hpreF.of_mem_subs (fr_spec hf).1) hsF1 hpF h1 hfp'
  have hIR := seqI_dom_nat hRF hRd
  have htI := seqI_dom_nat ht hd
  have hfrp : fr (.K m) (.Xi m V) = [.Xi m V] := by simp [fr, hpK]
  intro n
  have hyF := (htI.1.good n).1
  have hyF' := hyF
  rw [hform n] at hyF'
  refine lbi_xi_seed_ret hpF hyF ?_ ?_
  · rw [hform n]
    exact (lt_K_iffY hyF' hm).mpr (Nat.le_refl _)
  · intro hVS
    have hz := wnf_xi_succT hpF hVS
    have hne : V ≠ succT V := fun e => by
      have := lt_succT V
      rw [← e] at this
      exact Lt.irrefl _ this
    have hPz : Lt (.Xi m V) (.Xi m (succT V)) := (ff_xiY hpF hz hne).mpr
      (Or.inl ⟨lt_succT V, fun f hf => FWOrder.k2x hz f (by rw [fr_succT]; exact hf)⟩)
    rw [hform n]
    refine le_xi_of_fr hyF' hz (Or.inr (lt_transY (hY n).1 hVF (succT_WNF hVF) (hY n).2 (lt_succT V)))
      fun f hf => ?_
    have hxF := (hIR.1.good n).1
    rcases mem_fr_oadd (wnf_oadd hpreF hxF) hpF hf with h | h
    · rcases mem_fr_oadd hpreF hxF h with h' | h'
      · exact lt_transY (hpreF.of_mem_subs (fr_spec h').1) hpF hz (hfrpre f h') hPz
      · exact lt_transY (hxF.of_mem_subs (fr_spec h').1) hpF hz (hfrR n f h') hPz
    · rw [hfrp] at h
      rw [List.mem_singleton.mp h]
      exact hPz

/-- 直接型の葉：種が `Ξ_m(V)` の場合の戻りを除いたもの -/
def FloorBSeedD3 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre, R, (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p ≠ R → dom R = .omega → p ∈ fr (.K m) R → Lt p (fund R .zero) → ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) →
      p ∉ fr (.K m) (fund R .zero) → ¬ Lt (fund R .zero) (.K m) →
      FloorBDirect R p → ¬ Lt R (.K m) →
      ∀ σ κ b, p = .Psi σ κ b → lev κ = m → IsOF κ → Lt (s0X (.Xi m q) m q).first κ →
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) →
      Lt ((info p).seq.nat 0) (s0X (.Xi m q) m q).first →
      ((∀ n a, κ ≠ .Xi n a) →
        ∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
          (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
      (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n))

theorem floorBSeedD2_of (h : FloorBSeedD3) : FloorBSeedD2 := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK hshape hfrR hp0f
  rcases hshape with ⟨σ, κ, b, hpe, hl, hκ, hfκ⟩ | ⟨V, hpe⟩
  · obtain ⟨hM, hSR0⟩ := h m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
      σ κ b hpe hl hκ hfκ hfrR hp0f
    refine ⟨fun ⟨σ', κ', b', hpe', hκx⟩ => ?_, hSR0⟩
    rw [hpe] at hpe'
    cases hpe'
    exact hM hκx
  · subst hpe
    refine ⟨fun ⟨σ', κ', b', hpe', _⟩ => (by cases hpe'), ?_⟩
    exact floorB_sr0_xi ht hs hsum hsp he hd hRd hpu hR0K hfp hdir hRK hpR0 hfrR

theorem ladderLB_of_leaves100 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBD : FloorBSeedD3) (hFBN : FloorBSeedN) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves99 hI hD hS hSA hSD hSI hFL (floorBSeedD2_of hFBD) hFBN hFM

end RTKA.Fund
