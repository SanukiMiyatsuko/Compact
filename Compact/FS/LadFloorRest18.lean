import Compact.FS.LadFloorRest17

/-! 場合 B の直接型：種が `Ψ^σ_κ(b)`（`κ = Ξ_m(W)`）のときの厳密な戻り。 -/

namespace RTKA.Fund

open Tm W

/-- 種の厳密な戻り（上の項 `z` は一般）：種 `P = Ψ^ζ_π(V_p)` と `z < π` で、`A < V_p` を越える引数の崩壊
    `d ∈ (P, π)` の閉包に `z` が入るなら、`(P, z]` の主要項 `u` は `P < u[0]` -/
theorem seed_return_genZ {π Vp A ζ z : Tm} (hP : WNF (.Psi ζ π Vp)) (hc4 : IdxC4 π ζ (.Psi ζ π Vp))
    (hπ : ∀ c, π ≠ .Om c) (hAF : WNF A) (hAV : Lt A Vp) (hzF : WNF z) (hzπ : Lt z π)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt A g → Lt (.Psi ζ π Vp) (.Psi s κ g) →
      Lt (.Psi s κ g) π → inC z g (.Psi s κ g) = true) :
    ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ζ π Vp) u → Le u z →
      Lt (.Psi ζ π Vp) (fund u .zero) := by
  intro u hu hup h1 h2
  have hπF := hP.psi.piF
  have hVF := hP.psi.aF
  have hu1 : u ≠ .one := fun e => by
    rw [e] at h1
    have := lt_oneY hP h1
    cases this
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hu hup hu1
  by_cases hmin : MinOver (.Psi ζ π Vp) u
  · exfalso
    have huπ : Lt u π := lt_of_le_of_ltY hu hzF hπF h2 hzπ
    -- 鎖の端の引数は `A` を越える
    have hcA : ∀ {ζ₀ c₀ τ : Tm}, MChainZ π Vp ζ (.Psi ζ π Vp) ζ₀ c₀ τ → Lt A c₀ := by
      intro ζ₀ c₀ τ hch
      obtain ⟨-, hk, -, hc, -⟩ := hch.top_info
      rcases hc with h | ⟨e, -⟩
      · exact lt_transY hAF hVF hk.psi.aF hAV h
      · rw [e]
        exact hAV
    have hpush : ∀ {ζ₀ c₀ τ : Tm}, MChainZ π Vp ζ (.Psi ζ π Vp) ζ₀ c₀ τ → WNF τ →
        Lt (.Psi ζ π Vp) τ → Lt τ π → Lt z τ := fun hch hτ hPτ hτπ =>
      chain_push_lt hP hAF hzF hzπ hz hch.toM hτ hPτ hτπ (hcA hch)
    rcases min_shape_gen hP hu hup h1 huπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl⟩
    · obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ _ (Nat.le_refl _) hu
        (Or.inr (Or.inl ⟨m, q, rfl⟩)) h1 huπ hmin
      cases hch
    · obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ _ (Nat.le_refl _) hu
        (Or.inr (Or.inr ⟨s, ρ, a, rfl, hs⟩)) h1 huπ hmin
      exact not_lt_of_leY hu hzF h2 (hpush hch hu h1 huπ)
    · by_cases hρ : ρ = π
      · rw [hρ] at hu h1 h2 hmin
        have hWF := hu.psi.aF
        have hfrW : ∀ f, f ∈ fr π a → Lt f (.Psi ζ π Vp) := fun f hf =>
          hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1)))
            (FWOrder.k2 hu f hf)
        have hVW : Lt Vp a := by
          rcases triY hWF hVF with h | h | h
          · exfalso
            have hne0 : Tm.Psi .zero π a ≠ .Psi ζ π Vp := fun e => by
              cases e
              exact Lt.irrefl _ h
            have haC : inC a Vp (.Psi ζ π Vp) = true :=
              inC_of_fr_lt hWF hπF hP hWF hVF hu.psi.Ca (Or.inr (lt_psi_targetY hP)) (Or.inr h) hfrW
            have hπCV : inC π Vp (.Psi ζ π Vp) = true := inC_tgt_of_k2t hP fun v hv => FWOrder.k2t hP v hv
            have huP : Lt (.Psi .zero π a) (.Psi ζ π Vp) := by
              rw [lt_psi_psiY rfl hne0]
              exact Or.inr ⟨lt_psi_targetY hP, lt_psi_targetY hu, Or.inl ⟨h, haC, inC_zero _ _, hπCV⟩⟩
            exact Lt.asymmY hP hu h1 huP
          · exfalso
            rw [h] at h1 hu
            by_cases hζ0 : ζ = .zero
            · rw [hζ0] at h1
              exact Lt.irrefl _ h1
            · exact Lt.asymmY hP hu h1 (psi0_lt_idx hu hP hζ0)
          · exact h
        have hAa : Lt A a := lt_transY hAF hVF hWF hAV hVW
        exact not_lt_of_leY hu hzF h2 (coll_psiY hu z hzF (hz _ _ _ hu hAa h1 (lt_psi_targetY hu)) hzπ)
      · obtain ⟨hPρ, hρπ', hminρ⟩ := min_tgt_gen hP hu hρ h1 huπ hmin
        obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hP hπ hc4 _ ρ (Nat.le_refl _) hu.psi.piF hu.psi.tgt hPρ hρπ'
          hminρ
        have hyρ := hpush hch hu.psi.piF hPρ hρπ'
        obtain ⟨hc0F, hc0a⟩ := chain_arg hch.toM _ _ hu
        have hAa : Lt A a := lt_transY hAF hc0F hu.psi.aF (hcA hch) hc0a
        exact not_lt_of_leY hu hzF h2 (coll_psiY hu _ hzF (hz _ _ _ hu hAa h1 huπ) hyρ)
  · obtain ⟨v, hv, hne, hlt, hPv⟩ : ∃ v, v ∈ subs u ∧ v ≠ u ∧ Lt v u ∧ ¬ Lt v (.Psi ζ π Vp) :=
      Classical.byContradiction fun hn => hmin fun v hv hne hlt =>
        Classical.byContradiction fun h' => hn ⟨v, hv, hne, hlt, h'⟩
    have hvF := hu.of_mem_subs hv
    exact lt_of_le_of_ltY hP hvF (fund_wnf hu WNF.zero) (le_of_not_ltY hvF hP hPv)
      (gap_first hu hup hd0 hd1 hv hne hlt)

/-- 直接型・種 `Ψ^σ_κ(b)`（`κ = Ξ_m(W)`）の厳密な戻り（添字の第 4 の場合の除外 `IdxC4` を仮定） -/
theorem floorB_sr0_psiXi {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {σ W b : Tm}
    (hsp : splitGtD (.Psi σ (.Xi m W) b) (info q).sums = some (pre, R, (info R).seq))
    (he : (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q (.Psi σ (.Xi m W) b))
    (hd : (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega) (hRd : dom R = .omega)
    (hpu : .Psi σ (.Xi m W) b ∈ fr (.K m) R) (hR0K : ¬ Lt (fund R .zero) (.K m))
    (hfp : Lt (s0X (.Xi m q) m q).first (.Psi σ (.Xi m W) b))
    (hfκ : Lt (s0X (.Xi m q) m q).first (.Xi m W))
    (hdir : FloorBDirect R (.Psi σ (.Xi m W) b)) (hRK : ¬ Lt R (.K m))
    (hpR0 : Lt (.Psi σ (.Xi m W) b) (fund R .zero))
    (hfrR : ∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f (.Psi σ (.Xi m W) b))
    (hc4 : IdxC4 (.Xi m W) σ (.Psi σ (.Xi m W) b)) :
    ∀ n, LBI (.Psi σ (.Xi m W) b) ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) := by
  obtain ⟨π, X, H, hR, hX, hseq, hpd⟩ := hdir
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF (.Psi σ (.Xi m W) b) := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt (.Psi σ (.Xi m W) b) (.K m) := (fr_spec hpu).2
  have hκF := hpF.psi.piF
  have hm := hκF.xi.1
  have hKF := WNF.K' hm
  have hWF := hκF.xi.2.1
  have hbF := hpF.psi.aF
  have hκK : Lt (.Xi m W) (.K m) := (lt_K_iffY hκF hm).mpr (Nat.le_refl _)
  have hpκ : Lt (.Psi σ (.Xi m W) b) (.Xi m W) := lt_psi_targetY hpF
  have hWb : Lt W b := by
    rcases inC_xi_iff.mp hpF.psi.Cpi with h | h
    · exact absurd h (Lt.irrefl _)
    · exact h.2
  have hWs : W ∈ subs (.Psi σ (.Xi m W) b) := subs_psi_p (subs_xi (self_mem_subs W))
  have hY := floorB_lt_U ht hsum hR hX hseq hpd hRd hpR0 hWF hWs
      (floorB_q0_lt_U ht hs hsum hR hX hseq hpd hRd hRK hpu hκF hWs hfκ
        fun w hw => FWOrder.k2t hpF w (fr_xi_self hκF hw))
  have hform := floorB_form ht hsum hsp he hRd hpu hR0K
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  obtain ⟨hfe, hsF1⟩ := s0_first_xi hρ hs
  have hfp' := hfp
  rw [hfe] at hfp'
  have hfrpre : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Lt f (.Psi σ (.Xi m W) b) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    have h1 := floor_pre_fr_lt ht hs hsum hs' hfs
    exact lt_transY (hpreF.of_mem_subs (fr_spec hf).1) hsF1 hpF h1 hfp'
  have hIR := seqI_dom_nat hRF hRd
  have htI := seqI_dom_nat ht hd
  have hfrp : fr (.K m) (.Psi σ (.Xi m W) b) = [.Psi σ (.Xi m W) b] := by simp [fr, hpK]
  intro n
  have hzF := (htI.1.good n).1
  have hzF' := hzF
  rw [hform n] at hzF'
  obtain ⟨hYF, hYW⟩ := hY n
  have hxF := (hIR.1.good n).1
  have hfrY : ∀ w, w ∈ fr (.K m) (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Psi σ (.Xi m W) b)) →
      Le w (.Psi σ (.Xi m W) b) := fun f hf => by
    rcases mem_fr_oadd (wnf_oadd hpreF hxF) hpF hf with h | h
    · rcases mem_fr_oadd hpreF hxF h with h' | h'
      · exact Or.inr (hfrpre f h')
      · exact Or.inr (hfrR n f h')
    · rw [hfrp] at h
      exact Or.inl (List.mem_singleton.mp h)
  have hne : oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Psi σ (.Xi m W) b) ≠ W := fun e => by
    rw [e] at hYW
    exact Lt.irrefl _ hYW
  have hzπ : Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) (.Xi m W) := by
    rw [hform n]
    exact (ff_xiY hzF' hκF hne).mpr (Or.inl ⟨hYW, fun w hw =>
      lt_of_le_of_ltY (hYF.of_mem_subs (fr_spec hw).1) hpF hκF (hfrY w hw) hpκ⟩)
  have hz : ∀ s κ g, WNF (.Psi s κ g) →
      Lt (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Psi σ (.Xi m W) b)) g →
      Lt (.Psi σ (.Xi m W) b) (.Psi s κ g) → Lt (.Psi s κ g) (.Xi m W) →
      inC ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) g (.Psi s κ g) = true := by
    intro s κ g hdF hAg hPd hdπ
    rw [hform n]
    refine inC_xi_iff.mpr (Or.inr ⟨?_, hAg⟩)
    exact inC_of_fr_lt hYF hKF hdF hYF hdF.psi.aF hzF'.xi.2.2.2.2
      (Or.inr (lt_transY hdF hκF hKF hdπ hκK)) (Or.inr hAg)
      fun w hw => lt_of_le_of_ltY (hYF.of_mem_subs (fr_spec hw).1) hpF hdF (hfrY w hw) hPd
  have hAV := lt_transY hYF hWF hbF hYW hWb
  exact lbi_of_min hpF rfl fun w hw hwp h1 h2 _ =>
    Or.inr (seed_return_genZ hpF hc4 (fun c e => by cases e) hYF hAV hzF hzπ hz w hw hwp h1 h2)

/-- 直接型の葉：目標が `Ξ` 型なら添字の条件 `IdxC4` だけ、それ以外は保護と戻り -/
def FloorBSeedD4 : Prop :=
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
      (∀ W, κ = .Xi m W → IdxC4 κ σ p) ∧
      ((∀ n a, κ ≠ .Xi n a) →
        (∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
          (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
        (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n)))

theorem floorBSeedD3_of (h : FloorBSeedD4) : FloorBSeedD3 := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    σ κ b hpe hl hκ hfκ hfrR hp0f
  obtain ⟨hC4, hO⟩ := h m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    σ κ b hpe hl hκ hfκ hfrR hp0f
  by_cases hκx : ∃ n a, κ = .Xi n a
  · obtain ⟨n, W, hκe⟩ := hκx
    subst hκe
    have hn : n = m := hl
    subst hn hpe
    refine ⟨fun hne => absurd rfl (hne n W), ?_⟩
    exact floorB_sr0_psiXi ht hs hsum hsp he hd hRd hpu hR0K hfp hfκ hdir hRK hpR0 hfrR (hC4 W rfl)
  · obtain ⟨h1, h2⟩ := hO fun n a e => hκx ⟨n, a, e⟩
    exact ⟨fun _ => h1, h2⟩

theorem ladderLB_of_leaves101 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBD : FloorBSeedD4) (hFBN : FloorBSeedN) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves100 hI hD hS hSA hSD hSI hFL (floorBSeedD3_of hFBD) hFBN hFM

end RTKA.Fund
