import Compact.FS.LadFloorRest18

/-! 場合 B の直接型：種 `Ψ^σ_κ(b)` の目標 `κ` を、目標の鎖の底の `Ξ_m(W)` で扱う（`κ` が Mahlo 型の場合も）。 -/

namespace RTKA.Fund

open Tm W

/-- 目標の鎖：`τ = Ψ^{ζ₁}_{Ψ^{ζ₂}_{⋯}(⋯)}(⋯)` で、底が `Ξ_m(W)` -/
inductive XiChain (m : Nat) (W : Tm) : Tm → Prop
  | base : XiChain m W (.Xi m W)
  | step {ζ τ c : Tm} : XiChain m W τ → XiChain m W (.Psi ζ τ c)

theorem XiChain.lev {m : Nat} {W τ : Tm} (h : XiChain m W τ) : lev τ = m := by
  induction h with
  | base => rfl
  | step _ ih => exact ih

theorem XiChain.subs {m : Nat} {W τ : Tm} (h : XiChain m W τ) : W ∈ subs τ := by
  induction h with
  | base => exact subs_xi (self_mem_subs W)
  | step _ ih => exact subs_psi_p ih

theorem XiChain.wnf {m : Nat} {W τ : Tm} (h : XiChain m W τ) : WNF τ → WNF (.Xi m W) := by
  induction h with
  | base => exact id
  | step _ ih => exact fun hτ => ih hτ.psi.piF

theorem XiChain.le {m : Nat} {W τ : Tm} (h : XiChain m W τ) : WNF τ → Le τ (.Xi m W) := by
  induction h with
  | base => exact fun _ => Or.inl rfl
  | @step ζ τ c h' ih =>
    intro hτ
    have hτ'F := hτ.psi.piF
    exact Or.inr (lt_of_lt_of_leY hτ hτ'F (h'.wnf hτ'F) (lt_psi_targetY hτ) (ih hτ'F))

/-- 鎖の目標が `C(b)` に入れば `W < b` -/
theorem XiChain.arg_lt {m : Nat} {W τ : Tm} (h : XiChain m W τ) {b d : Tm} :
    WNF τ → WNF d → inC τ b d = true → ¬ Lt τ d → Lt W b := by
  induction h with
  | base =>
    intro _ _ hC hn
    rcases inC_xi_iff.mp hC with h | h
    · exact absurd h hn
    · exact h.2
  | @step ζ τ c h' ih =>
    intro hτ hd hC hn
    rcases inC_psi_iff.mp hC with h | ⟨hC', -, -, -⟩
    · exact absurd h hn
    · exact ih hτ.psi.piF hd hC' fun hl => hn (lt_transY hτ hτ.psi.piF hd (lt_psi_targetY hτ) hl)

/-- `Ω` でない目標は、底が `Ξ` の鎖 -/
theorem xiChain_of_tgt : ∀ τ : Tm, WNF τ → IsTgt τ → (∀ c, τ ≠ .Om c) → ∃ W, XiChain (lev τ) W τ := by
  intro τ
  induction τ with
  | Xi n a => exact fun _ _ _ => ⟨a, .base⟩
  | Psi ζ κ b _ ihκ _ =>
    intro hτ ht _
    have hζ : ζ ≠ .zero := by
      rcases ht with ⟨c, e, -⟩ | ⟨n, p, e⟩ | ⟨ζ', κ', b', e, hne⟩
      · cases e
      · cases e
      · cases e
        exact hne
    have hκF := hτ.psi.piF
    have hκO : ∀ c, κ ≠ .Om c := by
      intro c e
      subst e
      have hm := hτ.psi.mlt
      exact hζ (lt_oneY hτ.psi.xiF hm)
    obtain ⟨W, hW⟩ := ihκ hκF hτ.psi.tgt hκO
    exact ⟨W, .step hW⟩
  | Om c _ => exact fun _ _ h => absurd rfl (h c)
  | _ =>
    intro _ ht _
    rcases ht with ⟨c, e, -⟩ | ⟨n, p, e⟩ | ⟨ζ', κ', b', e, -⟩ <;> cases e

/-- `x < W`、`x` の前線が `τ` 未満なら `Ξ_m(x) < τ` -/
theorem xi_lt_chain {m : Nat} {W x τ : Tm} (h : XiChain m W τ) : WNF τ → WNF (.Xi m x) → Lt x W →
    (∀ f, f ∈ fr (.K m) x → Lt f τ) → Lt (.Xi m x) τ := by
  induction h with
  | base =>
    intro hτ hx hxW hfr
    rcases le_xi_of_fr hx hτ (Or.inr hxW) hfr with e | h
    · exfalso
      have e2 := (Tm.Xi.inj e).2
      rw [e2] at hxW
      exact Lt.irrefl _ hxW
    · exact h
  | @step ζ τ c h' ih =>
    intro hτ hx hxW hfr
    have hτ'F := hτ.psi.piF
    have hxF := hx.xi.2.1
    have hm := hx.xi.1
    have hKF := WNF.K' hm
    have hl : lev τ = m := h'.lev
    have hτ'τ := lt_psi_targetY hτ
    have hIH := ih hτ'F hx hxW fun f hf =>
      lt_transY (hxF.of_mem_subs (fr_spec hf).1) hτ hτ'F (hfr f hf) hτ'τ
    have hτK : Lt (.Psi ζ τ c) (.K m) := (lt_K_iffY hτ hm).mpr (by show lev τ ≤ m; omega)
    refine (lt_xi_psiY hl).mpr fun hh => ?_
    rcases (lt_psi_xiY hl).mp hh with h1 | ⟨h2, h3⟩
    · exact not_lt_of_leY hτ'F hx (le_of_ne_gtY hτ'F hx h1) hIH
    · have hC : inC x c (.Psi ζ τ c) = true :=
        inC_of_fr_lt hxF hKF hτ hxF hτ.psi.aF hx.xi.2.2.2.2 (Or.inr hτK) (Or.inr h2) hfr
      rw [hC] at h3
      cases h3

/-- 種 `Ψ^σ_κ(b)`（`κ` は底が `Ξ_m(W)` の鎖）で `Y_k < W` なら保護の性質 -/
theorem floorB_prot_chain {m : Nat} {σ κ b W : Tm} (hP : WNF (.Psi σ κ b)) (hch : XiChain m W κ)
    {Y : Nat → Tm} (hY : ∀ k, WNF (Y k) ∧ Lt (Y k) W) :
    ∀ k x, WNF (.Xi m x) → Le x (Y k) → (∀ f, f ∈ fr (.K m) x → Lt f (.Psi σ κ b)) →
      Lt (.Xi m x) (.Psi σ κ b) := by
  intro k x hx hle hfr
  have hκF := hP.psi.piF
  have hXF := hch.wnf hκF
  have hm := hXF.xi.1
  have hKF := WNF.K' hm
  have hWF := hXF.xi.2.1
  have hbF := hP.psi.aF
  have hxF := hx.xi.2.1
  have hl := hch.lev
  have hpκ := lt_psi_targetY hP
  have hpK : Lt (.Psi σ κ b) (.K m) := (lt_K_iffY hP hm).mpr (by show lev κ ≤ m; omega)
  have hxW : Lt x W := lt_of_le_of_ltY hxF (hY k).1 hWF hle (hY k).2
  have hxκ := xi_lt_chain hch hκF hx hxW fun f hf =>
    lt_transY (hxF.of_mem_subs (fr_spec hf).1) hP hκF (hfr f hf) hpκ
  refine (lt_xi_psiY hl).mpr fun h => ?_
  rcases (lt_psi_xiY hl).mp h with h1 | ⟨h2, h3⟩
  · exact not_lt_of_leY hκF hx (le_of_ne_gtY hκF hx h1) hxκ
  · have hC : inC x b (.Psi σ κ b) = true :=
      inC_of_fr_lt hxF hKF hP hxF hbF hx.xi.2.2.2.2 (Or.inr hpK) (Or.inr h2) hfr
    rw [hC] at h3
    cases h3

/-- 直接型・種 `Ψ^σ_κ(b)`（`κ` は底が `Ξ_m(W)` の鎖）の厳密な戻り（`IdxC4` と `W` の前線が種未満を仮定） -/
theorem floorB_sr0_chain {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {σ κ W b : Tm} (hch : XiChain m W κ)
    (hsp : splitGtD (.Psi σ κ b) (info q).sums = some (pre, R, (info R).seq))
    (he : (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q (.Psi σ κ b))
    (hd : (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega) (hRd : dom R = .omega)
    (hpu : .Psi σ κ b ∈ fr (.K m) R) (hR0K : ¬ Lt (fund R .zero) (.K m))
    (hfp : Lt (s0X (.Xi m q) m q).first (.Psi σ κ b))
    (hfκ : Lt (s0X (.Xi m q) m q).first κ)
    (hwU : ∀ w, w ∈ fr (.K m) W → Lt w (.Psi σ κ b))
    (hdir : FloorBDirect R (.Psi σ κ b)) (hRK : ¬ Lt R (.K m))
    (hpR0 : Lt (.Psi σ κ b) (fund R .zero))
    (hfrR : ∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f (.Psi σ κ b))
    (hc4 : IdxC4 κ σ (.Psi σ κ b)) :
    ∀ n, LBI (.Psi σ κ b) ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) := by
  obtain ⟨π, X, H, hR, hX, hseq, hpd⟩ := hdir
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF (.Psi σ κ b) := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt (.Psi σ κ b) (.K m) := (fr_spec hpu).2
  have hκF := hpF.psi.piF
  have hXF := hch.wnf hκF
  have hm := hXF.xi.1
  have hKF := WNF.K' hm
  have hWF := hXF.xi.2.1
  have hbF := hpF.psi.aF
  have hl := hch.lev
  have hκK : Lt κ (.K m) := (lt_K_iffY hκF hm).mpr (by omega)
  have hpκ : Lt (.Psi σ κ b) κ := lt_psi_targetY hpF
  have hWb : Lt W b := hch.arg_lt hκF hκF hpF.psi.Cpi (Lt.irrefl _)
  have hWs : W ∈ subs (.Psi σ κ b) := subs_psi_p hch.subs
  obtain ⟨hfe0, hsF0⟩ := s0_first_xi hρ hs
  have hfF : WNF (s0X (.Xi m q) m q).first := by rw [hfe0]; exact hsF0
  have hfX : Lt (s0X (.Xi m q) m q).first (.Xi m W) := lt_of_lt_of_leY hfF hκF hXF hfκ (hch.le hκF)
  have hY := floorB_lt_U ht hsum hR hX hseq hpd hRd hpR0 hWF hWs
      (floorB_q0_lt_U ht hs hsum hR hX hseq hpd hRd hRK hpu hXF hWs hfX hwU)
  have hform := floorB_form ht hsum hsp he hRd hpu hR0K
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  obtain ⟨hfe, hsF1⟩ := s0_first_xi hρ hs
  have hfp' := hfp
  rw [hfe] at hfp'
  have hfrpre : ∀ f, f ∈ fr (.K m) (ofSummands pre) → Lt f (.Psi σ κ b) := fun f hf => by
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    have h1 := floor_pre_fr_lt ht hs hsum hs' hfs
    exact lt_transY (hpreF.of_mem_subs (fr_spec hf).1) hsF1 hpF h1 hfp'
  have hIR := seqI_dom_nat hRF hRd
  have htI := seqI_dom_nat ht hd
  have hfrp : fr (.K m) (.Psi σ κ b) = [.Psi σ κ b] := by simp [fr, hpK]
  intro n
  have hzF := (htI.1.good n).1
  have hzF' := hzF
  rw [hform n] at hzF'
  obtain ⟨hYF, hYW⟩ := hY n
  have hxF := (hIR.1.good n).1
  have hfrY : ∀ w, w ∈ fr (.K m) (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Psi σ κ b)) →
      Le w (.Psi σ κ b) := fun f hf => by
    rcases mem_fr_oadd (wnf_oadd hpreF hxF) hpF hf with h | h
    · rcases mem_fr_oadd hpreF hxF h with h' | h'
      · exact Or.inr (hfrpre f h')
      · exact Or.inr (hfrR n f h')
    · rw [hfrp] at h
      exact Or.inl (List.mem_singleton.mp h)
  have hne : oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Psi σ κ b) ≠ W := fun e => by
    rw [e] at hYW
    exact Lt.irrefl _ hYW
  have hzπ : Lt ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) κ := by
    rw [hform n]
    exact xi_lt_chain hch hκF hzF' hYW fun w hw =>
      lt_of_le_of_ltY (hYF.of_mem_subs (fr_spec hw).1) hpF hκF (hfrY w hw) hpκ
  have hz : ∀ s κ' g, WNF (.Psi s κ' g) →
      Lt (oadd (oadd (ofSummands pre) ((info R).seq.nat n)) (.Psi σ κ b)) g →
      Lt (.Psi σ κ b) (.Psi s κ' g) → Lt (.Psi s κ' g) κ →
      inC ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n) g (.Psi s κ' g) = true := by
    intro s κ' g hdF hAg hPd hdπ
    rw [hform n]
    refine inC_xi_iff.mpr (Or.inr ⟨?_, hAg⟩)
    exact inC_of_fr_lt hYF hKF hdF hYF hdF.psi.aF hzF'.xi.2.2.2.2
      (Or.inr (lt_transY hdF hκF hKF hdπ hκK)) (Or.inr hAg)
      fun w hw => lt_of_le_of_ltY (hYF.of_mem_subs (fr_spec hw).1) hpF hdF (hfrY w hw) hPd
  have hκO : ∀ c, κ ≠ .Om c := fun c e => by
    rw [e] at hch
    cases hch
  have hAV := lt_transY hYF hWF hbF hYW hWb
  exact lbi_of_min hpF rfl fun w hw hwp h1 h2 _ =>
    Or.inr (seed_return_genZ hpF hc4 hκO hYF hAV hzF hzπ hz w hw hwp h1 h2)

/-- 直接型の葉：目標の鎖の底 `Ξ_m(W)` について、添字の条件 `IdxC4` と（`κ` が Mahlo 型なら）`W` の前線が種未満 -/
def FloorBSeedD5 : Prop :=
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
      ∀ W, XiChain m W κ → IdxC4 κ σ p ∧ ((∀ a, κ ≠ .Xi m a) → ∀ w, w ∈ fr (.K m) W → Lt w p)

theorem floorBSeedD4_of (h : FloorBSeedD5) : FloorBSeedD4 := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    σ κ b hpe hl hκ hfκ hfrR hp0f
  have hL := h m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    σ κ b hpe hl hκ hfκ hfrR hp0f
  subst hpe
  have hρ := ht.psi.piF
  have hqF := hρ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF (.Psi σ κ b) := hRF.of_mem_subs (fr_spec hpu).1
  have hκF := hpF.psi.piF
  have hκO : ∀ c, κ ≠ .Om c := by
    intro c e'
    rcases hκ with ⟨n, a, e⟩ | ⟨ξ, π, a, e, -, -⟩ <;> rw [e] at e' <;> cases e'
  obtain ⟨W, hch⟩ := xiChain_of_tgt κ hκF hpF.psi.tgt hκO
  rw [hl] at hch
  refine ⟨fun W' hW' => ?_, fun hκx => ?_⟩
  · subst hW'
    exact (hL W' .base).1
  · obtain ⟨hc4, hfr⟩ := hL W hch
    have hwU := hfr fun a e => hκx m a e
    obtain ⟨π, X, H, hR, hX, hseq, hpd⟩ := hdir
    have hXF := hch.wnf hκF
    have hWF := hXF.xi.2.1
    have hWs : W ∈ subs (.Psi σ κ b) := subs_psi_p hch.subs
    obtain ⟨hfe0, hsF0⟩ := s0_first_xi hρ hs
    have hfF : WNF (s0X (.Xi m q) m q).first := by rw [hfe0]; exact hsF0
    have hfX : Lt (s0X (.Xi m q) m q).first (.Xi m W) := lt_of_lt_of_leY hfF hκF hXF hfκ (hch.le hκF)
    have hY := floorB_lt_U ht hsum hR hX hseq hpd hRd hpR0 hWF hWs
      (floorB_q0_lt_U ht hs hsum hR hX hseq hpd hRd hRK hpu hXF hWs hfX hwU)
    exact ⟨floorB_prot_chain hpF hch hY,
      floorB_sr0_chain ht hs hsum hch hsp he hd hRd hpu hR0K hfp hfκ hwU ⟨π, X, H, hR, hX, hseq, hpd⟩
        hRK hpR0 hfrR hc4⟩

theorem ladderLB_of_leaves102 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBD : FloorBSeedD5) (hFBN : FloorBSeedN) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves101 hI hD hS hSA hSD hSI hFL (floorBSeedD4_of hFBD) hFBN hFM

/-- 底の `W` の前線は鎖の目標 `τ` の自分自身についての前線 -/
theorem XiChain.fr_mem {m : Nat} {W τ : Tm} (h : XiChain m W τ) :
    WNF τ → ∀ w, w ∈ fr (.K m) W → w ∈ fr τ τ := by
  induction h with
  | base => exact fun hτ w hw => fr_xi_self hτ hw
  | step _ ih => exact fun hτ w hw => fr_comp_mem hτ (Or.inr (Or.inl (ih hτ.psi.piF w hw)))

/-- 直接型の葉：添字の条件 `IdxC4` だけ -/
def FloorBSeedD6 : Prop :=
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
      IdxC4 κ σ p

theorem floorBSeedD5_of (h : FloorBSeedD6) : FloorBSeedD5 := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    σ κ b hpe hl hκ hfκ hfrR hp0f W hch
  have hc4 := h m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    σ κ b hpe hl hκ hfκ hfrR hp0f
  refine ⟨hc4, fun _ w hw => ?_⟩
  subst hpe
  have hqF := ht.psi.piF.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF (.Psi σ κ b) := hRF.of_mem_subs (fr_spec hpu).1
  exact FWOrder.k2t hpF w (hch.fr_mem hpF.psi.piF w hw)

theorem ladderLB_of_leaves103 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBD : FloorBSeedD6) (hFBN : FloorBSeedN) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves102 hI hD hS hSA hSD hSI hFL (floorBSeedD5_of hFBD) hFBN hFM

end RTKA.Fund
