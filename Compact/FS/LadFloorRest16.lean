import Compact.FS.LadFloorRest15

/-! `FloorBSeedD`（直接型）の保護の性質：種の中の `Ξ_m(U)`（種そのもの、または種の目標）について、
`pre ⊕ R[k] ⊕ p < U` がすべての `k` で成り立つ。 -/

namespace RTKA.Fund

open Tm W

/-- 共通の接頭辞をもつ加数の列の間に挟まれた列は、挟む位置の加数を持つ -/
theorem lexi_mid : ∀ (pre Lu : List Tm) {A B C : Tm},
    (∀ x, x ∈ pre → WNF x ∧ isPrincipal x = true) → (∀ x, x ∈ Lu → WNF x ∧ isPrincipal x = true) →
    cmpList (pre ++ [A]) Lu = .lt → cmpList Lu (pre ++ [B, C]) ≠ .gt →
    ∃ u, u ∈ Lu ∧ cmpP A u ≠ .gt ∧ cmpP u B ≠ .gt
  | [], [], _, _, _, _, _, h1, _ => by rw [List.nil_append, cmpList_cons_nil] at h1; cases h1
  | [], u :: Lu', A, B, C, _, _, h1, h2 => by
    refine ⟨u, List.mem_cons_self, fun e => ?_, fun e => ?_⟩
    · rw [List.nil_append, cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at h1; cases h1
    · apply h2; rw [List.nil_append, cmpList_cons_cons_ne _ _ (by rw [e]; decide), e]
  | s :: pre', [], _, _, _, _, _, h1, _ => by rw [List.cons_append, cmpList_cons_nil] at h1; cases h1
  | s :: pre', u :: Lu', A, B, C, hp, hu, h1, h2 => by
    have hs := hp s List.mem_cons_self
    have hu0 := hu u List.mem_cons_self
    have hsw := cmpP_swapP hs hu0
    cases e : cmpP s u with
    | lt =>
      exfalso; apply h2
      rw [List.cons_append, cmpList_cons_cons_ne _ _ (by rw [hsw, e]; decide), hsw, e]; rfl
    | gt =>
      rw [List.cons_append, cmpList_cons_cons_ne _ _ (by rw [e]; decide), e] at h1; cases h1
    | eq =>
      rw [List.cons_append, cmpList_cons_cons_eq _ _ e] at h1
      rw [List.cons_append, cmpList_cons_cons_eq _ _ (by rw [hsw, e]; rfl)] at h2
      obtain ⟨v, hv, h3, h4⟩ := lexi_mid pre' Lu' (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hu x (List.mem_cons_of_mem _ hx)) h1 h2
      exact ⟨v, List.mem_cons_of_mem _ hv, h3, h4⟩

/-- 良い列は 0 番目から単調 -/
theorem natGood_le0 {t : Tm} {s : SeqD} (h : NatGood t s) : ∀ k, Le (s.nat 0) (s.nat k)
  | 0 => Or.inl rfl
  | k + 1 => Or.inr (lt_of_le_of_ltY (h 0).1 (h k).1 (h (k + 1)).1 (natGood_le0 h k) (h k).2.2)

/-- 直接型：種の部分項 `U` が `q[0]` より大きければ、すべての `k` で `pre ⊕ R[k] ⊕ p < U` -/
theorem floorB_lt_U {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q)))
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {p : Tm}
    {π X : Tm} {H : List Tm} (hR : R = .Psi .zero π X) (hX : summands X = H ++ [p])
    (hseq : (info R).seq = .app π (.psi0 π) H p (info p).seq .zero .zero)
    (hpd : dom p = .omega) (hRd : dom R = .omega) (hpR0 : Lt p (fund R .zero))
    {U : Tm} (hUF : WNF U) (hUs : U ∈ subs p) (hq0U : Lt (fund q .zero) U) :
    ∀ k, WNF (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) ∧
      Lt (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) U := by
  have hξ := ht.psi.piF
  have hqF := hξ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hqN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hpreN : NFL pre := nfl_append_left hqN
  have hpreW : ∀ x, x ∈ pre → WNF x ∧ isPrincipal x = true := fun x hx =>
    summands_WNF _ hqF x (by rw [hsum]; simp [hx])
  have hpreR : ∀ s, s ∈ pre → Le R s := fun s hs =>
    le_of_ne_gtY hRF (hpreW s hs).1 (le_of_nfl_append (rest := []) hqN s hs)
  subst hR
  have hXF := hRF.psi.aF
  have hpm : p ∈ summands X := by rw [hX]; simp
  have hpW := summands_WNF _ hXF p hpm
  have hpF := hpW.1
  have hpsR : p ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hpm)
  have hRI := seqI_dom_nat hRF hRd
  have hgood := hRI.1.good
  have hnb : ∀ σ, (info p).seq.dom ≠ .big σ := fun σ e => by
    have : dom p = .big σ := e
    rw [hpd] at this; cases this
  have hkP : ∀ k, isPrincipal ((info (.Psi .zero π X)).seq.nat k) = true := fun k => by
    rw [hseq, app_nat_of_not_big hnb]; rfl
  have hR0e : fund (.Psi .zero π X) .zero = (info (.Psi .zero π X)).seq.nat 0 := fund_omega hRd 0
  rw [hR0e] at hpR0
  have hfq : fund q .zero = oadd (ofSummands pre) ((info (.Psi .zero π X)).seq.nat 0) := by
    rw [fund_of_summands_last pre hqF hsum, hR0e]
  intro k
  have h0k := natGood_le0 hgood k
  have hP0 := hkP 0
  have hPk := hkP k
  have hR0F := (hgood 0).1
  have hRkF := (hgood k).1
  have hR0R := (hgood 0).2.1
  have hRkR := (hgood k).2.1
  generalize hR0d : (info (.Psi .zero π X)).seq.nat 0 = R0 at hpR0 hfq h0k hP0 hR0F hR0R
  generalize (info (.Psi .zero π X)).seq.nat k = Rk at h0k hPk hRkF hRkR ⊢
  have hpRk : Lt p Rk := lt_of_lt_of_leY hpF hR0F hRkF hpR0 h0k
  have hsR0 : ∀ s, s ∈ pre → Le R0 s := fun s hs =>
    Or.inr (lt_of_lt_of_leY hR0F hRF (hpreW s hs).1 hR0R (hpreR s hs))
  have hsRk : ∀ s, s ∈ pre → Le Rk s := fun s hs =>
    Or.inr (lt_of_lt_of_leY hRkF hRF (hpreW s hs).1 hRkR (hpreR s hs))
  have hS0 : summands (fund q .zero) = pre ++ [R0] := by
    rw [hfq, summands_oadd_le hpreN hR0F (fun s hs u hu => by
      rw [summands_principal hP0] at hu; rw [List.mem_singleton.mp hu]; exact hsR0 s hs),
      summands_principal hP0]
  have hSk1 : summands (oadd (ofSummands pre) Rk) = pre ++ [Rk] := by
    rw [summands_oadd_le hpreN hRkF (fun s hs u hu => by
      rw [summands_principal hPk] at hu; rw [List.mem_singleton.mp hu]; exact hsRk s hs),
      summands_principal hPk]
  have hY1F : WNF (oadd (ofSummands pre) Rk) := wnf_oadd (wnf_ofSummands hpreN) hRkF
  have hN1 : NFL (pre ++ [Rk]) := hSk1 ▸ nfl_summands hY1F
  have hSk : summands (oadd (oadd (ofSummands pre) Rk) p) = pre ++ [Rk, p] := by
    have e1 : oadd (ofSummands pre) Rk = ofSummands (pre ++ [Rk]) := by
      rw [← hSk1, ofSummands_summands _ hY1F]
    rw [e1, summands_oadd_le hN1 hpF (fun s hs u hu => by
      rw [summands_principal hpW.2] at hu; rw [List.mem_singleton.mp hu]
      rcases List.mem_append.mp hs with hs | hs
      · exact Or.inr (lt_of_lt_of_leY hpF hRkF (hpreW s hs).1 hpRk (hsRk s hs))
      · rw [List.mem_singleton.mp hs]; exact Or.inr hpRk),
      summands_principal hpW.2]
    simp
  have hYF : WNF (oadd (oadd (ofSummands pre) Rk) p) := wnf_oadd hY1F hpF
  refine ⟨hYF, Classical.byContradiction fun hn => ?_⟩
  have hle := le_of_not_ltY hYF hUF hn
  have h2 : cmpList (summands U) (pre ++ [Rk, p]) ≠ .gt := by
    rw [← hSk, ← cmp_eq]; exact cmp_ne_gt_of_le hle
  have h1 : cmpList (pre ++ [R0]) (summands U) = .lt := by
    rw [← hS0, ← cmp_eq]; exact hq0U
  obtain ⟨u, hu, hu1, hu2⟩ := lexi_mid pre (summands U) hpreW (fun x hx => summands_WNF _ hUF x hx) h1 h2
  have huW := summands_WNF _ hUF u hu
  have hR0u : Le R0 u := le_of_ne_gtY hR0F huW.1 (by rw [cmp_principal hP0 huW.2]; exact hu1)
  have huRk : Le u Rk := le_of_ne_gtY huW.1 hRkF (by rw [cmp_principal huW.2 hPk]; exact hu2)
  have huR : Lt u (.Psi .zero π X) := lt_of_le_of_ltY huW.1 hRkF hRF huRk hRkR
  have hus : u ∈ subs (.Psi .zero π X) := subs_trans hpsR (subs_trans hUs (mem_subs_of_mem_summands hu))
  have hne : u ≠ .Psi .zero π X := fun e => by rw [e] at huR; exact not_lt_of_leY hRF hRF (Or.inl rfl) huR
  have hlt := hRI.2 0 u hus hne huR
  rw [hR0d] at hlt
  exact not_lt_of_leY hR0F huW.1 hR0u hlt

/-- 直接型：種の中の `Ξ_m(U)` が `first` より大きく、`U` の前線が種未満なら `q[0] < U` -/
theorem floorB_q0_lt_U {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {p : Tm}
    {π X : Tm} {H : List Tm} (hR : R = .Psi .zero π X) (hX : summands X = H ++ [p])
    (hseq : (info R).seq = .app π (.psi0 π) H p (info p).seq .zero .zero)
    (hpd : dom p = .omega) (hRd : dom R = .omega) (hRK : ¬ Lt R (.K m)) (hpu : p ∈ fr (.K m) R)
    {U : Tm} (hXU : WNF (.Xi m U)) (hUs : U ∈ subs p) (hfirst : Lt (s0X (.Xi m q) m q).first (.Xi m U))
    (hwU : ∀ w, w ∈ fr (.K m) U → Lt w p) : Lt (fund q .zero) U := by
  have hξ := ht.psi.piF
  have hqF := hξ.xi.2.1
  obtain ⟨hfe, hfF1⟩ := s0_first_xi hξ hs
  rw [hfe] at hfirst
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have h0 := floorB_p0_lt_first ht hs hsum hR hX hseq hpd hRd hRK hpu
  have hαF := hfF1.xi.2.1
  have hUF := hXU.xi.2.1
  have hq0F : WNF (fund q .zero) := fund_wnf hqF WNF.zero
  have hp0F := ((seqI_dom_nat hpF hpd).1.good 0).1
  by_cases hα : succT (fund q .zero) = U
  · rw [hα] at hfirst; exact absurd hfirst (not_lt_of_leY hXU hXU (Or.inl rfl))
  rcases (ff_xiY hfF1 hXU hα).mp hfirst with ⟨h1, -⟩ | ⟨-, w, hw, hnw⟩
  · exact lt_transY hq0F hαF hUF (lt_succT _) h1
  · have hwp := hwU w hw
    have hwF : WNF w := hUF.of_mem_subs (fr_spec hw).1
    have hws : w ∈ subs p := subs_trans hUs (fr_spec hw).1
    have hne : w ≠ p := fun e => by rw [e] at hwp; exact not_lt_of_leY hpF hpF (Or.inl rfl) hwp
    have hw0 := (seqI_dom_nat hpF hpd).2 0 w hws hne hwp
    exact absurd (lt_transY hwF hp0F hfF1 hw0 h0) hnw

/-- 種が `Ξ_m(V)` で `pre ⊕ R[k] ⊕ p < V` なら保護の性質 -/
theorem floorB_prot_xi {m : Nat} {V : Tm} (hP : WNF (.Xi m V)) {Y : Nat → Tm}
    (hY : ∀ k, WNF (Y k) ∧ Lt (Y k) V) :
    ∀ k x, WNF (.Xi m x) → Le x (Y k) → (∀ f, f ∈ fr (.K m) x → Lt f (.Xi m V)) → Lt (.Xi m x) (.Xi m V) := by
  intro k x hx hle hfr
  have hVF := hP.xi.2.1
  have hxV : Lt x V := lt_of_le_of_ltY hx.xi.2.1 (hY k).1 hVF hle (hY k).2
  rcases le_xi_of_fr hx hP (Or.inr hxV) hfr with e | h
  · exfalso
    have e2 := (Tm.Xi.inj e).2
    rw [e2] at hxV; exact not_lt_of_leY hVF hVF (Or.inl rfl) hxV
  · exact h

/-- 種が `Ψ^σ_{Ξ_m(W)}(b)` で `pre ⊕ R[k] ⊕ p < W` なら保護の性質 -/
theorem floorB_prot_psi {m : Nat} {σ W b : Tm} (hP : WNF (.Psi σ (.Xi m W) b)) {Y : Nat → Tm}
    (hY : ∀ k, WNF (Y k) ∧ Lt (Y k) W) :
    ∀ k x, WNF (.Xi m x) → Le x (Y k) → (∀ f, f ∈ fr (.K m) x → Lt f (.Psi σ (.Xi m W) b)) →
      Lt (.Xi m x) (.Psi σ (.Xi m W) b) := by
  intro k x hx hle hfr
  have hκF := hP.psi.piF
  have hm := hκF.xi.1
  have hKF := WNF.K' hm
  have hWF := hκF.xi.2.1
  have hbF := hP.psi.aF
  have hxF := hx.xi.2.1
  have hpκ := lt_psi_targetY hP
  have hpK : Lt (.Psi σ (.Xi m W) b) (.K m) := (lt_K_iffY hP hm).mpr (by simp only [lev]; omega)
  have hxW : Lt x W := lt_of_le_of_ltY hxF (hY k).1 hWF hle (hY k).2
  have hfrκ : ∀ f, f ∈ fr (.K m) x → Lt f (.Xi m W) := fun f hf =>
    lt_transY (hxF.of_mem_subs (fr_spec hf).1) hP hκF (hfr f hf) hpκ
  have hxκ : Lt (.Xi m x) (.Xi m W) := by
    rcases le_xi_of_fr hx hκF (Or.inr hxW) hfrκ with e | h
    · exfalso
      have e2 := (Tm.Xi.inj e).2
      rw [e2] at hxW; exact not_lt_of_leY hWF hWF (Or.inl rfl) hxW
    · exact h
  refine (lt_xi_psiY (show lev (Tm.Xi m W) = m from rfl)).mpr fun h => ?_
  rcases (lt_psi_xiY (show lev (Tm.Xi m W) = m from rfl)).mp h with h1 | ⟨h2, h3⟩
  · exact not_lt_of_leY hκF hx (le_of_ne_gtY hκF hx h1) hxκ
  · have hC : inC x b (.Psi σ (.Xi m W) b) = true :=
      inC_of_fr_lt hxF hKF hP hxF hbF hx.xi.2.2.2.2 (Or.inr hpK) (Or.inr h2) hfr
    rw [hC] at h3; cases h3

/-- 直接型の残りの葉：種への戻りと、目標が Mahlo 型の `Ψ` の場合の保護の性質 -/
def FloorBSeedD2 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre, R, (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p ≠ R → dom R = .omega → p ∈ fr (.K m) R → Lt p (fund R .zero) → ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) →
      p ∉ fr (.K m) (fund R .zero) → ¬ Lt (fund R .zero) (.K m) →
      FloorBDirect R p → ¬ Lt R (.K m) →
      ((∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ IsOF κ ∧ Lt (s0X (.Xi m q) m q).first κ) ∨ ∃ V, p = .Xi m V) →
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) →
      Lt ((info p).seq.nat 0) (s0X (.Xi m q) m q).first →
      ((∃ σ κ b, p = .Psi σ κ b ∧ ∀ n a, κ ≠ .Xi n a) →
        ∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
          (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
      (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n))

theorem floorBSeedD_of (h : FloorBSeedD2) : FloorBSeedD := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK hshape hfrR hp0f
  obtain ⟨hM, hSR0⟩ := h m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hRK
    hshape hfrR hp0f
  refine ⟨?_, hSR0⟩
  obtain ⟨π, X, H, hR, hX, hseq, hpd⟩ := hdir
  have hqF := ht.psi.piF.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  rcases hshape with ⟨σ, κ, b, hpe, hl, hκ, hfκ⟩ | ⟨V, hpe⟩
  · by_cases hκx : ∃ n a, κ = .Xi n a
    · obtain ⟨n, W, hκe⟩ := hκx
      subst hκe
      have hn : n = m := hl
      subst hn hpe
      have hκF := hpF.psi.piF
      have hY := floorB_lt_U ht hsum hR hX hseq hpd hRd hpR0 hκF.xi.2.1
        (subs_psi_p (subs_xi (self_mem_subs W)))
        (floorB_q0_lt_U ht hs hsum hR hX hseq hpd hRd hRK hpu hκF (subs_psi_p (subs_xi (self_mem_subs W))) hfκ
          fun w hw => FWOrder.k2t hpF w (fr_xi_self hκF hw))
      exact floorB_prot_psi hpF hY
    · exact hM ⟨σ, κ, b, hpe, fun n a e => hκx ⟨n, a, e⟩⟩
  · subst hpe
    have hY := floorB_lt_U ht hsum hR hX hseq hpd hRd hpR0 hpF.xi.2.1 (subs_xi (self_mem_subs V))
      (floorB_q0_lt_U ht hs hsum hR hX hseq hpd hRd hRK hpu hpF (subs_xi (self_mem_subs V)) hfp
        fun w hw => FWOrder.k2x hpF w hw)
    exact floorB_prot_xi hpF hY

theorem ladderLB_of_leaves99 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBD : FloorBSeedD2) (hFBN : FloorBSeedN) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves98 hI hD hS hSA hSD hSI hFL (floorBSeedD_of hFBD) hFBN hFM

end RTKA.Fund
