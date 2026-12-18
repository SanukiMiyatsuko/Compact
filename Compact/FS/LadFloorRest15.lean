import Compact.FS.LadFloorRest14

/-! `FloorBSeed` の直接型：最後の加数が `R = Ψ_0(π, H ⊕ p)` で、`R` の列が種 `p` の列をそのまま差し込む場合。
このとき `R[k] = Ψ_0(π, H ⊕ p[k])` で、`R[k]` の前線はすべて `p` 未満。 -/

namespace RTKA.Fund

open Tm W

/-- `Ψ_0(π, Y)` が `K_m` 以上なら、`K_m` についての前線は `π` と `Y` の前線 -/
theorem mem_fr_psi0_K {m : Nat} {π Y f : Tm} (h : ¬ Lt (.Psi .zero π Y) (.K m)) :
    f ∈ fr (.K m) (.Psi .zero π Y) ↔ f ∈ fr (.K m) π ∨ f ∈ fr (.K m) Y := by
  rw [fr, if_neg h]
  simp [fr]

/-- 直接型では `R[k]` の前線は種 `p` 未満 -/
theorem floorB_frR_direct {m : Nat} {q : Tm} (hξ : WNF (.Xi m q)) {pre : List Tm} {R : Tm}
    (hsum : summands q = pre ++ [R]) {p : Tm} (hp : maxL (frB (.Xi m q) (.Xi m q)) = some p)
    {π X : Tm} {H : List Tm} (hR : R = .Psi .zero π X) (hX : summands X = H ++ [p])
    (hseq : (info R).seq = .app π (.psi0 π) H p (info p).seq .zero .zero)
    (hpd : dom p = .omega) (hRd : dom R = .omega) (hRK : ¬ Lt R (.K m))
    (hp0 : p ∉ fr (.K m) (fund R .zero)) :
    ∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p := by
  have hm := hξ.xi.1
  have hqF := hξ.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  subst hR
  have hXF := hRF.psi.aF
  have hXN : NFL (H ++ [p]) := by rw [← hX]; exact nfl_summands hXF
  have hpm : p ∈ summands X := by rw [hX]; simp
  have hpF := (summands_WNF _ hXF p hpm).1
  have hHN : NFL H := nfl_append_left hXN
  have hHF : WNF (ofSummands H) := wnf_ofSummands hHN
  have hpI := (seqI_dom_nat hpF hpd).1.good
  have hRI := (seqI_dom_nat hRF hRd).1.good
  have hnb : ∀ σ, (info p).seq.dom ≠ .big σ := fun σ e => by
    have : dom p = .big σ := e
    rw [hpd] at this; cases this
  have hk : ∀ k, (info (.Psi .zero π X)).seq.nat k =
      .Psi .zero π (combine (.psi0 π) H .zero .zero ((info p).seq.nat k)) := fun k => by
    rw [hseq, app_nat_of_not_big hnb]; rfl
  have hfrWNF : ∀ x, x ∈ frB (.Xi m q) (.Xi m q) → WNF x := fun x hx => by
    rw [frB_eq_fr] at hx
    exact hξ.of_mem_subs (fr_spec hx).1
  have hleP : ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → Le f p := fun f hf => by
    have hfq : f ∈ fr (.K m) q := (mem_fr_iff hqF).mpr ⟨_, hRm, hf⟩
    exact le_maxL hfrWNF hp (by rw [frB_eq_fr]; exact fr_xi_self hξ hfq)
  have hnot : ∀ k, ¬ Lt (.Psi .zero π (combine (.psi0 π) H .zero .zero ((info p).seq.nat k))) (.K m) := by
    intro k hlt
    have hW := hk k ▸ (hRI k).1
    exact hRK ((lt_K_iffY hRF hm).mpr ((lt_K_iffY hW hm).mp hlt))
  have hR0 : fund (.Psi .zero π X) .zero =
      .Psi .zero π (combine (.psi0 π) H .zero .zero ((info p).seq.nat 0)) := by
    rw [← hk 0]; exact fund_omega hRd 0
  have hfin : ∀ f, f ∈ fr (.K m) (.Psi .zero π X) →
      f ∈ fr (.K m) (fund (.Psi .zero π X) .zero) → Lt f p := fun f h1 h2 => by
    rcases hleP f h1 with e | h
    · subst e; exact absurd h2 hp0
    · exact h
  intro k f hf
  rw [hk k, mem_fr_psi0_K (hnot k)] at hf
  rcases hf with hf | hf
  · exact hfin f ((mem_fr_psi0_K hRK).mpr (Or.inl hf))
      (by rw [hR0, mem_fr_psi0_K (hnot 0)]; exact Or.inl hf)
  · have hpkF := (hpI k).1
    rcases mem_fr_combine_psi0 hHF WNF.zero WNF.zero hpkF hf with h | h | h | h
    · -- `H` の前線
      have hX1 : f ∈ fr (.K m) X := by
        rw [fr_ofSummands, List.mem_flatMap] at h
        obtain ⟨s, hs, hfs⟩ := h
        exact (mem_fr_iff hXF).mpr ⟨s, by rw [hX]; simp [hs], hfs⟩
      have hp0F := (hpI 0).1
      have hHs : summands (ofSummands H) = H :=
        summands_ofSummands H fun s hs => (summands_WNF _ hXF s (by rw [hX]; simp [hs])).2
      have hkeep : ∀ s hd r, s ∈ summands (ofSummands H) →
          summands (nsum (oadd .zero ((info p).seq.nat 0)) .zero) = hd :: r → leB hd s = true := by
        intro s hd r hs hsr
        rw [hHs] at hs
        rw [zero_oadd hp0F, nsum_zero _ hp0F] at hsr
        have hsX : s ∈ summands X := by rw [hX]; simp [hs]
        have hsF := (summands_WNF _ hXF s hsX).1
        have hdm : hd ∈ summands ((info p).seq.nat 0) := by rw [hsr]; simp
        have hdF := (summands_WNF _ hp0F hd hdm).1
        have hps : Le p s := le_of_ne_gtY hpF hsF (le_of_nfl_append (rest := []) hXN s hs)
        have hdp : Lt hd p := lt_of_le_of_ltY hdF hp0F hpF (summand_le hp0F hdm) (hpI 0).2.1
        exact le_leB (Or.inr (lt_of_lt_of_leY hdF hpF hsF hdp hps))
      have h0 : f ∈ fr (.K m) (combine (.psi0 π) H .zero .zero ((info p).seq.nat 0)) :=
        fr_oadd_of_left hHF (wnf_nsum (wnf_oadd WNF.zero hp0F) WNF.zero) hkeep h
      exact hfin f ((mem_fr_psi0_K hRK).mpr (Or.inr hX1))
        (by rw [hR0, mem_fr_psi0_K (hnot 0)]; exact Or.inr h0)
    · simp [fr] at h
    · have hfF := hpkF.of_mem_subs (fr_spec h).1
      exact lt_of_le_of_ltY hfF hpkF hpF (fr_K_le hm _ hpkF f h) (hpI k).2.1
    · simp [fr] at h

/-- 種 `Ψ^σ_κ(b)`（`κ` は `Ω` の不動点で水準 `m`）以上で `K_m` 未満の項は、種以上の前線の元を持つ -/
theorem front_ge_psi {m : Nat} {σ κ b x : Tm} (hP : WNF (.Psi σ κ b)) (hκ : IsOF κ) (hl : lev κ = m)
    (hx : WNF x) (h1 : Le (.Psi σ κ b) x) (h2 : Lt x (.K m)) :
    ∃ f, f ∈ fr (.K m) x ∧ Le (.Psi σ κ b) f := by
  have hκF := hP.psi.piF
  have hm : 1 ≤ m := by
    rw [← hl]; exact lev_posY hκF (by rcases hκ with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> intro e <;> cases e)
  have hKF := WNF.K' hm
  have hPK : Lt (.Psi σ κ b) (.K m) := (lt_K_iffY hP hm).mpr (by simp only [lev]; omega)
  have hPn : (∃ m' a, Tm.Psi σ κ b = .Xi m' a) ∨ ∃ s q a, Tm.Psi σ κ b = .Psi s q a := Or.inr ⟨σ, κ, b, rfl⟩
  have hΩ : ∀ e, WNF (.Om e) → Lt (.Psi σ κ b) (.Om e) → Lt (.Om e) (.K m) → Le (.Psi σ κ b) e := by
    intro e hO h1 h2
    rcases triY hO hκF with h | h | h
    · exact seed_hΩ hP e hO h1 h
    · exfalso; rcases hκ with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> cases h
    · have hκe := (lt_OF_omG hκ hκF hO.om.1).mp h
      exact Or.inr (lt_transY hP hκF hO.om.1 (lt_psi_targetY hP) hκe)
  have hK : ∀ n, WNF (.K n) → Lt (.K n) (.K m) → Le (.K n) (.Psi σ κ b) := by
    intro n hKn h
    have := (lt_K_iffY hKn hm).mp h
    simp only [lev] at this
    exact Or.inr (Fund.K_lt_of_lev hP rfl rfl (by simp only [lev]; omega))
  rcases h1 with e | hlt
  · subst e
    exact ⟨_, mem_fr_self hPn hPK, Or.inl rfl⟩
  · have hx0 : x ≠ .zero := fun e => by rw [e] at hlt; exact not_lt_zero _ hlt
    obtain ⟨u, rest, hs⟩ : ∃ u rest, summands x = u :: rest := by
      cases h : summands x with
      | nil => exact absurd (eq_zero_of_summands_nil h) hx0
      | cons u rest => exact ⟨u, rest, rfl⟩
    have hum : u ∈ summands x := by rw [hs]; exact List.mem_cons_self
    have huN := (nfl_summands hx).1 u hum
    have hPu : Le (.Psi σ κ b) u := le_head_of_prin_lt hP rfl hx hs hlt
    have huK : Lt u (.K m) := lt_of_le_of_ltY huN.1 hx hKF (summand_le hx hum) h2
    have hsub : ∀ f, f ∈ fr (.K m) u → f ∈ fr (.K m) x := fun f hf => (mem_fr_iff hx).mpr ⟨u, hum, hf⟩
    rcases hPu with e | hPu
    · rw [← e] at hsub
      exact ⟨_, hsub _ (mem_fr_self hPn hPK), Or.inl rfl⟩
    · obtain ⟨f, hf, hPf⟩ := front_ge_of_between hKF hP hPn hPK hΩ hK u huN.1 huN.2 hPu huK
      exact ⟨f, hsub f hf, hPf⟩

/-- 直接型では種の列の 0 番目 `p[0]` は `first = Ξ_m(succ(q[0]))` 未満 -/
theorem floorB_p0_lt_first {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {p : Tm}
    {π X : Tm} {H : List Tm} (hR : R = .Psi .zero π X) (hX : summands X = H ++ [p])
    (hseq : (info R).seq = .app π (.psi0 π) H p (info p).seq .zero .zero)
    (hpd : dom p = .omega) (hRd : dom R = .omega) (hRK : ¬ Lt R (.K m)) (hpu : p ∈ fr (.K m) R) :
    Lt ((info p).seq.nat 0) (.Xi m (succT (fund q .zero))) := by
  have hξ := ht.psi.piF
  have hm := hξ.xi.1
  have hqF := hξ.xi.2.1
  have hKF := WNF.K' hm
  obtain ⟨-, hfF1⟩ := s0_first_xi hξ hs
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have hpK : Lt p (.K m) := (fr_spec hpu).2
  subst hR
  have hXF := hRF.psi.aF
  have hHN : NFL H := nfl_append_left (by rw [← hX]; exact nfl_summands hXF)
  have hHF : WNF (ofSummands H) := wnf_ofSummands hHN
  have hpI := (seqI_dom_nat hpF hpd).1.good
  have hRI := (seqI_dom_nat hRF hRd).1.good
  have hnb : ∀ σ, (info p).seq.dom ≠ .big σ := fun σ e => by
    have : dom p = .big σ := e
    rw [hpd] at this; cases this
  have hk0 : (info (.Psi .zero π X)).seq.nat 0 =
      .Psi .zero π (combine (.psi0 π) H .zero .zero ((info p).seq.nat 0)) := by
    rw [hseq, app_nat_of_not_big hnb]; rfl
  have hnot : ¬ Lt (.Psi .zero π (combine (.psi0 π) H .zero .zero ((info p).seq.nat 0))) (.K m) := by
    intro hlt
    have hW := hk0 ▸ (hRI 0).1
    exact hRK ((lt_K_iffY hRF hm).mpr ((lt_K_iffY hW hm).mp hlt))
  have hp0F := (hpI 0).1
  have hp0K : Lt ((info p).seq.nat 0) (.K m) := lt_transY hp0F hpF hKF (hpI 0).2.1 hpK
  refine Classical.byContradiction fun hn => ?_
  have hle := le_of_not_ltY hp0F hfF1 hn
  obtain ⟨f, hf, hff⟩ := front_ge_xi hfF1 hp0F hle hp0K
  have hf0 : f ∈ fr (.K m) (fund (.Psi .zero π X) .zero) := by
    have e : fund (.Psi .zero π X) .zero = (info (.Psi .zero π X)).seq.nat 0 := fund_omega hRd 0
    rw [e, hk0, mem_fr_psi0_K hnot]
    exact Or.inr (fr_combine_psi0_of_x hHF WNF.zero WNF.zero hp0F hf)
  have hfF : WNF f := hp0F.of_mem_subs (fr_spec hf).1
  exact not_lt_of_leY hfF1 hfF hff (floor_R0_fr_lt ht hs hsum hf0)

/-- 直接型では種 `p` の目標は `Ω` ではない -/
theorem floorB_direct_not_om {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {p : Tm}
    {π X : Tm} {H : List Tm} (hR : R = .Psi .zero π X) (hX : summands X = H ++ [p])
    (hseq : (info R).seq = .app π (.psi0 π) H p (info p).seq .zero .zero)
    (hpd : dom p = .omega) (hRd : dom R = .omega) (hRK : ¬ Lt R (.K m)) (hpu : p ∈ fr (.K m) R)
    {σ c b : Tm} (hpe : p = .Psi σ (.Om c) b) (hfκ : Lt (s0X (.Xi m q) m q).first (.Om c)) : False := by
  have hξ := ht.psi.piF
  have hqF := hξ.xi.2.1
  obtain ⟨hfe, hfF1⟩ := s0_first_xi hξ hs
  rw [hfe] at hfκ
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
  have h0 := floorB_p0_lt_first ht hs hsum hR hX hseq hpd hRd hRK hpu
  subst hpe
  obtain ⟨hcF, -, -, -, -, hσ⟩ := hpF.psiOm
  subst hσ
  have hfc : Lt (.Xi m (succT (fund q .zero))) c := (lt_OF_omG (xiOF _ _) hfF1 hcF).mp hfκ
  have hcp : Lt c (.Psi .zero (.Om c) b) := FWOrder.cx hpF
  have hc0 := (seqI_dom_nat hpF hpd).2 0 c (mem_subs_psi_c _ _ _)
    (ne_of_size_lt (by simp only [Tm.size]; omega)) hcp
  have hp0F := ((seqI_dom_nat hpF hpd).1.good 0).1
  exact not_lt_of_leY hfF1 hp0F (Or.inr (lt_transY hfF1 hcF hp0F hfc hc0)) h0

/-- 直接型：最後の加数 `R = Ψ_0(π, H ⊕ p)` の列が種 `p` の列をそのまま差し込む -/
def FloorBDirect (R p : Tm) : Prop :=
  ∃ π X H, R = .Psi .zero π X ∧ summands X = H ++ [p] ∧
    (info R).seq = .app π (.psi0 π) H p (info p).seq .zero .zero ∧ dom p = .omega

/-- 場合 B の種の一般の形：`R` の列の項は主要項、`p` は `R` の部分項で `ω` 型の主要項、`p[0] < first` -/
def FloorBGen (m : Nat) (q R p : Tm) : Prop :=
  (∀ k, isPrincipal ((info R).seq.nat k) = true) ∧ p ∈ subs R ∧ dom p = .omega ∧
    Lt ((info p).seq.nat 0) (.Xi m (succT (fund q .zero))) ∧ isPrincipal p = true

theorem floorBGen_of_direct {m : Nat} {q : Tm} (ht : WNF (.Psi .zero (.Xi m q) (sc q))) (hs : ¬ isSucc q = true)
    {pre : List Tm} {R : Tm} (hsum : summands q = pre ++ [R]) {p : Tm} (hdir : FloorBDirect R p)
    (hRd : dom R = .omega) (hRK : ¬ Lt R (.K m)) (hpu : p ∈ fr (.K m) R) : FloorBGen m q R p := by
  obtain ⟨π, X, H, hR, hX, hseq, hpd⟩ := hdir
  have h0 := floorB_p0_lt_first ht hs hsum hR hX hseq hpd hRd hRK hpu
  have hqF := ht.psi.piF.xi.2.1
  have hRm : R ∈ summands q := by rw [hsum]; simp
  have hRF := (summands_WNF _ hqF R hRm).1
  subst hR
  have hXF := hRF.psi.aF
  have hpm : p ∈ summands X := by rw [hX]; simp
  have hnb : ∀ σ, (info p).seq.dom ≠ .big σ := fun σ e => by
    have : dom p = .big σ := e
    rw [hpd] at this; cases this
  refine ⟨fun k => ?_, subs_psi_a (mem_subs_of_mem_summands hpm), hpd, h0, (summands_WNF _ hXF p hpm).2⟩
  rw [hseq, app_nat_of_not_big hnb]; rfl

/-- 直接型の葉：保護の性質と種への戻りだけが残る（前線の性質と `p[0] < first` は仮定に入れてある） -/
def FloorBSeedD : Prop :=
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
      (∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
        (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
      (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n))

/-- 直接型でない場合の葉 -/
def FloorBSeedN : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) → (info (.Psi .zero (.Xi m q) (sc q))).seq.dom = .omega →
    ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → Lt (s0X (.Xi m q) m q).first p →
      splitGtD p (info q).sums = some (pre, R, (info R).seq) →
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p →
      p ≠ R → dom R = .omega → p ∈ fr (.K m) R → Lt p (fund R .zero) → ((∃ c, R = .Om c) ∨ ¬ Lt R (.K m)) →
      p ∉ fr (.K m) (fund R .zero) → ¬ Lt (fund R .zero) (.K m) →
      ¬ FloorBDirect R p →
      ((∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ Lt (s0X (.Xi m q) m q).first κ) ∨ ∃ V, p = .Xi m V) →
      (∀ x, WNF x → Le p x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le p f) ∧
      (∀ k f, f ∈ fr (.K m) ((info R).seq.nat k) → Lt f p) ∧
      (∀ k x, WNF (.Xi m x) → Le x (oadd (oadd (ofSummands pre) ((info R).seq.nat k)) p) →
        (∀ f, f ∈ fr (.K m) x → Lt f p) → Lt (.Xi m x) p) ∧
      (∀ n, LBI p ((info (.Psi .zero (.Xi m q) (sc q))).seq.nat n))

theorem floorBSeed_of (hD : FloorBSeedD) (hN : FloorBSeedN) : FloorBSeed := by
  intro m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hshape
  by_cases hdir : FloorBDirect R p
  · obtain ⟨π, X, H, hR, hX, hseq, hpd⟩ := hdir
    have hξ := ht.psi.piF
    have hqF := hξ.xi.2.1
    have hRm : R ∈ summands q := by rw [hsum]; simp
    have hRF := (summands_WNF _ hqF R hRm).1
    have hpF : WNF p := hRF.of_mem_subs (fr_spec hpu).1
    have hRK : ¬ Lt R (.K m) := by
      rcases hROm with ⟨c, e⟩ | h
      · rw [hR] at e; cases e
      · exact h
    have hfrR := floorB_frR_direct hξ hsum hp hR hX hseq hpd hRd hRK hp0
    have hp0f : Lt ((info p).seq.nat 0) (s0X (.Xi m q) m q).first := by
      rw [(s0_first_xi hξ hs).1]
      exact floorB_p0_lt_first ht hs hsum hR hX hseq hpd hRd hRK hpu
    have hshape' : (∃ σ κ b, p = .Psi σ κ b ∧ lev κ = m ∧ IsOF κ ∧ Lt (s0X (.Xi m q) m q).first κ) ∨
        ∃ V, p = .Xi m V := by
      rcases hshape with ⟨σ, κ, b, hpe, hl, hfκ⟩ | h
      · have hPF : WNF (.Psi σ κ b) := hpe ▸ hpF
        rcases hPF.psi.tgt.cases hPF.psi.piF with ⟨c, hc⟩ | hκ
        · subst hc
          exact absurd (floorB_direct_not_om ht hs hsum hR hX hseq hpd hRd hRK hpu hpe hfκ) id
        · exact Or.inl ⟨σ, κ, b, hpe, hl, hκ, hfκ⟩
      · exact Or.inr h
    have hfge : ∀ x, WNF x → Le p x → Lt x (.K m) → ∃ f, f ∈ fr (.K m) x ∧ Le p f := by
      intro x hx h1 h2
      rcases hshape' with ⟨σ, κ, b, hpe, hl, hκ, -⟩ | ⟨V, hpe⟩
      · subst hpe; exact front_ge_psi hpF hκ hl hx h1 h2
      · subst hpe; exact front_ge_xi hpF hx h1 h2
    obtain ⟨hprot, hSR0⟩ := hD m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K
      ⟨π, X, H, hR, hX, hseq, hpd⟩ hRK hshape' hfrR hp0f
    exact ⟨hfge, hfrR, hprot, hSR0⟩
  · exact hN m q pre R ht hs hsum hSL hd p hp hfp hsp he hpR hRd hpu hpR0 hROm hp0 hR0K hdir hshape

theorem ladderLB_of_leaves98 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFBD : FloorBSeedD) (hFBN : FloorBSeedN) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves97 hI hD hS hSA hSD hSI hFL (floorBSeed_of hFBD hFBN) hFM

end RTKA.Fund
