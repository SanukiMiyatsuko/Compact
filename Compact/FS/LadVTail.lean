import Compact.FS.LadDiagKold

/-! 底の列（`Ξ_m(q)`、`q` 極限）の種の挿入 `vTail` が `Ω` の塔になる場合。

`q` の加数が全て種 `p`（最大の前線）以下なら `q = p` で、`p` が `Ω_c` への崩壊なら隙間で `c < p[0]` となり、
最初の近似 `Ξ_m(q[0]+1)` が `Ω_c > p` を越えて仮定に反する。したがって種は `Ω` の不動点で、塔の列は `ladL_tower`。 -/

namespace RTKA.Fund

open Tm W

/-- 種の挿入が `Ω` の塔になるなら、種は `Ω` の不動点 -/
theorem fixZ_vtail_seed {m : Nat} {q p : Tm} (hq : WNF (.Xi m q)) (hs : ¬ isSucc q = true)
    (hp : maxL (frB (.Xi m q) (.Xi m q)) = some p) (hlt : Lt (s0X (.Xi m q) m q).first p)
    (hsp : splitGtD p (info q).sums = none) : FixZ p := by
  have ht := wnf_base_xi hq
  obtain ⟨Sp, hpm, -⟩ := maxL_frt ht hp
  have hpF := Sp.hF
  rcases Sp.hn with ⟨m', a, rfl⟩ | ⟨s, ρ', a, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨m', a, rfl⟩))
  by_cases hom : ¬ ∃ c, ρ' = .Om c
  · exact Or.inr (Or.inr (IsOF.psi hpF fun c e => hom ⟨c, e⟩))
  have hom' : ∃ c, ρ' = .Om c := Classical.byContradiction hom
  exfalso
  obtain ⟨c, rfl⟩ := hom'
  have hm := hq.xi.1
  have hKF := WNF.K' hm
  have hqF := hq.xi.2.1
  have hq0 := hq.xi.2.2.1
  -- 最初の近似 `Ξ_m(q[0] + 1)`
  have hc0 : Chain (.Xi m q) (.Xi m q) := .refl _
  have hIS : ∀ u, u ∈ subs (.Psi .zero (.Xi m q) (sc q)) → u ≠ .Psi .zero (.Xi m q) (sc q) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  obtain ⟨hS, hqs, hqσ⟩ := xi_parts ht hIS hc0
  obtain ⟨pre, R, hsum, hR1, -, -, hs0, o0⟩ := s0x_out ht hc0 hS hqs hqσ hq0 hs
  obtain ⟨-, -, -, -, hsF1, -⟩ := o0.form _ o0.mem
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hqF
  have hRm : R ∈ summands q := by
    rw [hsum]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRN := (nfl_summands hqF).1 R hRm
  have hRF := hRN.1
  have hR0 : R ≠ .zero := fun e' => by
    have := hRN.2
    rw [e'] at this
    cases this
  have hRs : ¬ isSucc R = true := fun h' => by
    rw [isSucc_principal hRN.2] at h'
    exact hR1 (beq_iff_eq.mp h')
  have hdR : dom R = .omega ∨ ∃ σ, dom R = .big σ := by
    cases hd : dom R with
    | zero => exact absurd ((dom_eq_zero_iff hRF).mp hd) hR0
    | one => exact absurd ((dom_eq_one_iff hRF).mp hd) hRs
    | omega => exact Or.inl rfl
    | big σ => exact Or.inr ⟨σ, rfl⟩
  have hx0F := fund_wnf hRF WNF.zero
  have hpreN : NFL pre := nfl_append_left hN
  have hfq : fund q .zero = oadd (ofSummands pre) (fund R .zero) := fund_of_summands_last pre hqF hsum
  have hz0F : WNF (fund q .zero) := fund_wnf hqF WNF.zero
  have hRle : ∀ s, s ∈ pre → Le R s := fun s hs' =>
    le_of_ne_gtY hRF (hpreN.1 s hs').1 (le_of_nfl_append (rest := []) hN s hs')
  have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (fund R .zero) → Le u s := by
    intro s hs' u hu
    have hsF := (hpreN.1 s hs').1
    have huF := ((nfl_summands hx0F).1 u hu).1
    exact le_transY huF hRF hsF (le_transY huF hx0F hRF (summand_le hx0F hu) (fund_zero_le hRF)) (hRle s hs')
  have h1R : Lt .one R := one_lt_of_prin hRF hRN.2 hR1
  have h1pre : ∀ s, s ∈ pre → Le .one s := fun s hs' =>
    le_transY WNF.one hRF (hpreN.1 s hs').1 (Or.inr h1R) (hRle s hs')
  have hV₀ : xA .one pre .zero (fund R .zero) = succT (fund q .zero) := by
    unfold xA
    rw [zero_nsum _ hx0F, nsum_one_left hx0F, hfq]
    exact oadd_succT hpreN hx0F hge h1pre
  have hfirst : (s0X (.Xi m q) m q).first = .Xi m (succT (fund q .zero)) := by
    rw [hs0, app_xi_first hdR, hV₀]
  rw [hfirst] at hsF1 hlt
  have hsz : summands (fund q .zero) = pre ++ summands (fund R .zero) := by
    rw [hfq]
    exact summands_oadd_le hpreN hx0F hge
  -- `q[0] + 1` の前線は最初の近似未満
  have hfrX : ∀ f, f ∈ fr (.K m) (fund q .zero) → Lt f (.Xi m (succT (fund q .zero))) := fun f hf =>
    FWOrder.k2x hsF1 f (by rw [fr_succT]; exact hf)
  -- 種は `q` の加数で、`q` の加数は全て種以下
  have hpq : Tm.Psi s (.Om c) a ∈ fr (.K m) q := fr_cover_xi hq hpm
  have hpK : Lt (.Psi s (.Om c) a) (.K m) := (fr_spec hpq).2
  obtain ⟨u, hu, hpu⟩ := (mem_fr_iff hqF).mp hpq
  have huF := ((nfl_summands hqF).1 u hu).1
  have hle_u : Le (.Psi s (.Om c) a) u := fr_leY hKF huF hpu
  have hall : ∀ v, v ∈ summands q → Le v (.Psi s (.Om c) a) := by
    obtain ⟨x, xs, hxs⟩ : ∃ x xs, (info q).sums = x :: xs := by
      cases e : (info q).sums with
      | nil =>
        exfalso
        have := info_sums_fst q
        rw [e] at this
        exact hq0 (eq_zero_of_summands_nil this.symm)
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hhead := splitGtD_none_head (hxs ▸ hsp)
    have hxm : summands q = x.1 :: xs.map Prod.fst := by
      rw [← info_sums_fst q, hxs]
      rfl
    have hxF := ((nfl_summands hqF).1 x.1 (by rw [hxm]; exact List.mem_cons_self)).1
    have hxp : Le x.1 (.Psi s (.Om c) a) := le_of_not_ltY hpF hxF fun h => by
      rw [ltB_iff.mpr h] at hhead
      cases hhead
    intro v hv
    have hvF := ((nfl_summands hqF).1 v hv).1
    have hvx : Le v x.1 := by
      rw [hxm] at hv
      rcases List.mem_cons.mp hv with e | hv
      · rw [e]; exact Or.inl rfl
      · exact le_of_ne_gtY hvF hxF (le_head_of_nfl (hxm ▸ nfl_summands hqF) v hv)
    exact le_transY hvF hxF hpF hvx hxp
  have hup : u = .Psi s (.Om c) a := le_antisymmY huF hpF (hall u hu) hle_u
  subst hup
  rw [hsum] at hu
  rcases List.mem_append.mp hu with hu | hu
  · -- 種が `pre` にあれば `q[0] + 1` の前線
    have hpz : Tm.Psi s (.Om c) a ∈ fr (.K m) (fund q .zero) :=
      (mem_fr_iff hz0F).mpr ⟨_, by rw [hsz]; exact List.mem_append_left _ hu, hpu⟩
    exact Lt.asymmY hpF hsF1 (hfrX _ hpz) hlt
  · -- 種が最後の加数：`c < p[0] < Ξ_m(q[0]+1)` で `p < Ω_c < Ξ_m(q[0]+1)`
    rw [List.mem_singleton] at hu
    rw [← hu] at hx0F hfq hsz
    obtain ⟨hcF, hOF, -, -, -, hs0'⟩ := hpF.psiOm
    subst hs0'
    have hcΩ : Lt c (.Om c) := hOF.om.2.2
    have hcC : inC c a (.Psi .zero (.Om c) a) = true := by
      have := inC_tgt_of_k2t hpF fun v hv => FWOrder.k2t hpF v hv
      rwa [inC_om] at this
    have hcp : Lt c (.Psi .zero (.Om c) a) := coll_psiY hpF c hcF hcC hcΩ
    have hcs : c ∈ subs (.Psi .zero (.Om c) a) := subs_psi_p (subs_om (self_mem_subs c))
    have hcne : c ≠ .Psi .zero (.Om c) a := ne_of_size_lt (by
      have := size_le_of_mem_subs (self_mem_subs c)
      simp only [Tm.size]
      omega)
    have hd := dom_psi0_ne hpF
    have hcf : Lt c (fund (.Psi .zero (.Om c) a) .zero) := gap_first hpF rfl hd.1 hd.2 hcs hcne hcp
    have hfK : Lt (fund (.Psi .zero (.Om c) a) .zero) (.K m) :=
      lt_of_le_of_ltY hx0F hpF hKF (fund_zero_le hpF) hpK
    have hfX : Lt (fund (.Psi .zero (.Om c) a) .zero) (.Xi m (succT (fund q .zero))) :=
      lt_xi_of_frK hsF1 hx0F hfK fun f hf => by
        obtain ⟨v, hv, hfv⟩ := (mem_fr_iff hx0F).mp hf
        exact hfrX f ((mem_fr_iff hz0F).mpr ⟨v, by rw [hsz]; exact List.mem_append_right _ hv, hfv⟩)
    have hcX : Lt c (.Xi m (succT (fund q .zero))) := lt_transY hcF hx0F hsF1 hcf hfX
    have hOX : Lt (.Om c) (.Xi m (succT (fund q .zero))) := (lt_om_OFG (Or.inl ⟨m, _, rfl⟩)).mpr hcX
    exact Lt.asymmY hpF hsF1 (lt_transY hpF hOF hsF1 (lt_psi_targetY hpF) hOX) hlt

/-- 底の場合（`q` 極限）の残り：`R` の対角化か、`Ω` の塔にならない種の挿入 -/
def FloorXiLimRest4 : Prop :=
  ∀ (m : Nat) q pre R, WNF (.Psi .zero (.Xi m q) (sc q)) → ¬ isSucc q = true → summands q = pre ++ [R] →
    SubLad (.Psi .zero (.Xi m q) (sc q)) →
    ((∃ σ, dom R = .big σ ∧ ltB σ (.Xi m q) = false ∧ R ≠ .K m ∧ R ≠ succK m ∧
      ((info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (info R).seq .zero .one ∨
       (info (.Psi .zero (.Xi m q) (sc q))).seq = .app (.Xi m q) (.xi m) pre R (.shift (info R).seq) .zero .one)) ∨
     (∃ p x, maxL (frB (.Xi m q) (.Xi m q)) = some p ∧ Lt (s0X (.Xi m q) m q).first p ∧
      splitGtD p (info q).sums = some x ∧
      (info (.Psi .zero (.Xi m q) (sc q))).seq = vTail (.Xi m q) m q p)) →
    LadL (info (.Psi .zero (.Xi m q) (sc q))).seq

theorem floorXiLimRest3_of (h : FloorXiLimRest4) : FloorXiLimRest3 := by
  intro m q pre R ht hq hsum hIH hc
  rcases hc with hd | ⟨p, hp, hlt, he⟩
  · exact h m q pre R ht hq hsum hIH (Or.inl hd)
  · cases hsp : splitGtD p (info q).sums with
    | none =>
      have hv : vTail (.Xi m q) m q p = .tower p := by
        unfold vTail
        rw [hsp]
      rw [he, hv]
      have hρ := ht.psi.piF
      exact ladL_tower (maxL_frt ht hp).1.hF (fixZ_vtail_seed hρ hq hp hlt hsp)
    | some x => exact h m q pre R ht hq hsum hIH (Or.inr ⟨p, x, hp, hlt, hsp, he⟩)

/-- 全体の帰着（底の種の挿入の `Ω` の塔を証明した後の葉） -/
theorem ladderLB_of_leaves8 (hA : AdjCaseGen) (hD : DiagRestGen3) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest4) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves7 hA hD hS hSA hSD hSI hSX hSM hFS (floorXiLimRest3_of hFL) hFM

end RTKA.Fund
