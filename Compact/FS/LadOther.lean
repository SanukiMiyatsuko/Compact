import Compact.FS.LadTGen

/-! 別の目標への極小な崩壊（`hOther`）のための補題。

* `floor_psi_canon`：Mahlo 型の目標 `ρ = Ψ^ζ_κ(γ)` の底 `Ψ^0_ρ(γ + 1)` の列（族の閉包）の項は `mcanon` 以上
  （`floor_psi` と同じ場合分けで `mahlo_below`）。
* `lt_psi_mahlo_floor`：`ρ = Ψ^ζ_κ(c)`（`ζ ≠ 0`）への標準形の崩壊は `Ψ^0_κ(c)` より大きい。
* `fund0_ge_floor`：`ρ = Ψ^ζ_κ(c)` への標準形の崩壊 `w` は `Ψ^0_κ(c) ≤ w[0]`。 -/

namespace RTKA.Fund

open Tm W

/-- Mahlo 型の目標の底の列の項は `mcanon` 以上 -/
theorem floor_psi_canon {ζ κ γ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) (sc γ))) :
    ∀ y, InSeq (famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)))) y →
      WNF y ∧ Le (mcanon (.Psi ζ κ γ) κ γ ζ) y := by
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) (sc γ)) → u ≠ .Psi .zero (.Psi ζ κ γ) (sc γ) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hρ := ht.psi.piF
  have hP := hρ.psi
  have hζF := hP.xiF
  have hζ0 : ζ ≠ .zero := by
    rcases ht.psi.tgt with ⟨c, e, -⟩ | ⟨n, p', e⟩ | ⟨ζ', κ', b, e, h⟩
    · cases e
    · cases e
    · cases e
      exact h
  have hc : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain (X := sc γ) ht hc
  have M := mpar_chain ht hIH (hc.snoc rfl) hP.tgt
  obtain ⟨hSY, hSμ, hμs⟩ := psi_parts hIH hc
  have hfam : ∀ p', SeedP (.Psi ζ κ γ) (sc γ) p' → Le (.Psi .zero κ γ) p' →
      SeedBelow (famSeq (info κ).fam (.Psi ζ κ γ) (some p')) p' :=
    fun p' S' hle' => fam_below ht hIH κ (hc.snoc rfl) (tgt_not_om hρ hζ0) p' γ S' C.hw0 hle'
  have e : (info (.Psi ζ κ γ)).fam = .psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums := rfl
  rw [e, famSeq]
  by_cases h1 : ζ = .one
  · have h := mahlo_below C M hζ0 hSY hSμ hμs (fun p hm => (maxL_frt ht hm).1) (fun _ _ _ h' => absurd h1 h') hfam
    exact fun y hy => ⟨(h y hy).1, (h y hy).2.1⟩
  by_cases hs : isSucc ζ = true
  · have h := mahlo_below C M hζ0 hSY hSμ hμs (fun p hm => (maxL_frt ht hm).1) (fun _ _ h' _ => absurd hs h') hfam
    exact fun y hy => ⟨(h y hy).1, (h y hy).2.1⟩
  -- 極限
  obtain ⟨pre, R, hsum, hR1, -, -, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, hz₀μ, -, -, hx₀0, hx₀g⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by
    rcases hP₀ with h | h <;> exact h
  subst e0
  have hN : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hζF
  have hζe : ζ = ofSummands (pre ++ R :: []) := by rw [← hsum, ofSummands_summands ζ hζF]
  have hI : ∀ s, Tm.Psi s κ γ ∈ subs ζ → Lt s ζ → Lt s (approx pre .zero x₀) := fun s hn hsζ => by
    obtain ⟨S, hSm, hnS⟩ := mem_subs_summand rfl hn
    rw [hsum] at hSm
    have hsne : s ≠ S := by
      refine ne_of_size_lt ?_
      have h3 := size_le_of_mem_subs hnS
      simp only [Tm.size] at h3
      omega
    exact lt_approx_summand hN hx₀F WNF.zero hyR hx₀0 hx₀g hSm
      (subs_trans hnS (subs_psi_s (self_mem_subs s))) hsne (by rw [← hζe]; exact hsζ)
  have hnefirst : ∀ p, p ∈ fr (.Psi ζ κ γ) (.Psi ζ κ γ) → (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p := by
    intro p hp e'
    rw [hz₀] at e'
    subst e'
    have hps := (fr_spec hp).1
    have hsz := size_lt_of_mem_subs_ne hps (fr_spec hp).2.ne
    simp only [subs, List.mem_cons, List.mem_append] at hps
    rcases hps with e' | (h | h) | h
    · exact (fr_spec hp).2.ne e'
    · exact Lt.irrefl _ (hI _ h hz₀μ)
    · have h3 := size_le_of_mem_subs h
      simp only [Tm.size] at h3
      omega
    · have h3 := size_le_of_mem_subs h
      simp only [Tm.size] at h3
      omega
  have h := mahlo_below C M hζ0 hSY hSμ hμs (fun p' hm' => (maxL_frt ht hm').1)
    (fun p' hm' _ _ _ e' => hnefirst p' (maxL_frt ht hm').2.1 e') hfam
  exact fun y hy => ⟨(h y hy).1, (h y hy).2.1⟩

/-- `ρ = Ψ^ζ_κ(c)`（`ζ ≠ 0`）への標準形の崩壊は `Ψ^0_κ(c)` より大きい -/
theorem lt_psi_mahlo_floor {ζ κ c V : Tm} (hq : WNF (.Psi .zero (.Psi ζ κ c) V)) (hζ0 : ζ ≠ .zero)
    (h0 : WNF (.Psi .zero κ c)) :
    Lt (.Psi .zero κ c) (.Psi .zero (.Psi ζ κ c) V) := by
  have hρ := hq.psi.piF
  have hP := hρ.psi
  have hcV : Lt c V := arg_lt_of_psi hq rfl
  have hρC : inC (.Psi ζ κ c) V (.Psi .zero (.Psi ζ κ c) V) = true :=
    inC_tgt_of_k2t hq fun v hv => FWOrder.k2t hq v hv
  have hlt : Lt (.Psi .zero κ c) (.Psi ζ κ c) := psi0_lt_idx h0 hρ hζ0
  rcases inC_psi_iff.mp hρC with h' | ⟨h1, -, h3, -⟩
  · exact absurd h' (Lt.asymmY hq hρ (lt_psi_targetY hq))
  · have hC : inC (.Psi .zero κ c) V (.Psi .zero (.Psi ζ κ c) V) = true :=
      inC_psi_iff.mpr (Or.inr ⟨h1, inC_zero _ _, h3, hcV⟩)
    exact coll_psiY hq _ h0 hC hlt

/-- 後者の引数で `W - 1` が有効でない（底）崩壊の列は族の閉包 -/
theorem cs_floor {π W : Tm} (hw : WNF (.Psi .zero π W)) (hs : isSucc W = true)
    (hval : validR π (pred W) = false) :
    cs π W = famSeq (info π).fam π (maxL (frB π π)) := by
  have hX := hw.psi.aF
  have hW0 : W ≠ .zero := fun e => by rw [e] at hs; simp [isSucc, summands] at hs
  unfold cs cseq
  rw [ite_eq_right hW0]
  have hd1 : (lastS (info W).sums).dom = .one := by
    rw [lastS_dom hX hW0]
    exact (dom_eq_one_iff hX).mpr hs
  rw [hd1]
  dsimp only
  rw [ite_eq_left hval]

/-- `ρ = Ψ^ζ_κ(c)` への標準形の崩壊 `w` は `Ψ^0_κ(c) ≤ w[0]` -/
theorem fund0_ge_floor {ζ κ c a : Tm} (hw : WNF (.Psi .zero (.Psi ζ κ c) a)) :
    WNF (.Psi .zero κ c) ∧ Le (.Psi .zero κ c) (fund (.Psi .zero (.Psi ζ κ c) a) .zero) := by
  have hρ := hw.psi.piF
  have hζ0 : ζ ≠ .zero := by
    rcases hw.psi.tgt with ⟨c', e, -⟩ | ⟨n, p', e⟩ | ⟨ζ', κ', b, e, h⟩
    · cases e
    · cases e
    · cases e
      exact h
  have C := mctx_chain (X := a) hw (.refl _)
  have h0 := C.hw0
  refine ⟨h0, ?_⟩
  have hf := fund_wnf hw WNF.zero
  have haF := hw.psi.aF
  have hca : Lt c a := arg_lt_of_psi hw rfl
  have ha0 : a ≠ .zero := ne_zero_of_lt hca
  by_cases hs : isSucc a = true
  · by_cases hv : validR (.Psi ζ κ c) (pred a) = true
    · obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
      exact le_transY h0 hq hf (Or.inr (lt_psi_mahlo_floor hq hζ0 h0)) hle
    · -- 底：`a = c + 1`
      have hpF := wnf_pred haF
      have hcF := hρ.psi.aF
      have hnc : ¬ Lt c (pred a) := fun h => hv (by
        unfold validR
        exact ltB_iff.mpr h)
      have h3 : Le c (pred a) := le_of_lt_succT hcF hpF (by rw [succT_pred haF hs]; exact hca)
      have hce : c = pred a := h3.resolve_right hnc
      have hae : a = sc c := by rw [hce]; exact (succT_pred haF hs).symm
      have hfl := cs_floor hw hs (Bool.eq_false_iff.mpr hv)
      have hd := dom_psi0_ne hw
      have hmem := inSeq_first hw hd.1 hd.2
      have e1 : (info (.Psi .zero (.Psi ζ κ c) a)).seq = cs (.Psi ζ κ c) a := by simp [info, cs]
      rw [e1, hfl] at hmem
      subst hae
      obtain ⟨hyF, hle⟩ := floor_psi_canon hw _ hmem
      have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ c) (sc c)) → u ≠ .Psi .zero (.Psi ζ κ c) (sc c) →
          SeqI u (info u).seq := fun u hu _ => seqI_all u (hw.of_mem_subs hu)
      obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH (.refl _)
      obtain ⟨hcanF, hcanle⟩ := mcanon_ge C hζ0 hSμ hμs
      rw [fund_psi0_first hw, hfl]
      exact le_transY h0 hcanF hyF hcanle hle
  · -- 極限
    have hm := mkApp_plain_ne_none haF ha0 hw.psi (ceil := .Psi ζ κ c) (r := lastS (info a).sums)
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp hm
    obtain ⟨hs0F, A', hA'⟩ := plain_first_wnf hw ha0 hs hs0
    have hle := plain_le_first hw ha0 hs hs0
    rw [hA'] at hs0F hle
    exact le_transY h0 hs0F hf (Or.inr (lt_psi_mahlo_floor hs0F hζ0 h0)) hle


/-! ### 目標の鎖 -/

/-- `z` は `y` について極小：`z` の真の部分項で `z` 未満のものは全て `y` 未満 -/
def MinOver (y z : Tm) : Prop := ∀ u, u ∈ subs z → u ≠ z → Lt u z → Lt u y

/-- 目標の鎖：`τ` から目標をたどって、`π` の Mahlo 型の節点 `Ψ^ζ_π(c₀)`（`c₀ ≥ A`、`c₀` の前線は `y` 未満）に着く -/
inductive MChain (π A y : Tm) : Tm → Tm → Prop where
  | top {ζ c : Tm} : ζ ≠ .zero → Le A c → (∀ f, f ∈ fr π c → Lt f y) → MChain π A y (.Psi ζ π c) c
  | step {ζ κ c c₀ : Tm} : ζ ≠ .zero → Lt κ π → MChain π A y κ c₀ → MChain π A y (.Psi ζ κ c) c₀

/-- 成分の部分項は節点と異なる -/
theorem ne_of_mem_comp {ζ κ c w : Tm} (h : w ∈ subs ζ ∨ w ∈ subs κ ∨ w ∈ subs c) : w ≠ .Psi ζ κ c := by
  refine ne_of_size_lt ?_
  rcases h with h | h | h <;>
  · have := size_le_of_mem_subs h
    simp only [Tm.size]
    omega

/-- 極小な崩壊の目標も極小 -/
theorem MinOver.tgt {y ζ ρ a : Tm} (hw : WNF (.Psi ζ ρ a)) (h : MinOver y (.Psi ζ ρ a)) : MinOver y ρ :=
  fun u hu _ hlt => h u (subs_psi_p hu) (ne_of_mem_comp (Or.inr (Or.inl hu))) (lt_of_mem_tgt hw hu hlt)

/-- 極小な目標 `τ ∈ (y, π)`（`y = Ψ^0_π(A)`）は Mahlo 型で、目標の鎖が `π` の節点に着く -/
theorem chain_of_min {π A : Tm} (hy : WNF (.Psi .zero π A)) :
    ∀ (n : Nat) (τ : Tm), τ.size ≤ n → WNF τ → IsTgt τ → Lt (.Psi .zero π A) τ → Lt τ π →
      MinOver (.Psi .zero π A) τ → ∃ c₀, MChain π A (.Psi .zero π A) τ c₀ := by
  have hπF := hy.psi.piF
  have hAF := hy.psi.aF
  have hyπ : Lt (.Psi .zero π A) π := lt_psi_targetY hy
  have hπC : inC π A (.Psi .zero π A) = true := inC_tgt_of_k2t hy fun v hv => FWOrder.k2t hy v hv
  intro n
  induction n with
  | zero =>
    intro τ h
    have := Tm.size_pos τ
    omega
  | succ n ih =>
    intro τ hsz hτ ht h1 h2 hmin
    rcases ht with ⟨e, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, c, rfl, hζ⟩
    · -- `Ω_e`：`e < y` なので `Ω_e < y`
      exfalso
      have heF := hτ.om.1
      have heO : Lt e (.Om e) := hτ.om.2.2
      have hey : Lt e (.Psi .zero π A) :=
        hmin e (subs_om (self_mem_subs e)) (ne_of_size_lt (by simp only [Tm.size]; omega)) heO
      by_cases hom : ∃ d, π = .Om d
      · obtain ⟨d, rfl⟩ := hom
        have hed : Lt e d := (lt_om_iffY heF hπF.om.1).mp h2
        exact Lt.asymmY hy hτ h1 ((lt_om_psiY hy).mpr hed)
      · have hOF : IsOF (.Psi .zero π A) := IsOF.psi hy fun d e' => hom ⟨d, e'⟩
        exact Lt.asymmY hy hτ h1 ((lt_om_OFG hOF).mpr hey)
    · -- `Ξ_m(q)`：`q` は `C(A, y)` に入る
      exfalso
      have hqF := hτ.xi.2.1
      have hm := hτ.xi.1
      have hKF : WNF (.K m) := WNF.K' hm
      have hl : lev π = m := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := lev_le_of_lt_gen h2
        simp only [lev] at a1 a2
        omega
      rcases (lt_psi_xiY hl).mp h1 with h | ⟨hqA, hnC⟩
      · exact not_lt_of_leY hπF hτ (le_of_ne_gtY hπF hτ h) h2
      · have hτK : Lt (.Xi m q) (.K m) := (lt_K_iffY hτ hm).mpr (Nat.le_refl _)
        have hC : inC q A (.Psi .zero π A) = true :=
          inC_of_fr_lt hqF hKF hy hqF hAF hτ.xi.2.2.2.2 (Or.inr (lt_transY hy hτ hKF h1 hτK)) (Or.inr hqA)
            fun w hw => hmin w (subs_xi (fr_spec hw).1) (ne_of_size_lt (by
              have := size_le_of_mem_subs (fr_spec hw).1
              simp only [Tm.size]
              omega)) (FWOrder.k2x hτ w hw)
        rw [hC] at hnC
        cases hnC
    · -- `Ψ^ζ_κ(c)`
      have hP := hτ.psi
      have hκF := hP.piF
      have hcF := hP.aF
      have hζF := hP.xiF
      have hl : lev π = lev κ := by
        have a1 := lev_le_of_lt_gen h1
        have a2 := lev_le_of_lt_gen h2
        simp only [lev] at a1 a2
        omega
      have hfa : ∀ w, w ∈ fr κ c → Lt w (.Psi .zero π A) := fun w hw =>
        hmin w (subs_psi_a (fr_spec hw).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hw).1))) (FWOrder.k2 hτ w hw)
      have hfs : ∀ w, w ∈ fr κ ζ → Lt w (.Psi .zero π A) := fun w hw =>
        hmin w (subs_psi_s (fr_spec hw).1) (ne_of_mem_comp (Or.inl (fr_spec hw).1)) (FWOrder.k2s hτ w hw)
      have hfp : ∀ w, w ∈ fr κ κ → Lt w (.Psi .zero π A) := fun w hw =>
        hmin w (subs_psi_p (fr_spec hw).1) (ne_of_mem_comp (Or.inr (Or.inl (fr_spec hw).1))) (FWOrder.k2t hτ w hw)
      rcases triY hκF hπF with hκπ | hκπ | hκπ
      · -- `κ < π`：`κ` も極小
        obtain ⟨c₀, h⟩ := ih κ (by simp only [Tm.size] at hsz; omega) hκF hP.tgt
          (lt_transY hy hτ hκF h1 (lt_psi_targetY hτ)) hκπ (MinOver.tgt hτ hmin)
        exact ⟨c₀, MChain.step hζ hκπ h⟩
      · -- `κ = π`
        subst hκπ
        refine ⟨c, MChain.top hζ ?_ hfa⟩
        refine le_of_not_ltY hcF hAF fun hcA => ?_
        have hne : Tm.Psi .zero κ A ≠ .Psi ζ κ c := fun e => hζ (Tm.Psi.inj e).1.symm
        rcases (lt_psi_psiY rfl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
        · exact h h2
        · exact Lt.asymmY hcF hAF hcA h.1
        · apply h.2
          exact ⟨inC_of_fr_lt hcF hκF hy hcF hAF hP.Ca (Or.inr hyπ) (Or.inr hcA) hfa,
            inC_of_fr_lt hζF hκF hy hcF hAF hP.Cxi (Or.inr hyπ) (Or.inr hcA) hfs, hπC⟩
        · have e' := FWOrder.eq hAF hcF h.1
          rw [e'] at hcA
          exact Lt.irrefl _ hcA
        · exact not_lt_zero _ h.1
      · -- `π < κ` は起きない
        exfalso
        have hne : Tm.Psi .zero π A ≠ .Psi ζ κ c := fun e => by
          cases e
          exact Lt.irrefl _ hκπ
        have hyκ : Lt (.Psi .zero π A) κ := lt_transY hy hτ hκF h1 (lt_psi_targetY hτ)
        rcases (lt_psi_psiY hl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
        · exact h h2
        · exact Lt.asymmY hτ hπF h2 (coll_psiY hτ π hπF h.2.2.2 hκπ)
        · have hcA : Le c A := le_of_ne_gtY hcF hAF h.1
          apply h.2
          exact ⟨inC_of_fr_lt hcF hκF hy hcF hAF hP.Ca (Or.inr hyκ) hcA hfa,
            inC_of_fr_lt hζF hκF hy hcF hAF hP.Cxi (Or.inr hyκ) hcA hfs,
            inC_of_fr_lt hκF hκF hy hcF hAF hP.Cpi (Or.inr hyκ) hcA hfp⟩
        · rw [h.2.1] at hκπ
          exact Lt.irrefl _ hκπ
        · exact not_lt_zero _ h.1

/-- 極小な別の目標の崩壊の目標は `π` 未満で、極小 -/
theorem min_tgt {π A ρ a : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi .zero π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi .zero π A) (.Psi .zero ρ a)) :
    Lt (.Psi .zero π A) ρ ∧ Lt ρ π ∧ MinOver (.Psi .zero π A) ρ := by
  have hπF := hy.psi.piF
  have hAF := hy.psi.aF
  have hρF := hw.psi.piF
  have haF := hw.psi.aF
  have hyρ : Lt (.Psi .zero π A) ρ := lt_transY hy hw hρF h1 (lt_psi_targetY hw)
  refine ⟨hyρ, ?_, MinOver.tgt hw hmin⟩
  have hl : lev π = lev ρ := by
    have a1 := lev_le_of_lt_gen h1
    have a2 := lev_le_of_lt_gen h2
    simp only [lev] at a1 a2
    omega
  rcases triY hρF hπF with h | h | hπρ
  · exact h
  · exact absurd h hρπ
  · exfalso
    have hne : Tm.Psi .zero π A ≠ .Psi .zero ρ a := fun e => by
      cases e
      exact hρπ rfl
    have hfa : ∀ w, w ∈ fr ρ a → Lt w (.Psi .zero π A) := fun w hw' =>
      hmin w (subs_psi_a (fr_spec hw').1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hw').1))) (FWOrder.k2 hw w hw')
    have hfp : ∀ w, w ∈ fr ρ ρ → Lt w (.Psi .zero π A) := fun w hw' =>
      hmin w (subs_psi_p (fr_spec hw').1) (ne_of_mem_comp (Or.inr (Or.inl (fr_spec hw').1))) (FWOrder.k2t hw w hw')
    rcases (lt_psi_psiY hl hne).mp h1 with h | ⟨-, -, h | h | h | h⟩
    · exact h h2
    · exact Lt.asymmY hw hπF h2 (coll_psiY hw π hπF h.2.2.2 hπρ)
    · have haA : Le a A := le_of_ne_gtY haF hAF h.1
      apply h.2
      exact ⟨inC_of_fr_lt haF hρF hy haF hAF hw.psi.Ca (Or.inr hyρ) haA hfa, inC_zero _ _,
        inC_of_fr_lt hρF hρF hy haF hAF hw.psi.Cpi (Or.inr hyρ) haA hfp⟩
    · exact hρπ h.2.1
    · exact not_lt_zero _ h.1

/-- 鎖の不等式：鎖の上の目標への標準形の崩壊 `w` は `Ψ^0_π(c₀) ≤ w[0]` -/
theorem chain_ineq {π A y τ c₀ : Tm} (h : MChain π A y τ c₀) :
    Le A c₀ ∧ (∀ f, f ∈ fr π c₀ → Lt f y) ∧
      ∀ a, WNF (.Psi .zero τ a) → WNF (.Psi .zero π c₀) ∧ Le (.Psi .zero π c₀) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | top hζ hAc hfr => exact ⟨hAc, hfr, fun a hw => fund0_ge_floor hw⟩
  | step hζ _ _ ih =>
    refine ⟨ih.1, ih.2.1, fun a hw => ?_⟩
    obtain ⟨h0, hle⟩ := fund0_ge_floor hw
    obtain ⟨hq', hle'⟩ := ih.2.2 _ h0
    refine ⟨hq', ?_⟩
    have hf0 := fund_wnf h0 WNF.zero
    have hf := fund_wnf hw WNF.zero
    exact le_transY hq' hf0 hf hle' (le_transY hf0 h0 hf (fund_zero_le h0) hle)

/-- 鎖の上の目標への崩壊の引数は `c₀` を越える -/
theorem chain_arg {π A y τ c₀ : Tm} (h : MChain π A y τ c₀) :
    ∀ s a, WNF (.Psi s τ a) → WNF c₀ ∧ Lt c₀ a := by
  induction h with
  | top hζ hAc hfr => exact fun s a hw => ⟨hw.psi.piF.psi.aF, arg_lt_of_psi hw rfl⟩
  | step hζ _ _ ih =>
    intro s a hw
    have hτ := hw.psi.piF
    obtain ⟨h0, h1⟩ := ih _ _ hτ
    exact ⟨h0, lt_transY h0 hτ.psi.aF hw.psi.aF h1 (arg_lt_of_psi hw rfl)⟩

/-- 押し込み：`z` が引数 `g > X` の崩壊 `d = Ψ^s_κ(g)` の閉包 `C(g, d)` に入るなら、鎖の端の引数が `X` 以上のとき、
    `z` は鎖の上の全ての目標の下にある -/
theorem chain_push {π A y X z : Tm} (hyF : WNF y) (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt y (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X)) {τ c₀ : Tm} (h : MChain π A y τ c₀) :
    WNF τ → Lt y τ → Lt τ π → Le X c₀ → Lt z τ := by
  induction h with
  | @top ζ c hζ hAc hfr =>
    intro hτ hyτ hτπ hXc
    rcases hXc with e | hlt
    · subst e
      exact htop ζ hζ hτ
    · exact coll_psiY hτ z hzF (hz ζ π c hτ hlt hyτ hτπ) hzπ
  | @step ζ κ c c₀ hζ hκπ hch ih =>
    intro hτ hyτ hτπ hXc
    have hκF : WNF κ := hτ.psi.piF
    have hyκ : Lt y κ := lt_transY hyF hτ hκF hyτ (lt_psi_targetY hτ)
    have hzκ : Lt z κ := ih hκF hyκ hκπ hXc
    obtain ⟨hc0F, hc0c⟩ := chain_arg hch _ _ hτ
    have hXg : Lt X c := lt_of_le_of_ltY hXF hc0F hτ.psi.aF hXc hc0c
    exact coll_psiY hτ z hzF (hz ζ κ c hτ hXg hyτ hτπ) hzκ

/-- 区間の極小な別の目標の崩壊の 0 番目の下界：`z ≥ w` が引数 `> X` の崩壊の閉包に入り、
    `(A, X)` の元 `c`（前線は `y` 未満）が `A ∈ D(c)` を満たすなら、`y ≤ w[0]` -/
theorem other_lb {π A ρ a X z : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi .zero π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi .zero π A) (.Psi .zero ρ a))
    (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π) (hwz : Le (.Psi .zero ρ a) z)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X))
    (hT : ∀ c, WNF c → Lt A c → Lt c X → (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → DescT A c) :
    Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hρF := hw.psi.piF
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt hy hw hρπ h1 h2 hmin
  obtain ⟨c₀, hch⟩ := chain_of_min hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨hAc, hfr, hineq⟩ := chain_ineq hch
  obtain ⟨hq, hle⟩ := hineq a hw
  obtain ⟨hc0F, hc0a⟩ := chain_arg hch _ _ hw
  have hf := fund_wnf hw WNF.zero
  -- `c₀ < X`
  have hc0X : Lt c₀ X := by
    refine Classical.byContradiction fun hn => ?_
    have hXc : Le X c₀ := le_of_not_ltY hc0F hXF hn
    have hzρ := chain_push hy hXF hzF hzπ hz htop hch hρF hyρ hρπ' hXc
    have hXa : Lt X a := lt_of_le_of_ltY hXF hc0F hw.psi.aF hXc hc0a
    have hzw : Lt z (.Psi .zero ρ a) := coll_psiY hw z hzF (hz .zero ρ a hw hXa h1 h2) hzρ
    exact not_lt_of_leY hw hzF hwz hzw
  -- `y ≤ Ψ^0_π(c₀)`
  have hyq : Le (.Psi .zero π A) (.Psi .zero π c₀) := by
    rcases hAc with e | hlt
    · rw [e]
      exact Or.inl rfl
    · exact le_psi_of_descT_gen hy ⟨c₀, hc0F⟩ hq (hT c₀ hc0F hlt hc0X hfr)
  exact le_transY hy hq hf hyq hle

/-- 一般の目標の崩壊の列の区間の下界：`t = Ψ^0_π(X)`、`t[n] = Ψ^0_π(A)`。`(A, X)` の元 `c`（前線は `t[n]` 未満）が
    全て `A ∈ D(c)` を満たせば `LBI t[n] t[n+1]`（同じ目標の極小な崩壊は z 側、別の目標の極小な崩壊は鎖と押し込み） -/
theorem lbi_psi_of_tside {π X A : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (n : Nat) (hy : (info (.Psi .zero π X)).seq.nat n = .Psi .zero π A)
    (hT : ∀ c, WNF c → Lt A c → Lt c X → (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → DescT A c) :
    LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hG n).1
  have hyt : Lt (.Psi .zero π A) (.Psi .zero π X) := hy ▸ (hG n).2.1
  have hy'F := (hG (n + 1)).1
  have hy't := (hG (n + 1)).2.1
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hAF := hyF.psi.aF
  have htπ := lt_psi_targetY ht
  have hy'π : Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) π := lt_transY hy'F ht hπF hy't htπ
  -- `X` の前線は `t[n]` 未満（隙間）
  have hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A) := fun f hf => by
    have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hy] at this
  -- `A < X`
  have hAX : Lt A X := by
    rcases triY hAF hXF with h | h | h
    · exact h
    · rw [h] at hyt; exact absurd hyt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hyF h hgapX) (Lt.asymmY hyF ht hyt)
  -- `t[n+1]` は引数が `X` を越える崩壊の閉包に入る（`t` の閉包と列の上界）
  have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC ((info (.Psi .zero π X)).seq.nat (n + 1)) g (.Psi s κ g) = true := by
    intro s κ g hdF hXg hyd hdπ
    have hgF := hdF.psi.aF
    have hπC : inC π g (.Psi s κ g) = true :=
      inC_of_fr_lt hπF hπF hdF hAF hgF hyF.psi.Cpi (Or.inr hdπ) (Or.inr (lt_transY hAF hXF hgF hAX hXg))
        fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2t hyF f hf) hyd
    have hXC : inC X g (.Psi s κ g) = true :=
      inC_of_fr_lt hXF hπF hdF hXF hgF ht.psi.Ca (Or.inr hdπ) (Or.inr hXg)
        fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hdF (hgapX f hf) hyd
    have htC : inC (.Psi .zero π X) g (.Psi s κ g) = true :=
      inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hXC, hXg⟩)
    exact hI.1.ub g (.Psi s κ g) (n + 1) hgF hdF htC
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) (.Psi ζ π X) := by
    intro ζ _ hζF
    by_cases hζ : ζ = .zero
    · subst hζ
      exact hy't
    · exact lt_transY hy'F ht hζF hy't (psi0_lt_idx ht hζF hζ)
  refine lbi_psi_of_desc ht hd n hy hy'π (fun W hw h1 h2 hmin => ?_)
    (fun ρ a hw hρπ h1 h2 hmin => other_lb hyF hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hXF hy'F
      hy'π h2 hz htop hT)
  -- 同じ目標の極小な崩壊：`W ∈ (A, X)`
  have hWF := hw.psi.aF
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
    hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
  have hAW : Lt A W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
  have hwt : Lt (.Psi .zero π W) (.Psi .zero π X) := lt_of_le_of_ltY hw hy'F ht h2 hy't
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at hwt; exact absurd hwt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hw
        (hgapX f hf) h1) (Lt.asymmY hw ht hwt)
  exact (hT W hWF hAW hWX hfrW).of_ne fun e => by rw [e] at hAW; exact Lt.irrefl _ hAW

/-! ### 素の近似の列（一般の目標） -/

/-- 素の近似の列の列の側：`(pre ⊕ R[m], X)` の元は `pre ⊕ R[m]` を降下列に持つ -/
theorem tside_plain {X : Tm} (hXF : WNF X) {pre : List Tm} {R : Tm}
    (hsum : summands X = pre ++ [R]) (hdR : dom R = .omega)
    (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1))) (m : Nat) :
    ∀ c, WNF c → Lt (oadd (ofSummands pre) ((info R).seq.nat m)) c → Lt c X →
      DescT (oadd (ofSummands pre) ((info R).seq.nat m)) c := by
  intro c hcF h1 h2
  have hN : NFL (pre ++ [R]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hRN := hN.1 R (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hU := (seqI_dom_nat hRN.1 hdR).1
  have hxF := (hU.good m).1
  have hxR := (hU.good m).2.1
  have hXe := eq_oadd_last hXF hsum
  rw [hXe] at h2
  obtain ⟨c', hc'F, hxc', hc'R, hce, hge⟩ := between_pre hN hxF hxR hcF (Or.inr h1) h2
  have hxc : Lt ((info R).seq.nat m) c' := by
    rcases hxc' with e | h
    · rw [hce, ← e] at h1; exact absurd h1 (Lt.irrefl _)
    · exact h
  have hD := desc_of_chain hRN.1 hdR hLR m c' hc'F hxc hc'R
  rw [hce]
  exact desc_oadd_pre hpreN hD hc'F hge

/-- 素の近似の列（`t[n] = Ψ^0_π(pre ⊕ R[n+j])`、目標は一般）の隣り合う項の区間の下界 -/
theorem lbi_plain_gen {π X : Tm} (ht : WNF (.Psi .zero π X)) {pre : List Tm} {R : Tm}
    (hsum : summands X = pre ++ [R]) (hdR : dom R = .omega)
    (hLR : ∀ m, LBI ((info R).seq.nat m) ((info R).seq.nat (m + 1))) (j : Nat)
    (hd : dom (.Psi .zero π X) = .omega)
    (hs : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) ((info R).seq.nat (n + j)))) (n : Nat) :
    LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
  lbi_psi_of_tside ht hd n (hs n) fun c hcF h1 h2 _ => tside_plain ht.psi.aF hsum hdR hLR (n + j) c hcF h1 h2

/-! ### 鎖の端の `mcanon` による下界 -/

/-- 底の列の 0 番目は `mcanon` 以上で、`mcanon` は `Ψ^0_κ(c)` 以上 -/
theorem base_canon {ζ κ c : Tm} (hb : WNF (.Psi .zero (.Psi ζ κ c) (sc c))) :
    WNF (mcanon (.Psi ζ κ c) κ c ζ) ∧ Le (.Psi .zero κ c) (mcanon (.Psi ζ κ c) κ c ζ) ∧
      Le (mcanon (.Psi ζ κ c) κ c ζ) (fund (.Psi .zero (.Psi ζ κ c) (sc c)) .zero) := by
  have hρ := hb.psi.piF
  have hζ0 : ζ ≠ .zero := by
    rcases hb.psi.tgt with ⟨c', e, -⟩ | ⟨n, p', e⟩ | ⟨ζ', κ', b, e, h⟩
    · cases e
    · cases e
    · cases e
      exact h
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ c) (sc c)) → u ≠ .Psi .zero (.Psi ζ κ c) (sc c) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (hb.of_mem_subs hu)
  have C := mctx_chain (X := sc c) hb (.refl _)
  obtain ⟨-, hSμ, hμs⟩ := psi_parts hIH (.refl _)
  obtain ⟨hcanF, hcanle⟩ := mcanon_ge C hζ0 hSμ hμs
  refine ⟨hcanF, hcanle, ?_⟩
  have hcF := hρ.psi.aF
  have hs : isSucc (sc c) = true := isSucc_succT c
  have hv : validR (.Psi ζ κ c) (pred (sc c)) = false := by
    show validR (.Psi ζ κ c) (pred (succT c)) = false
    rw [pred_succT hcF]
    unfold validR
    simp only [argR?]
    exact Bool.eq_false_iff.mpr fun h => Lt.irrefl _ (ltB_iff.mp h)
  have hfl := cs_floor hb hs hv
  have hd := dom_psi0_ne hb
  have hmem := inSeq_first hb hd.1 hd.2
  have e1 : (info (.Psi .zero (.Psi ζ κ c) (sc c))).seq = cs (.Psi ζ κ c) (sc c) := by simp [info, cs]
  rw [e1, hfl] at hmem
  obtain ⟨-, hle⟩ := floor_psi_canon hb _ hmem
  rw [fund_psi0_first hb, hfl]
  exact hle

/-- `ρ = Ψ^ζ_κ(c)` への標準形の崩壊 `w` は `mcanon(ρ) ≤ w[0]` -/
theorem mcanon_le_fund0 {ζ κ c a : Tm} (hw : WNF (.Psi .zero (.Psi ζ κ c) a)) :
    WNF (mcanon (.Psi ζ κ c) κ c ζ) ∧
      Le (mcanon (.Psi ζ κ c) κ c ζ) (fund (.Psi .zero (.Psi ζ κ c) a) .zero) := by
  have hρ := hw.psi.piF
  have hζ0 : ζ ≠ .zero := by
    rcases hw.psi.tgt with ⟨c', e, -⟩ | ⟨n, p', e⟩ | ⟨ζ', κ', b, e, h⟩
    · cases e
    · cases e
    · cases e
      exact h
  have hb := wnf_base_psi hρ hζ0
  obtain ⟨hcanF, -, hcanb⟩ := base_canon hb
  refine ⟨hcanF, ?_⟩
  have hb0F := fund_wnf hb WNF.zero
  have hcanlt : Lt (mcanon (.Psi ζ κ c) κ c ζ) (.Psi .zero (.Psi ζ κ c) (sc c)) :=
    lt_of_le_of_ltY hcanF hb0F hb hcanb (fund_zero_lt hb (by intro e; cases e))
  have hf := fund_wnf hw WNF.zero
  have haF := hw.psi.aF
  have hcF := hρ.psi.aF
  have hca : Lt c a := arg_lt_of_psi hw rfl
  have ha0 : a ≠ .zero := ne_zero_of_lt hca
  -- 有効な `V` について `base ρ ≤ Ψ^0_ρ(V)`
  have hbase : ∀ V, WNF (.Psi .zero (.Psi ζ κ c) V) →
      Le (.Psi .zero (.Psi ζ κ c) (sc c)) (.Psi .zero (.Psi ζ κ c) V) := by
    intro V hq
    have hcV : Lt c V := arg_lt_of_psi hq rfl
    have hscV : Le (sc c) V := succT_le_of_lt hcF hq.psi.aF hcV
    refine le_psi_of_inC hb hq hscV ?_
    have hρC : inC (.Psi ζ κ c) V (.Psi .zero (.Psi ζ κ c) V) = true :=
      inC_tgt_of_k2t hq fun v hv => FWOrder.k2t hq v hv
    rcases inC_psi_iff.mp hρC with h' | ⟨-, -, h3, -⟩
    · exact absurd h' (Lt.asymmY hq hρ (lt_psi_targetY hq))
    · exact inC_succT h3
  by_cases hs : isSucc a = true
  · by_cases hv : validR (.Psi ζ κ c) (pred a) = true
    · obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
      exact le_transY hcanF hq hf (Or.inr (lt_of_lt_of_leY hcanF hb hq hcanlt (hbase _ hq))) hle
    · -- 底：`a = c + 1`
      have hpF := wnf_pred haF
      have hnc : ¬ Lt c (pred a) := fun h => hv (by
        unfold validR
        exact ltB_iff.mpr h)
      have h3 : Le c (pred a) := le_of_lt_succT hcF hpF (by rw [succT_pred haF hs]; exact hca)
      have hce : c = pred a := h3.resolve_right hnc
      have hae : a = sc c := by rw [hce]; exact (succT_pred haF hs).symm
      subst hae
      exact hcanb
  · -- 極限
    have hm := mkApp_plain_ne_none haF ha0 hw.psi (ceil := .Psi ζ κ c) (r := lastS (info a).sums)
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp hm
    obtain ⟨hs0F, A', hA'⟩ := plain_first_wnf hw ha0 hs hs0
    have hle := plain_le_first hw ha0 hs hs0
    rw [hA'] at hs0F hle
    exact le_transY hcanF hs0F hf (Or.inr (lt_of_lt_of_leY hcanF hb hs0F hcanlt (hbase _ hs0F))) hle

/-- 鎖の不等式（`mcanon` 版）：鎖の上の目標への標準形の崩壊 `w` は、鎖の端の節点 `κ* = Ψ^ζ_π(c₀)` について
    `mcanon(κ*) ≤ w[0]` -/
theorem chain_canon {π A y τ c₀ : Tm} (h : MChain π A y τ c₀) :
    ∃ ζ, ζ ≠ .zero ∧ ∀ a, WNF (.Psi .zero τ a) →
      WNF (.Psi ζ π c₀) ∧ WNF (mcanon (.Psi ζ π c₀) π c₀ ζ) ∧
        Le (mcanon (.Psi ζ π c₀) π c₀ ζ) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | @top ζ c hζ hAc hfr =>
    exact ⟨ζ, hζ, fun a hw => ⟨hw.psi.piF, (mcanon_le_fund0 hw).1, (mcanon_le_fund0 hw).2⟩⟩
  | step hζ _ _ ih =>
    obtain ⟨ζ, hζ', ih⟩ := ih
    refine ⟨ζ, hζ', fun a hw => ?_⟩
    obtain ⟨h0, hle⟩ := fund0_ge_floor hw
    obtain ⟨hk, hcanF, hle'⟩ := ih _ h0
    refine ⟨hk, hcanF, ?_⟩
    have hf0 := fund_wnf h0 WNF.zero
    have hf := fund_wnf hw WNF.zero
    exact le_transY hcanF hf0 hf hle' (le_transY hf0 h0 hf (fund_zero_le h0) hle)

/-- 区間の極小な別の目標の崩壊の 0 番目の下界（`mcanon` 版）：鎖の端の節点 `Ψ^ζ_π(c)`（`c ∈ [A, X)`）について
    `y ≤ mcanon` なら `y ≤ w[0]` -/
theorem other_lb2 {π A ρ a X z : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi .zero π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi .zero π A) (.Psi .zero ρ a))
    (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π) (hwz : Le (.Psi .zero ρ a) z)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X))
    (hM : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ)) :
    Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hρF := hw.psi.piF
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt hy hw hρπ h1 h2 hmin
  obtain ⟨c₀, hch⟩ := chain_of_min hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨hAc, hfr, -⟩ := chain_ineq hch
  obtain ⟨ζ, hζ, hcan⟩ := chain_canon hch
  obtain ⟨hk, hcanF, hle⟩ := hcan a hw
  obtain ⟨hc0F, hc0a⟩ := chain_arg hch _ _ hw
  have hf := fund_wnf hw WNF.zero
  have hc0X : Lt c₀ X := by
    refine Classical.byContradiction fun hn => ?_
    have hXc : Le X c₀ := le_of_not_ltY hc0F hXF hn
    have hzρ := chain_push hy hXF hzF hzπ hz htop hch hρF hyρ hρπ' hXc
    have hXa : Lt X a := lt_of_le_of_ltY hXF hc0F hw.psi.aF hXc hc0a
    have hzw : Lt z (.Psi .zero ρ a) := coll_psiY hw z hzF (hz .zero ρ a hw hXa h1 h2) hzρ
    exact not_lt_of_leY hw hzF hwz hzw
  exact le_transY hy hcanF hf (hM ζ c₀ hk hζ hAc hc0X hfr) hle

/-- 素の近似などの列の義務：`A ∈ D(c)` から `y ≤ mcanon(Ψ^ζ_π(c))` -/
theorem le_mcanon_of_desc {π A ζ c : Tm} (hy : WNF (.Psi .zero π A)) (hk : WNF (.Psi ζ π c)) (hζ : ζ ≠ .zero)
    (hAc : Le A c) (hD : Lt A c → DescT A c) :
    Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ) := by
  have hb := wnf_base_psi hk hζ
  obtain ⟨hcanF, h0le, -⟩ := base_canon hb
  have hq : WNF (.Psi .zero π c) := (mctx_chain (X := sc c) hb (.refl _)).hw0
  have hyq : Le (.Psi .zero π A) (.Psi .zero π c) := by
    rcases hAc with e | hlt
    · rw [e]
      exact Or.inl rfl
    · exact le_psi_of_descT_gen hy ⟨c, hk.psi.aF⟩ hq (hD hlt)
  exact le_transY hy hq hcanF hyq h0le

/-- 列の文脈での別の目標の極小な崩壊の下界：鎖の端の節点 `Ψ^ζ_π(c)`（`c ∈ [A, X)`）について `t[n] ≤ mcanon` なら
    `t[n] ≤ w[0]`（`t[n+1]` の閉包の性質は列の上界から） -/
theorem other_of_hM {π X A : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (n : Nat) (hy : (info (.Psi .zero π X)).seq.nat n = .Psi .zero π A)
    (hM : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ)) :
    ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ π → Lt (.Psi .zero π A) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) ((info (.Psi .zero π X)).seq.nat (n + 1)) →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero π A)) →
      Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hyF : WNF (.Psi .zero π A) := hy ▸ (hG n).1
  have hyt : Lt (.Psi .zero π A) (.Psi .zero π X) := hy ▸ (hG n).2.1
  have hy'F := (hG (n + 1)).1
  have hy't := (hG (n + 1)).2.1
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hAF := hyF.psi.aF
  have htπ := lt_psi_targetY ht
  have hy'π : Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) π := lt_transY hy'F ht hπF hy't htπ
  have hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A) := fun f hf => by
    have hfs : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hf).1
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hf
    have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
    have := hI.2 n f hfs hne hft
    rwa [hy] at this
  have hAX : Lt A X := by
    rcases triY hAF hXF with h | h | h
    · exact h
    · rw [h] at hyt; exact absurd hyt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg ht hyF h hgapX) (Lt.asymmY hyF ht hyt)
  have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC ((info (.Psi .zero π X)).seq.nat (n + 1)) g (.Psi s κ g) = true := by
    intro s κ g hdF hXg hyd hdπ
    have hgF := hdF.psi.aF
    have hπC : inC π g (.Psi s κ g) = true :=
      inC_of_fr_lt hπF hπF hdF hAF hgF hyF.psi.Cpi (Or.inr hdπ) (Or.inr (lt_transY hAF hXF hgF hAX hXg))
        fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2t hyF f hf) hyd
    have hXC : inC X g (.Psi s κ g) = true :=
      inC_of_fr_lt hXF hπF hdF hXF hgF ht.psi.Ca (Or.inr hdπ) (Or.inr hXg)
        fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hdF (hgapX f hf) hyd
    have htC : inC (.Psi .zero π X) g (.Psi s κ g) = true :=
      inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hXC, hXg⟩)
    exact hI.1.ub g (.Psi s κ g) (n + 1) hgF hdF htC
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt ((info (.Psi .zero π X)).seq.nat (n + 1)) (.Psi ζ π X) := by
    intro ζ _ hζF
    by_cases hζ : ζ = .zero
    · subst hζ
      exact hy't
    · exact lt_transY hy'F ht hζF hy't (psi0_lt_idx ht hζF hζ)
  exact fun ρ a hw hρπ h1 h2 hmin =>
    other_lb2 hyF hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hXF hy'F hy'π h2 hz htop hM

end RTKA.Fund
