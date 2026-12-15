import Compact.FS.LadDeadSeed

/-! 見える元だけの下界。

崩壊の区間の下界 `LBI Ψ^0_π(A) Ψ^0_π(A')` を、引数の区間 `(A, A']` の全ての元ではなく、
`π` で崩壊したときに `Ψ^0_π(A)` より上に見える元（`WNF (Ψ^ζ_π c)`、前線が `Ψ^0_π(A)` 未満）
についての降下列の性質だけから導く。 -/

namespace RTKA.Fund

open Tm W

/-- 鎖の不等式に、目標が鎖の頂点以下であることを添えたもの -/
theorem chain_canon_top {π A y τ c₀ : Tm} (h : MChain π A y τ c₀) :
    ∃ ζ, ζ ≠ .zero ∧ (WNF τ → WNF (.Psi ζ π c₀) ∧ Le τ (.Psi ζ π c₀)) ∧ ∀ a, WNF (.Psi .zero τ a) →
      WNF (.Psi ζ π c₀) ∧ WNF (mcanon (.Psi ζ π c₀) π c₀ ζ) ∧
        Le (mcanon (.Psi ζ π c₀) π c₀ ζ) (fund (.Psi .zero τ a) .zero) := by
  induction h with
  | @top ζ c hζ hAc hfr =>
    exact ⟨ζ, hζ, fun hτ => ⟨hτ, Or.inl rfl⟩,
      fun a hw => ⟨hw.psi.piF, (mcanon_le_fund0 hw).1, (mcanon_le_fund0 hw).2⟩⟩
  | step hζ _ _ ih =>
    obtain ⟨ζ, hζ', itop, ih⟩ := ih
    refine ⟨ζ, hζ', fun hτ => ?_, fun a hw => ?_⟩
    · have hκF := hτ.psi.piF
      obtain ⟨htF, hle⟩ := itop hκF
      exact ⟨htF, le_transY hτ hκF htF (Or.inr (lt_psi_targetY hτ)) hle⟩
    · obtain ⟨h0, hle⟩ := fund0_ge_floor hw
      obtain ⟨hk, hcanF, hle'⟩ := ih _ h0
      refine ⟨hk, hcanF, ?_⟩
      have hf0 := fund_wnf h0 WNF.zero
      have hf := fund_wnf hw WNF.zero
      exact le_transY hcanF hf0 hf hle' (le_transY hf0 h0 hf (fund_zero_le h0) hle)

/-- `other_lb2` の見える版：`hM` は `Ψ^0_π(A) < Ψ^ζ_π(c)` の節点だけでよい -/
theorem other_lb2_vis {π A ρ a X z : Tm} (hy : WNF (.Psi .zero π A)) (hw : WNF (.Psi .zero ρ a)) (hρπ : ρ ≠ π)
    (h1 : Lt (.Psi .zero π A) (.Psi .zero ρ a)) (h2 : Lt (.Psi .zero ρ a) π)
    (hmin : MinOver (.Psi .zero π A) (.Psi .zero ρ a))
    (hXF : WNF X) (hzF : WNF z) (hzπ : Lt z π) (hwz : Le (.Psi .zero ρ a) z)
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC z g (.Psi s κ g) = true)
    (htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt z (.Psi ζ π X))
    (hM : ∀ ζ c, WNF (.Psi ζ π c) → ζ ≠ .zero → Le A c → Lt c X →
      (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → Lt (.Psi .zero π A) (.Psi ζ π c) →
      Le (.Psi .zero π A) (mcanon (.Psi ζ π c) π c ζ)) :
    Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero) := by
  have hρF := hw.psi.piF
  obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt hy hw hρπ h1 h2 hmin
  obtain ⟨c₀, hch⟩ := chain_of_min hy _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
  obtain ⟨hAc, hfr, -⟩ := chain_ineq hch
  obtain ⟨ζ, hζ, htopc, hcan⟩ := chain_canon_top hch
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
  have hvis : Lt (.Psi .zero π A) (.Psi ζ π c₀) :=
    lt_of_lt_of_leY hy hρF hk hyρ (htopc hρF).2
  exact le_transY hy hcanF hf (hM ζ c₀ hk hζ hAc hc0X hfr hvis) hle

/-- `lbi_coll` の見える版：引数の区間 `(A, A']` の元の降下列は、`π` の前線が `Ψ^0_π(A)` 未満のものだけでよい -/
theorem lbi_coll_vis {π A A' : Tm} (hyF : WNF (.Psi .zero π A)) (hy'F : WNF (.Psi .zero π A'))
    (hAA' : Lt A A') (hfr' : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A))
    (hR : RegLB (.Psi .zero π A) (.Psi .zero π A'))
    (hD : ∀ c, WNF c → Lt A c → Le c A' → (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → DescT A c) :
    LBI (.Psi .zero π A) (.Psi .zero π A') := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hA'F := hy'F.psi.aF
  have hy'π : Lt (.Psi .zero π A') π := lt_psi_targetY hy'F
  have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt A' g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC (.Psi .zero π A') g (.Psi s κ g) = true := by
    intro s κ g hdF hA'g hyd hdπ
    have hgF := hdF.psi.aF
    have hπC : inC π g (.Psi s κ g) = true :=
      inC_of_fr_lt hπF hπF hdF hAF hgF hyF.psi.Cpi (Or.inr hdπ) (Or.inr (lt_transY hAF hA'F hgF hAA' hA'g))
        fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2t hyF f hf) hyd
    have hA'C : inC A' g (.Psi s κ g) = true :=
      inC_of_fr_lt hA'F hπF hdF hA'F hgF hy'F.psi.Ca (Or.inr hdπ) (Or.inr hA'g)
        fun f hf => lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hyF hdF (hfr' f hf) hyd
    exact inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hA'C, hA'g⟩)
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π A') → Lt (.Psi .zero π A') (.Psi ζ π A') :=
    fun ζ hζ hζF => psi0_lt_idx hy'F hζF hζ
  refine lbi_psi_reduce_abs hyF hy'F hy'π hR (fun ρ a hw hρπ h1 h2 hmin => ?_) fun W hw h1 h2 hmin => ?_
  · exact other_lb2_vis hyF hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hA'F hy'F hy'π h2 hz htop
      fun ζ c hk hζ hAc hcA' hfrc _ => le_mcanon_of_desc hyF hk hζ hAc fun hlt =>
        hD c hk.psi.aF hlt (Or.inr hcA') hfrc
  · have hWF := hw.psi.aF
    have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
      hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
    have hAW : Lt A W := by
      rcases triY hAF hWF with h | h | h
      · exact h
      · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
      · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
    have hWA' : Le W A' := by
      refine le_of_not_ltY hA'F hWF fun h => ?_
      have := psi_lt_psi_of_arg hy'F hw h fun f hf =>
        lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hyF hw (hfr' f hf) h1
      exact not_lt_of_leY hw hy'F h2 this
    have hW0 : W ≠ .zero := by
      rintro rfl
      exact not_lt_of_leY hw hyF (le_psi_of_inC hw hyF (zero_le A) (inC_zero _ _)) h1
    exact le_fund_of_desc_gen hyF hw hW0 ((hD W hWF hAW hWA' hfrW).of_ne fun e => by
      rw [e] at hAW; exact Lt.irrefl _ hAW)

/-- `lbi_seq_coll` の見える版 -/
theorem lbi_seq_coll_vis {t π A A' : Tm} (ht : WNF t) (hd : dom t = .omega) (n : Nat)
    (hy : (info t).seq.nat n = .Psi .zero π A) (hy' : (info t).seq.nat (n + 1) = .Psi .zero π A')
    (hAA' : Lt A A') (hfr : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A))
    (hD : ∀ c, WNF c → Lt A c → Le c A' → (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → DescT A c) :
    LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hI := seqI_dom_nat ht hd
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hR : RegLB ((info t).seq.nat n) ((info t).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy, hy'] at hR ⊢
  rw [hy] at hyF
  rw [hy'] at hy'F
  exact lbi_coll_vis hyF hy'F hAA' hfr hR hD

end RTKA.Fund
