import Compact.FS.LadDeadXi

/-! 外の種（目標が異なる種）を持つ ψ0 の列のための、見える元の降下。 -/

namespace RTKA.Fund

open Tm W

/-- `lbi_coll` の見える版（見えることを降下の仮定に渡す）：引数の区間 `(A, A']` の元の降下列は、`π` の前線が `Ψ^0_π(A)` 未満のものだけでよい -/
theorem lbi_coll_vis2 {π A A' : Tm} (hyF : WNF (.Psi .zero π A)) (hy'F : WNF (.Psi .zero π A'))
    (hAA' : Lt A A') (hfr' : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A))
    (hR : RegLB (.Psi .zero π A) (.Psi .zero π A'))
    (hD : ∀ c, WNF c → Lt A c → Le c A' → (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) →
      (∃ ζ, WNF (.Psi ζ π c) ∧ Lt (.Psi .zero π A) (.Psi ζ π c)) → DescT A c) :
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
      fun ζ c hk hζ hAc hcA' hfrc hv => le_mcanon_of_desc hyF hk hζ hAc fun hlt =>
        hD c hk.psi.aF hlt (Or.inr hcA') hfrc ⟨ζ, hk, hv⟩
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
    exact le_fund_of_desc_gen hyF hw hW0 ((hD W hWF hAW hWA' hfrW ⟨.zero, hw, h1⟩).of_ne fun e => by
      rw [e] at hAW; exact Lt.irrefl _ hAW)

/-- `lbi_seq_coll` の見える版（見えることを降下の仮定に渡す） -/
theorem lbi_seq_coll_vis2 {t π A A' : Tm} (ht : WNF t) (hd : dom t = .omega) (n : Nat)
    (hy : (info t).seq.nat n = .Psi .zero π A) (hy' : (info t).seq.nat (n + 1) = .Psi .zero π A')
    (hAA' : Lt A A') (hfr : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A))
    (hD : ∀ c, WNF c → Lt A c → Le c A' → (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) →
      (∃ ζ, WNF (.Psi ζ π c) ∧ Lt (.Psi .zero π A) (.Psi ζ π c)) → DescT A c) :
    LBI ((info t).seq.nat n) ((info t).seq.nat (n + 1)) := by
  have hI := seqI_dom_nat ht hd
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hR : RegLB ((info t).seq.nat n) ((info t).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy, hy'] at hR ⊢
  rw [hy] at hyF
  rw [hy'] at hy'F
  exact lbi_coll_vis2 hyF hy'F hAA' hfr hR hD

end RTKA.Fund
