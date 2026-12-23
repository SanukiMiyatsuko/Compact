import Compact.FS.LadKeepFr68

/-!
# 前線の保存（69）：添字の生成の列の形、床で列の 0 番目が Ψ^I_κ(γ - 1) なら前線は保たれる
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 添字の生成の `app` の各項は `0` か `Ψ^I_κ(Y)` -/
theorem nat_app_idx_form {τ κ Y R P c : Tm} {pre : List Tm} {r : SeqD} (k : Nat) :
    (SeqD.app τ (.idx κ Y) pre R r P c).nat k = .zero ∨
      ∃ I, (SeqD.app τ (.idx κ Y) pre R r P c).nat k = .Psi I κ Y := by
  unfold SeqD.nat
  cases r.dom with
  | big σ =>
    simp only []
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  | zero => exact Or.inr ⟨_, rfl⟩
  | one => exact Or.inr ⟨_, rfl⟩
  | omega => exact Or.inr ⟨_, rfl⟩

/-- 床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ + 1)`（`γ` 後者）で、列の 0 番目が `Ψ^I_κ(γ - 1)` で `ζ` の前線を含むなら前線は保たれる -/
theorem keptFr_idx_pred {m : Nat} {ζ κ γ I : Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hγs : isSucc γ = true)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) (.K m))
    (h0 : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0 = .Psi I κ (pred γ))
    (hζ0 : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0)) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
  have hπF := hRF.psi.piF
  have hγF : WNF γ := hπF.psi.aF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have e : succT (pred γ) = γ := succT_pred hγF hγs
  intro f hf
  have hR0' := hR0
  rw [h0] at hR0'
  have hγ0 : f ∈ fr (.K m) γ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) := by
    intro h
    rw [h0]
    refine (mem_fr_psi_K hR0').mpr (Or.inr (Or.inr ?_))
    rw [← e, fr_succT] at h; exact h
  rcases (mem_fr_psi0_K hRK).mp hf with h | h
  · rcases (mem_fr_psi_K hπK).mp h with h | h | h
    · exact hζ0 f h
    · rw [h0]; exact (mem_fr_psi_K hR0').mpr (Or.inr (Or.inl h))
    · exact hγ0 h
  · rw [fr_succT] at h; exact hγ0 h

end RTKA.Fund
