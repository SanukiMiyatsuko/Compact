import Compact.FS.LadKeepFr5

/-! 後者の引数で `X - 1` が無効、目標 `Ψ^ζ_κ(γ)` で `ζ` が `1` か後者のとき：
上限 `Ψ^0_κ(γ)`・`Ψ^{ζ-1}_κ(γ)` が目標の前線の最大に勝ち、その前線が `R` の前線を含む。 -/

namespace RTKA.Fund

open Tm W

/-- `x` を上限とする Ψ の段の閉包（`ζ` が `1` か後者）は、`x` を運ぶか、族の閉包か、対角化 -/
theorem mahloSeq_bound_cases (m : Nat) (κ : Tm) (κf : Fam) (ceil γ : Tm) (γs : DL) (ζ : Tm) (ζs : DL)
    (P : Option Tm) (x : Tm) (hx : (ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ))
    (hmo : maxO P x = x) (hγs : DLok γs) (hζs : DLok ζs) (hκf : DLok κf.mdl)
    (hζl : DLlt ceil ζs) (hκl : DLlt ceil κf.mdl)
    (hκF : WNF κ) (hch : Chain ceil κ) (hγF : WNF γ) (hγC : inC γ γ κ = true) (hγe : γs = (info γ).sums) :
    Carries m x (mahloSeq κ κf ceil γ γs ζ ζs P) ∨ mahloSeq κ κf ceil γ γs ζ ζs P = famSeq κf ceil (some x) ∨
      DiagSeed ceil x (mahloSeq κ κf ceil γ γs ζ ζs P) := by
  unfold mahloSeq
  rcases hx with ⟨h1, rfl⟩ | ⟨h1, hs, rfl⟩
  · rw [if_pos h1, hmo]
    exact insertAtM_cases m κ κf ceil _ γ γs hγs hκf hκl hκF hch hγF hγC hγe
  · rw [if_neg h1, if_pos hs]
    split
    · rename_i pre R r eS
      rw [hmo]
      split
      · rename_i s hm
        rcases mkApp_carries_or (m := m) hm (dlok_splitPosD (dlok_dropLast hζs) eS)
          (fun _ => hζl _ (List.dropLast_subset _ (mem_splitPosD eS))) (fun τ h => by simp [Gen.tgt?] at h) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact insertAtM_cases m κ κf ceil _ γ γs hγs hκf hκl hκF hch hγF hγC hγe
    · rw [hmo]; exact insertAtM_cases m κ κf ceil _ γ γs hγs hκf hκl hκF hch hγF hγC hγe

/-- 目標 `Ψ^ζ_κ(γ)`（`ζ` が `1` か後者）の前線の最大は上限 `x` に負け、`x` は標準形 -/
theorem psi_bound_dom {X ζ κ γ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (x : Tm)
    (hx : (ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) :
    WNF x ∧ maxO (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) x = x := by
  have hρ := ht.psi.piF
  have hζF := hρ.psi.xiF
  have C := mctx_chain ht (Chain.refl (.Psi ζ κ γ))
  have hxF : WNF x := by
    rcases hx with ⟨-, rfl⟩ | ⟨h1, hs, rfl⟩
    · exact C.hw0
    · exact C.nfI (wnf_pred hζF) (pred_lt hζF hs) h1 (inC_pred_of hζF C.hμ1) (inC_pred_of hζF C.hμ2)
  refine ⟨hxF, ?_⟩
  cases hm : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
  | none => rfl
  | some p =>
    obtain ⟨-, hpm, -⟩ := maxL_frt ht hm
    have hlt : Lt p x := by
      rcases hx with ⟨h1, rfl⟩ | ⟨h1, hs, rfl⟩
      · rcases fr_cover hρ hpm with h | h | h
        · rw [h1] at h; simp [fr] at h
        · exact FWOrder.k2t hxF p h
        · exact FWOrder.k2 hxF p h
      · rcases fr_cover hρ hpm with h | h | h
        · have e' : fr κ ζ = fr κ (pred ζ) := by
            have := fr_succT κ (pred ζ)
            rwa [succT_pred hζF hs] at this
          rw [e'] at h
          exact FWOrder.k2s hxF p h
        · exact FWOrder.k2t hxF p h
        · exact FWOrder.k2 hxF p h
    simp [maxO, ltB_iff.mpr hlt]

/-- 目標 `Ψ^ζ_κ(γ)`・引数 `γ + 1` の前線は上限 `x` の前線に入る -/
theorem fr_R_psi_bound {m : Nat} {ζ κ γ x : Tm} (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m)) (hm : 1 ≤ m) (hxF : WNF x)
    (hx : (ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) :
    ∀ f, f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) (succT γ)) → f ∈ fr (.K m) x := by
  have hπF := hRF.psi.piF
  have hζF := hπF.psi.xiF
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := not_lt_K_of_lev hm hπF (by simpa [lev] using hlR)
  intro f hf
  have hf' : f ∈ fr (.K m) ζ ∨ f ∈ fr (.K m) κ ∨ f ∈ fr (.K m) γ := by
    rcases (mem_fr_psi0_K hRK).mp hf with h | h
    · exact (mem_fr_psi_K hπK).mp h
    · rw [fr_succT] at h; exact Or.inr (Or.inr h)
  rcases hx with ⟨h1, rfl⟩ | ⟨h1, hs, rfl⟩
  · have hxK : ¬ Lt (.Psi .zero κ γ) (.K m) := not_lt_K_of_lev hm hxF (by simpa [lev] using hlR)
    rcases hf' with h | h | h
    · rw [h1] at h; simp [fr] at h
    · exact (mem_fr_psi_K hxK).mpr (Or.inr (Or.inl h))
    · exact (mem_fr_psi_K hxK).mpr (Or.inr (Or.inr h))
  · have hxK : ¬ Lt (.Psi (pred ζ) κ γ) (.K m) := not_lt_K_of_lev hm hxF (by simpa [lev] using hlR)
    rcases hf' with h | h | h
    · rw [← succT_pred hζF hs, fr_succT] at h
      exact (mem_fr_psi_K hxK).mpr (Or.inl h)
    · exact (mem_fr_psi_K hxK).mpr (Or.inr (Or.inl h))
    · exact (mem_fr_psi_K hxK).mpr (Or.inr (Or.inr h))

/-- 葉：`LostFrPsiRest15` で、後者の引数・`X - 1` 無効・目標 Ψ の `ζ` が `1` か後者では、
上限 `x` を種とする次の段の族の閉包か対角化 -/
def LostFrPsiRest16 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagSeed π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagSeed π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some x) ∨
          DiagSeed π x (info (.Psi .zero π X)).seq)) →
    KeptOr m π X

theorem rest15_of_rest16 (h : LostFrPsiRest16) : LostFrPsiRest15 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5
  by_cases hC : isSucc X = true ∧ validR π (pred X) = false ∧ ∃ ζ κ γ, π = .Psi ζ κ γ ∧
      (ζ = .one ∨ (ζ ≠ .one ∧ isSucc ζ = true))
  · obtain ⟨hs, hv, ζ, κ, γ, rfl, hζ⟩ := hC
    have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
    have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
    obtain ⟨x, hx⟩ : ∃ x : Tm, (ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ) := by
      rcases hζ with h1 | ⟨h1, hs'⟩
      · exact ⟨_, Or.inl ⟨h1, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨h1, hs', rfl⟩⟩
    obtain ⟨hxF, hmo⟩ := psi_bound_dom hRF x hx
    have e : (info (.Psi .zero (.Psi ζ κ γ) X)).seq =
        mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums
          (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) := by
      rw [info_seq_psi0, cs_fam hRF hs hv, info_fam_psi]; unfold famSeq; rfl
    rcases mahloSeq_bound_cases m κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums _ x hx hmo
      (dlok_info γ hRF.psi.piF.psi.aF) (dlok_info ζ hRF.psi.piF.psi.xiF) (dlok_mdl (famDL_info κ hRF.psi.piF.psi.piF))
      (dllt_sums (by simp only [Tm.size]; omega)) (dllt_mdl (by simp only [Tm.size]; omega))
      hRF.psi.piF.psi.piF (Chain.step (Chain.refl κ)) hRF.psi.piF.psi.aF hRF.psi.piF.psi.Ca rfl
      with hc | hc | hc
    · rw [← e] at hc
      subst hXe
      exact Or.inl <| keptFr_of_carries hd hR0 hc (fr_R_psi_bound hRF hRK hm hxF hx)
    · rw [← e] at hc
      exact h m _ X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 fun _ _ ζ' κ' γ' e' => by
        cases e'; exact Or.inr ⟨x, hxF, hx, Or.inl hc⟩
    · rw [← e] at hc
      exact h m _ X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 fun _ _ ζ' κ' γ' e' => by
        cases e'; exact Or.inr ⟨x, hxF, hx, Or.inr hc⟩
  · refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 fun hs hv ζ κ γ e => Or.inl ?_
    have : ¬ (ζ = .one ∨ (ζ ≠ .one ∧ isSucc ζ = true)) := fun hq => hC ⟨hs, hv, ζ, κ, γ, e, hq⟩
    exact ⟨fun e' => this (Or.inl e'), fun e' => this (Or.inr ⟨fun e'' => this (Or.inl e''), e'⟩)⟩

theorem ladderLB_of_leaves127 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest16) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves126 hI hD hS hSA hSD hSI hFL (rest15_of_rest16 hLP) hFM

end RTKA.Fund
