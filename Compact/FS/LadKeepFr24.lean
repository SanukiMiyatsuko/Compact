import Compact.FS.LadKeepFr23

/-! 共終数 `K_n` の項：`L[ξ]` は `L` と `ξ` の前線を持つ（最も内側の正則項は `K_n` で前線がない）。 -/

namespace RTKA.Fund

open Tm W

/-- 共終数 `K_n` の項の `ξ` 番目は、`L` と `ξ` の前線を持つ -/
def BigKeepKAt (L : Tm) : Prop :=
  ∀ (m n : Nat) (ξ : Tm), 1 ≤ m → WNF L → dom L = .big (.K n) → Lt (.K m) (.K n) → WNF ξ → Lt ξ (.K n) →
    ∀ f, (f ∈ fr (.K m) L ∨ f ∈ fr (.K m) ξ) → f ∈ fr (.K m) ((info L).seq.big ξ)

theorem bigKeepK_K (n' : Nat) : BigKeepKAt (.K n') := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  show f ∈ fr (.K m) (oadd (base (.K n')) ξ)
  rcases hf with hf | hf
  · simp [fr] at hf
  · exact fr_oadd_of_right (wnf_base_K n') hξF hf

theorem bigKeepK_plus {a b : Tm} (hIH : BigKeepKAt b) : BigKeepKAt (.plus a b) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  obtain ⟨ha, hb, hap, hb0⟩ := hLF.plus
  have hdb : dom b = .big (.K n) := hd
  obtain ⟨hyF, hyb⟩ := (seqI_dom_big hb hdb).1.good.1 ξ hξF hξ
  show f ∈ fr (.K m) (oadd a ((info b).seq.big ξ))
  have hfb : ∀ f, (f ∈ fr (.K m) b ∨ f ∈ fr (.K m) ξ) → f ∈ fr (.K m) (oadd a ((info b).seq.big ξ)) :=
    fun f h => fr_oadd_of_right ha hyF (hIH m n ξ hm hb hdb hKn hξF hξ f h)
  rcases hf with hf | hf
  · rw [fr, List.mem_append] at hf
    rcases hf with hf | hf
    · refine fr_oadd_of_left ha hyF ?_ hf
      intro s h' r hs e
      rw [summands_principal hap, List.mem_singleton] at hs
      subst hs
      have hhm := (nfl_summands hyF).1 h' (by rw [e]; exact List.mem_cons_self)
      have hhb : Lt h' b := lt_of_le_of_ltY hhm.1 hyF hb (summand_le hyF (by rw [e]; exact List.mem_cons_self)) hyb
      apply le_leB
      cases b with
      | zero => exact absurd rfl hb0
      | plus b1 b2 =>
        have h1 : Le h' b1 := (lt_prin_plus_iffY hhm.1 hhm.2 hb).mp hhb
        have h2 : Le b1 s := le_of_ne_gtY hb.plus.1 ha (WNF.plus_head hLF (by rw [summands_plus]))
        exact le_transY hhm.1 hb.plus.1 ha h1 h2
      | _ =>
        have h2 : Le _ s := le_of_ne_gtY hb ha (WNF.plus_head hLF (rest := []) rfl)
        exact Or.inr (lt_of_lt_of_leY hhm.1 hb ha hhb h2)
    · exact hfb f (Or.inl hf)
  · exact hfb f (Or.inr hf)

theorem bigKeepK_om {c : Tm} (hs : ¬ isSucc c = true) (hIH : BigKeepKAt c) : BigKeepKAt (.Om c) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hcF := hLF.om.1
  have he : (info (.Om c)).seq = .om (info c).seq := by simp [info, hs]
  have hdc : dom c = .big (.K n) := by
    have hd' : (info (.Om c)).seq.dom = .big (.K n) := hd
    rw [he] at hd'; exact hd'
  rw [he]
  show f ∈ fr (.K m) (.Om (sc ((info c).seq.big ξ)))
  rw [fr, sc, fr_succT]
  rcases hf with hf | hf
  · rw [fr] at hf
    exact hIH m n ξ hm hcF hdc hKn hξF hξ f (Or.inl hf)
  · exact hIH m n ξ hm hcF hdc hKn hξF hξ f (Or.inr hf)

theorem bigKeepK_psi0_adj {π X c : Tm} (hIH : BigKeepKAt (lastT (info X).sums)) (hcF : WNF c)
    (hcL : Lt c (lastT (info X).sums))
    (he : (info (.Psi .zero π X)).seq =
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) :
    BigKeepKAt (.Psi .zero π X) := by
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hXF := hLF.psi.aF
  have hπF := hLF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hKnF : WNF (.K n) := dom_big_wnf hLF hd
  have hd' : (info (.Psi .zero π X)).seq.dom = .big (.K n) := hd
  have hrd : (lastS (info X).sums).dom = .big (.K n) ∧ ltB (.K n) π = true := by
    rw [he] at hd'
    revert hd'
    simp only [SeqD.dom]
    cases (lastS (info X).sums).dom with
    | big σ' =>
      cases h : ltB σ' π with
      | true => intro e; dsimp only at e; rw [h] at e; simp only [↓reduceIte] at e; cases e; exact ⟨rfl, h⟩
      | false => intro e; dsimp only at e; rw [h] at e; simp at e
    | _ => intro e; cases e
  have hX : X ≠ .zero := by
    intro e; subst e
    have := hrd.1
    simp [info, lastS, SeqD.dom] at this
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info X).sums := ⟨_, rfl⟩
  have hrs : lastS (info X).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hX
  rw [← hpre, ← hL, hrs] at he
  rw [← hL] at hIH hcL
  rw [hrs] at hrd
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hL'F, hL'p⟩ := summands_WNF _ hXF L hLm
  have hdL : dom L = .big (.K n) := hrd.1
  have hσπ : Lt (.K n) π := ltB_iff.mp hrd.2
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hL'F hdL).1.good.1 ξ hξF hξ
  have hKπ : Lt (.K m) π := lt_transY hKF hKnF hπF hKn hσπ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hBe : (info (.Psi .zero π X)).seq.big ξ =
      .Psi .zero π (oadd (ofSummands pre) (oadd c ((info L).seq.big ξ))) := by
    rw [he]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.big ξ)) .zero)) = _
    rw [nsum_zero _ (wnf_oadd hcF hbF)]
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (.Psi .zero π (oadd (ofSummands pre) (oadd c ((info L).seq.big ξ)))) (.K m) :=
    not_lt_of_leY hKF hBF (Or.inr (K_lt_psi hBF hKπ))
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hyF := wnf_oadd hcF hbF
  refine (mem_fr_psi0_K hBK).mpr ?_
  rcases hf with hf | hf
  · rcases (mem_fr_psi0_K hLK).mp hf with hf | hf
    · exact Or.inl hf
    · exact Or.inr (fr_keep_core hXF hsum hL'F hcF hbF (oadd_lt_prin hcF hbF hL'p hcL hbL)
        (fun f hf => hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inl hf)) hf)
  · exact Or.inr (fr_oadd_of_right hpreF hyF (fr_oadd_of_right hcF hbF (hIH m n ξ hm hL'F hdL hKn hξF hξ f (Or.inr hf))))

/-- 葉：調整つきの素の対角化でない、共終数 `K_n` の崩壊 `Ψ^0_π(X)` -/
def BigKeepKRest : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepK_all (h : BigKeepKRest) : ∀ L, BigKeepKAt L := by
  have key : ∀ n L, L.size ≤ n → BigKeepKAt L := by
    intro n
    induction n with
    | zero => intro L hL; cases L <;> simp [Tm.size] at hL
    | succ n ih =>
      intro L hL
      have hIH : ∀ L' : Tm, L'.size < L.size → BigKeepKAt L' := fun L' h' => ih L' (by omega)
      cases L with
      | zero => intro m n ξ _ _ hd; cases hd
      | one => intro m n ξ _ _ hd; cases hd
      | K n' => exact bigKeepK_K n'
      | plus a b => exact bigKeepK_plus (hIH b (by simp only [Tm.size]; omega))
      | Om c =>
        by_cases hs : isSucc c = true
        · intro m n ξ _ _ hd
          have : (info (.Om c)).seq = .reg (.Om c) (base (.Om c)) := by simp [info, hs]
          have hd' : (info (.Om c)).seq.dom = .big (.K n) := hd
          rw [this] at hd'; cases hd'
        · exact bigKeepK_om hs (hIH c (by simp only [Tm.size]; omega))
      | Xi j q => intro m n ξ _ _ hd; cases hd
      | Psi ζ π X =>
        by_cases hζ : ζ = .zero
        · subst hζ
          by_cases hc : ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧ (info (.Psi .zero π X)).seq =
              .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c
          · obtain ⟨c, hcF, hcL, he⟩ := hc
            refine bigKeepK_psi0_adj ?_ hcF hcL he
            by_cases hX : X = .zero
            · subst hX
              intro m n ξ _ _ hd; cases hd
            refine hIH _ ?_
            have hm : lastT (info X).sums ∈ summands X := by rw [summands_pre_last hX]; simp
            have := size_le_of_mem_subs (mem_subs_of_mem_summands hm)
            simp only [Tm.size]; omega
          · exact h π X hIH fun c hcF hcL he => hc ⟨c, hcF, hcL, he⟩
        · intro m n ξ _ _ hd
          have : (info (.Psi ζ π X)).seq = .reg (.Psi ζ π X) (base (.Psi ζ π X)) := by simp [info, hζ]
          have hd' : (info (.Psi ζ π X)).seq.dom = .big (.K n) := hd
          rw [this] at hd'; cases hd'
  exact fun L => key _ L (Nat.le_refl _)

end RTKA.Fund
