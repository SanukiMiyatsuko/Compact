import Compact.FS.LadVis
import Compact.FS.LadKStart

/-! 閉じた点から始まる `K_m` の正準な塔。

始点 `G = Ξ_m(w)`（`w ≥ pre ⊕ K_m`）から `γ_{k+1} = Ξ_m(pre ⊕ γ_k)` で積む塔について、
`w` の部分項で `G` より大きいものは塔全体より大きい（`tow_above`）。 -/

namespace RTKA.Fund

open Tm W

/-- `K_m` だけからなる列の前線は空 -/
theorem fr_ofSummands_K {R : Tm} {m : Nat} : ∀ {pre : List Tm}, (∀ s, s ∈ pre → s = .K m) →
    fr R (ofSummands pre) = []
  | [], _ => by simp [ofSummands, fr]
  | [a], h => by rw [h a List.mem_cons_self]; simp [ofSummands, fr]
  | a :: b :: l, h => by
    have ih := fr_ofSummands_K (R := R) (pre := b :: l) fun s hs => h s (List.mem_cons_of_mem _ hs)
    show fr R (.plus a (ofSummands (b :: l))) = []
    rw [fr, ih, h a List.mem_cons_self]; simp [fr]

/-- 塔の始点より大きい `w` の部分項は塔のどの段よりも大きい -/
theorem tow_above {m : Nat} {pre : List Tm} {w : Tm} {γ : Nat → Tm}
    (hpreK : ∀ s, s ∈ pre → s = .K m) (hpreN : NFL pre)
    (hG : WNF (.Xi m w)) (hTw : Le (oadd (ofSummands pre) (.K m)) w)
    (hγ0 : γ 0 = .Xi m w) (hγs : ∀ k, γ (k+1) = .Xi m (oadd (ofSummands pre) (γ k)))
    (hγF : ∀ k, WNF (γ k)) (hγK : ∀ k, Lt (γ k) (.K m)) :
    ∀ u, u ∈ subs w → WNF u → Lt (.Xi m w) u → ∀ k, Lt (γ k) u := by
  have hm : 1 ≤ m := hG.xi.1
  have hwF : WNF w := hG.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands hpreN
  have hTF : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have hγX : ∀ k, ∃ b, γ k = .Xi m b := fun k => by
    cases k with
    | zero => exact ⟨w, hγ0⟩
    | succ k => exact ⟨_, hγs k⟩
  -- 塔の段の大きさは始点以上
  have hsz : ∀ k, (Tm.Xi m w).size ≤ (γ k).size := by
    intro k
    induction k with
    | zero => rw [hγ0]; exact Nat.le_refl _
    | succ k ih =>
      obtain ⟨b', hb'⟩ := hγX k
      have hmem : γ k ∈ subs (oadd (ofSummands pre) (γ k)) :=
        mem_subs_oadd_right hpreN (hγF k) (by rw [hb']; exact Tm.noConfusion) fun s hs u hu => by
          rw [hb', summands_principal rfl, List.mem_singleton] at hu
          rw [hpreK s hs, hu, ← hb']; exact Or.inr (hγK k)
      have := size_le_of_mem_subs hmem
      rw [hγs k]; simp only [Tm.size] at ih ⊢; omega
  -- `w` の部分項は始点より小さい大きさ
  have hsmall : ∀ v, v ∈ subs w → v.size < (Tm.Xi m w).size := fun v hv => by
    have := size_le_of_mem_subs hv; simp only [Tm.size]; omega
  have hneG : ∀ v, v ∈ subs w → v ≠ .Xi m w := fun v hv e => by
    have := hsmall v hv; rw [e] at this; exact Nat.lt_irrefl _ this
  have hGlt : ∀ v, v ∈ subs w → WNF v → ¬ Lt v (.Xi m w) → Lt (.Xi m w) v := fun v hv hvF hn => by
    rcases triY hvF hG with h | h | h
    · exact absurd h hn
    · exact absurd h (hneG v hv)
    · exact h
  intro u
  refine size_induction (P := fun u => u ∈ subs w → WNF u → Lt (.Xi m w) u → ∀ k, Lt (γ k) u)
    (fun u ih => ?_) u
  intro hus huF hGu k
  have hnuG : ¬ Lt u (.Xi m w) := Lt.asymmY hG huF hGu
  by_cases huK' : ¬ Lt u (.K m)
  · exact lt_of_lt_of_leY (hγF k) hKF huF (hγK k) (le_of_not_ltY huF hKF huK')
  have huK : Lt u (.K m) := Classical.not_not.mp huK'
  have hlevu : lev u ≤ m := lev_le_of_lt_KY hm huF huK
  have hlow : ¬ lev u < m := fun h => hnuG (lt_of_lev_lt' (by simp only [lev]; exact h))
  -- 真の部分項への帰納法の仮定
  have ihs : ∀ v, v ∈ subs u → v.size < u.size → ¬ Lt v (.Xi m w) → ∀ k, Lt (γ k) v :=
    fun v hv hvs hn => by
      have hvw : v ∈ subs w := subs_trans hus hv
      have hvF : WNF v := WNF.of_mem_subs huF hv
      exact ih v hvs hvw hvF (hGlt v hvw hvF hn)
  cases u with
  | zero => exact absurd hGu (by intro h; unfold Lt at h; simp [cmp, summands, cmpList] at h)
  | one => exact absurd (lt_oneY hG hGu) Tm.noConfusion
  | K n =>
    exact absurd (K_lt_xi hG (by simp only [lev] at hlevu; exact hlevu)) hnuG
  | plus x y =>
    have hall : ¬ ∀ s, s ∈ summands (.plus x y) → Lt s (.Xi m w) := fun h =>
      hnuG (lt_of_summands_lt huF hG rfl h)
    obtain ⟨s, hs, hns⟩ : ∃ s, s ∈ summands (.plus x y) ∧ ¬ Lt s (.Xi m w) :=
      Classical.byContradiction fun hc => hall fun s hs => Classical.byContradiction fun h => hc ⟨s, hs, h⟩
    have hss : s ∈ subs (.plus x y) := mem_subs_of_mem_summands hs
    have hssz : s.size < (Tm.plus x y).size := by
      simp only [summands, List.mem_cons] at hs
      rcases hs with rfl | hs
      · simp only [Tm.size]; omega
      · have := size_le_of_mem_subs (mem_subs_of_mem_summands hs); simp only [Tm.size]; omega
    exact lt_of_lt_of_leY (hγF k) (WNF.of_mem_subs huF hss) huF (ihs s hss hssz hns k) (summand_le huF hs)
  | Om c =>
    have hcF : WNF c := huF.om.1
    have hc : c ∈ subs (.Om c) := by simp [subs, self_mem_subs]
    have hcsz : c.size < (Tm.Om c).size := by simp only [Tm.size]; omega
    have hnc : ¬ Lt c (.Xi m w) := fun h =>
      hnuG ((lt_OF_omG (X := .Xi m w) (Or.inl ⟨m, w, rfl⟩) hG hcF).mp hGu |> fun h' => absurd h (Lt.asymmY hG hcF h'))
    obtain ⟨b', hb'⟩ := hγX k
    exact (lt_OF_omG (X := γ k) (Or.inl ⟨m, b', hb'⟩) (hγF k) hcF).mpr (ihs c hc hcsz hnc k)
  | Xi m' B =>
    have hm' : m' = m := by simp only [lev] at hlevu hlow; omega
    subst hm'
    have hBF : WNF B := huF.xi.2.1
    have hwne : w ≠ B := fun e => hneG _ hus (by rw [e])
    induction k with
    | zero => rw [hγ0]; exact hGu
    | succ k ihk =>
      have hbF : WNF (oadd (ofSummands pre) (γ k)) := wnf_oadd hpreF (hγF k)
      have hb1 : WNF (.Xi m' (oadd (ofSummands pre) (γ k))) := hγs k ▸ hγF (k+1)
      have hbne : oadd (ofSummands pre) (γ k) ≠ B := fun e => by
        have h1 := hsz (k+1); have h2 := hsmall _ hus
        rw [hγs k, e] at h1; omega
      have hbw : Lt (oadd (ofSummands pre) (γ k)) w :=
        lt_of_lt_of_leY hbF hTF hwF (oadd_lt_oadd hpreF (hγF k) hKF (hγK k)) hTw
      rw [hγs k, ff_xiY hb1 huF hbne]
      rcases triY hbF hBF with h | h | h
      · refine Or.inl ⟨h, fun f hf => ?_⟩
        rcases mem_fr_oadd hpreF (hγF k) hf with hf | hf
        · rw [fr_ofSummands_K hpreK] at hf; exact absurd hf List.not_mem_nil
        · obtain ⟨b', hb'⟩ := hγX k
          rw [eq_of_mem_fr_node (Or.inl ⟨m', b', hb'⟩) (hγK k) hf]; exact ihk
      · exact absurd h hbne
      · refine Or.inr ⟨h, ?_⟩
        rcases (ff_xiY hG huF hwne).mp hGu with ⟨hwB, -⟩ | ⟨-, f, hf, hnf⟩
        · exact absurd (lt_transY hBF hbF hwF h hbw) (Lt.asymmY hwF hBF hwB)
        · refine ⟨f, hf, ?_⟩
          have hfs : f ∈ subs B := (fr_spec hf).1
          have hfu : f ∈ subs (.Xi m' B) := subs_xi hfs
          have hfsz : f.size < (Tm.Xi m' B).size := by
            have := size_le_of_mem_subs hfs; simp only [Tm.size]; omega
          have hfF : WNF f := WNF.of_mem_subs huF hfu
          have := ihs f hfu hfsz hnf (k+1)
          rw [hγs k] at this
          exact Lt.asymmY hb1 hfF this
  | Psi s κ a =>
    have hl : lev κ = m := by simp only [lev] at hlevu hlow; omega
    have hκ : κ ∈ subs (.Psi s κ a) := subs_psi_p (self_mem_subs κ)
    have hκsz : κ.size < (Tm.Psi s κ a).size := by simp only [Tm.size]; omega
    have hκF : WNF κ := WNF.of_mem_subs huF hκ
    have hcG : cmp κ (.Xi m w) = .gt :=
      Classical.byContradiction fun hc => hnuG ((lt_psi_xiY hl).mpr (Or.inl hc))
    have hnκ : ¬ Lt κ (.Xi m w) := Lt.asymmY hG hκF (lt_of_gtY hκF hG hcG)
    induction k with
    | zero => rw [hγ0]; exact hGu
    | succ k ihk =>
      have hbF : WNF (oadd (ofSummands pre) (γ k)) := wnf_oadd hpreF (hγF k)
      have hb1 : WNF (.Xi m (oadd (ofSummands pre) (γ k))) := hγs k ▸ hγF (k+1)
      rw [hγs k, lt_xi_psiY hl, lt_psi_xiY hl]
      rintro (hc | ⟨-, hC⟩)
      · have h := ihs κ hκ hκsz hnκ (k+1)
        rw [hγs k] at h
        have hs := FWOrder.swap hb1 hκF
        exact hc (by rw [hs, h]; rfl)
      · have h1 : inC (ofSummands pre) a (.Psi s κ a) = true :=
          (inC_ofSummands pre).mpr fun x hx => by rw [hpreK x hx]; exact inC_K _ _ _
        obtain ⟨b', hb'⟩ := hγX k
        have h2 : inC (γ k) a (.Psi s κ a) = true := by
          rw [hb']; exact inC_xi_iff.mpr (Or.inl (hb' ▸ ihk))
        rw [inC_oadd hpreF (hγF k) h1 h2] at hC
        exact Bool.noConfusion hC

/-- 閉じた点 `G = Ξ_m(w)` から始まる `K_m` の正準な塔（`pre` は `K_m` だけ）の各段の区間の下界 -/
theorem tow_lbi {m : Nat} {pre : List Tm} {w : Tm} {γ : Nat → Tm}
    (hpreK : ∀ s, s ∈ pre → s = .K m) (hpreN : NFL pre)
    (hG : WNF (.Xi m w)) (hTw : Le (oadd (ofSummands pre) (.K m)) w)
    (hγ0 : γ 0 = .Xi m w) (hγs : ∀ k, γ (k+1) = .Xi m (oadd (ofSummands pre) (γ k)))
    (hγF : ∀ k, WNF (γ k)) (hγK : ∀ k, Lt (γ k) (.K m)) (hmono : ∀ k, Lt (γ k) (γ (k+1))) :
    ∀ k, LBI (γ k) (γ (k+1)) := by
  have hm : 1 ≤ m := hG.xi.1
  have hwF : WNF w := hG.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands hpreN
  have hTF : WNF (oadd (ofSummands pre) (.K m)) := wnf_oadd hpreF hKF
  have habove := tow_above hpreK hpreN hG hTw hγ0 hγs hγF hγK
  have hγX : ∀ k, ∃ b, γ k = .Xi m b := fun k => by
    cases k with
    | zero => exact ⟨w, hγ0⟩
    | succ k => exact ⟨_, hγs k⟩
  -- 始点はどの段以下
  have hGle : ∀ k, Le (.Xi m w) (γ k) := by
    intro k
    induction k with
    | zero => rw [hγ0]; exact Or.inl rfl
    | succ k ih => exact Or.inr (lt_of_le_of_ltY hG (hγF k) (hγF (k+1)) ih (hmono k))
  -- 目標の不変量：始点の部分項
  have hTg : ∀ k, TgtOK (· ∈ subs (.Xi m w)) (γ k) := by
    intro k
    induction k with
    | zero => rw [hγ0]; exact tgtOK_self _
    | succ k ih =>
      rw [hγs k]
      exact tgtOK_xi (tgtOK_oadd (tgtOK_ofSummands fun x hx => by rw [hpreK x hx]; exact tgtOK_K _ m) ih)
  -- 正則項の下界：始点の部分項で区間に入るものはない
  have hReg : ∀ k, RegLB (γ k) (γ (k+1)) := by
    intro k
    refine regLB_of_tgt (hγF k) (hγF (k+1)) _ (hTg k) fun ρ hρ hρF _ h1 h2 => ?_
    have hGρ : Lt (.Xi m w) ρ := lt_of_le_of_ltY hG (hγF k) hρF (hGle k) h1
    simp only [subs, List.mem_cons] at hρ
    rcases hρ with e | hρ
    · rw [e] at hGρ; exact Lt.irrefl _ hGρ
    · have ha := habove ρ hρ hρF hGρ (k+1)
      rcases h2 with e | h
      · rw [e] at ha; exact Lt.irrefl _ ha
      · exact Lt.asymmY hρF (hγF (k+1)) h ha
  have hge : ∀ k, ∀ s, s ∈ pre → ∀ u, u ∈ summands (γ k) → Le u s := by
    intro k s hs u hu
    obtain ⟨b, hb⟩ := hγX k
    rw [hb, summands_principal rfl, List.mem_singleton] at hu
    rw [hpreK s hs, hu, ← hb]
    exact Or.inr (hγK k)
  intro k
  induction k with
  | zero =>
    have hy' : WNF (.Xi m (oadd (ofSummands pre) (.Xi m w))) := by
      have := hγF 1; rwa [hγs 0, hγ0] at this
    have hBB : Lt (oadd (ofSummands pre) (.Xi m w)) w :=
      lt_of_lt_of_leY (wnf_oadd hpreF hG) hTF hwF (oadd_lt_oadd hpreF hG hKF (hγ0 ▸ hγK 0)) hTw
    have hR : RegLB (.Xi m w) (.Xi m (oadd (ofSummands pre) (.Xi m w))) := by
      have := hReg 0; rwa [hγs 0, hγ0] at this
    have key := lbi_kstart_xi hG hy' hpreF hBB
      (fun f hf => by rw [fr_ofSummands_K hpreK] at hf; exact absurd hf List.not_mem_nil) hR
    rw [hγs 0, hγ0]
    exact key
  | succ k ih =>
    have hyB : WNF (.Xi m (oadd (ofSummands pre) (γ k))) := hγs k ▸ hγF (k+1)
    have hyB' : WNF (.Xi m (oadd (ofSummands pre) (γ (k+1)))) := hγs (k+1) ▸ hγF (k+1+1)
    have hR : RegLB (.Xi m (oadd (ofSummands pre) (γ k))) (.Xi m (oadd (ofSummands pre) (γ (k+1)))) := by
      rw [← hγs k, ← hγs (k+1)]; exact hReg (k+1)
    have hL : LBI (oadd (ofSummands pre) (γ k)) (oadd (ofSummands pre) (γ (k+1))) :=
      lbi_oadd_pre hpreN (hγF k) (hγF (k+1)) (Or.inr (hmono k)) (hge (k+1)) ih
    have key := lbi_xi_coll floorXi_holds hyB hyB' (fun f hf => by
      rcases mem_fr_oadd hpreF (hγF (k+1)) hf with hf | hf
      · rw [fr_ofSummands_K hpreK] at hf; exact absurd hf List.not_mem_nil
      · obtain ⟨b, hb⟩ := hγX (k+1)
        have e := eq_of_mem_fr_node (Or.inl ⟨m, b, hb⟩) (hγK (k+1)) hf
        exact Or.inl (by rw [e, hγs k])) hR hL
    rw [← hγs k, ← hγs (k+1)] at key
    exact key

end RTKA.Fund
