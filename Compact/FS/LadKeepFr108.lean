import Compact.FS.LadKeepFr107

/-! 内側の梯子（`InnerLadRest`）の添字型の段：`R = Ψ^0_τ(Y)`、`R[ζ] = Ψ^{Q ⊕ π[ζ]}_τ(Y')`（`m(τ) = Q ⊕ π`）。
* `gap_idx`：添字だけが違う二つの崩壊 `Ψ^z_τ(A) ≤ v ≤ Ψ^{z'}_τ(A)` の間に、添字の隙間を持つ集合の項は入らない。 -/

namespace RTKA.Fund

open Tm W

/-- 添字の隙間：`z' < Ψ^z_τ(A)` で、集合 `S` の項が `[z, z']` に入らなければ、`S` の項は
    `[Ψ^z_τ(A), Ψ^{z'}_τ(A)]` に入らない -/
theorem gap_idx {τ A z z' : Tm} (S : Tm → Prop) (hSF : ∀ v, S v → WNF v)
    (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hy : WNF (.Psi z τ A)) (hy' : WNF (.Psi z' τ A)) (hπ : ∀ c, τ ≠ .Om c) (hzz' : Lt z z')
    (hz'y : Lt z' (.Psi z τ A))
    (hzG : ∀ u, S u → Le z u → Le u z' → False) :
    ∀ v, S v → Le (.Psi z τ A) v → Le v (.Psi z' τ A) → False := by
  have hτF := hy.psi.piF
  have hAF := hy.psi.aF
  have hzF := hy.psi.xiF
  have hz'F := hy'.psi.xiF
  have hy'τ : Lt (.Psi z' τ A) τ := lt_psi_targetY hy'
  have hzy : Lt z (.Psi z τ A) := lt_transY hzF hz'F hy hzz' hz'y
  have hAy : inC A A (.Psi z τ A) = true :=
    inC_of_fr_lt hAF hτF hy hAF hAF hy.psi.Ca (Or.inr (lt_psi_targetY hy)) (Or.inl rfl)
      fun f hf => FWOrder.k2 hy f hf
  have hτy : inC τ A (.Psi z τ A) = true := inC_tgt_of_k2t hy fun v hv => FWOrder.k2t hy v hv
  have hmonoC : ∀ x d, WNF x → WNF d → Lt (.Psi z τ A) d → inC x A (.Psi z τ A) = true →
      inC x A d = true := fun x d hx hd hlt h =>
    inC_mono x A _ A d h (fun u hu hu' => lt_transY (hx.of_mem_subs hu) hy hd hu' hlt) (fun _ _ h => h)
  suffices H : ∀ n, ∀ v, v.size ≤ n → S v → Le (.Psi z τ A) v → Le v (.Psi z' τ A) → False from
    fun v => H v.size v (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro v h
    have := Tm.size_pos v
    omega
  | succ n ih =>
    intro v hsz hv h1 h2
    have hvF := hSF v hv
    have hlv : lev v = lev τ := by
      rcases Nat.lt_trichotomy (lev v) (lev τ) with hl | hl | hl
      · exact absurd (lt_of_lev_lt' (b := .Psi z τ A) hl) (not_lt_of_leY hy hvF h1)
      · exact hl
      · exact absurd (lt_of_lev_lt' (a := .Psi z' τ A) hl) (not_lt_of_leY hvF hy' h2)
    have hne1 : ∀ v', v' ≠ .Psi z τ A → Le (.Psi z τ A) v' → Lt (.Psi z τ A) v' := fun v' hn h =>
      h.resolve_left fun e => hn e.symm
    have hne2 : ∀ v', v' ≠ .Psi z' τ A → Le v' (.Psi z' τ A) → Lt v' (.Psi z' τ A) := fun v' hn h =>
      h.resolve_left hn
    have hdiff : ∀ w, WNF w → w.size ≤ n → (∀ u, u ∈ subs w → S u) →
        inC w A (.Psi z' τ A) = true → inC w A (.Psi z τ A) = false → False := by
      intro w hwF hws hwS h' h0
      obtain ⟨u, hu, h | h⟩ := inC_diff hwF hy hAF h' h0
      · exact ih u (Nat.le_trans (size_le_of_mem_subs hu) hws) (hwS u hu) h.1 (Or.inr h.2)
      · exact not_lt_of_leY hAF (hwF.of_mem_subs hu) h.1 h.2
    cases v with
    | zero => exact absurd (zero_lt (t := .Psi z τ A) (by intro e; cases e)) (not_lt_of_leY hy WNF.zero h1)
    | one =>
      exact absurd (one_lt_of_prin hy rfl (by intro e; cases e)) (not_lt_of_leY hy WNF.one h1)
    | K m =>
      have hm := hvF.k
      have hlt : Lt (.K m) (.Psi z τ A) := by
        rcases triY hvF hy with h | h | h
        · exact h
        · cases h
        · have := (lt_K_iffY hy hm).mp h
          simp only [lev] at this hlv
          omega
      exact absurd hlt (not_lt_of_leY hy hvF h1)
    | plus a b =>
      obtain ⟨ha, -, hap, -⟩ := hvF.plus
      have h1' : Le (.Psi z τ A) a := (lt_prin_plus_iffY hy rfl hvF).mp (hne1 _ (by intro e; cases e) h1)
      have hav : Lt a (.plus a b) := (lt_prin_plus_iffY ha hap hvF).mpr (Or.inl rfl)
      have h2' : Le a (.Psi z' τ A) :=
        Or.inr (lt_transY ha hvF hy' hav (hne2 _ (by intro e; cases e) h2))
      exact ih a (by simp only [Tm.size] at hsz; omega) (hSsub _ a hv (by simp [subs, self_mem_subs])) h1' h2'
    | Om e =>
      have heF := hvF.om.1
      have heS : S e := hSsub _ e hv (mem_subs_om e)
      have hes : e.size ≤ n := by simp only [Tm.size] at hsz; omega
      have h1s := hne1 _ (by intro e'; cases e') h1
      have h2s := hne2 _ (by intro e'; cases e') h2
      have hOF : IsOF (.Psi z τ A) := IsOF.psi hy hπ
      have hOF' : IsOF (.Psi z' τ A) := IsOF.psi hy' hπ
      exact ih e hes heS (Or.inr ((lt_OF_omG hOF hy heF).mp h1s)) (Or.inr ((lt_om_OFG hOF').mp h2s))
    | Xi m q =>
      have hqF := hvF.xi.2.1
      have hqS : ∀ u, u ∈ subs q → S u := fun u hu => hSsub _ u hv (subs_xi hu)
      have hqs : q.size ≤ n := by simp only [Tm.size] at hsz; omega
      have hl : lev τ = m := by simp only [lev] at hlv; omega
      have h1s := (lt_psi_xiY hl).mp (hne1 _ (by intro e'; cases e') h1)
      have h2s := (lt_xi_psiY hl).mp (hne2 _ (by intro e'; cases e') h2)
      rw [lt_psi_xiY hl] at h2s
      have h2a : ¬ (cmp τ (.Xi m q) ≠ .gt) := fun h => h2s (Or.inl h)
      have h2b : ¬ (Lt q A ∧ inC q A (.Psi z' τ A) = false) := fun h => h2s (Or.inr h)
      rcases h1s with h | ⟨hqA, hC0⟩
      · exact h2a h
      · have hC1 : inC q A (.Psi z' τ A) = true := by
          cases hc : inC q A (.Psi z' τ A) with
          | true => rfl
          | false => exact absurd ⟨hqA, hc⟩ h2b
        exact hdiff q hqF hqs hqS hC1 hC0
    | Psi s κ a =>
      have hP := hvF.psi
      have hsF := hP.xiF
      have hκF := hP.piF
      have haF := hP.aF
      have hκS : S κ := hSsub _ κ hv (subs_psi_p (self_mem_subs κ))
      have hsS : S s := hSsub _ s hv (subs_psi_s (self_mem_subs s))
      have hsS' : ∀ u, u ∈ subs s → S u := fun u hu => hSsub _ u hv (subs_psi_s hu)
      have hκS' : ∀ u, u ∈ subs κ → S u := fun u hu => hSsub _ u hv (subs_psi_p hu)
      have haS' : ∀ u, u ∈ subs a → S u := fun u hu => hSsub _ u hv (subs_psi_a hu)
      have hss : s.size ≤ n := by simp only [Tm.size] at hsz; omega
      have hκs : κ.size ≤ n := by simp only [Tm.size] at hsz; omega
      have has : a.size ≤ n := by simp only [Tm.size] at hsz; omega
      have hl : lev τ = lev κ := by simp only [lev] at hlv; omega
      by_cases e1 : Tm.Psi s κ a = .Psi z τ A
      · injection e1 with e _ _
        subst e
        exact hzG s hsS (Or.inl rfl) (Or.inr hzz')
      by_cases e2 : Tm.Psi s κ a = .Psi z' τ A
      · injection e2 with e _ _
        subst e
        exact hzG s hsS (Or.inr hzz') (Or.inl rfl)
      have h1s := hne1 _ e1 h1
      have h2s := hne2 _ e2 h2
      have hvτ : Lt (.Psi s κ a) τ := lt_transY hvF hy' hτF h2s hy'τ
      have hz'v : Lt z' (.Psi s κ a) := lt_transY hz'F hy hvF hz'y h1s
      have hz'Cv : ∀ g, inC z' g (.Psi s κ a) = true := fun g => WFY.inC_of_ltY g hz'F hvF hz'v
      have hAv := hmonoC A _ hAF hvF h1s hAy
      have hτv := hmonoC τ _ hτF hvF h1s hτy
      have H1 := (lt_psi_psiY hl (fun e => e1 e.symm)).mp h1s
      have H2 := (lt_psi_psiY hl.symm e2).mp h2s
      rcases H1 with H1 | ⟨-, hyκ, H1⟩
      · exact H1 hvτ
      rcases H2 with H2 | ⟨-, -, H2⟩
      · exact ih κ hκs hκS (Or.inr hyκ) (le_of_not_ltY hy' hκF H2)
      have hd4 : ¬ (Lt z' s ∧ inC z' s (.Psi s κ a) = false) := fun h => by
        have := hz'Cv s
        rw [h.2] at this
        cases this
      rcases H1 with c1 | c2 | c3 | c4
      · rcases H2 with d1 | d2 | d3 | d4
        · exact Lt.asymmY hAF haF c1.1 d1.1
        · exact d2.2 ⟨c1.2.1, hz'Cv a, c1.2.2.2⟩
        · have e := FWOrder.eq haF hAF d3.1
          rw [e] at c1
          exact Lt.irrefl _ c1.1
        · exact hd4 d4
      · rcases H2 with d1 | d2 | d3 | d4
        · by_cases ea : inC a A (.Psi z τ A) = true
          · by_cases es : inC s A (.Psi z τ A) = true
            · have eκ : inC κ A (.Psi z τ A) = false := by
                cases h : inC κ A (.Psi z τ A) with
                | false => rfl
                | true => exact absurd ⟨ea, es, h⟩ c2.2
              exact hdiff κ hκF hκs hκS' d1.2.2.2 eκ
            · exact hdiff s hsF hss hsS' d1.2.2.1 (by simpa using es)
          · exact hdiff a haF has haS' d1.2.1 (by simpa using ea)
        · have haA : Le a A := le_of_ne_gtY haF hAF c2.1
          have hAa : Le A a := le_of_ne_gtY hAF haF d2.1
          have e : a = A := by
            rcases haA with e | h
            · exact e
            · exact absurd h (not_lt_of_leY hAF haF hAa)
          subst e
          exact d2.2 ⟨hAv, hz'Cv a, hτv⟩
        · have e := FWOrder.eq haF hAF d3.1
          subst e
          rw [← d3.2.1] at c2
          have es : inC s a (.Psi z τ a) = false := by
            cases h : inC s a (.Psi z τ a) with
            | false => rfl
            | true => exact absurd ⟨hAy, h, hτy⟩ c2.2
          exact hdiff s hsF hss hsS' d3.2.2.2 es
        · exact hd4 d4
      · have e := FWOrder.eq hAF haF c3.1
        subst e
        rcases H2 with d1 | d2 | d3 | d4
        · exact Lt.irrefl _ d1.1
        · exact d2.2 ⟨hAv, hz'Cv A, hτv⟩
        · exact hzG s hsS (Or.inr c3.2.2.1) (Or.inr d3.2.2.1)
        · exact hd4 d4
      · have := WFY.inC_of_ltY z hsF hy (lt_transY hsF hzF hy c4.1 hzy)
        rw [c4.2] at this
        cases this

/-- `Ξ` の隙間：集合 `S` の項が `[A, A']` に入らず、`A` についての閉包が `A'` に移れば、`S` の項は
    `[Ξ_n(A), Ξ_n(A')]` に入らない -/
theorem gap_xi {n : Nat} {A A' : Tm} (S : Tm → Prop) (hSF : ∀ v, S v → WNF v)
    (hSsub : ∀ v u, S v → u ∈ subs v → S u)
    (hy : WNF (.Xi n A)) (hy' : WNF (.Xi n A')) (hAA' : Lt A A')
    (hAG : ∀ u, S u → Le A u → Le u A' → False)
    (hCT : ∀ g d, S g → S d → WNF g → WNF d → Lt (.Xi n A) d → inC A g d = true → inC A' g d = true) :
    ∀ v, S v → Le (.Xi n A) v → Le v (.Xi n A') → False := by
  have hAF := hy.xi.2.1
  have hA'F := hy'.xi.2.1
  suffices H : ∀ N, ∀ v, v.size ≤ N → S v → Le (.Xi n A) v → Le v (.Xi n A') → False from
    fun v => H v.size v (Nat.le_refl _)
  intro N
  induction N with
  | zero =>
    intro v h
    have := Tm.size_pos v
    omega
  | succ N ih =>
    intro v hsz hv h1 h2
    have hvF := hSF v hv
    have hlv : lev v = n := by
      rcases Nat.lt_trichotomy (lev v) n with hl | hl | hl
      · exact absurd (lt_of_lev_lt' (b := .Xi n A) (by simp only [lev]; exact hl)) (not_lt_of_leY hy hvF h1)
      · exact hl
      · exact absurd (lt_of_lev_lt' (a := .Xi n A') (by simp only [lev]; exact hl)) (not_lt_of_leY hvF hy' h2)
    have hne1 : ∀ v', v' ≠ .Xi n A → Le (.Xi n A) v' → Lt (.Xi n A) v' := fun v' hn h =>
      h.resolve_left fun e => hn e.symm
    have hne2 : ∀ v', v' ≠ .Xi n A' → Le v' (.Xi n A') → Lt v' (.Xi n A') := fun v' hn h =>
      h.resolve_left hn
    have hdiff : ∀ w, WNF w → w.size ≤ N → (∀ u, u ∈ subs w → S u) →
        inC w A' (.Xi n A') = true → inC w A (.Xi n A) = false → False := by
      intro w hwF hws hwS h' h0
      obtain ⟨u, hu, h | h⟩ := inC_diff hwF hy hAF h' h0
      · exact ih u (Nat.le_trans (size_le_of_mem_subs hu) hws) (hwS u hu) h.1 (Or.inr h.2)
      · exact hAG u (hwS u hu) h.1 (Or.inr h.2)
    cases v with
    | zero => exact absurd (zero_lt (t := .Xi n A) (by intro e; cases e)) (not_lt_of_leY hy WNF.zero h1)
    | one =>
      exact absurd (one_lt_of_prin hy rfl (by intro e; cases e)) (not_lt_of_leY hy WNF.one h1)
    | K m =>
      have hm := hvF.k
      have hlt : Lt (.K m) (.Xi n A) := by
        rcases triY hvF hy with h | h | h
        · exact h
        · cases h
        · have := (lt_K_iffY hy hm).mp h
          simp only [lev] at this hlv
          omega
      exact absurd hlt (not_lt_of_leY hy hvF h1)
    | plus a b =>
      obtain ⟨ha, -, hap, -⟩ := hvF.plus
      have h1' : Le (.Xi n A) a := (lt_prin_plus_iffY hy rfl hvF).mp (hne1 _ (by intro e; cases e) h1)
      have hav : Lt a (.plus a b) := (lt_prin_plus_iffY ha hap hvF).mpr (Or.inl rfl)
      have h2' : Le a (.Xi n A') :=
        Or.inr (lt_transY ha hvF hy' hav (hne2 _ (by intro e; cases e) h2))
      exact ih a (by simp only [Tm.size] at hsz; omega) (hSsub _ a hv (by simp [subs, self_mem_subs])) h1' h2'
    | Om e =>
      have heF := hvF.om.1
      have heS : S e := hSsub _ e hv (mem_subs_om e)
      have hes : e.size ≤ N := by simp only [Tm.size] at hsz; omega
      have h1s := hne1 _ (by intro e'; cases e') h1
      have h2s := hne2 _ (by intro e'; cases e') h2
      have hOF : IsOF (.Xi n A) := Or.inl ⟨n, A, rfl⟩
      have hOF' : IsOF (.Xi n A') := Or.inl ⟨n, A', rfl⟩
      exact ih e hes heS (Or.inr ((lt_OF_omG hOF hy heF).mp h1s)) (Or.inr ((lt_om_OFG hOF').mp h2s))
    | Xi m q =>
      have hqF := hvF.xi.2.1
      have hqS : S q := hSsub _ q hv (subs_xi (self_mem_subs q))
      have hqS' : ∀ u, u ∈ subs q → S u := fun u hu => hSsub _ u hv (subs_xi hu)
      have hqs : q.size ≤ N := by simp only [Tm.size] at hsz; omega
      have hmn : m = n := by simp only [lev] at hlv; exact hlv
      subst hmn
      by_cases e1 : q = A
      · subst e1
        exact hAG q hqS (Or.inl rfl) (Or.inr hAA')
      by_cases e2 : q = A'
      · subst e2
        exact hAG q hqS (Or.inr hAA') (Or.inl rfl)
      have h1s := hne1 _ (by intro e; injection e with _ e; exact e1 e) h1
      have h2s := hne2 _ (by intro e; injection e with _ e; exact e2 e) h2
      rcases (lt_xi_xi0 (fun e => e1 e.symm)).mp h1s with a1 | a2
      · rcases (lt_xi_xi0 e2).mp h2s with b1 | b2
        · exact hAG q hqS (Or.inr a1.1) (Or.inr b1.1)
        · have := hCT q _ hqS hv hqF hvF h1s a1.2
          rw [b2.2] at this
          cases this
      · rcases (lt_xi_xi0 e2).mp h2s with b1 | b2
        · exact hdiff q hqF hqs hqS' b1.2 a2.2
        · exact Lt.asymmY hAF hA'F hAA' (lt_transY hA'F hqF hAF b2.1 a2.1)
    | Psi s κ a =>
      have hP := hvF.psi
      have hκF := hP.piF
      have haF := hP.aF
      have hκS : S κ := hSsub _ κ hv (subs_psi_p (self_mem_subs κ))
      have haS : S a := hSsub _ a hv (subs_psi_a (self_mem_subs a))
      have hκs : κ.size ≤ N := by simp only [Tm.size] at hsz; omega
      have hl : lev κ = n := by simp only [lev] at hlv; exact hlv
      have h1s := hne1 _ (by intro e; cases e) h1
      have h2s := hne2 _ (by intro e; cases e) h2
      have H1 : ¬ (cmp κ (.Xi n A) ≠ .gt ∨ (Lt A a ∧ inC A a (.Psi s κ a) = false)) := by
        rw [← lt_psi_xiY hl, ← lt_xi_psiY hl]
        exact h1s
      have H2 := (lt_psi_xiY hl).mp h2s
      rcases H2 with H2 | H2
      · have hyκ : Lt (.Xi n A) κ := Classical.byContradiction fun hn =>
          H1 (Or.inl (ne_gt_of_le (le_of_not_ltY hy hκF hn)))
        exact ih κ hκs hκS (Or.inr hyκ) (le_of_ne_gtY hκF hy' H2)
      · have hAa : Lt A a := lt_transY hAF hA'F haF hAA' H2.1
        have hC : inC A a (.Psi s κ a) = true := by
          cases h : inC A a (.Psi s κ a) with
          | true => rfl
          | false => exact absurd (Or.inr ⟨hAa, h⟩) H1
        have := hCT a _ haS hv haF hvF h1s hC
        rw [H2.2] at this
        cases this

/-- 背骨の内側の梯子（`inner_plain` の一般化：塔は `R` のもの、背骨 `R''` は `t` の部分項なら何でもよい） -/
theorem inner_spine_gen {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)
    {R'' : Tm} (hsp : PSpine π R'') (hR''s : R'' ∈ subs (.Psi .zero π X)) (hR''F : WNF R'')
    (hfr'' : ∀ f, f ∈ fr π R'' → Lt f (gamT .zero π pre (info R).seq .zero .zero 1)) :
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R'').seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R'').seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) := by
  obtain ⟨hnat, hγF, hγπ, hT, habs⟩ := tower_in_facts ht hsum hdR hRπ j he
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  -- 外側の隙間と単調性
  have hI := seqI_all _ ht
  unfold SeqI at hI
  rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
  have hgap := hI.2
  have hgood := hI.1.good
  have hγ0 : gamT .zero π pre (info R).seq .zero .zero 0 = .zero := rfl
  have hγ1 : gamT .zero π pre (info R).seq .zero .zero 1 ≠ .zero := by rw [hT 0]; intro e; cases e
  have hmono : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact zero_lt hγ1
    | succ k =>
      have h := (hgood k).2.2
      rw [hnat k, hnat (k + 1)] at h
      exact h
  have hle1 : ∀ k, Le (gamT .zero π pre (info R).seq .zero .zero 1)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono (k + 1)))
  have hlt_t : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero (k + 1)) (.Psi .zero π X) := by
    intro k
    rw [← hnat k]
    exact (hgood k).2.1
  -- `R` の `π` についての前線は `γ_1` 未満
  have hfrR : ∀ f, f ∈ fr π R → Lt f (gamT .zero π pre (info R).seq .zero .zero 1) := by
    intro f hf
    have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨R, hRm, hf⟩
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have h := hgap 0 f (subs_psi_a (fr_spec hfX).1) hft.ne hft
    rw [hnat 0] at h
    exact h
  have hcl : ∀ k, Cl π (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := fun k => by
    have h := hγF (k + 1)
    rw [hT k] at h ⊢
    exact Cl.of_psi h
  have hsh : ∀ k, ∃ s p a, gamT .zero π pre (info R).seq .zero .zero (k + 1) = .Psi s p a :=
    fun k => ⟨_, _, _, hT k⟩
  have hpr : ∀ k, isPrincipal ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) = true :=
    fun k => by rw [habs k, hT k]; rfl
  intro k hL
  cases k with
  | zero =>
    -- `ξ = 0`：正則項の性質は `BigGap` から
    obtain ⟨B, hbe, -, -⟩ := base_psi_form hπF hπt
    have hb0 : isPrincipal ((info π).seq.big .zero) = true := by
      rw [info_tgt_reg hπt]
      show isPrincipal (oadd (base π) .zero) = true
      rw [oadd_zero, hbe]
      rfl
    refine spine_lbi (fun _ => True) (fun _ _ _ _ => trivial) hπF hπt WNF.zero (hγF 1) (hmono 0) (hγπ 1)
      (habs 0) (hcl 0) (hsh 0) hb0 (hpr 0) hL ?_ R'' hsp trivial hR''F hfr''
    intro τ Y hsp' _ hRF' _
    have hdom' := hsp'.domBig hπt
    obtain ⟨-, -, -, hyF, -, hRG'⟩ := psi_level_lo hπt hRF' hdom' WNF.zero (zero_lt hπt.ne_zero)
    obtain ⟨-, -, -, hy'F, hy'R, -⟩ := psi_level_lo hπt hRF' hdom' (hγF 1) (hγπ 1)
    refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero τ Y) ∨ ρ ∈ subs .zero) (tgtInv_big _ _)
      fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | hρ
    · have hρR : Lt ρ (.Psi .zero τ Y) := lt_of_le_of_ltY hρF hy'F hRF' h2 hy'R
      exact Lt.asymmY hyF hρF h1 (hRG' .zero WNF.zero (zero_lt hπt.ne_zero) ρ hρ hρR.ne hρR)
    · rw [subs_zero_eq hρ] at hreg
      exact not_xm_zero hreg
  | succ k =>
    -- `ξ = γ_{k+1}`：段の隙間から
    have hξF := hγF (k + 1)
    have hηF := hγF (k + 1 + 1)
    have hξη := hmono (k + 1)
    have hηπ := hγπ (k + 1 + 1)
    have hG0 : ∀ v, v ∈ subs (.Psi .zero π X) → Le (gamT .zero π pre (info R).seq .zero .zero (k + 1)) v →
        Le v (gamT .zero π pre (info R).seq .zero .zero (k + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := ht.of_mem_subs hv
      have hvt : Lt v (.Psi .zero π X) := lt_of_le_of_ltY hvF hηF ht h2 (hlt_t (k + 1))
      have h := hgap 0 v hv hvt.ne hvt
      rw [hnat 0] at h
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) hξF hvF (hle1 k) h1) h
    have hξp : isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1)) = true := by
      rw [hT k]; rfl
    have hηp : isPrincipal (gamT .zero π pre (info R).seq .zero .zero (k + 1 + 1)) = true := by
      rw [hT (k + 1)]; rfl
    have SG := spine_gap (fun v => v ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv)
      (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF hξη hηπ (habs k) (habs (k + 1)) hξp hηp hG0
    refine spine_lbi (fun v => v ∈ subs (.Psi .zero π X)) (fun v u hv hu => subs_trans hv hu) hπF hπt hξF hηF
      hξη hηπ (habs (k + 1)) (hcl (k + 1)) (hsh (k + 1)) (hpr k) (hpr (k + 1)) hL ?_ R'' hsp hR''s hR''F
      fun f hf => lt_of_lt_of_leY (hR''F.of_mem_subs (fr_spec hf).1) (hγF 1) hηF (hfr'' f hf) (hle1 (k + 1))
    intro τ Y hsp' hS' hRF' _
    have hG := (SG _ hsp' hS' hRF').1
    have hdom' := hsp'.domBig hπt
    obtain ⟨-, -, -, hyF, -, -⟩ := psi_level_lo hπt hRF' hdom' hξF (hγπ (k + 1))
    obtain ⟨-, -, -, hy'F, -, -⟩ := psi_level_lo hπt hRF' hdom' hηF hηπ
    have hγt : TgtOK (· ∈ subs (.Psi .zero π X)) (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
      rw [← hnat k]
      exact tgtInv_nat _ k
    exact regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs (.Psi .zero π X))
      ((seqOK_val ((info_OK (.Psi .zero τ Y)).1.mono fun _ h => subs_trans hS' h)).2 _ hγt)
      fun ρ hρ _ _ h1 h2 => hG ρ hρ (Or.inr h1) h2

/-- 内側の梯子の添字型の段（中の列は目標 `π` そのもの）：`R = Ψ^0_τ(Y)`、`m(τ) = Q ⊕ π`、
    `R[ζ] = Ψ^{Q ⊕ π[ζ]}_τ(Y')` -/
theorem inner_idx_base {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)
    {τ Y Y' : Tm} {Q : List Tm} (hRe : R = .Psi .zero τ Y) (hμ : summands (mi τ) = Q ++ [π])
    (hseq : (info R).seq = .app τ (.idx τ Y') Q π (info π).seq .zero .zero) (hμτ : Lt (mi τ) τ) :
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) := by
  obtain ⟨hnat, hγF, hγπ, hT, habs⟩ := tower_in_facts ht hsum hdR hRπ j he
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  have hI := seqI_all _ ht
  unfold SeqI at hI
  rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
  have hgap := hI.2
  have hgood := hI.1.good
  have hγ0 : gamT .zero π pre (info R).seq .zero .zero 0 = .zero := rfl
  have hγ1 : gamT .zero π pre (info R).seq .zero .zero 1 ≠ .zero := by rw [hT 0]; intro e; cases e
  have hmono : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact zero_lt hγ1
    | succ k =>
      have h := (hgood k).2.2
      rw [hnat k, hnat (k + 1)] at h
      exact h
  have hle1 : ∀ k, Le (gamT .zero π pre (info R).seq .zero .zero 1)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono (k + 1)))
  have hlt_t : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero (k + 1)) (.Psi .zero π X) := by
    intro k
    rw [← hnat k]
    exact (hgood k).2.1
  -- 目標 `π` の列
  have hπ1 : π ≠ .one := fun e => by
    subst e
    rcases hπt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨ζ, κ, b, e, -⟩ <;> cases e
  have hrd : dom π = .big π := by
    show (info π).seq.dom = _
    rw [info_tgt_reg hπt]
    rfl
  obtain ⟨hπU, -⟩ := seqI_dom_big hπF hrd
  -- 添字型の段
  have hRF' := hRF
  rw [hRe] at hRF'
  have hτF := hRF'.psi.piF
  have hτt := hRF'.psi.tgt
  have hπm : π ∈ summands (mi τ) := by rw [hμ]; exact List.mem_append_right _ List.mem_cons_self
  have hμ1 : mi τ ≠ .one := fun e => by
    rw [e] at hπm
    exact hπ1 (by simpa [summands] using hπm)
  have hμs := mi_mem_subs hτt hμ1
  have hμF : WNF (mi τ) := hτF.of_mem_subs hμs
  have hN : NFL (Q ++ [π]) := hμ ▸ nfl_summands hμF
  have hQN := nfl_append_left hN
  have hQF := wnf_ofSummands hQN
  have hπO : ∀ c, τ ≠ .Om c := fun c e => by
    subst e
    exact hμ1 rfl
  have hbig : ∀ ζ, WNF ζ → Lt ζ π → (info R).seq.big ζ =
      .Psi (oadd (ofSummands Q) ((info π).seq.big ζ)) τ Y' := by
    intro ζ hζF hζπ
    have hxF := (hπU.good.1 ζ hζF hζπ).1
    rw [hseq]
    show Tm.Psi (oadd (ofSummands Q) (nsum .zero (nsum .zero ((info π).seq.big ζ)))) τ Y' = _
    rw [zero_nsum _ hxF, zero_nsum _ hxF]
  have hμR : Lt (mi τ) R := by rw [hRe]; exact mi_lt_psi0 hRF' hμτ hμ1
  have hμRs : mi τ ∈ subs R := by rw [hRe]; exact subs_psi_p hμs
  intro k hL
  obtain ⟨γ, hγe⟩ : ∃ γ : Nat → Tm, γ = gamT .zero π pre (info R).seq .zero .zero := ⟨_, rfl⟩
  rw [← hγe] at hγF hγπ hmono hle1 hlt_t hL hnat hT habs ⊢
  have hxF := (hπU.good.1 _ (hγF k) (hγπ k)).1
  have hx'F := (hπU.good.1 _ (hγF (k + 1)) (hγπ (k + 1))).1
  have hx'π := (hπU.good.1 _ (hγF (k + 1)) (hγπ (k + 1))).2
  have hxx' := hπU.good.2 _ _ (hγF k) (hγF (k + 1)) (hmono k) (hγπ (k + 1))
  obtain ⟨-, -, -, hyF0, -, hRG⟩ := psi_level_lo hπt (hRe ▸ hRF) (hRe ▸ hdR) (hγF k) (hγπ k)
  obtain ⟨-, -, -, hy'F0, hy'R, -⟩ := psi_level_lo hπt (hRe ▸ hRF) (hRe ▸ hdR) (hγF (k + 1)) (hγπ (k + 1))
  rw [← hRe] at hyF0 hRG hy'F0 hy'R
  have hyF := hyF0
  have hy'F := hy'F0
  rw [hbig _ (hγF k) (hγπ k)] at hyF
  rw [hbig _ (hγF (k + 1)) (hγπ (k + 1))] at hy'F
  have hz'F := wnf_oadd hQF hx'F
  have hzF := wnf_oadd hQF hxF
  have hzz' := oadd_lt_oadd hQF hxF hx'F hxx'
  have hz'μ : Lt (oadd (ofSummands Q) ((info π).seq.big (γ (k + 1)))) (mi τ) := hy'F.psi.mlt
  have hz'τ := lt_transY hz'F hμF hτF hz'μ hμτ
  have hμy : Lt (mi τ) ((info R).seq.big (γ k)) := hRG _ (hγF k) (hγπ k) _ hμRs hμR.ne hμR
  rw [hbig _ (hγF k) (hγπ k)] at hμy
  have hz'y := lt_transY hz'F hμF hyF hz'μ hμy
  -- 目標は `R` か `t` の部分項（`k = 0` なら `R` の部分項）
  have htg : TgtOK (fun ρ => ρ ∈ subs R ∨ (k ≠ 0 ∧ ρ ∈ subs (.Psi .zero π X))) ((info R).seq.big (γ k)) := by
    rcases k with _ | k
    · have h0 : γ 0 = .zero := by rw [hγe]; rfl
      rw [h0]
      exact ((seqOK_val (info_OK R).1).2 .zero (tgtOK_zero _)).mono fun _ h => Or.inl h
    · have hγt : TgtOK (· ∈ subs (.Psi .zero π X)) (γ (k + 1)) := by
        rw [← hnat k]
        exact tgtInv_nat _ k
      exact ((seqOK_val ((info_OK R).1.mono fun _ h => subs_trans hRs h)).2 _ hγt).mono
        fun _ h => Or.inr ⟨Nat.succ_ne_zero k, h⟩
  rw [hbig _ (hγF k) (hγπ k)] at htg
  rw [hbig _ (hγF k) (hγπ k), hbig _ (hγF (k + 1)) (hγπ (k + 1))]
  refine lbi_idx hyF hy'F hπO hzz' hz'τ ?_ (fun d hdF hyd => WFY.inC_of_ltY Y' hz'F hdF
      (lt_transY hz'F hμF hdF hz'μ (lt_transY hμF hyF hdF hμy hyd)))
    (lbi_oadd_pre hQN hxF hx'F (Or.inr hxx') (ge_of_last hN hπF hx'F hx'π) hL)
  refine regLB_of_tgt hyF hy'F _ htg fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | ⟨hk0, hρ⟩
  · rw [← hbig _ (hγF k) (hγπ k)] at h1
    rw [← hbig _ (hγF (k + 1)) (hγπ (k + 1))] at h2
    have hρR : Lt ρ R := lt_of_le_of_ltY hρF hy'F0 hRF h2 hy'R
    exact Lt.asymmY hyF0 hρF h1 (hRG _ (hγF k) (hγπ k) ρ hρ hρR.ne hρR)
  · -- `t` の部分項：添字の隙間
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hxe : (info π).seq.big (γ (k' + 1)) = γ (k' + 1) := habs k'
    have hx'e : (info π).seq.big (γ (k' + 1 + 1)) = γ (k' + 1 + 1) := habs (k' + 1)
    have hxp : isPrincipal ((info π).seq.big (γ (k' + 1))) = true := by rw [hxe, hT k']; rfl
    have hx'p : isPrincipal ((info π).seq.big (γ (k' + 1 + 1))) = true := by rw [hx'e, hT (k' + 1)]; rfl
    have hxπ := (hπU.good.1 _ (hγF (k' + 1)) (hγπ (k' + 1))).2
    have hsA : summands (oadd (ofSummands Q) ((info π).seq.big (γ (k' + 1)))) =
        Q ++ [(info π).seq.big (γ (k' + 1))] := by
      rw [summands_oadd_le hQN hxF (ge_of_last hN hπF hxF hxπ), summands_principal hxp]
    have hsA' : summands (oadd (ofSummands Q) ((info π).seq.big (γ (k' + 1 + 1)))) =
        Q ++ [(info π).seq.big (γ (k' + 1 + 1))] := by
      rw [summands_oadd_le hQN hx'F (ge_of_last hN hπF hx'F hx'π), summands_principal hx'p]
    have hzG : ∀ u, u ∈ subs (.Psi .zero π X) → Le (oadd (ofSummands Q) ((info π).seq.big (γ (k' + 1)))) u →
        Le u (oadd (ofSummands Q) ((info π).seq.big (γ (k' + 1 + 1)))) → False := by
      intro u hu hu1 hu2
      have huF := ht.of_mem_subs hu
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hxF hxp hx'F hx'p
        (Or.inr hxx') huF hsA hsA' hu1 hu2
      have hhs : h ∈ subs (.Psi .zero π X) := subs_trans hu (mem_subs_of_mem_summands hm)
      have hhF := ht.of_mem_subs hhs
      rw [hxe] at hh1
      rw [hx'e] at hh2
      have hht : Lt h (.Psi .zero π X) := lt_of_le_of_ltY hhF (hγF (k' + 1 + 1)) ht hh2 (hlt_t (k' + 1))
      have hg := hgap 0 h hhs hht.ne hht
      rw [hnat 0] at hg
      exact not_lt_of_leY (hγF 1) hhF (le_transY (hγF 1) (hγF (k' + 1)) hhF (hle1 k') hh1) hg
    exact gap_idx (· ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv) (fun v u hv hu => subs_trans hv hu)
      hyF hy'F hπO hzz' hz'y hzG ρ hρ (Or.inr h1) h2

/-- 内側の梯子の添字型の段（中の列は背骨 `R'`）：`R = Ψ^0_τ(Y)`、`m(τ) = Q ⊕ R'`、
    `R[ζ] = Ψ^{Q ⊕ R'[ζ]}_τ(Y')` -/
theorem inner_idx {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)
    {τ Y Y' R' : Tm} {Q : List Tm} (hRe : R = .Psi .zero τ Y) (hμ : summands (mi τ) = Q ++ [R'])
    (hseq : (info R).seq = .app τ (.idx τ Y') Q R' (info R').seq .zero .zero) (hμτ : Lt (mi τ) τ)
    (hsp' : PSpine π R') :
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) := by
  obtain ⟨hnat, hγF, hγπ, hT, habs⟩ := tower_in_facts ht hsum hdR hRπ j he
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  have hI := seqI_all _ ht
  unfold SeqI at hI
  rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
  have hgap := hI.2
  have hgood := hI.1.good
  have hγ0 : gamT .zero π pre (info R).seq .zero .zero 0 = .zero := rfl
  have hγ1 : gamT .zero π pre (info R).seq .zero .zero 1 ≠ .zero := by rw [hT 0]; intro e; cases e
  have hmono : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact zero_lt hγ1
    | succ k =>
      have h := (hgood k).2.2
      rw [hnat k, hnat (k + 1)] at h
      exact h
  have hle1 : ∀ k, Le (gamT .zero π pre (info R).seq .zero .zero 1)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono (k + 1)))
  have hlt_t : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero (k + 1)) (.Psi .zero π X) := by
    intro k
    rw [← hnat k]
    exact (hgood k).2.1
  -- 目標 `π` の列
  have hπ1 : π ≠ .one := fun e => by
    subst e
    rcases hπt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨ζ, κ, b, e, -⟩ <;> cases e
  have hrd : dom π = .big π := by
    show (info π).seq.dom = _
    rw [info_tgt_reg hπt]
    rfl
  obtain ⟨hπU, -⟩ := seqI_dom_big hπF hrd
  -- 添字型の段
  have hRF' := hRF
  rw [hRe] at hRF'
  have hτF := hRF'.psi.piF
  have hτt := hRF'.psi.tgt
  have hR'm : R' ∈ summands (mi τ) := by rw [hμ]; exact List.mem_append_right _ List.mem_cons_self
  have hrd' : (info R').seq.dom = .big π := hsp'.domBig hπt
  have hR'1 : R' ≠ .one := fun e => by
    rw [e] at hrd'
    simp [info, SeqD.dom] at hrd'
  have hμ1 : mi τ ≠ .one := fun e => by
    rw [e] at hR'm
    exact hR'1 (by simpa [summands] using hR'm)
  have hμs := mi_mem_subs hτt hμ1
  have hμF : WNF (mi τ) := hτF.of_mem_subs hμs
  have hN : NFL (Q ++ [R']) := hμ ▸ nfl_summands hμF
  have hR'F : WNF R' := hμF.of_mem_subs (mem_subs_of_mem_summands hR'm)
  obtain ⟨hR'U, -⟩ := seqI_dom_big hR'F hrd'
  have hR'sR : R' ∈ subs R := by rw [hRe]; exact subs_psi_p (subs_trans hμs (mem_subs_of_mem_summands hR'm))
  have hR's : R' ∈ subs (.Psi .zero π X) := subs_trans hRs hR'sR
  have hQN := nfl_append_left hN
  have hQF := wnf_ofSummands hQN
  have hπO : ∀ c, τ ≠ .Om c := fun c e => by
    subst e
    exact hμ1 rfl
  have hbig : ∀ ζ, WNF ζ → Lt ζ π → (info R).seq.big ζ =
      .Psi (oadd (ofSummands Q) ((info R').seq.big ζ)) τ Y' := by
    intro ζ hζF hζπ
    have hxF := (hR'U.good.1 ζ hζF hζπ).1
    rw [hseq]
    show Tm.Psi (oadd (ofSummands Q) (nsum .zero (nsum .zero ((info R').seq.big ζ)))) τ Y' = _
    rw [zero_nsum _ hxF, zero_nsum _ hxF]
  have hμR : Lt (mi τ) R := by rw [hRe]; exact mi_lt_psi0 hRF' hμτ hμ1
  have hμRs : mi τ ∈ subs R := by rw [hRe]; exact subs_psi_p hμs
  -- `R'` の `π` についての前線は `γ_1` 未満
  have hπR : Lt π R := by
    rw [hRe]; exact (psi_level_lo hπt hRF' (hRe ▸ hdR) WNF.zero (zero_lt hπt.ne_zero)).1
  have hπτ : Lt π τ := lt_transY hπF hRF hτF hπR (by rw [hRe]; exact lt_psi_targetY hRF')
  have hnτπ : ¬ Lt τ π := Lt.asymmY hπF hτF hπτ
  have hnRπ : ¬ Lt R π := Lt.asymmY hπF hRF hπR
  have hfrμ : ∀ f, f ∈ fr π (mi τ) → f ∈ fr π R := by
    intro f hf
    rw [hRe] at hnRπ ⊢
    have hfτ : f ∈ fr π τ := by
      rcases hτt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
      · exact absurd rfl (hπO c)
      · simp only [fr, hnτπ, ↓reduceIte]
        exact hf
      · simp only [fr, hnτπ, ↓reduceIte, List.mem_append]
        exact Or.inl (Or.inl hf)
    simp only [fr, hnRπ, ↓reduceIte, List.mem_append]
    exact Or.inl (Or.inr hfτ)
  have hfr' : ∀ f, f ∈ fr π R' → Lt f (gamT .zero π pre (info R).seq .zero .zero 1) := by
    intro f hf
    have hfR : f ∈ fr π R := hfrμ f ((mem_fr_iff hμF).mpr ⟨R', hR'm, hf⟩)
    have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨R, hRm, hfR⟩
    have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
    have h := hgap 0 f (subs_psi_a (fr_spec hfX).1) hft.ne hft
    rw [hnat 0] at h
    exact h
  intro k hL
  have hL' := inner_spine_gen ht hd hsum hdR hRπ j he hsp' hR's hR'F hfr' k hL
  obtain ⟨γ, hγe⟩ : ∃ γ : Nat → Tm, γ = gamT .zero π pre (info R).seq .zero .zero := ⟨_, rfl⟩
  rw [← hγe] at hγF hγπ hmono hle1 hlt_t hL hL' hnat hT habs ⊢
  have hxF := (hR'U.good.1 _ (hγF k) (hγπ k)).1
  have hx'F := (hR'U.good.1 _ (hγF (k + 1)) (hγπ (k + 1))).1
  have hx'π := (hR'U.good.1 _ (hγF (k + 1)) (hγπ (k + 1))).2
  have hxx' := hR'U.good.2 _ _ (hγF k) (hγF (k + 1)) (hmono k) (hγπ (k + 1))
  obtain ⟨-, -, -, hyF0, -, hRG⟩ := psi_level_lo hπt (hRe ▸ hRF) (hRe ▸ hdR) (hγF k) (hγπ k)
  obtain ⟨-, -, -, hy'F0, hy'R, -⟩ := psi_level_lo hπt (hRe ▸ hRF) (hRe ▸ hdR) (hγF (k + 1)) (hγπ (k + 1))
  rw [← hRe] at hyF0 hRG hy'F0 hy'R
  have hyF := hyF0
  have hy'F := hy'F0
  rw [hbig _ (hγF k) (hγπ k)] at hyF
  rw [hbig _ (hγF (k + 1)) (hγπ (k + 1))] at hy'F
  have hz'F := wnf_oadd hQF hx'F
  have hzF := wnf_oadd hQF hxF
  have hzz' := oadd_lt_oadd hQF hxF hx'F hxx'
  have hz'μ : Lt (oadd (ofSummands Q) ((info R').seq.big (γ (k + 1)))) (mi τ) := hy'F.psi.mlt
  have hz'τ := lt_transY hz'F hμF hτF hz'μ hμτ
  have hμy : Lt (mi τ) ((info R).seq.big (γ k)) := hRG _ (hγF k) (hγπ k) _ hμRs hμR.ne hμR
  rw [hbig _ (hγF k) (hγπ k)] at hμy
  have hz'y := lt_transY hz'F hμF hyF hz'μ hμy
  -- 目標は `R` か `t` の部分項（`k = 0` なら `R` の部分項）
  have htg : TgtOK (fun ρ => ρ ∈ subs R ∨ (k ≠ 0 ∧ ρ ∈ subs (.Psi .zero π X))) ((info R).seq.big (γ k)) := by
    rcases k with _ | k
    · have h0 : γ 0 = .zero := by rw [hγe]; rfl
      rw [h0]
      exact ((seqOK_val (info_OK R).1).2 .zero (tgtOK_zero _)).mono fun _ h => Or.inl h
    · have hγt : TgtOK (· ∈ subs (.Psi .zero π X)) (γ (k + 1)) := by
        rw [← hnat k]
        exact tgtInv_nat _ k
      exact ((seqOK_val ((info_OK R).1.mono fun _ h => subs_trans hRs h)).2 _ hγt).mono
        fun _ h => Or.inr ⟨Nat.succ_ne_zero k, h⟩
  rw [hbig _ (hγF k) (hγπ k)] at htg
  rw [hbig _ (hγF k) (hγπ k), hbig _ (hγF (k + 1)) (hγπ (k + 1))]
  refine lbi_idx hyF hy'F hπO hzz' hz'τ ?_ (fun d hdF hyd => WFY.inC_of_ltY Y' hz'F hdF
      (lt_transY hz'F hμF hdF hz'μ (lt_transY hμF hyF hdF hμy hyd)))
    (lbi_oadd_pre hQN hxF hx'F (Or.inr hxx') (ge_of_last hN hR'F hx'F hx'π) hL')
  refine regLB_of_tgt hyF hy'F _ htg fun ρ hρ hρF hreg h1 h2 => ?_
  rcases hρ with hρ | ⟨hk0, hρ⟩
  · rw [← hbig _ (hγF k) (hγπ k)] at h1
    rw [← hbig _ (hγF (k + 1)) (hγπ (k + 1))] at h2
    have hρR : Lt ρ R := lt_of_le_of_ltY hρF hy'F0 hRF h2 hy'R
    exact Lt.asymmY hyF0 hρF h1 (hRG _ (hγF k) (hγπ k) ρ hρ hρR.ne hρR)
  · -- `t` の部分項：添字の隙間
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hξp : isPrincipal (γ (k' + 1)) = true := by rw [hT k']; rfl
    have hηp : isPrincipal (γ (k' + 1 + 1)) = true := by rw [hT (k' + 1)]; rfl
    have hxp : isPrincipal ((info R').seq.big (γ (k' + 1))) = true := hsp'.prin (by rw [habs k']; exact hξp) (hγF (k' + 1))
    have hx'p : isPrincipal ((info R').seq.big (γ (k' + 1 + 1))) = true :=
      hsp'.prin (by rw [habs (k' + 1)]; exact hηp) (hγF (k' + 1 + 1))
    have hxπ := (hR'U.good.1 _ (hγF (k' + 1)) (hγπ (k' + 1))).2
    have hsA : summands (oadd (ofSummands Q) ((info R').seq.big (γ (k' + 1)))) =
        Q ++ [(info R').seq.big (γ (k' + 1))] := by
      rw [summands_oadd_le hQN hxF (ge_of_last hN hR'F hxF hxπ), summands_principal hxp]
    have hsA' : summands (oadd (ofSummands Q) ((info R').seq.big (γ (k' + 1 + 1)))) =
        Q ++ [(info R').seq.big (γ (k' + 1 + 1))] := by
      rw [summands_oadd_le hQN hx'F (ge_of_last hN hR'F hx'F hx'π), summands_principal hx'p]
    have hG0 : ∀ v, v ∈ subs (.Psi .zero π X) → Le (γ (k' + 1)) v → Le v (γ (k' + 1 + 1)) → False := by
      intro v hv h1 h2
      have hvF := ht.of_mem_subs hv
      have hvt : Lt v (.Psi .zero π X) := lt_of_le_of_ltY hvF (hγF (k' + 1 + 1)) ht h2 (hlt_t (k' + 1))
      have h := hgap 0 v hv hvt.ne hvt
      rw [hnat 0] at h
      exact not_lt_of_leY (hγF 1) hvF (le_transY (hγF 1) (hγF (k' + 1)) hvF (hle1 k') h1) h
    have SG := spine_gap (fun v => v ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv)
      (fun v u hv hu => subs_trans hv hu) hπF hπt (hγF (k' + 1)) (hγF (k' + 1 + 1)) (hmono (k' + 1))
      (hγπ (k' + 1 + 1)) (habs k') (habs (k' + 1)) hξp hηp hG0
    have hGR' := (SG R' hsp' hR's hR'F).1
    have hzG : ∀ u, u ∈ subs (.Psi .zero π X) → Le (oadd (ofSummands Q) ((info R').seq.big (γ (k' + 1)))) u →
        Le u (oadd (ofSummands Q) ((info R').seq.big (γ (k' + 1 + 1)))) → False := by
      intro u hu hu1 hu2
      have huF := ht.of_mem_subs hu
      obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hxF hxp hx'F hx'p
        (Or.inr hxx') huF hsA hsA' hu1 hu2
      exact hGR' h (subs_trans hu (mem_subs_of_mem_summands hm)) hh1 hh2
    exact gap_idx (· ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv) (fun v u hv hu => subs_trans hv hu)
      hyF hy'F hπO hzz' hz'y hzG ρ hρ (Or.inr h1) h2

/-- 内側の梯子の `Ξ` 型の段（中の列は目標 `π` そのもの）：`R = Ψ^0_{Ξ_n(q)}(q+1)`、`q = Q ⊕ π`、
    `R[ζ] = Ξ_n(Q ⊕ (π[ζ] + 1))` -/
theorem inner_xi_base {π X : Tm} {pre : List Tm} {R : Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hsum : summands X = pre ++ [R]) (hdR : dom R = .big π)
    (hRπ : R ≠ π) (j : Nat)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero)
    {n : Nat} {q : Tm} {Q : List Tm} (hRe : R = .Psi .zero (.Xi n q) (sc q)) (hsq : summands q = Q ++ [π])
    (hseq : (info R).seq = .app (.Xi n q) (.xi n) Q π (info π).seq .zero .one) :
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) := by
  obtain ⟨hnat, hγF, hγπ, hT, habs⟩ := tower_in_facts ht hsum hdR hRπ j he
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hRm : R ∈ summands X := by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self
  have hRF : WNF R := hXF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hRs : R ∈ subs (.Psi .zero π X) := subs_psi_a (mem_subs_of_mem_summands hRm)
  have hI := seqI_all _ ht
  unfold SeqI at hI
  rw [show (info (Tm.Psi .zero π X)).seq.dom = .omega from hd] at hI
  have hgap := hI.2
  have hgood := hI.1.good
  have hγ0 : gamT .zero π pre (info R).seq .zero .zero 0 = .zero := rfl
  have hγ1 : gamT .zero π pre (info R).seq .zero .zero 1 ≠ .zero := by rw [hT 0]; intro e; cases e
  have hmono : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero k)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    cases k with
    | zero => rw [hγ0]; exact zero_lt hγ1
    | succ k =>
      have h := (hgood k).2.2
      rw [hnat k, hnat (k + 1)] at h
      exact h
  have hle1 : ∀ k, Le (gamT .zero π pre (info R).seq .zero .zero 1)
      (gamT .zero π pre (info R).seq .zero .zero (k + 1)) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact le_transY (hγF 1) (hγF (k + 1)) (hγF (k + 2)) ih (Or.inr (hmono (k + 1)))
  have hlt_t : ∀ k, Lt (gamT .zero π pre (info R).seq .zero .zero (k + 1)) (.Psi .zero π X) := by
    intro k
    rw [← hnat k]
    exact (hgood k).2.1
  -- 目標 `π` の列
  have hπ1 : π ≠ .one := fun e => by
    subst e
    rcases hπt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨ζ, κ, b, e, -⟩ <;> cases e
  have hrd : dom π = .big π := by
    show (info π).seq.dom = _
    rw [info_tgt_reg hπt]
    rfl
  obtain ⟨hπU, -⟩ := seqI_dom_big hπF hrd
  -- `Ξ` 型の段
  have hRF' := hRF
  rw [hRe] at hRF'
  have hρF := hRF'.psi.piF
  have hqF := hρF.xi.2.1
  have hnn : 1 ≤ n := hρF.xi.1
  have hKnF : WNF (.K n) := WNF.K' hnn
  have hN : NFL (Q ++ [π]) := hsq ▸ nfl_summands hqF
  have hQN := nfl_append_left hN
  have hQF := wnf_ofSummands hQN
  have hbig : ∀ ζ, WNF ζ → Lt ζ π → (info R).seq.big ζ =
      .Xi n (oadd (ofSummands Q) (succT ((info π).seq.big ζ))) := by
    intro ζ hζF hζπ
    have hxF := (hπU.good.1 ζ hζF hζπ).1
    rw [hseq]
    show Tm.Xi n (oadd (ofSummands Q) (nsum .one (nsum .zero ((info π).seq.big ζ)))) = _
    rw [zero_nsum _ hxF, nsum_one_left hxF]
  intro k hL
  obtain ⟨γ, hγe⟩ : ∃ γ : Nat → Tm, γ = gamT .zero π pre (info R).seq .zero .zero := ⟨_, rfl⟩
  rw [← hγe] at hγF hγπ hmono hle1 hlt_t hL hnat hT habs ⊢
  have hxF := (hπU.good.1 _ (hγF k) (hγπ k)).1
  have hxπ := (hπU.good.1 _ (hγF k) (hγπ k)).2
  have hx'F := (hπU.good.1 _ (hγF (k + 1)) (hγπ (k + 1))).1
  have hx'π := (hπU.good.1 _ (hγF (k + 1)) (hγπ (k + 1))).2
  have hxx' := hπU.good.2 _ _ (hγF k) (hγF (k + 1)) (hmono k) (hγπ (k + 1))
  have hx'e : (info π).seq.big (γ (k + 1)) = γ (k + 1) := habs k
  have hx'p : isPrincipal ((info π).seq.big (γ (k + 1))) = true := by rw [hx'e, hT k]; rfl
  obtain ⟨-, -, hπy0, hyF0, -, hRG⟩ := psi_level_lo hπt (hRe ▸ hRF) (hRe ▸ hdR) (hγF k) (hγπ k)
  obtain ⟨-, -, -, hy'F0, hy'R, -⟩ := psi_level_lo hπt (hRe ▸ hRF) (hRe ▸ hdR) (hγF (k + 1)) (hγπ (k + 1))
  rw [← hRe] at hπy0 hyF0 hRG hy'F0 hy'R
  have hyF := hyF0
  have hy'F := hy'F0
  have hπy := hπy0
  rw [hbig _ (hγF k) (hγπ k)] at hyF hπy
  rw [hbig _ (hγF (k + 1)) (hγπ (k + 1))] at hy'F
  have hge := ge_of_last hN hπF hx'F hx'π
  have hgex := ge_of_last hN hπF hxF hxπ
  have hN' : NFL (Q ++ [(info π).seq.big (γ (k + 1))]) :=
    nfl_append hQN (nfl_of_wnf_principal hx'F hx'p) fun a b ha hb => by
      have hb' : b = (info π).seq.big (γ (k + 1)) := by simpa using hb.symm
      subst hb'
      exact ne_gt_of_le (hge a (List.mem_of_getLast? ha) _
        (by rw [summands_principal hx'p]; exact List.mem_singleton.mpr rfl))
  have hgs : ∀ s, s ∈ Q → ∀ u, u ∈ summands (succT ((info π).seq.big (γ k))) → Le u s := by
    intro s hs u hu
    rw [summands_succT] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hgex s hs u hu
    · rw [List.mem_singleton.mp hu]
      by_cases e : s = .one
      · exact Or.inl e.symm
      · exact Or.inr (one_lt_of_prin (hQN.1 s hs).1 (hQN.1 s hs).2 e)
  have hgs' : ∀ s, s ∈ Q → ∀ u, u ∈ summands (succT ((info π).seq.big (γ (k + 1)))) → Le u s := by
    intro s hs u hu
    rw [summands_succT] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hge s hs u hu
    · rw [List.mem_singleton.mp hu]
      by_cases e : s = .one
      · exact Or.inl e.symm
      · exact Or.inr (one_lt_of_prin (hQN.1 s hs).1 (hQN.1 s hs).2 e)
  have hηy : Lt (γ (k + 1)) (.Xi n (oadd (ofSummands Q) (succT ((info π).seq.big (γ k))))) :=
    lt_transY (hγF (k + 1)) hπF hyF (hγπ (k + 1)) hπy
  -- 目標は `R` か `t` の部分項（`k = 0` なら `R` の部分項）
  have htg : TgtOK (fun ρ => ρ ∈ subs R ∨ (k ≠ 0 ∧ ρ ∈ subs (.Psi .zero π X))) ((info R).seq.big (γ k)) := by
    rcases k with _ | k
    · have h0 : γ 0 = .zero := by rw [hγe]; rfl
      rw [h0]
      exact ((seqOK_val (info_OK R).1).2 .zero (tgtOK_zero _)).mono fun _ h => Or.inl h
    · have hγt : TgtOK (· ∈ subs (.Psi .zero π X)) (γ (k + 1)) := by
        rw [← hnat k]
        exact tgtInv_nat _ k
      exact ((seqOK_val ((info_OK R).1.mono fun _ h => subs_trans hRs h)).2 _ hγt).mono
        fun _ h => Or.inr ⟨Nat.succ_ne_zero k, h⟩
  rw [hbig _ (hγF k) (hγπ k)] at htg
  rw [hbig _ (hγF k) (hγπ k), hbig _ (hγF (k + 1)) (hγπ (k + 1))]
  refine lbi_xi_level hyF hy'F hN' hxF hxx'
    (fun v hv h1 h2 => descT_of_LBI ⟨v, hv⟩ (Or.inr h1) (LBI.mono hv hx'F hL h2)) (fun f hf => ?_) ?_
  · -- 前線
    rcases mem_fr_oadd hQF (succT_WNF hx'F) hf with h | h
    · exact Or.inr (FWOrder.k2x hyF f (fr_oadd_of_pre hQN (succT_WNF hxF) hgs h))
    · rw [fr_succT, hx'e] at h
      exact Or.inr (lt_of_le_of_ltY ((hγF (k + 1)).of_mem_subs (fr_spec h).1) (hγF (k + 1)) hyF
        (fr_leY hKnF (hγF (k + 1)) h) hηy)
  · -- 正則項の性質
    refine regLB_of_tgt hyF hy'F _ htg fun ρ hρ hρF hreg h1 h2 => ?_
    rcases hρ with hρ | ⟨hk0, hρ⟩
    · rw [← hbig _ (hγF k) (hγπ k)] at h1
      rw [← hbig _ (hγF (k + 1)) (hγπ (k + 1))] at h2
      have hρR : Lt ρ R := lt_of_le_of_ltY hρF hy'F0 hRF h2 hy'R
      exact Lt.asymmY hyF0 hρF h1 (hRG _ (hγF k) (hγπ k) ρ hρ hρR.ne hρR)
    · -- `t` の部分項：`Ξ` の隙間
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hxe : (info π).seq.big (γ (k' + 1)) = γ (k' + 1) := habs k'
      have hxp : isPrincipal ((info π).seq.big (γ (k' + 1))) = true := by rw [hxe, hT k']; rfl
      have hx1 : (info π).seq.big (γ (k' + 1)) ≠ .one := by rw [hxe, hT k']; intro e; cases e
      have hx'1 : (info π).seq.big (γ (k' + 1 + 1)) ≠ .one := by rw [hx'e, hT (k' + 1)]; intro e; cases e
      have hsA : summands (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1))))) =
          Q ++ (info π).seq.big (γ (k' + 1)) :: [.one] := by
        rw [summands_oadd_le hQN (succT_WNF hxF) hgs, summands_succT, summands_principal hxp]
        rfl
      have hsA' : summands (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1 + 1))))) =
          Q ++ (info π).seq.big (γ (k' + 1 + 1)) :: [.one] := by
        rw [summands_oadd_le hQN (succT_WNF hx'F) hgs', summands_succT, summands_principal hx'p]
        rfl
      have hAF := wnf_oadd hQF (succT_WNF hxF)
      have hA'F := wnf_oadd hQF (succT_WNF hx'F)
      have hAA' : Lt (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1)))))
          (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1 + 1))))) :=
        oadd_lt_oadd hQF (succT_WNF hxF) (succT_WNF hx'F) (succT_lt_succT hxF hx'F hxx')
      have hAG : ∀ u, u ∈ subs (.Psi .zero π X) →
          Le (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1))))) u →
          Le u (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1 + 1))))) → False := by
        intro u hu hu1 hu2
        have huF := ht.of_mem_subs hu
        obtain ⟨h, hm, hh1, hh2⟩ := sandwich_summand (fun s hs => hQN.1 s hs) hxF hxp hx'F hx'p
          (Or.inr hxx') huF hsA hsA' hu1 hu2
        have hhs : h ∈ subs (.Psi .zero π X) := subs_trans hu (mem_subs_of_mem_summands hm)
        have hhF := ht.of_mem_subs hhs
        rw [hxe] at hh1
        rw [hx'e] at hh2
        have hht : Lt h (.Psi .zero π X) := lt_of_le_of_ltY hhF (hγF (k' + 1 + 1)) ht hh2 (hlt_t (k' + 1))
        have hg := hgap 0 h hhs hht.ne hht
        rw [hnat 0] at hg
        exact not_lt_of_leY (hγF 1) hhF (le_transY (hγF 1) (hγF (k' + 1)) hhF (hle1 k') hh1) hg
      have hCT : ∀ g d, g ∈ subs (.Psi .zero π X) → d ∈ subs (.Psi .zero π X) → WNF g → WNF d →
          Lt (.Xi n (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1)))))) d →
          inC (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1))))) g d = true →
          inC (oadd (ofSummands Q) (succT ((info π).seq.big (γ (k' + 1 + 1))))) g d = true := by
        intro g d _ _ hgF hdF hyd hA
        rw [inC_iff_summands hAF, hsA] at hA
        rw [inC_iff_summands hA'F, hsA']
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hA z (List.mem_append_left _ hz)
        · rcases List.mem_cons.mp hz with hz | hz
          · subst hz
            exact WFY.inC_of_ltY g hx'F hdF (lt_transY hx'F hπF hdF hx'π
              (lt_transY hπF hyF hdF hπy hyd))
          · rw [List.mem_singleton.mp hz]
            simp [inC]
      exact gap_xi (· ∈ subs (.Psi .zero π X)) (fun v hv => ht.of_mem_subs hv) (fun v u hv hu => subs_trans hv hu)
        hyF hy'F hAA' hAG hCT ρ hρ (Or.inr h1) h2

/-- 内側の梯子の残り（添字型で中の列が `π` そのものの段を除く） -/
def InnerLadRest2 : Prop :=
  ∀ π X (pre : List Tm) R j, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → summands X = pre ++ [R] →
    dom R = .big π → R ≠ π →
    (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero →
    SubLad (.Psi .zero π X) → ¬ PSpine π R →
    ¬ (∃ (τ Y Y' : Tm) (Q : List Tm), R = .Psi .zero τ Y ∧ summands (mi τ) = Q ++ [π] ∧
      (info R).seq = .app τ (.idx τ Y') Q π (info π).seq .zero .zero ∧ Lt (mi τ) τ) →
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)))

theorem innerLadRest_of2 (h : InnerLadRest2) : InnerLadRest := by
  intro π X pre R j ht hd hsum hdR hRπ he hsub hsp
  by_cases hx : ∃ (τ Y Y' : Tm) (Q : List Tm), R = .Psi .zero τ Y ∧ summands (mi τ) = Q ++ [π] ∧
      (info R).seq = .app τ (.idx τ Y') Q π (info π).seq .zero .zero ∧ Lt (mi τ) τ
  · obtain ⟨τ, Y, Y', Q, hRe, hμ, hseq, hμτ⟩ := hx
    exact inner_idx_base ht hd hsum hdR hRπ j he hRe hμ hseq hμτ
  · exact h π X pre R j ht hd hsum hdR hRπ he hsub hsp hx

theorem ladderLB_of_leaves230 (hI : InnerLadRest2) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14) (hFL : FloorXiLimRest14)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves229 (innerLadRest_of2 hI) hD hS hSA hSD hSI hFL hFM

/-- 内側の梯子の残り（添字型で中の列が背骨の段を除く） -/
def InnerLadRest3 : Prop :=
  ∀ π X (pre : List Tm) R j, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → summands X = pre ++ [R] →
    dom R = .big π → R ≠ π →
    (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero →
    SubLad (.Psi .zero π X) → ¬ PSpine π R →
    ¬ (∃ (τ Y Y' R' : Tm) (Q : List Tm), R = .Psi .zero τ Y ∧ summands (mi τ) = Q ++ [R'] ∧
      (info R).seq = .app τ (.idx τ Y') Q R' (info R').seq .zero .zero ∧ Lt (mi τ) τ ∧ PSpine π R') →
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)))

theorem innerLadRest2_of3 (h : InnerLadRest3) : InnerLadRest2 := by
  intro π X pre R j ht hd hsum hdR hRπ he hsub hsp _
  by_cases hx : ∃ (τ Y Y' R' : Tm) (Q : List Tm), R = .Psi .zero τ Y ∧ summands (mi τ) = Q ++ [R'] ∧
      (info R).seq = .app τ (.idx τ Y') Q R' (info R').seq .zero .zero ∧ Lt (mi τ) τ ∧ PSpine π R'
  · obtain ⟨τ, Y, Y', R', Q, hRe, hμ, hseq, hμτ, hsp'⟩ := hx
    exact inner_idx ht hd hsum hdR hRπ j he hRe hμ hseq hμτ hsp'
  · exact h π X pre R j ht hd hsum hdR hRπ he hsub hsp hx

theorem ladderLB_of_leaves231 (hI : InnerLadRest3) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14) (hFL : FloorXiLimRest14)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves230 (innerLadRest2_of3 hI) hD hS hSA hSD hSI hFL hFM

/-- 内側の梯子の残り（`Ξ` 型で中の列が `π` そのものの段を除く） -/
def InnerLadRest4 : Prop :=
  ∀ π X (pre : List Tm) R j, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → summands X = pre ++ [R] →
    dom R = .big π → R ≠ π →
    (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre R (shiftN j (info R).seq) .zero .zero →
    SubLad (.Psi .zero π X) → ¬ PSpine π R →
    ¬ (∃ (τ Y Y' R' : Tm) (Q : List Tm), R = .Psi .zero τ Y ∧ summands (mi τ) = Q ++ [R'] ∧
      (info R).seq = .app τ (.idx τ Y') Q R' (info R').seq .zero .zero ∧ Lt (mi τ) τ ∧ PSpine π R') →
    ¬ (∃ (n : Nat) (q : Tm) (Q : List Tm), R = .Psi .zero (.Xi n q) (sc q) ∧ summands q = Q ++ [π] ∧
      (info R).seq = .app (.Xi n q) (.xi n) Q π (info π).seq .zero .one) →
    ∀ k, LBI ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info π).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1))) →
      LBI ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero k))
        ((info R).seq.big (gamT .zero π pre (info R).seq .zero .zero (k + 1)))

theorem innerLadRest3_of4 (h : InnerLadRest4) : InnerLadRest3 := by
  intro π X pre R j ht hd hsum hdR hRπ he hsub hsp hn3
  by_cases hx : ∃ (n : Nat) (q : Tm) (Q : List Tm), R = .Psi .zero (.Xi n q) (sc q) ∧ summands q = Q ++ [π] ∧
      (info R).seq = .app (.Xi n q) (.xi n) Q π (info π).seq .zero .one
  · obtain ⟨n, q, Q, hRe, hsq, hseq⟩ := hx
    exact inner_xi_base ht hd hsum hdR hRπ j he hRe hsq hseq
  · exact h π X pre R j ht hd hsum hdR hRπ he hsub hsp hn3 hx

theorem ladderLB_of_leaves232 (hI : InnerLadRest4) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14) (hFL : FloorXiLimRest14)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves231 (innerLadRest3_of4 hI) hD hS hSA hSD hSI hFL hFM

end RTKA.Fund
