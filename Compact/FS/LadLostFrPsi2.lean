import Compact.FS.LadLostFrPsi

/-! `LostFrPsiRest3` を帰納の仮定つきの葉 `LostFrPsiRest4` に置き換える（引数の最後の加数などへの帰納を使えるように）。 -/

namespace RTKA.Fund

open Tm W

/-- 前線の性質の帰納の仮定 -/
def IHF (n m : Nat) : Prop :=
  ∀ (R p : Tm), sizeOf R ≤ n → 1 ≤ m → WNF R → isPrincipal R = true → dom R = .omega →
    p ∈ fr (.K m) R → p ≠ R → p ∉ fr (.K m) ((info R).seq.nat 0) → FrConcl m R p

/-- 葉：`LostFrPsiRest3` に、より小さい項についての帰納の仮定を付けたもの -/
def LostFrPsiRest4 : Prop :=
  ∀ (n m : Nat) (π X p : Tm), IHF n m → sizeOf (Tm.Psi .zero π X) ≤ n + 1 →
    1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq .zero .zero) →
    FrConcl m (.Psi .zero π X) p

theorem rest4_of_rest3 (h : LostFrPsiRest3) : LostFrPsiRest4 :=
  fun _ m π X p _ _ hm hRF hd hX hRK hp hpR hp0 hR0 hne => h m π X p hm hRF hd hX hRK hp hpR hp0 hR0 hne

theorem frConcl_of_lost3 (hP : LostFrPsiRest4) : ∀ (n m : Nat) (R p : Tm), sizeOf R ≤ n → 1 ≤ m →
    WNF R → isPrincipal R = true → dom R = .omega → p ∈ fr (.K m) R → p ≠ R →
    p ∉ fr (.K m) ((info R).seq.nat 0) → FrConcl m R p := by
  intro n
  induction n with
  | zero => intro m R p hn; cases R <;> simp at hn <;> omega
  | succ n ih =>
  intro m R p hn hm hRF hpr hd hp hpR hp0
  have ih' : ∀ (R p : Tm), sizeOf R ≤ n → 1 ≤ m → WNF R → isPrincipal R = true → dom R = .omega →
      p ∈ fr (.K m) R → p ≠ R → p ∉ fr (.K m) ((info R).seq.nat 0) → FrConcl m R p :=
    fun R p => ih m R p
  cases R with
  | zero => simp [dom, info, SeqD.dom] at hd
  | one => simp [dom, info, SeqD.dom] at hd
  | K _ => simp [dom, info, SeqD.dom] at hd
  | plus _ _ => simp [isPrincipal] at hpr
  | Xi _ _ => rw [dom_xi] at hd; cases hd
  | Psi ζ π X =>
    by_cases hζ : ¬ ζ = .zero
    · simp [dom, info, hζ, SeqD.dom] at hd
    have hζ : ζ = .zero := Classical.byContradiction hζ
    subst hζ
    have hRK : ¬ Lt (.Psi .zero π X) (.K m) := fun h => by
      rw [fr, if_pos h] at hp; simp at hp; exact hpR hp
    have hlR : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hRI := (seqI_dom_nat hRF hd).1.good
    have hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m) := fun k =>
      not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
    have hXF := hRF.psi.aF
    by_cases hX : X = .zero
    · subst hX; exact absurd (not_lost_X0 hRF hd hRK hp) hp0
    have hcase : PsiStep π X ∨ FrConcl m (.Psi .zero π X) p := by
      by_cases hf : ∃ pre L, summands X = pre ++ [L] ∧ dom L = .omega ∧
          (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre L (info L).seq .zero .zero
      · obtain ⟨pre, L, hs, hLd, he⟩ := hf
        have hLF := (summands_WNF _ hXF L (by rw [hs]; simp)).1
        exact Or.inl (psiStep_of_app hXF hs hLF hLd he)
      · exact Or.inr (hP n m π X p ih' hn hm hRF hd hX hRK hp hpR hp0 (hKk 0)
          fun pre L hs hLd he => hf ⟨pre, L, hs, hLd, he⟩)
    rcases hcase with ⟨hXd, hst⟩ | h
    · have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat k) ↔
          f ∈ fr (.K m) π ∨ f ∈ fr (.K m) ((info X).seq.nat k) := fun k f => by
        have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi0_K this
      have hpπ : p ∉ fr (.K m) π := fun h => hp0 ((hfrk 0 p).mpr (Or.inl h))
      have hpX : p ∈ fr (.K m) X := ((mem_fr_psi0_K hRK).mp hp).resolve_left hpπ
      have hpX0 : p ∉ fr (.K m) ((info X).seq.nat 0) := fun h => hp0 ((hfrk 0 p).mpr (Or.inr h))
      have hsz : sizeOf X ≤ n := by simp at hn; omega
      obtain ⟨hpd, hA, hB⟩ := frSum ih' hsz hXF hXd hpX hpX0 hm
      refine ⟨hpd, fun k => by rw [hst k]; rfl, fun k f hf => ?_,
        fun f hf => (hfrk 0 f).mpr (Or.inr (hB f hf))⟩
      rcases (hfrk k f).mp hf with h | h
      · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inl h), (hfrk 0 f).mpr (Or.inl h)⟩
      · rcases hA k f h with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inr h1), (hfrk 0 f).mpr (Or.inr h2)⟩
        · exact Or.inr h3
    · exact h
  | Om c =>
    rw [dom_om] at hd
    by_cases hcs : isSucc c = true
    · rw [if_pos hcs] at hd; cases hd
    rw [if_neg hcs] at hd
    have hcF := hRF.om.1
    have hk : ∀ k, (info (.Om c)).seq.nat k = .Om (sc ((info c).seq.nat k)) := fun k => by
      simp [info, hcs, SeqD.nat]
    have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Om c)).seq.nat k) ↔ f ∈ fr (.K m) ((info c).seq.nat k) :=
      fun k f => by rw [hk k]; show f ∈ fr (.K m) (succT _) ↔ _; rw [fr_succT]
    have hsz : sizeOf c ≤ n := by simp at hn; omega
    have hpc : p ∈ fr (.K m) c := hp
    obtain ⟨hpd, hA, hB⟩ := frSum ih' hsz hcF hd hpc (fun h => hp0 ((hfrk 0 p).mpr h)) hm
    refine ⟨hpd, fun k => by rw [hk k]; rfl, fun k f hf => ?_, fun f hf => (hfrk 0 f).mpr (hB f hf)⟩
    rcases hA k f ((hfrk k f).mp hf) with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨h1, (hfrk 0 f).mpr h2⟩
    · exact Or.inr h3



theorem mkApp_noshift_omega {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} {s : SeqD}
    (hr : r.dom = .omega) (h : mkApp ceil g pre R r P c = some s) : ∃ c', s = .app ceil g pre R r P c' := by
  have hcs : ∀ τ k, canonSecondValid τ ceil g pre R r P k = false := fun τ k => by
    unfold canonSecondValid; rw [hr]
  unfold mkApp at h
  split at h
  · cases h
  · split at h
    · dsimp only at h
      split at h
      · exact ⟨_, (Option.some.inj h).symm⟩
      · split at h
        · cases h
        · split at h
          · exact ⟨_, (Option.some.inj h).symm⟩
          · rw [hcs] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact ⟨_, (Option.some.inj h).symm⟩
    · exact ⟨_, (Option.some.inj h).symm⟩

theorem leB_of_nfl_tail {pre T : List Tm} (h : NFL (pre ++ T)) {t s : Tm} (ht : t ∈ T) (hs : s ∈ pre) :
    leB t s = true := by
  obtain ⟨T1, T2, rfl⟩ := List.append_of_mem ht
  have h' : NFL ((pre ++ T1) ++ t :: T2) := by simpa using h
  have hc := le_of_nfl_append h' s (List.mem_append_left _ hs)
  have htF := (h.1 t (List.mem_append_right _ (by simp))).1
  have hsF := (h.1 s (List.mem_append_left _ hs)).1
  exact le_leB (le_of_ne_gtY htF hsF hc)

/-- 一般の段：`R[k] = Ψ_0(π, pre ⊕ (c ⊕ L[k]))`（`c` の前線は `π` の前線に含まれる）なら、
落ちる種について前線の性質が成り立つ（`L` への帰納） -/
theorem frConcl_gstep {n m : Nat} {π X L c p : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m))
    (hXF : WNF X) (hs : summands X = pre ++ [L]) (hLd : dom L = .omega)
    (hcF : WNF c) (hcπ : ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π)
    (hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) → summands (oadd c ((info L).seq.nat 0)) = hd :: r →
      leB hd s = true)
    (hst : ∀ k, (info (.Psi .zero π X)).seq.nat k = .Psi .zero π (oadd (ofSummands pre) (oadd c ((info L).seq.nat k))))
    (hp : p ∈ fr (.K m) (.Psi .zero π X)) (hp0 : p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0)) :
    FrConcl m (.Psi .zero π X) p := by
  have hLm : L ∈ summands X := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hXF L hLm
  have hXN : NFL (pre ++ [L]) := by rw [← hs]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hcL : ∀ k, WNF (oadd c ((info L).seq.nat k)) := fun k => wnf_oadd hcF (hLI k).1
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat k) ↔
      f ∈ fr (.K m) π ∨ f ∈ fr (.K m) (oadd (ofSummands pre) (oadd c ((info L).seq.nat k))) := fun k f => by
    have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi0_K this
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_left hpreF (hcL 0) hkeep h))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero π X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact (mem_fr_psi0_K hRK).mpr (Or.inr ((mem_fr_iff hXF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩))
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (fr_oadd_of_right hpreF (hcL 0) (fr_oadd_of_right hcF (hLI 0).1 h)))
  have hLX : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) (.Psi .zero π X) := fun f h =>
    (mem_fr_psi0_K hRK).mpr (Or.inr ((mem_fr_iff hXF).mpr ⟨L, hLm, h⟩))
  have hπ0 : ∀ f, f ∈ fr (.K m) π → f ∈ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl h)
  -- 種は `L` の前線にある
  have hpL : p ∈ fr (.K m) L := by
    rcases (mem_fr_psi0_K hRK).mp hp with h | h
    · exact absurd (hπ0 p h) hp0
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hXF).mp h
    rw [hs] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · refine absurd (hpre0 p ?_) hp0
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    · rw [List.mem_singleton] at hs'; subst hs'; exact hps
  obtain ⟨hpd, hA, hB⟩ : dom p = .omega ∧
      (∀ k f, f ∈ fr (.K m) ((info L).seq.nat k) →
        (f ∈ fr (.K m) L ∧ f ∈ fr (.K m) ((info L).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
      (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info L).seq.nat 0)) := by
    by_cases hpL' : p = L
    · subst hpL'; exact ⟨hLd, fun _ _ h => Or.inr h, fun _ h => h⟩
    have := ih L p hsz hm hLF hLpr hLd hpL hpL' fun h => hp0 (hL0 p h)
    exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  refine ⟨hpd, fun k => by rw [hst k]; rfl, fun k f hf => ?_, fun f hf => hL0 f (hB f hf)⟩
  rcases (hfrk k f).mp hf with h | h
  · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inl h), hπ0 f h⟩
  rcases mem_fr_oadd hpreF (hcL k) h with h | h
  · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
  rcases mem_fr_oadd hcF (hLI k).1 h with h | h
  · exact Or.inl ⟨(mem_fr_psi0_K hRK).mpr (Or.inl (hcπ f h)), hπ0 f (hcπ f h)⟩
  rcases hA k f h with ⟨h1, h2⟩ | h3
  · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
  · exact Or.inr h3


/-- 極限の引数で、列が素の近似（`mkApp` の出力）のとき（最後の加数の共終数が ω） -/
theorem frConcl_s0 {n m : Nat} {π X L p : Tm} {pre : List Tm} (ih : IHF n m)
    (hn : sizeOf (Tm.Psi .zero π X) ≤ n + 1) (hm : 1 ≤ m) (hRF : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hRK : ¬ Lt (.Psi .zero π X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m))
    (hs : summands X = pre ++ [L]) (hLd : dom L = .omega)
    (he : (info (.Psi .zero π X)).seq = (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none)
    (hp : p ∈ fr (.K m) (.Psi .zero π X)) (hp0 : p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0)) :
    FrConcl m (.Psi .zero π X) p := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hLm : L ∈ summands X := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hXF L hLm
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hXN : NFL (pre ++ [L]) := by rw [← hs]; exact nfl_summands hXF
  have hR1 : L ≠ .one := fun e => by subst e; simp [dom, info, SeqD.dom] at hLd
  have hsz : sizeOf L ≤ n := by
    have := sizeOf_summand L X hLm
    simp only [Tm.Psi.sizeOf_spec] at hn; omega
  have hrd : (info L).seq.dom = .omega := hLd
  cases hmk : mkApp π (.psi0 π) pre L (info L).seq .zero .zero with
  | none =>
    rw [hmk] at he
    rw [show dom (Tm.Psi .zero π X) = (info (Tm.Psi .zero π X)).seq.dom from rfl, he] at hd
    simp [SeqD.dom] at hd
  | some s =>
    obtain ⟨c', hc'⟩ := mkApp_noshift_omega hrd hmk
    obtain ⟨c, i, hcF, hc⟩ := mkApp_plain_form hRF hs hR1 0 (by omega) hmk
    have hcc : c' = c := by
      rw [hc'] at hc
      cases i with
      | zero => cases hc; rfl
      | succ i => simp [shiftN] at hc
    subst hcc
    have hcT := fun hc0 => mkApp_omega_adj hRF hs hLd 0 (by omega) hmk (i := 0) hc' hc0
    have hnb : ∀ σ, (info L).seq.dom ≠ .big σ := fun σ e => by rw [hrd] at e; cases e
    have hst : ∀ k, (info (.Psi .zero π X)).seq.nat k =
        .Psi .zero π (oadd (ofSummands pre) (oadd c' ((info L).seq.nat k))) := fun k => by
      rw [he, hmk, Option.getD_some, hc', app_nat_of_not_big hnb k]
      show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c' ((info L).seq.nat k)) .zero)) = _
      rw [nsum_zero _ (wnf_oadd hcF (hLI k).1)]
    have hπK : ¬ Lt π (.K m) := fun h => hRK (lt_transY hRF hπF (WNF.K' hm) (lt_psi_targetY hRF) h)
    -- 調整 `c'` の加数は `π` の引数の下限の加数
    have hcT' : c' ≠ .zero → ∃ r T, argR? π = some r ∧ WNF r ∧ summands r = pre ++ T ∧
        ∀ u, u ∈ summands c' → u ∈ T := fun hc0 => by
      obtain ⟨r, T, k, hr, hsr, hck⟩ := hcT hc0
      have hrF : WNF r := by
        cases π with
        | Xi _ q => simp [argR?] at hr; subst hr; exact hπF.xi.2.1
        | Psi _ _ γ => simp [argR?] at hr; subst hr; exact hπF.psi.aF
        | _ => simp [argR?] at hr
      have hrN := nfl_summands hrF
      rw [hsr] at hrN
      refine ⟨r, T, hr, hrF, hsr, fun u hu => ?_⟩
      rw [hck, summands_ofSummands _ fun x hx =>
        (hrN.1 x (List.mem_append_right _ (List.mem_of_mem_take hx))).2] at hu
      exact List.mem_of_mem_take hu
    have hcπ : ∀ f, f ∈ fr (.K m) c' → f ∈ fr (.K m) π := fun f hf => by
      by_cases hc0 : c' = .zero
      · subst hc0; simp [fr] at hf
      obtain ⟨r, T, hr, hrF, hsr, hT⟩ := hcT' hc0
      obtain ⟨u, hu, hfu⟩ := (mem_fr_iff hcF).mp hf
      have hfr : f ∈ fr (.K m) r := (mem_fr_iff hrF).mpr ⟨u, by rw [hsr]; exact List.mem_append_right _ (hT u hu), hfu⟩
      cases π with
      | Xi _ q => simp [argR?] at hr; subst hr; rw [fr, if_neg hπK]; exact hfr
      | Psi _ _ γ => simp [argR?] at hr; subst hr; rw [fr, if_neg hπK]; simp [hfr]
      | _ => simp [argR?] at hr
    have hpreS : summands (ofSummands pre) = pre :=
      summands_ofSummands pre fun x hx => (hXN.1 x (List.mem_append_left _ hx)).2
    have hkeep0 := keep_of_last hXF hs hLF (hLI 0).1 (hLI 0).2.1
    have hkc : ∀ s' u, s' ∈ pre → u ∈ summands c' → leB u s' = true := fun s' u hs' hu => by
      by_cases hc0 : c' = .zero
      · subst hc0; simp [summands] at hu
      obtain ⟨r, T, hr, hrF, hsr, hT⟩ := hcT' hc0
      have hrN := nfl_summands hrF
      rw [hsr] at hrN
      exact leB_of_nfl_tail hrN (hT u hu) hs'
    have hkeep : ∀ s' hd r', s' ∈ summands (ofSummands pre) →
        summands (oadd c' ((info L).seq.nat 0)) = hd :: r' → leB hd s' = true := by
      intro s' hd r' hs' hsum'
      rw [hpreS] at hs'
      cases hL0s : summands ((info L).seq.nat 0) with
      | nil =>
        rw [eq_zero_of_summands_nil hL0s, oadd_zero] at hsum'
        exact hkc s' hd hs' (by rw [hsum']; simp)
      | cons h0 t0 =>
        rw [summands_oadd hL0s (fun x hx => (summands_WNF _ hcF x hx).2)
          (fun x hx => (summands_WNF _ (hLI 0).1 x hx).2)] at hsum'
        cases htw : (summands c').takeWhile (fun s => leB h0 s) with
        | nil =>
          rw [htw, List.nil_append, hL0s] at hsum'
          rw [← (List.cons.inj hsum').1]
          exact hkeep0 s' h0 t0 (by rw [hpreS]; exact hs') hL0s
        | cons a t =>
          rw [htw, List.cons_append] at hsum'
          rw [← (List.cons.inj hsum').1]
          have ha : a ∈ summands c' := (List.takeWhile_sublist _).subset (by rw [htw]; simp)
          exact hkc s' a hs' ha
    exact frConcl_gstep ih hsz hm hRK hKk hXF hs hLd hcF hcπ hkeep hst hp hp0

theorem lostFr_of3 (hP : LostFrPsiRest4) : LostFr := by
  intro m R p hm hRF hpr hd hp hpR hp0 _
  exact frConcl_of_lost3 hP _ m R p (Nat.le_refl _) hm hRF hpr hd hp hpR hp0

theorem ladderLB_of_leaves115 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest4) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves109 hI hD hS hSA hSD hSI hFL (lostFr_of3 hLP) hFM

/-- 葉：`LostFrPsiRest4` で、列が（最後の加数の共終数が ω の）素の近似でもない場合 -/
def LostFrPsiRest5 : Prop :=
  ∀ (n m : Nat) (π X p : Tm), IHF n m → sizeOf (Tm.Psi .zero π X) ≤ n + 1 →
    1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → p ∈ fr (.K m) (.Psi .zero π X) → p ≠ .Psi .zero π X →
    p ∉ fr (.K m) ((info (.Psi .zero π X)).seq.nat 0) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    FrConcl m (.Psi .zero π X) p

theorem rest4_of_rest5 (h : LostFrPsiRest5) : LostFrPsiRest4 := by
  intro n m π X p ih hn hm hRF hd hX hRK hp hpR hp0 hR0 _
  by_cases hf : ∃ pre L, summands X = pre ++ [L] ∧ dom L = .omega ∧
      (info (.Psi .zero π X)).seq = (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none
  · obtain ⟨pre, L, hs, hLd, he⟩ := hf
    have hlR : m < lev (.Psi .zero π X) := by
      apply Classical.byContradiction; intro hc
      exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
    have hRI := (seqI_dom_nat hRF hd).1.good
    have hKk : ∀ k, ¬ Lt ((info (.Psi .zero π X)).seq.nat k) (.K m) := fun k =>
      not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
    exact frConcl_s0 ih hn hm hRF hd hRK hKk hs hLd he hp hp0
  · exact h n m π X p ih hn hm hRF hd hX hRK hp hpR hp0 hR0 fun pre L hs hLd he => hf ⟨pre, L, hs, hLd, he⟩

theorem ladderLB_of_leaves116 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest5) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves115 hI hD hS hSA hSD hSI hFL (rest4_of_rest5 hLP) hFM

end RTKA.Fund
