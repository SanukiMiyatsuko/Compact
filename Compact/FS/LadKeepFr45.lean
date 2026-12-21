import Compact.FS.LadKeepFr44

/-! 一般形の近似の拡張：後ろの加数の前線は種 `P` か、生成の母数（どの近似にも現れる）に入ればよい。
添字の生成 `Ψ^Z_κ(Y - 1)` の分割の後ろの加数は `κ` の前線に入るので、この形になる。 -/

namespace RTKA.Fund

open Tm W

/-- 一般形の近似（後ろの加数の前線は種か生成の母数に入る） -/
def GenForm2 (π X : Tm) (s : SeqD) : Prop :=
  ∃ Y pre R' r rest P c τ g, (r.dom = dom R' ∧ ∀ ξ, r.big ξ = (info R').seq.big ξ) ∧ WNF Y ∧ R'.size < (Tm.Psi .zero π X).size ∧ summands Y = pre ++ R' :: rest ∧
    (∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s →
      f ∈ fr (.K m) P ∨ ∀ Z, ¬ Lt (Gen.ap g Z) (.K m) → f ∈ fr (.K m) (Gen.ap g Z)) ∧
    WNF c ∧ Lt c R' ∧ WNF P ∧ Lt P R' ∧
    (∀ Z, lev (Gen.ap g Z) = lev π) ∧
    (∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) →
      f ∈ fr (.K m) Y ∨ f ∈ fr (.K m) P ∨ ∀ Z, ¬ Lt (Gen.ap g Z) (.K m) → f ∈ fr (.K m) (Gen.ap g Z)) ∧
    s = .app τ g pre R' r P c

theorem GenForm.to2 {π X : Tm} {s : SeqD} (h : GenForm π X s) : GenForm2 π X s := by
  obtain ⟨Y, pre, R', r, rest, P, c, τ, g, hr, hYF, hsz, hsum, hrest, hcF, hcR, hPF, hPR, hlev, hcov, he⟩ := h
  exact ⟨Y, pre, R', r, rest, P, c, τ, g, hr, hYF, hsz, hsum,
    fun m hm hLK s hs f hf => Or.inl (hrest m hm hLK s hs f hf), hcF, hcR, hPF, hPR, hlev, hcov, he⟩

theorem fr_combine_core2 {m : Nat} {g : Gen} {Y R' x c P f : Tm} {pre rest : List Tm} (hYF : WNF Y)
    (hsum : summands Y = pre ++ R' :: rest) (hxF : WNF x) (hcF : WNF c) (hPF : WNF P)
    (hcR : Lt c R') (hPR : Lt P R') (hxR : Lt x R')
    (hR : ∀ f, f ∈ fr (.K m) R' → f ∈ fr (.K m) x)
    (hrest : ∀ s, s ∈ rest → f ∈ fr (.K m) s → f ∈ fr (.K m) P) (hf : f ∈ fr (.K m) Y) :
    f ∈ fr (.K m) (combine g pre c P x) := by
  have hXN : NFL (pre ++ R' :: rest) := by rw [← hsum]; exact nfl_summands hYF
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  have hRp := (summands_WNF _ hYF R' hR'm).2
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  obtain ⟨y, ey, hyF, hyL⟩ := combine_split (g := g) (pre := pre) hcF hPF hxF hRp hcR hPR hxR
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hYF).mp hf
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre) → summands y = hd :: r → leB hd s = true := by
      intro s hd r hs e
      rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs
      exact head_le_pre hXN hyF hyL s hd r hs e
    rw [ey]
    exact fr_oadd_of_left hpreF hyF hkeep hpre'
  rcases List.mem_cons.mp hs' with rfl | hs'
  · exact fr_combine_x g pre c P (hR f hfs)
  · exact fr_combine_P g pre c x (hrest s hs' hfs)

theorem bigKeep_gen2 {π X : Tm} (hIH : ∀ L', L'.size < (Tm.Psi .zero π X).size → BigKeepAt L')
    (h : GenForm2 π X (info (.Psi .zero π X)).seq) : BigKeepAt (.Psi .zero π X) := by
  obtain ⟨Y, pre, R', r, rest, P, c, τ, g, ⟨hrd0, hrb⟩, hYF, hsz, hsum, hrest, hcF, hcR, hPF, hPR, hlev, hcov, he⟩ := h
  intro m σ hm hLF hd hKσ f hf
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom' he hd
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hR'F, -⟩ := summands_WNF _ hYF R' hR'm
  have hdL : dom R' = .big σ := hrd0 ▸ hrd.1
  have hσF := dom_big_wnf hR'F hdL
  have hσ0 : σ ≠ .zero := fun e => by rw [e] at hKσ; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdL).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hσF hLF hKσ hUB.hσle))
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY hLF hm).mpr (by omega))
  have hBe : (info (.Psi .zero π X)).seq.big .zero = g.ap (combine g pre c P ((info R').seq.big .zero)) := by
    rw [he, ← hrb]; rfl
  have hBF := (hUB.good.1 .zero WNF.zero (zero_lt hσ0)).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (g.ap (combine g pre c P ((info R').seq.big .zero))) (.K m) :=
    not_lt_K_of_lev hm hBF (by rw [hlev]; simpa [lev] using hlR)
  rcases hcov m f hm hLK hf with h1 | h1 | h1
  · by_cases hA : ∀ Z, ¬ Lt (Gen.ap g Z) (.K m) → f ∈ fr (.K m) (Gen.ap g Z)
    · exact hA _ hBK
    exact fr_ap g hBK (fr_combine_core2 hYF hsum hbF hcF hPF hcR hPR hbL
      (fun f hf => hIH R' hsz m σ hm hR'F hdL hKσ f hf)
      (fun s hs hfs => (hrest m hm hLK s hs f hfs).resolve_right hA) h1)
  · exact fr_ap g hBK (fr_combine_P g pre c _ h1)
  · exact h1 _ hBK

theorem bigKeepK_gen2 {π X : Tm} (hIH : ∀ L', L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L')
    (h : GenForm2 π X (info (.Psi .zero π X)).seq) : BigKeepKAt (.Psi .zero π X) := by
  obtain ⟨Y, pre, R', r, rest, P, c, τ, g, ⟨hrd0, hrb⟩, hYF, hsz, hsum, hrest, hcF, hcR, hPF, hPR, hlev, hcov, he⟩ := h
  intro m n ξ hm hLF hd hKn hξF hξ f hf
  have hKF : WNF (.K m) := WNF.K' hm
  have hrd := app_big_dom' he hd
  have hR'm : R' ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hR'F, -⟩ := summands_WNF _ hYF R' hR'm
  have hdL : dom R' = .big (.K n) := hrd0 ▸ hrd.1
  have hKnF := dom_big_wnf hR'F hdL
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdL).1.good.1 ξ hξF hξ
  have hUB := (seqI_dom_big hLF hd).1
  have hLK : ¬ Lt (.Psi .zero π X) (.K m) :=
    not_lt_of_leY hKF hLF (Or.inr (lt_of_lt_of_leY hKF hKnF hLF hKn hUB.hσle))
  have hlR : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY hLF hm).mpr (by omega))
  have hBe : (info (.Psi .zero π X)).seq.big ξ = g.ap (combine g pre c P ((info R').seq.big ξ)) := by
    rw [he, ← hrb]; rfl
  have hBF := (hUB.good.1 ξ hξF hξ).1
  rw [hBe] at hBF ⊢
  have hBK : ¬ Lt (g.ap (combine g pre c P ((info R').seq.big ξ))) (.K m) :=
    not_lt_K_of_lev hm hBF (by rw [hlev]; simpa [lev] using hlR)
  rcases hf with hf | hf
  · rcases hcov m f hm hLK hf with h1 | h1 | h1
    · by_cases hA : ∀ Z, ¬ Lt (Gen.ap g Z) (.K m) → f ∈ fr (.K m) (Gen.ap g Z)
      · exact hA _ hBK
      exact fr_ap g hBK (fr_combine_core2 hYF hsum hbF hcF hPF hcR hPR hbL
        (fun f hf => hIH R' hsz m n ξ hm hR'F hdL hKn hξF hξ f (Or.inl hf))
        (fun s hs hfs => (hrest m hm hLK s hs f hfs).resolve_right hA) h1)
    · exact fr_ap g hBK (fr_combine_P g pre c _ h1)
    · exact h1 _ hBK
  · exact fr_ap g hBK (fr_combine_x g pre c P (hIH R' hsz m n ξ hm hR'F hdL hKn hξF hξ f (Or.inr hf)))

/-- 塞がった挿入の添字の生成 `Ψ^{pre ⊕ R[ξ] ⊕ p}_τ(Y - 1)`：分割の後ろの加数の前線は `τ` の前線に入る -/
theorem deadIdxQ_genform2 {π X p τ Y σ R : Tm} {pre : List Tm} {r : SeqD} (G : InsQ π X p τ Y)
    (hs2 : isSucc Y = true) (hτs : τ.size < (Tm.Psi .zero π X).size)
    (hsp : splitGtD p (info τ).fam.mdl = some (pre, R, r))
    (he : (info (.Psi .zero π X)).seq = .app π (.idx τ (pred Y)) pre R r p .zero)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm2 π X (info (.Psi .zero π X)).seq := by
  have hτF := G.hτF
  have hYF := G.hYF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, -⟩ := app_big_dom' rfl hd'
  rcases mdl_cases hτF with ⟨T, hT, hTs, hTF, hTτ⟩ | hT
  · rw [hT] at hsp
    obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hTF ⟨[], by simp⟩ hsp
    subst hr
    have hRm : R ∈ summands T := by rw [hsum]; simp
    obtain ⟨hRF, hRp⟩ := summands_WNF _ hTF _ hRm
    have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
    refine ⟨T, pre, R, (info R).seq, rest, _, .zero, π, .idx τ (pred Y), ⟨rfl, fun _ => rfl⟩, hTF, ?_,
      hsum, ?_, WNF.zero, zero_lt hR0, G.hpF, hpR, fun _ => G.hlevτ, ?_, rfl⟩
    · have := size_le_of_mem_summands T R hRm; omega
    · intro m hm1 hLK s hs' f hf
      have hlR : m < lev (.Psi .zero π X) := by
        apply Classical.byContradiction; intro hc
        exact hLK ((lt_K_iffY G.ht hm1).mpr (by omega))
      have hτK : ¬ Lt τ (.K m) := not_lt_K_of_lev hm1 hτF (by have := G.hlevτ; simp only [lev] at hlR; omega)
      have hfτ := hTτ m f hτK (fr_of_summand hTF (by rw [hsum]; simp [hs']) hf)
      exact Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl hfτ))
    · intro m f hm1 hLK hf
      rcases G.hcov m f hm1 hLK hf with h | h | h
      · rw [← succT_pred hYF hs2, fr_succT] at h
        exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
  · rw [hT] at hsp
    exfalso
    have hm := mem_splitGtD hsp
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    cases hrd

theorem deadMQ_cases2 {π X p τ Y σ : Tm} (G : InsQ π X p τ Y) (hτs : τ.size < (Tm.Psi .zero π X).size)
    (he : (info (.Psi .zero π X)).seq = deadSeqM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm2 π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p) := by
  have hi := G.hidx
  have hYF := G.hYF
  cases hdom : (lastS (info Y).sums).dom with
  | one =>
    have hY0 : Y ≠ .zero := by
      intro e; rw [e] at hdom; simp [info, lastS, SeqD.dom] at hdom
    have hs2 : isSucc Y = true := by
      rw [lastS_dom hYF hY0] at hdom; exact (dom_eq_one_iff hYF).mp hdom
    by_cases hc : (leB τ (mOfT τ) && leB τ (pred Y) && validR τ (pred Y)) = true
    · cases hsp : splitGtD p (info τ).fam.mdl with
      | none => right; rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        left
        exact deadIdxQ_genform2 G hs2 hτs hsp (by rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]) hd
    · right; rw [he]; unfold deadSeqM; simp [hi, hdom, hc]
  | zero | omega | big _ =>
    all_goals
    cases hm : mkApp π (.mahlo p τ) (preT (info Y).sums) (lastT (info Y).sums)
        (lastS (info Y).sums) .zero .zero with
    | none => right; rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
    | some s =>
      left
      have he' : (info (.Psi .zero π X)).seq = s := by rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
      have hY0 : Y ≠ .zero := by
        intro e
        have hd' : (info (.Psi .zero π X)).seq.dom = _ := hd
        rw [he'] at hd'
        have := (mkApp_dom_big_lt hm hd').1
        rw [e] at this; simp [info, lastS, SeqD.dom] at this
      exact (deadMahloQ_genform G hY0 hm he' hd).to2

theorem insMQ_cases2 {π X p τ Y σ : Tm} (G : InsQ π X p τ Y) (hτs : τ.size < (Tm.Psi .zero π X).size)
    (he : (info (.Psi .zero π X)).seq = insertAtM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm2 π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p) := by
  cases hsp : splitGtD p (info Y).sums with
  | none => right; rw [he]; unfold insertAtM; simp [hsp]
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    by_cases hc : (!ltB p (lastT (info Y).sums) && idxOK τ p) = true
    · exact deadMQ_cases2 G hτs (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_pos hc]) hd
    cases hm : mkApp π (.psi0 τ) pre R r p .zero with
    | none => exact deadMQ_cases2 G hτs (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd
    | some s =>
      left
      have hpL : ltB p (lastT (info Y).sums) = true := by
        rw [G.hidx] at hc; simpa using hc
      exact (seededQ_genform G (ltB_iff.mp hpL) hsp hm
        (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd).to2

theorem psi_hyp8 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm2 π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  subst e
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  rcases psi_false_cases4 ht hs hv hd with g | pl | ⟨hζs, hζ0, p, hP, hall, hge, he⟩ | ⟨hζs, hf⟩
  · exact absurd g.to2 hg
  · exact absurd pl (h3 ζ κ γ rfl hXe)
  · refine ⟨hζs, hζ0, p, hP, hall, ?_, ?_⟩
    · cases hsp : splitGtD p (info γ).sums with
      | none => exact (psi_none_false ht hζ0 hζs hP hge hsp).elim
      | some t => exact ⟨t, rfl⟩
    rcases insMQ_cases2 (insQ_psi ht hXe hζ0 hall) (by simp only [Tm.size]; omega) he hd with g | f
    · exact absurd g hg
    · exact f
  · exact (famL5' ht hs hv hd hζs hf (fun g => hg g.to2)).elim

/-- 葉：`BigKeepRest20` で、添字の生成の場合はない（一般形の拡張） -/
def BigKeepRest21 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R r P c, (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R r P c) →
    ¬ GenForm2 π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest18` で、同上 -/
def BigKeepKRest19 : Prop :=
  ∀ π X : Tm, (∀ L' : Tm, L'.size < (Tm.Psi .zero π X).size → BigKeepKAt L') →
    (∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
      .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) →
    (∀ j q, π = .Xi j q → X = succT q → (info (.Psi .zero π X)).seq ≠
      .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) →
    (∀ p Y, (Y = X ∨ (isSucc X = true ∧ Y = pred X)) → (info (.Psi .zero π X)).seq ≠
      .app π (.mahlo p π) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero .zero) →
    ¬ SeededForm π X (info (.Psi .zero π X)).seq →
    (isSucc X = true → ∀ ceil pre R P c, WNF R → R.size < (Tm.Psi .zero π X).size →
      (info (.Psi .zero π X)).seq ≠ .app ceil (.idx π (pred X)) pre R (info R).seq P c) →
    ¬ GenForm2 π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest20_of_21 (h : BigKeepRest21) : BigKeepRest20 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  by_cases hg : GenForm2 π X (info (.Psi .zero π X)).seq
  · exact bigKeep_gen2 hIH hg
  exact h π X hIH h1 h2 h3 h4 h5 h6 hg h8 h9 (psi_hyp8 h3 hg)

theorem bigKeepKRest18_of_19 (h : BigKeepKRest19) : BigKeepKRest18 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  by_cases hg : GenForm2 π X (info (.Psi .zero π X)).seq
  · exact bigKeepK_gen2 hIH hg
  exact h π X hIH h1 h2 h3 h4 h5 h6 hg h8 h9 (psi_hyp8 h3 hg)

theorem ladderLB_of_leaves165 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest21) (hBK : BigKeepKRest19)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves164 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest20_of_21 hB) (bigKeepKRest18_of_19 hBK) hFM

end RTKA.Fund
