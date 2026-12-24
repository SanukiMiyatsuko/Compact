import Compact.FS.LadKeepFr84

/-!
# 前線の保存（85）：Mahlo の生成の調整つきの列 `Ψ^p_κ(pre ⊕ (c + L[k]))` で落ちる種の性質
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem frConcl_dstepC {n m : Nat} {ζ κ γ X L Z p c : Tm} {pre : List Tm} (ih : IHF n m) (hsz : sizeOf L ≤ n)
    (hm : 1 ≤ m) (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m))
    (hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) (.K m))
    (hπK : ¬ Lt (.Psi ζ κ γ) (.K m)) (hγF : WNF γ)
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) γ)
    (hs : summands γ = pre ++ [L]) (hLd : dom L = .omega)
    (hcF : WNF c) (hcL : Lt c L) (hcκ : ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) κ)
    (hζZ : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) Z) (hZζ : ∀ f, f ∈ fr (.K m) Z → f ∈ fr (.K m) ζ)
    (hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k =
      .Psi Z κ (oadd (ofSummands pre) (oadd c ((info L).seq.nat k))))
    (hp : p ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X))
    (hp0 : p ∉ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0)) :
    FrConcl m (.Psi .zero (.Psi ζ κ γ) X) p := by
  have hLm : L ∈ summands γ := by rw [hs]; simp
  obtain ⟨hLF, hLpr⟩ := summands_WNF _ hγF L hLm
  have hXN : NFL (pre ++ [L]) := by rw [← hs]; exact nfl_summands hγF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hyF : ∀ k, WNF (oadd c ((info L).seq.nat k)) := fun k => wnf_oadd hcF (hLI k).1
  have hy0L : Lt (oadd c ((info L).seq.nat 0)) L := oadd_lt_prin hcF (hLI 0).1 hLpr hcL (hLI 0).2.1
  have hkeep := keep_of_lt hγF hs hLF (hyF 0) hy0L
  have hfrk : ∀ k f, f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat k) ↔
      f ∈ fr (.K m) Z ∨ f ∈ fr (.K m) κ ∨ f ∈ fr (.K m) (oadd (ofSummands pre) (oadd c ((info L).seq.nat k))) :=
    fun k f => by have := hKk k; rw [hst k] at this ⊢; exact mem_fr_psi_K this
  have hπR : ∀ f, f ∈ fr (.K m) (.Psi ζ κ γ) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h => by
    rw [fr, if_neg hRK]; simp [h]
  have hκR : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inl h)))
  have hγR : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inr (Or.inr h)))
  have hζR : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hπR f ((mem_fr_psi_K hπK).mpr (Or.inl h))
  have hZ0 : ∀ f, f ∈ fr (.K m) Z → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inl h)
  have hκ0 : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inl h))
  have hpre0 : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inr (fr_oadd_of_left hpreF (hyF 0) hkeep h)))
  have hpreX : ∀ f, f ∈ fr (.K m) (ofSummands pre) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h => by
    rw [fr_ofSummands, List.mem_flatMap] at h
    obtain ⟨s, hs', hfs⟩ := h
    exact hγR f ((mem_fr_iff hγF).mpr ⟨s, by rw [hs]; simp [hs'], hfs⟩)
  have hL0 : ∀ f, f ∈ fr (.K m) ((info L).seq.nat 0) → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) :=
    fun f h => (hfrk 0 f).mpr (Or.inr (Or.inr (fr_oadd_of_right hpreF (hyF 0) (fr_oadd_of_right hcF (hLI 0).1 h))))
  have hLX : ∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) := fun f h =>
    hγR f ((mem_fr_iff hγF).mpr ⟨L, hLm, h⟩)
  have hγL : p ∈ fr (.K m) γ → p ∈ fr (.K m) L := fun hpγ => by
    obtain ⟨s, hs', hps⟩ := (mem_fr_iff hγF).mp hpγ
    rw [hs] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · refine absurd (hpre0 p ?_) hp0
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    · rw [List.mem_singleton] at hs'; subst hs'; exact hps
  have hpL : p ∈ fr (.K m) L := by
    rcases (mem_fr_psi0_K hRK).mp hp with h | h
    · rcases (mem_fr_psi_K hπK).mp h with h | h | h
      · exact absurd (hZ0 p (hζZ p h)) hp0
      · exact absurd (hκ0 p h) hp0
      · exact hγL h
    · exact hγL (hXq p h)
  obtain ⟨hpd, hA, hB⟩ : dom p = .omega ∧
      (∀ k f, f ∈ fr (.K m) ((info L).seq.nat k) →
        (f ∈ fr (.K m) L ∧ f ∈ fr (.K m) ((info L).seq.nat 0)) ∨ f ∈ fr (.K m) ((info p).seq.nat k)) ∧
      (∀ f, f ∈ fr (.K m) ((info p).seq.nat 0) → f ∈ fr (.K m) ((info L).seq.nat 0)) := by
    by_cases hpL' : p = L
    · subst hpL'; exact ⟨hLd, fun _ _ h => Or.inr h, fun _ h => h⟩
    have := ih L p hsz hm hLF hLpr hLd hpL hpL' fun h => hp0 (hL0 p h)
    exact ⟨this.1, this.2.2.1, this.2.2.2⟩
  refine ⟨hpd, fun k => by rw [hst k]; rfl, fun k f hf => ?_, fun f hf => hL0 f (hB f hf)⟩
  rcases (hfrk k f).mp hf with h | h | h
  · exact Or.inl ⟨hζR f (hZζ f h), hZ0 f h⟩
  · exact Or.inl ⟨hκR f h, hκ0 f h⟩
  · rcases mem_fr_oadd hpreF (hyF k) h with h | h
    · exact Or.inl ⟨hpreX f h, hpre0 f h⟩
    rcases mem_fr_oadd hcF (hLI k).1 h with h | h
    · exact Or.inl ⟨hκR f (hcκ f h), hκ0 f (hcκ f h)⟩
    rcases hA k f h with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨hLX f h1, hL0 f h2⟩
    · exact Or.inr h3

theorem lostOK_deadMahloC {m : Nat} {ζ κ γ p c : Tm} (hm : 1 ≤ m) (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ)))
    (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m)) (hγ0 : γ ≠ .zero)
    (hLd : dom (lastT (info γ).sums) = .omega)
    (hcF : WNF c) (hcL : Lt c (lastT (info γ).sums)) (hcκ : ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) κ)
    (hζZ : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) p) (hZζ : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) ζ)
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums)
      (lastT (info γ).sums) (lastS (info γ).sums) .zero c) :
    ∀ n, LostOK n m (.Psi ζ κ γ) (succT γ) := by
  intro n ih hn q hq _ hq0
  have hπF := hRF.psi.piF
  have hγF : WNF γ := hπF.psi.aF
  have hKF : WNF (.K m) := WNF.K' hm
  have hs := summands_pre_last hγ0
  have hLm : lastT (info γ).sums ∈ summands γ := by rw [hs]; simp
  have hLF : WNF (lastT (info γ).sums) := (summands_WNF _ hγF _ hLm).1
  have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
  have hLI := (seqI_dom_nat hLF hLd).1.good
  have hst : ∀ k, (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k =
      .Psi p κ (oadd (ofSummands (preT (info γ).sums)) (oadd c ((info (lastT (info γ).sums)).seq.nat k))) := by
    intro k
    rw [he, hlast]
    show (match (info (lastT (info γ).sums)).seq.dom with
      | .big σ => _
      | _ => Gen.ap (.mahlo p κ) (combine (.mahlo p κ) (preT (info γ).sums) c .zero
        ((info (lastT (info γ).sums)).seq.nat k))) = _
    rw [show (info (lastT (info γ).sums)).seq.dom = .omega from hLd]
    show Tm.Psi p κ (oadd (ofSummands (preT (info γ).sums)) (nsum (oadd c ((info (lastT (info γ).sums)).seq.nat k)) .zero)) = _
    rw [nsum_zero _ (wnf_oadd hcF (hLI k).1)]
  have hlR : m < lev (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hRI := (seqI_dom_nat hRF hd).1.good
  have hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat k) (.K m) := fun k =>
    not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hsz : sizeOf (lastT (info γ).sums) ≤ n := by
    have := sizeOf_summand _ γ hLm
    simp only [Tm.Psi.sizeOf_spec] at hn; omega
  have hXq : ∀ f, f ∈ fr (.K m) (succT γ) → f ∈ fr (.K m) γ := fun f h => by rwa [fr_succT] at h
  exact frConcl_dstepC ih hsz hm hRK hKk hπK hγF hXq hs hLd hcF hcL hcκ hζZ hZζ hst hq hq0

/-- 目標 `κ` の生成の、共終数 `ω` の加数への挿入（調整 0 から）の結果の `app` の調整は 0 か `adjC` -/
theorem mkApp_tgt_omega_c {ceil κ P c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} (hg : g.tgt? = some κ)
    (hd : r.dom = .omega) (h : mkApp ceil g pre R r P .zero = some (.app ceil g pre R r P c)) :
    c = .zero ∨ ∃ rr, tailRaw (argR? κ) pre = some rr ∧ ¬ leB R rr = true ∧
      c = oadd (adjC κ (fun c => combine g pre c P r.first) rr) .zero := by
  have hk : kAdj κ ceil g pre R r = .zero := by unfold kAdj; rw [hd]
  unfold mkApp at h
  rw [hg] at h
  dsimp only at h
  rw [hk] at h
  split at h
  · cases h
  · split at h
    · cases h; exact Or.inl rfl
    · rename_i rt hrt
      split at h
      · cases h
      · rename_i hle
        split at h
        · cases h; exact Or.inl rfl
        · split at h
          · cases h
          · cases h
            exact Or.inr ⟨rt, hrt, hle, rfl⟩

/-- 生成の調整 `c` の性質：整形、`R` 未満、前線は目標の前線 -/
theorem tgt_c_facts {m : Nat} {ceil κ P c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} (hg : g.tgt? = some κ)
    (hκF : WNF κ) (hκK : ¬ Lt κ (.K m)) (hRF : WNF R) (hRp : isPrincipal R = true) (hR1 : R ≠ .one)
    (hd : r.dom = .omega) (h : mkApp ceil g pre R r P .zero = some (.app ceil g pre R r P c)) :
    WNF c ∧ Lt c R ∧ ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) κ := by
  have hR0 : R ≠ .zero := fun e => by subst e; cases hRp
  rcases mkApp_tgt_omega_c hg hd h with rfl | ⟨rt, hrt, hle, rfl⟩
  · exact ⟨WNF.zero, zero_lt hR0, fun f hf => by simp [fr] at hf⟩
  obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hκF hrt
  have hrtR : Lt rt R := by
    rcases triY hrtF hRF with h' | h' | h'
    · exact h'
    · exact absurd (le_leB (Or.inl h'.symm)) hle
    · exact absurd (le_leB (Or.inr h')) hle
  have hrte : ofSummands (summands rt) = rt := ofSummands_summands rt hrtF
  generalize ha : adjC κ (fun c => combine g pre c P r.first) rt = a
  have hca : (∃ k, a = ofSummands ((summands rt).take k)) ∨ a = succT (ofSummands (summands rt)) := by
    rcases adjC_spec κ (fun c => combine g pre c P r.first) rt with ⟨k, hk, -⟩ | hk
    · exact Or.inl ⟨k, ha ▸ hk⟩
    · right; rw [← ha, hk, hrte]; rfl
  obtain ⟨haF, -, -⟩ := adjc_facts hκF hq hsq hca
  rw [oadd_zero]
  refine ⟨haF, ?_, fun f hf => fr_argR_subK hq hκK f (fr_adjc (wnf_of_argR hκF hq) hsq hca f hf)⟩
  rcases hca with ⟨k, hk⟩ | hk
  · have hN : NFL (summands rt) := nfl_summands hrtF
    have hle' := (ofSummands_take_le hN k).2
    rw [hrte] at hle'
    rw [hk]
    exact lt_of_le_of_ltY (wnf_ofSummands (ofSummands_take_le hN k).1) hrtF hRF hle' hrtR
  · rw [hk, hrte]
    rcases succT_leY hrtF hRF hrtR with e | h'
    · exact absurd e (succT_ne_principal rt hRp hR1)
    · exact h'

/-- 後者の引数の残りの形（`SuccResid7h` の第 3 形から、Mahlo の生成の調整つきの枝を除いたもの） -/
def SuccResid7i (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      ¬ lev p < j ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ lev p < lev κ ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ、`ζ` の加数が全て種（分割なし）で、`γ` への挿入が Mahlo の生成の素の `app` でない
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true →
        mkApp π (.psi0 κ) pre R r p .zero ≠ none) ∧
      (¬ ltB p (lastT (info γ).sums) = true → (lastS (info γ).sums).dom ≠ .one →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠ none) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega → ∀ c,
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero c)) ∧
      ¬ (isSucc γ = true ∧ validR κ (pred γ) = false ∧ ∃ s a, p = .Psi s κ a) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        dom (lastT (info γ).sums) = .omega →
        mkApp π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero ≠
          some (.app π (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero)) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid20Or` で、残りの形を `SuccResid7i` に狭めたもの -/
def SuccResid21Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7i m π X → KeptOr m π X

theorem succResid20Or_of (h : SuccResid21Or) : SuccResid20Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hT, hmk, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · by_cases hMC : ∃ t, splitGtD p (info γ).sums = some t ∧ ¬ ltB p (lastT (info γ).sums) = true ∧
        idxOK κ p = true ∧ dom (lastT (info γ).sums) = .omega ∧ ∃ c,
        mkApp (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero .zero =
          some (.app (.Psi ζ κ γ) (.mahlo p κ) (preT (info γ).sums) (lastT (info γ).sums) (lastS (info γ).sums) .zero c)
    · obtain ⟨t, hsg, hlt, hok, hLd, c, hm'⟩ := hMC
      right
      have hρ := hRF.psi.piF
      have hPρ := hρ.psi
      have hζ0 : ζ ≠ .zero := by
        rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, a, e⟩ | ⟨ζ', κ', b, e, h'⟩
        · cases e
        · cases e
        · cases e; exact h'
      have ht := wnf_base_psi hρ hζ0
      have hne : (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p :=
        floor_nefirst ht (fun u hu _ => seqI_all u (ht.of_mem_subs hu)) hζ0 hzs p (maxL_frt ht hP).2.1
      have hge' : ¬ ltB p ((mkApp (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero).getD .none).first = true := by
        rw [mkApp_idx_zero]; exact hl
      have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
      have hd1 : (lastS (info γ).sums).dom ≠ .one := by rw [hlast]; show dom _ ≠ _; rw [hLd]; intro e; cases e
      have hfam := famSeq_psi_dead hz1 hzs hge' hne hsn hsg hlt hok hd1 hm'
      have hX := floor_eq_succ_psi hRF hs hv
      subst hX
      have hγF : WNF γ := hPρ.aF
      have hγ0 : γ ≠ .zero := by rintro rfl; simp [info, splitGtD] at hsg
      have hζF := hPρ.xiF
      have hκF := hPρ.piF
      have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hLζF : WNF (lastT (info ζ).sums) := hζF.of_mem_subs (mem_subs_of_mem_summands hζL)
      have hpF : WNF p := hLζF.of_mem_subs (fr_spec hpL).1
      have hall := summands_all_eq_of_none hζF hζ0 hpF hsn (le_last_of_fr hκF hLζF hpF hpL)
      have hLm : lastT (info γ).sums ∈ summands γ := by rw [summands_pre_last hγ0]; simp
      obtain ⟨hLF, hLp⟩ := summands_WNF _ hγF _ hLm
      have hL1 : lastT (info γ).sums ≠ .one := fun e => by rw [e] at hLd; simp [dom, info, SeqD.dom] at hLd
      have hKF : WNF (.K m) := WNF.K' hm
      have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hρ hKF (lt_psi_targetY hRF) h)
      have hκK : ¬ Lt κ (.K m) := fun h => hπK (lt_transY hρ hκF hKF (lt_psi_targetY hρ) h)
      have hrd : (lastS (info γ).sums).dom = .omega := by rw [hlast]; exact hLd
      obtain ⟨hcF, hcL, hcκ⟩ := tgt_c_facts (m := m) (g := .mahlo p κ) rfl hκF hκK hLF hLp hL1 hrd hm'
      have hiff := fr_iff_of_all_eq (R := .K m) hζF hζ0 hall
      exact lostOK_deadMahloC hm hRF hd hRK hγ0 hLd hcF hcL hcκ (fun f h => (hiff f).mp h) (fun f h => (hiff f).mpr h)
        (he.trans hfam)
    · apply h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
      refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, ?_, hT, hmk, he, hcar, hnc⟩))
      intro t hsg hlt hok hLd c hm'
      exact hMC ⟨t, hsg, hlt, hok, hLd, c, hm'⟩
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr (Or.inr h4)))

theorem ladderLB_of_leaves201 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid21Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves200 hI hD hS hSA hSD hSI hFL (succResid20Or_of hLS) hLR hB hBK hFM

end RTKA.Fund
