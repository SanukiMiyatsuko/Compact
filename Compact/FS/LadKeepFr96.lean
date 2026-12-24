import Compact.FS.LadKeepFr95

/-!
# 前線の保存（96）：目標 Ξ の第 1 形で、`q` の分割の加数 `R'` に種 `p` を足す生成
共終数 ω なら落ちる種の前線の性質、大きい共終数（`K_n`・`π` 以外、または `K_n` で `p < K_n`）なら前線は保たれる
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- 目標 `Ξ_j(q)` の床で、種 `p` の閉包が `q` の分割の加数 `R'` への生成になるときの列と加数の形 -/
theorem xiSplit_seq {m j : Nat} {q p R' : Tm} {pre' : List Tm} {r' s : SeqD} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Xi j q) (succT q))) (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hq1 : q ≠ .one) (hqs : ¬ isSucc q = true)
    (hl : ¬ ltB p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .one).first = true)
    (hfe : ¬ (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .one).first = p)
    (hpL : p ∈ fr (.K j) (lastT (info q).sums)) (hsplit : splitGtD p (info q).sums = some (pre', R', r'))
    (hmk : mkApp (.Xi j q) (.xi j) pre' R' r' p .zero = some s)
    (hseq : (info (.Psi .zero (.Xi j q) (succT q))).seq = famSeq (info (.Xi j q)).fam (.Xi j q) (some p)) :
    WNF p ∧ m < j ∧ ∃ restL, summands q = pre' ++ R' :: restL ∧ (∀ x, x ∈ restL → x = p) ∧ Lt p R' ∧
      (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) pre' R' (info R').seq p .zero := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hq0 : q ≠ .zero := hπF.xi.2.2.1
  have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hmj : m < j := by simp only [lev] at hlR; exact hlR
  have hKjF : WNF (.K j) := WNF.K' (by omega)
  have hLm : lastT (info q).sums ∈ summands q := by rw [summands_pre_last hq0]; simp
  have hLF := (summands_WNF _ hqF _ hLm).1
  have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
  have hpF : WNF p := WNF.of_mem_subs hqF (fr_spec hpq).1
  obtain ⟨restL, hsumR, hrestp, hpR', hr'⟩ := split_rest_p hqF hq0 hpF (le_last_of_fr hKjF hLF hpF hpL) hsplit
  have hsc := mkApp_notgt rfl hmk
  rw [hr'] at hsc
  have e : (info (.Psi .zero (.Xi j q) (succT q))).seq = s := by
    rw [hseq, info_fam_xi]
    unfold famSeq
    unfold mahloVK
    rw [if_neg hq1, if_neg hqs]
    dsimp only
    rw [if_neg hl, if_neg hfe, hsplit]
    dsimp only
    rw [hmk]
  rw [hsc] at e
  exact ⟨hpF, hmj, restL, hsumR, hrestp, hpR', e⟩

/-- `p` の `K_m` の前線は `q` の前線（`p ∈ fr K_j q`、`m < j`） -/
theorem fr_p_sub_q {m j : Nat} {q p : Tm} (hm : 1 ≤ m) (hmj : m < j) (hqF : WNF q) (hpq : p ∈ fr (.K j) q) :
    ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) q := by
  have hKF : WNF (.K m) := WNF.K' hm
  have hKjF : WNF (.K j) := WNF.K' (by omega)
  have hKj : Lt (.K m) (.K j) := (lt_K_iffY hKF (by omega)).mpr (by simp only [lev]; omega)
  intro f hf
  by_cases hpK : Lt p (.K m)
  · have hfp : f = p := by
      have := hf
      rcases fr_shape hpq with ⟨a, b, rfl⟩ | ⟨a, b, c', rfl⟩
      · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
      · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
    subst hfp
    exact fr_of_fr hKjF hKF (Or.inr hKj) hqF hpq hpK
  · exact fr_trans_K hm hKjF (Or.inr hKj) hqF hpq hf

theorem keptOr_xiSplit {m j : Nat} {q p R' : Tm} {pre' : List Tm} {r' s : SeqD} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Xi j q) (succT q))) (hd : dom (.Psi .zero (.Xi j q) (succT q)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hq1 : q ≠ .one) (hqs : ¬ isSucc q = true)
    (hl : ¬ ltB p (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .one).first = true)
    (hfe : ¬ (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .one).first = p)
    (hpL : p ∈ fr (.K j) (lastT (info q).sums)) (hsplit : splitGtD p (info q).sums = some (pre', R', r'))
    (hRd : dom R' = .omega) (hmk : mkApp (.Xi j q) (.xi j) pre' R' r' p .zero = some s)
    (hseq : (info (.Psi .zero (.Xi j q) (succT q))).seq = famSeq (info (.Xi j q)).fam (.Xi j q) (some p)) :
    KeptOr m (.Xi j q) (succT q) := by
  obtain ⟨hpF, hmj, restL, hsumR, hrestp, hpR', e⟩ := xiSplit_seq hm hRF hRK hq1 hqs hl hfe hpL hsplit hmk hseq
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hq0 : q ≠ .zero := hπF.xi.2.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hlR : m < lev (.Psi .zero (.Xi j q) (succT q)) := by
    apply Classical.byContradiction; intro hc
    exact hRK ((lt_K_iffY hRF hm).mpr (by omega))
  have hRI := (seqI_dom_nat hRF hd).1.good
  have hKk : ∀ k, ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat k) (.K m) := fun k =>
    not_lt_K_of_lev hm (hRI k).1 (Nat.lt_of_lt_of_le hlR (lev_seq_nat _ hRF hd (by omega) k))
  have hπK' : ¬ Lt (.Xi j q) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hLm : lastT (info q).sums ∈ summands q := by rw [summands_pre_last hq0]; simp
  have hpq : p ∈ fr (.K j) q := (mem_fr_iff hqF).mpr ⟨_, hLm, hpL⟩
  have hRm : R' ∈ summands q := by rw [hsumR]; simp
  obtain ⟨hR'F, -⟩ := summands_WNF _ hqF R' hRm
  have hnb : ∀ σ, (info R').seq.dom ≠ .big σ := fun σ e' => by
    have : (info R').seq.dom = .omega := hRd
    rw [this] at e'; cases e'
  refine Or.inr fun n ih hn p' hp' hpR hp0 => ?_
  have hsz : sizeOf R' ≤ n := by
    have := sizeOf_summand R' q hRm
    simp only [Tm.Psi.sizeOf_spec, Tm.Xi.sizeOf_spec] at hn; omega
  have hst : ∀ k, (info (.Psi .zero (.Xi j q) (succT q))).seq.nat k =
      .Xi j (oadd (ofSummands pre') (nsum p ((info R').seq.nat k))) := fun k => by
    rw [e, app_nat_of_not_big hnb k]
    show Tm.Xi j (oadd (ofSummands pre') (nsum .zero (nsum p ((info R').seq.nat k)))) = _
    rw [zero_nsum _ (wnf_nsum hpF ((seqI_dom_nat hR'F hRd).1.good k).1)]
  exact frConcl_xstepP ih hsz hm hRK hKk hπK' hqF (fun f hf => by rw [fr_succT] at hf; exact hf) hsumR hRd
    (fun x hx f hf => by rw [hrestp x hx] at hf; exact hf) hpF hpR' (fr_p_sub_q hm hmj hqF hpq) hst hp' hp0

theorem nat0_xi_bigO {τ P c σ : Tm} {j : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hKn : ∀ n, σ ≠ .K n) (hστ : σ ≠ τ) (hlt : ltB σ τ = false) :
    (SeqD.app τ (.xi j) pre R r P c).nat 0 =
      .Xi j (oadd (ofSummands pre) (nsum c (nsum P (r.big .zero)))) := by
  have hck : canonK σ (.xi j) pre R = false := by cases σ <;> simp [canonK]
  have ho : outsideMode τ σ (.xi j) pre R = true := by
    cases σ with
    | K n => exact absurd rfl (hKn n)
    | _ => simp [outsideMode, Gen.tgt?, hστ]
  have hg0 : gam τ σ (.xi j) pre R r c P 0 = .zero := by
    simp only [gam, hck, ho]
    cases σ with
    | K n => exact absurd rfl (hKn n)
    | _ => simp [seedOut]
  have hcut : startCut τ σ (.xi j) pre R r c P = false := by
    simp [startCut, hck, ho, hg0]
  have hsd : seedN τ σ (.xi j) pre R r c P = P := by
    simp [seedN, hcut]
  rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
  show Tm.Xi j (argOf τ σ (.xi j) pre R r c P .zero) = _
  simp [argOf, hck, ho, combine]

theorem nat0_xi_bigK {τ P c : Tm} {j n : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big (.K n))
    (hlt : ltB (.K n) τ = false) :
    (SeqD.app τ (.xi j) pre R r P c).nat 0 =
      .Xi j (oadd (ofSummands pre) (nsum c (nsum .zero (r.big P)))) := by
  have hck : canonK (.K n) (.xi j) pre R = false := by simp [canonK]
  have ho : outsideMode τ (.K n) (.xi j) pre R = false := by simp [outsideMode]
  have hg0 : gam τ (.K n) (.xi j) pre R r c P 0 = P := by
    simp only [gam, hck, ho]; rfl
  have hcut : startCut τ (.K n) (.xi j) pre R r c P = false := by
    simp [startCut, hck, ho]
  have hsd : seedN τ (.K n) (.xi j) pre R r c P = P := by
    simp [seedN, hcut]
  rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
  show Tm.Xi j (argOf τ (.K n) (.xi j) pre R r c P P) = _
  simp [argOf, hck, ho, combine, seedOut]

/-- 目標 Ξ の生成で、種を共終数が大きい加数に挿入した列では前線が保たれる（`x` は 0 番目の引数の最後の部分） -/
theorem keptFr_xi_seed_gen {m j : Nat} {q R' y : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Xi j q) (succT q)))
    (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0) (.K m))
    (hsumR : summands q = pre' ++ R' :: rest)
    (hyF : WNF y) (hyR : Lt y R')
    (hR'y : ∀ f, f ∈ fr (.K m) R' → f ∈ fr (.K m) y)
    (hresty : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) y)
    (hR0e : (info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0 = .Xi j (oadd (ofSummands pre') y)) :
    KeptFr m (.Psi .zero (.Xi j q) (succT q)) := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Xi j q) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hqF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') → summands y = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hyF hyR s hd r hs' e
  have hq0 : ∀ f, f ∈ fr (.K m) q → f ∈ fr (.K m) (oadd (ofSummands pre') y) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hqF).mp hf
    rw [hsumR] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
      exact fr_oadd_of_left hpreF hyF hkeep hpre'
    rcases List.mem_cons.mp hs' with hs' | hs'
    · subst hs'; exact fr_oadd_of_right hpreF hyF (hR'y f hfs)
    · exact fr_oadd_of_right hpreF hyF (hresty s hs' f hfs)
  intro f hf
  rw [hR0e, mem_fr_xi_K hR0]
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact hq0 f ((mem_fr_xi_K hπK).mp hf)
  · rw [fr_succT] at hf; exact hq0 f hf

theorem keptFr_xi_seed_big {m j : Nat} {q p R' σ : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Xi j q) (succT q))) (hd : dom (.Psi .zero (.Xi j q) (succT q)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0) (.K m))
    (hsumR : summands q = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → s = p)
    (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big σ) (hKn : ∀ n, σ ≠ .K n) (hσπ : σ ≠ .Xi j q) (hB : BigKeepAt R')
    (he : (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) pre' R' (info R').seq p .zero) :
    KeptFr m (.Psi .zero (.Xi j q) (succT q)) := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hRm : R' ∈ summands q := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hqF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big σ := hdR
  have hd' : (info (.Psi .zero (.Xi j q) (succT q))).seq.dom = .omega := hd
  have hl : ltB σ (.Xi j q) = false := by
    cases h : ltB σ (.Xi j q) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by subst e; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hnat := nat0_xi_bigO (j := j) (P := p) (c := .zero) (pre := pre') (R := R') hdr hKn hσπ hl
  have hyF := wnf_nsum hpF hbF
  have hyR : Lt (nsum p ((info R').seq.big .zero)) R' := nsum_lt_prin hpF hbF hR'p hpR hbL
  refine keptFr_xi_seed_gen hm hRF hRK hR0 hsumR hyF hyR
    (fun f hf => fr_nsum_of_right hpF hbF (hB m σ hm hR'F hdR hKσ f hf))
    (fun s hs f hf => by rw [hrestf s hs] at hf; exact fr_nsum_of_left hpF hbF hf) ?_
  rw [he, hnat, zero_nsum _ hyF]

theorem keptFr_xi_seed_bigK {m j n : Nat} {q p R' : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Xi j q) (succT q))) (hd : dom (.Psi .zero (.Xi j q) (succT q)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Xi j q) (succT q)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Xi j q) (succT q))).seq.nat 0) (.K m))
    (hsumR : summands q = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → s = p)
    (hpF : WNF p) (hpK : Lt p (.K n))
    (hdR : dom R' = .big (.K n)) (hB : BigKeepKAt R')
    (he : (info (.Psi .zero (.Xi j q) (succT q))).seq = .app (.Xi j q) (.xi j) pre' R' (info R').seq p .zero) :
    KeptFr m (.Psi .zero (.Xi j q) (succT q)) := by
  have hπF := hRF.psi.piF
  have hqF : WNF q := hπF.xi.2.1
  have hKF : WNF (.K m) := WNF.K' hm
  have hRm : R' ∈ summands q := by rw [hsumR]; simp
  obtain ⟨hR'F, -⟩ := summands_WNF _ hqF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big (.K n) := hdR
  have hd' : (info (.Psi .zero (.Xi j q) (succT q))).seq.dom = .omega := hd
  have hl : ltB (.K n) (.Xi j q) = false := by
    cases h : ltB (.K n) (.Xi j q) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) (.K n) :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 p hpF hpK
  have hnat := nat0_xi_bigK (j := j) (P := p) (c := .zero) (pre := pre') (R := R') hdr hl
  have hBK := hB m n p hm hR'F hdR hKσ hpF hpK
  refine keptFr_xi_seed_gen hm hRF hRK hR0 hsumR hbF hbL (fun f hf => hBK f (Or.inl hf))
    (fun s hs f hf => by rw [hrestf s hs] at hf; exact hBK f (Or.inr hf)) ?_
  rw [he, hnat, zero_nsum _ hbF, zero_nsum _ hbF]

def SuccResid7t (m : Nat) (π X : Tm) : Prop :=
  -- 目標 Ξ、最後の加数の共終数が大きい
  (∃ j q p, π = .Xi j q ∧ q ≠ .one ∧ ¬ isSucc q = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∧
      p ∈ fr (.K j) (lastT (info q).sums) ∧
      ¬ lev p < j ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∧
      ¬ (¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p ∧
        ∃ pre' R' r' s, splitGtD p (info q).sums = some (pre', R', r') ∧
          (dom R' = .omega ∨ ∃ σ, dom R' = .big σ ∧ σ ≠ π ∧ (∀ n, σ = .K n → Lt p (.K n))) ∧
          mkApp π (.xi j) pre' R' r' p .zero = some s)) ∨
  -- 目標 Ψ、最後の加数の共終数が大きい
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ ζ ≠ .one ∧ ¬ isSucc ζ = true ∧ maxL (frB π π) = some p ∧
      ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧
      ¬ (splitGtD p (info ζ).sums = none ∧ p ∈ fr κ (lastT (info ζ).sums)) ∧
      p ∈ fr κ (lastT (info ζ).sums) ∧
      ¬ lev p < lev κ ∧
      (∃ t, splitGtD p (info γ).sums = some t) ∧
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) ∧
      ¬ (¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ pre' R' r' s, splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .omega ∧
          mkApp π (.idx κ γ) pre' R' r' p .zero = some s) ∧
      ¬ (¬ (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ pre' R' r' s σ, splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .big σ ∧ σ ≠ π ∧
          (∀ n, σ = .K n → Lt p (.K n)) ∧ mkApp π (.idx κ γ) pre' R' r' p .zero = some s)) ∨
  -- 目標 Ψ の insertAtM
  (∃ ζ κ γ p, π = .Psi ζ κ γ ∧ InsProv π ζ κ γ p ∧ maxL (frB π π) = some p ∧
      (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums ∧
      ¬ (ζ ≠ .one ∧ ¬ isSucc ζ = true ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        splitGtD p (info ζ).sums = none ∧ Carries m p (info (.Psi .zero π X)).seq) ∧
      ¬ (Carries m p (info (.Psi .zero π X)).seq ∧ ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p))

/-- 葉：`SuccResid31Or` で、残りの形を `SuccResid7t` に狭めたもの -/
def SuccResid32Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7t m π X → KeptOr m π X

theorem succResid31Or_of (hBA : ∀ L, BigKeepAt L) (hBK : ∀ L, BigKeepKAt L) (h : SuccResid32Or) : SuccResid31Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbg, hpL, hlev, he, hcar, hnc⟩ | h2 | h4
  · by_cases hc : ¬ (SeqD.app (.Xi j q) (.xi j) (preT (info q).sums) (lastT (info q).sums)
        (lastS (info q).sums) .zero .one).first = p ∧
        ∃ pre' R' r' s, splitGtD p (info q).sums = some (pre', R', r') ∧
          (dom R' = .omega ∨ ∃ σ, dom R' = .big σ ∧ σ ≠ .Xi j q ∧ (∀ n, σ = .K n → Lt p (.K n))) ∧
          mkApp (.Xi j q) (.xi j) pre' R' r' p .zero = some s
    · obtain ⟨hfe, pre', R', r', s, hsplit, hdR, hmk⟩ := hc
      have hpe : pred X = q := pred_eq_arg hRF hs hv rfl
      have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
      subst hXe
      rcases hdR with hRd | ⟨σ, hdR, hσπ, hpK⟩
      · exact keptOr_xiSplit hm hRF hd hRK hq1 hqs hl hfe hpL hsplit hRd hmk he
      obtain ⟨hpF, -, restL, hsumR, hrestp, hpR', e⟩ := xiSplit_seq hm hRF hRK hq1 hqs hl hfe hpL hsplit hmk he
      refine Or.inl ?_
      by_cases hK : ∃ n, σ = .K n
      · obtain ⟨n, rfl⟩ := hK
        exact keptFr_xi_seed_bigK hm hRF hd hRK hR0 hsumR hrestp hpF (hpK n rfl) hdR (hBK R') e
      · exact keptFr_xi_seed_big hm hRF hd hRK hR0 hsumR hrestp hpF hpR' hdR (fun n e' => hK ⟨n, e'⟩)
          hσπ (hBA R') e
    · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
        (Or.inl ⟨j, q, p, rfl, hq1, hqs, hP, hl, hbg, hpL, hlev, he, hcar, hnc, hc⟩)
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · exact h m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves212 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid32Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves211 hI hD hS hSA hSD hSI hFL
    (succResid31Or_of (bigKeep_of_23 hB) (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
