import Compact.FS.LadKeepFr94

/-!
# 前線の保存（95）：添字の生成で `ζ` の分割の加数 `R'` の共終数が大きい `σ`（`K_n`・`π` 以外）
`R[0] = Ψ^{pre ⊕ (p # R'[0])}_κ(γ)`、`R'[0]` が `R'` の前線を保つ（`BigKeepAt`）ので前線は保たれる
-/

namespace RTKA.Fund
open RTKA.W Tm

theorem nat0_idx_bigO {τ κ Y P c σ : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big σ)
    (hKn : ∀ n, σ ≠ .K n) (hστ : σ ≠ τ) (hlt : ltB σ τ = false) :
    (SeqD.app τ (.idx κ Y) pre R r P c).nat 0 =
      .Psi (oadd (ofSummands pre) (nsum c (nsum P (r.big .zero)))) κ Y := by
  have hck : canonK σ (.idx κ Y) pre R = false := by cases σ <;> simp [canonK]
  have ho : outsideMode τ σ (.idx κ Y) pre R = true := by
    cases σ with
    | K n => exact absurd rfl (hKn n)
    | _ => simp [outsideMode, Gen.tgt?, hστ]
  have hg0 : gam τ σ (.idx κ Y) pre R r c P 0 = .zero := by
    simp only [gam, hck, ho]
    cases σ with
    | K n => exact absurd rfl (hKn n)
    | _ => simp [seedOut]
  have hcut : startCut τ σ (.idx κ Y) pre R r c P = false := by
    simp [startCut, hck, ho, hg0]
  have hsd : seedN τ σ (.idx κ Y) pre R r c P = P := by
    simp [seedN, hcut]
  rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
  show Tm.Psi (argOf τ σ (.idx κ Y) pre R r c P .zero) κ Y = _
  simp [argOf, hck, ho, combine]

/-- 添字の生成で、種を共終数が大きい（`K_n`・`π` 以外の）加数に挿入した列では前線が保たれる -/
theorem keptFr_idx_seed_big {m : Nat} {ζ κ γ X p R' σ : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) (.K m))
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) γ)
    (hsumR : summands ζ = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → s = p)
    (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big σ) (hKn : ∀ n, σ ≠ .K n) (hσπ : σ ≠ .Psi ζ κ γ) (hB : BigKeepAt R')
    (he : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre' R' (info R').seq p .zero) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) X) := by
  have hπF := hRF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hRm : R' ∈ summands ζ := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hζF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big σ := hdR
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.dom = .omega := hd
  have hl : ltB σ (.Psi ζ κ γ) = false := by
    cases h : ltB σ (.Psi ζ κ γ) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) σ :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : σ ≠ .zero := fun e => by subst e; exact not_lt_zero _ hKσ
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  have hnat := nat0_idx_bigO (κ := κ) (Y := γ) (P := p) (c := .zero) (pre := pre') (R := R') hdr hKn hσπ hl
  have hyF := wnf_nsum hpF hbF
  have hyR : Lt (nsum p ((info R').seq.big .zero)) R' := nsum_lt_prin hpF hbF hR'p hpR hbL
  have hR0e : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0 =
      .Psi (oadd (ofSummands pre') (nsum p ((info R').seq.big .zero))) κ γ := by
    rw [he, hnat, zero_nsum _ hyF]
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') →
      summands (nsum p ((info R').seq.big .zero)) = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hyF hyR s hd r hs' e
  have hζ0 : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) (oadd (ofSummands pre') (nsum p ((info R').seq.big .zero))) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hζF).mp hf
    rw [hsumR] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
      exact fr_oadd_of_left hpreF hyF hkeep hpre'
    rcases List.mem_cons.mp hs' with hs' | hs'
    · subst hs'
      exact fr_oadd_of_right hpreF hyF (fr_nsum_of_right hpF hbF (hB m σ hm hR'F hdR hKσ f hfs))
    · rw [hrestf s hs'] at hfs
      exact fr_oadd_of_right hpreF hyF (fr_nsum_of_left hpF hbF hfs)
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi_K hR0).mpr ?_
  have hγ : f ∈ fr (.K m) γ → f ∈ fr (.K m) (oadd (ofSummands pre') (nsum p ((info R').seq.big .zero))) ∨
      f ∈ fr (.K m) κ ∨ f ∈ fr (.K m) γ := fun h => Or.inr (Or.inr h)
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with h | h | h
    · exact Or.inl (hζ0 f h)
    · exact Or.inr (Or.inl h)
    · exact hγ h
  · exact hγ (hXq f hf)

theorem nat0_idx_bigK {τ κ Y P c : Tm} {n : Nat} {pre : List Tm} {R : Tm} {r : SeqD} (hd : r.dom = .big (.K n))
    (hlt : ltB (.K n) τ = false) :
    (SeqD.app τ (.idx κ Y) pre R r P c).nat 0 =
      .Psi (oadd (ofSummands pre) (nsum c (nsum .zero (r.big P)))) κ Y := by
  have hck : canonK (.K n) (.idx κ Y) pre R = false := by simp [canonK]
  have ho : outsideMode τ (.K n) (.idx κ Y) pre R = false := by simp [outsideMode]
  have hg0 : gam τ (.K n) (.idx κ Y) pre R r c P 0 = P := by
    simp only [gam, hck, ho]; rfl
  have hcut : startCut τ (.K n) (.idx κ Y) pre R r c P = false := by
    simp [startCut, hck, ho]
  have hsd : seedN τ (.K n) (.idx κ Y) pre R r c P = P := by
    simp [seedN, hcut]
  rw [app_nat_bigS hd hlt 0 (Or.inl hcut), hsd, hg0]
  show Tm.Psi (argOf τ (.K n) (.idx κ Y) pre R r c P P) κ Y = _
  simp [argOf, hck, ho, combine, seedOut]

/-- 添字の生成で、種を共終数 `K_n` の加数に挿入した列（種 `p < K_n`）では前線が保たれる -/
theorem keptFr_idx_seed_bigK {m n : Nat} {ζ κ γ X p R' : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0) (.K m))
    (hXq : ∀ f, f ∈ fr (.K m) X → f ∈ fr (.K m) γ)
    (hsumR : summands ζ = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → s = p)
    (hpF : WNF p) (hpK : Lt p (.K n))
    (hdR : dom R' = .big (.K n)) (hB : BigKeepKAt R')
    (he : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre' R' (info R').seq p .zero) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) X) := by
  have hπF := hRF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hRm : R' ∈ summands ζ := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hζF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big (.K n) := hdR
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.dom = .omega := hd
  have hl : ltB (.K n) (.Psi ζ κ γ) = false := by
    cases h : ltB (.K n) (.Psi ζ κ γ) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) (.K n) :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 p hpF hpK
  have hnat := nat0_idx_bigK (κ := κ) (Y := γ) (P := p) (c := .zero) (pre := pre') (R := R') hdr hl
  have hR0e : (info (.Psi .zero (.Psi ζ κ γ) X)).seq.nat 0 =
      .Psi (oadd (ofSummands pre') ((info R').seq.big p)) κ γ := by
    rw [he, hnat, zero_nsum _ hbF, zero_nsum _ hbF]
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hζF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') →
      summands ((info R').seq.big p) = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hbF hbL s hd r hs' e
  have hBK := hB m n p hm hR'F hdR hKσ hpF hpK
  have hζ0 : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) (oadd (ofSummands pre') ((info R').seq.big p)) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hζF).mp hf
    rw [hsumR] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
      exact fr_oadd_of_left hpreF hbF hkeep hpre'
    rcases List.mem_cons.mp hs' with hs' | hs'
    · subst hs'
      exact fr_oadd_of_right hpreF hbF (hBK f (Or.inl hfs))
    · rw [hrestf s hs'] at hfs
      exact fr_oadd_of_right hpreF hbF (hBK f (Or.inr hfs))
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with h | h | h
    · exact Or.inl (hζ0 f h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr (hXq f hf))

/-- 種 `p` の閉包が `ζ` の分割の加数 `R'` への添字の生成になるときの列と加数の形 -/
theorem idxSplit_seq {ζ κ γ p R' : Tm} {pre' : List Tm} {r' s : SeqD}
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hz1 : ζ ≠ .one) (hzs : ¬ isSucc ζ = true)
    (hl : ¬ ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).first = true)
    (hfe : ¬ (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
      (lastS (info ζ).sums) .zero .zero).first = p)
    (hpL : p ∈ fr κ (lastT (info ζ).sums)) (hsplit : splitGtD p (info ζ).sums = some (pre', R', r'))
    (hmk : mkApp (.Psi ζ κ γ) (.idx κ γ) pre' R' r' p .zero = some s)
    (hseq : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (some p)) :
    WNF p ∧ ∃ restL, summands ζ = pre' ++ R' :: restL ∧ (∀ x, x ∈ restL → x = p) ∧ Lt p R' ∧
      (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = .app (.Psi ζ κ γ) (.idx κ γ) pre' R' (info R').seq p .zero := by
  have hπF := hRF.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hκF : WNF κ := hπF.psi.piF
  have hζ0 : ζ ≠ .zero := by
    rcases hRF.psi.tgt with ⟨c, e, -⟩ | ⟨n, q, e⟩ | ⟨a, b, c, e, h'⟩
    · cases e
    · cases e
    · cases e; exact h'
  have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hLF := (summands_WNF _ hζF _ hLm).1
  have hpζ : p ∈ fr κ ζ := (mem_fr_iff hζF).mpr ⟨_, hLm, hpL⟩
  have hpF : WNF p := WNF.of_mem_subs hζF (fr_spec hpζ).1
  obtain ⟨restL, hsumR, hrestp, hpR', hr'⟩ := split_rest_p hζF hζ0 hpF (le_last_of_fr hκF hLF hpF hpL) hsplit
  have hsc := mkApp_notgt rfl hmk
  rw [hr'] at hsc
  have e : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq = s := by
    rw [hseq, info_fam_psi]
    unfold famSeq
    unfold mahloSeq
    rw [if_neg hz1, if_neg hzs]
    dsimp only
    rw [mkApp_idx_zero]
    simp only [Option.getD_some]
    rw [if_neg hl, if_neg hfe, hsplit]
    dsimp only
    rw [hmk]
  rw [hsc] at e
  exact ⟨hpF, restL, hsumR, hrestp, hpR', e⟩

def SuccResid7s (m : Nat) (π X : Tm) : Prop :=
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

/-- 葉：`SuccResid30Or` で、残りの形を `SuccResid7s` に狭めたもの -/
def SuccResid31Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7s m π X → KeptOr m π X

theorem succResid30Or_of (hBA : ∀ L, BigKeepAt L) (hBK : ∀ L, BigKeepKAt L) (h : SuccResid31Or) : SuccResid30Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbg, hsn, hpL, hlev, hsg, he, hcar, hnc, hc1⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · by_cases hc : ¬ (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
        (lastS (info ζ).sums) .zero .zero).first = p ∧
        ∃ pre' R' r' s σ, splitGtD p (info ζ).sums = some (pre', R', r') ∧ dom R' = .big σ ∧ σ ≠ .Psi ζ κ γ ∧
          (∀ n, σ = .K n → Lt p (.K n)) ∧ mkApp (.Psi ζ κ γ) (.idx κ γ) pre' R' r' p .zero = some s
    · obtain ⟨hfe, pre', R', r', s, σ, hsplit, hdR, hσπ, hpK, hmk⟩ := hc
      have hXe := floor_eq_succ_psi hRF hs hv
      subst hXe
      obtain ⟨hpF, restL, hsumR, hrestp, hpR', e⟩ := idxSplit_seq hRF hz1 hzs hl hfe hpL hsplit hmk he
      have hXq : ∀ f, f ∈ fr (.K m) (succT γ) → f ∈ fr (.K m) γ := fun f h => by rwa [fr_succT] at h
      refine Or.inl ?_
      by_cases hK : ∃ n, σ = .K n
      · obtain ⟨n, rfl⟩ := hK
        exact keptFr_idx_seed_bigK hm hRF hd hRK hR0 hXq hsumR hrestp hpF (hpK n rfl) hdR (hBK R') e
      · exact keptFr_idx_seed_big hm hRF hd hRK hR0 hXq hsumR hrestp hpF hpR' hdR (fun n e' => hK ⟨n, e'⟩)
          hσπ (hBA R') e
    · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
        (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hbg, hsn, hpL, hlev, hsg, he, hcar, hnc, hc1, hc⟩))
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr h4))

theorem ladderLB_of_leaves211 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid31Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves210 hI hD hS hSA hSD hSI hFL
    (succResid30Or_of (bigKeep_of_23 hB) (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
