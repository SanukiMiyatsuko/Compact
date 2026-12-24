import Compact.FS.LadKeepFr52

/-!
# 前線の保存（53）：極限の引数の種つき近似

種 `p` を分割の加数 `R'` に挿入した種つきの近似 `mkApp π (psi0 π) pre' R' r' p 0 = some s` は、
`R'` の共終数が `ω` なら仮定 h10 で除かれ、`K_n` なら（ずらしでなければ）前線が保たれる。
-/

namespace RTKA.Fund
open RTKA.W Tm

/-- `keptFr_psi0_seed_K` の後ろの加数を、前線が種に入るものに広げたもの -/
theorem keptFr_psi0_seed_K' {m n : Nat} {π X p R' c : Tm} {pre' rest : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hsumR : summands X = pre' ++ R' :: rest) (hrestf : ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p)
    (hpF : WNF p) (hpR : Lt p R')
    (hdR : dom R' = .big (.K n)) (hB : BigKeepKAt R') (hcF : WNF c) (hcR : Lt c R')
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre' R' (info R').seq p c) :
    KeptFr m (.Psi .zero π X) := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hRm : R' ∈ summands X := by rw [hsumR]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
  have hσF := dom_big_wnf hR'F hdR
  have hdr : (info R').seq.dom = .big (.K n) := hdR
  have hd' : (info (.Psi .zero π X)).seq.dom = .omega := hd
  have hl : ltB (.K n) π = false := by
    cases h : ltB (.K n) π with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKσ : Lt (.K m) (.K n) :=
    lt_of_lt_of_leY hKF hπF hσF
      (lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF))
      (le_of_not_ltY hσF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl)
  have hσ0 : Tm.K n ≠ .zero := fun e => by cases e
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hR'F hdR).1.good.1 .zero WNF.zero (zero_lt hσ0)
  obtain ⟨k', hk, hnat⟩ := nat0_psi0_seedK (π := π) (P := p) (c := c) (pre := pre') (R := R') hdr hl
  obtain ⟨hkF, hkxL⟩ := adj_lt_prinP hπF hcF hbF hR'F hR'p hcR hbL hk
  have hkxF := wnf_oadd hkF hbF
  have hyF := wnf_nsum hkxF hpF
  have hyR : Lt (nsum (oadd k' ((info R').seq.big .zero)) p) R' := nsum_lt_prin hkxF hpF hR'p hkxL hpR
  have hR0e : (info (.Psi .zero π X)).seq.nat 0 =
      .Psi .zero π (oadd (ofSummands pre') (nsum (oadd k' ((info R').seq.big .zero)) p)) := by
    rw [he, hnat]; rfl
  rw [hR0e] at hR0
  have hXN : NFL (pre' ++ R' :: rest) := by rw [← hsumR]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hXN)
  have hkeep : ∀ s hd r, s ∈ summands (ofSummands pre') →
      summands (nsum (oadd k' ((info R').seq.big .zero)) p) = hd :: r → leB hd s = true := by
    intro s hd r hs' e
    rw [summands_ofSummands _ (nfl_principal (nfl_append_left hXN))] at hs'
    exact head_le_pre hXN hyF hyR s hd r hs' e
  intro f hf
  rw [hR0e]
  refine (mem_fr_psi0_K hR0).mpr ?_
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · exact Or.inl hf
  right
  obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hXF).mp hf
  rw [hsumR] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
    exact fr_oadd_of_left hpreF hyF hkeep hpre'
  rcases List.mem_cons.mp hs' with hs' | hs'
  · subst hs'
    exact fr_oadd_of_right hpreF hyF (fr_nsum_of_left hkxF hpF (fr_oadd_of_right hkF hbF
      (hB m n .zero hm hR'F hdR hKσ WNF.zero (zero_lt hσ0) f (Or.inl hfs))))
  · exact fr_oadd_of_right hpreF hyF (fr_nsum_of_right hkxF hpF (hrestf s hs' f hfs))

/-- 極限の引数の種つき近似：共終数 `ω` なら h10 で除かれ、`K_n` で `app` なら前線が保たれる。
    残るのは共終数が `K_n` 以外の大きいものか、ずらし -/
theorem lostFr_seeded {m : Nat} {π X p R' : Tm} {pre' : List Tm} {r' s : SeqD} (hm : 1 ≤ m)
    (hBK : ∀ L, BigKeepKAt L) (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (hp : maxL (frB π X) = some p) (hsp : splitGtD p (info X).sums = some (pre', R', r'))
    (hmk : mkApp π (.psi0 π) pre' R' r' p .zero = some s) (he : (info (.Psi .zero π X)).seq = s)
    (h10 : ∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) :
    KeptFr m (.Psi .zero π X) ∨ (∃ σ, dom R' = .big σ ∧ ∀ n, σ ≠ .K n) ∨ (∃ t, s = .shift t) := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt π (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
  have hpF : WNF p := WNF.of_mem_subs hXF (fr_spec hpX).1
  have hpπ : Lt p π := (fr_spec hpX).2
  obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hXF ⟨[], by simp⟩ hsp
  subst hr
  have hRm : R' ∈ summands X := by rw [hsum]; simp
  obtain ⟨hR'F, hR'p⟩ := summands_WNF _ hXF R' hRm
  have hrest : ∀ rest', summands X = pre' ++ R' :: rest' → ∀ m s, s ∈ rest' → ∀ f, f ∈ fr (.K m) s →
      f ∈ fr (.K m) p := by
    apply Classical.byContradiction
    intro hbad
    exact seedRestBad_false hRF hX0 hs ⟨p, pre', R', _, hp, hsp, by rw [he]; exact hmk, hbad⟩
  have hpXK : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) X := by
    intro f hf
    by_cases hpK : Lt p (.K m)
    · have hfp : f = p := by
        have := hf
        rcases fr_shape hpX with ⟨j, a, rfl⟩ | ⟨a, b, c', rfl⟩
        · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
        · rw [fr, if_pos hpK, List.mem_singleton] at this; exact this
      subst hfp
      exact fr_of_fr hπF hKF (le_of_not_ltY hπF hKF hπK) hXF hpX hpK
    · exact fr_trans_K hm hπF (le_of_not_ltY hπF hKF hπK) hXF hpX hf
  have hp0 : p ≠ .zero := by
    intro e; rw [e] at hpX; rcases fr_shape hpX with ⟨j, a, h⟩ | ⟨a, b, c', h⟩ <;> cases h
  have hR'1 : R' ≠ .one := fun e => by
    rw [e] at hpR
    exact hp0 (lt_oneY hpF hpR)
  obtain ⟨hd0, hd1⟩ := dom_ne_of_principal hR'F hR'p hR'1
  cases hdR : dom R' with
  | zero => exact absurd hdR hd0
  | one => exact absurd hdR hd1
  | omega =>
    exfalso
    have hrd : (info R').seq.dom = .omega := hdR
    obtain ⟨c, hsc, hc⟩ := mkApp_omega_seed hπF hR'F hrd hmk
    obtain ⟨hcF, hcL, hcπ⟩ : WNF c ∧ Lt c R' ∧ ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π := by
      rcases hc with rfl | ⟨q, rt, hq, hsq, hrtF, hrtL, hc⟩
      · exact ⟨WNF.zero, zero_lt (fun e => by rw [e] at hdR; cases hdR), fun f hf => by simp [fr] at hf⟩
      · exact adj_props hπF hπK hR'F hR'p hR'1 hq hsq hrtF hrtL hc
    exact h10 pre' R' rest c p hsum (hrest rest hsum m) hdR hcF hpF hcL hpR hcπ hpXK (by rw [he, hsc])
  | big σ =>
    by_cases hK : ∃ n, σ = .K n
    · obtain ⟨n, rfl⟩ := hK
      have hps : ¬ isSucc p = true := by
        rcases fr_shape hpX with ⟨j, a, e⟩ | ⟨a, b, c', e⟩ <;> rw [e] <;> simp [isSucc, summands]
      have S : SeedHyp π X p R' := ⟨hpF, hpR, hpπ, hps⟩
      obtain ⟨hx0F, hx0R⟩ := first_good (seqI_all R' hR'F) hd0 hd1
      have hk := kAdj_spec (ceil := π) (g := .psi0 π) (pre := pre') (r := (info R').seq) hπF
        (fun e => by rw [e] at hdR; cases hdR) hR'F
        fun σ hd => ⟨(seqI_dom_big hR'F hd).1.hσF, (seqI_dom_big hR'F hd).1.hσle⟩
      obtain ⟨c, adj, -, -, ⟨hse, -⟩ | ⟨hse, -⟩⟩ :=
        mkApp_psi (genPsi0 π) hRF hsum S hR'1 hx0F hx0R hk hmk
      · exact Or.inl (keptFr_psi0_seed_K' hm hRF hd hRK hR0 hsum (hrest rest hsum m) hpF hpR hdR (hBK R')
          adj.hF adj.hR (by rw [he, hse]))
      · exact Or.inr (Or.inr ⟨_, hse⟩)
    · exact Or.inr (Or.inl ⟨σ, rfl, fun n e => hK ⟨n, e⟩⟩)

/-- 塞がった挿入に入った分岐の情報：素の近似の 0 番目は種以下で、種が最後の加数以上か、種つきの近似が塞がる -/
def DeadInfo (π X p : Tm) : Prop :=
  ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
    .none).first = true ∧
  (¬ ltB p (lastT (info X).sums) = true ∨ ∃ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') ∧
    mkApp π (.psi0 π) pre' R' r' p .zero = none)

/-- 族の列に入った分岐：どの加数も種以下か、Mahlo の生成の素の `app` が作れないか、種の挿入が塞がり添字にもならない -/
def FamBr (π X p : Tm) : Prop :=
  splitGtD p (info X).sums = none ∨
    mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = none ∨
    ∃ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') ∧ mkApp π (.psi0 π) pre' R' r' p .zero = none ∧
      idxOK π p = false

/-- 族の列に入った分岐の情報：素の近似の 0 番目は種以下で、どの加数も種以下か、塞がった挿入 -/
def FamInfo (π X p : Tm) : Prop :=
  ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
    .none).first = true ∧
  (splitGtD p (info X).sums = none ∨ ¬ ltB p (lastT (info X).sums) = true ∨
    ∃ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') ∧ mkApp π (.psi0 π) pre' R' r' p .zero = none) ∧
  FamBr π X p

/-- 極限の引数で、`LostFrPsiRest40` の仮定と既にある補題では処理できない列の形 -/
def LimResid (m : Nat) (π X : Tm) : Prop :=
  (∃ p s0, mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0 ∧
      maxL (frB π X) = some p ∧ s0.first = p) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      DiagSeed π p (info (.Psi .zero π X)).seq ∧ ¬ Carries m p (info (.Psi .zero π X)).seq) ∨
  (∃ p, maxL (frB π X) = some p ∧ FamInfo π X p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) ∧
      Carries m p (info (.Psi .zero π X)).seq ∧ ¬ (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)) ∨
  (∃ p pre' R' r' s, maxL (frB π X) = some p ∧ splitGtD p (info X).sums = some (pre', R', r') ∧
      mkApp π (.psi0 π) pre' R' r' p .zero = some s ∧ (info (.Psi .zero π X)).seq = s ∧
      ((∃ σ, dom R' = .big σ ∧ ∀ n, σ ≠ .K n) ∨ ∃ t, s = .shift t)) ∨
  (∃ p s, maxL (frB π X) = some p ∧ idxOK π p = true ∧ DeadInfo π X p ∧
      mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s ∧
      (info (.Psi .zero π X)).seq = s ∧
      ¬ (dom (lastT (info X).sums) = .omega ∧
        (∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p) ∧
        ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧
          s = .app π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (info (lastT (info X).sums)).seq .zero c))

/-- 極限の引数の列の場合分け：前線が保たれるか、葉の仮定に反するか、`LimResid` -/
theorem lostFr_limit {m : Nat} {π X : Tm} (hm : 1 ≤ m) (hBK : ∀ L, BigKeepKAt L)
    (hRF : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hRK : ¬ Lt (.Psi .zero π X) (.K m)) (hR0 : ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m))
    (h1 : ∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none)
    (h9 : dom (lastT (info X).sums) ≠ .omega → ∀ c, WNF c → Lt c (lastT (info X).sums) →
      (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c)
    (h10 : ∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c)
    (h13 : ∀ s0 t, ¬ isSucc X = true →
      mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0 →
      (info (.Psi .zero π X)).seq = s0 → s0 = .shift t → False)
    (h15 : ∀ ζ c L pre, summands X = pre ++ [L] → dom L = .omega → (∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ζ) →
      WNF c → Lt c L → (info (.Psi .zero π X)).seq = .app π (.mahlo ζ π) pre L (info L).seq .zero c → False)
    (h16 : ∀ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
      (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) → False) :
    KeptFr m (.Psi .zero π X) ∨ LimResid m π X := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp (mkApp_plain_ne_none hXF hX0 hRF.psi π (lastS (info X).sums))
  have hpl : (mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
      .none = s0 := by rw [hs0]; rfl
  have plainF : (info (.Psi .zero π X)).seq = s0 → False := fun he =>
    lim_plain_excluded hRF hX0 hs hs0 he h1 h9 h13
  have famH : ∀ p, maxL (frB π X) = some p → ¬ ltB p s0.first = true →
      (splitGtD p (info X).sums = none ∨ ¬ ltB p (lastT (info X).sums) = true ∨
        ∃ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') ∧ mkApp π (.psi0 π) pre' R' r' p .zero = none) →
      FamBr π X p →
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → KeptFr m (.Psi .zero π X) ∨ LimResid m π X := by
    intro p hp hge hbr hfb he
    have hfi : FamInfo π X p := ⟨by rw [hpl]; exact hge, hbr, hfb⟩
    obtain ⟨hyF, A, hyA⟩ := plain_first_wnf hRF hX0 hs hs0
    have hpF := (wnf_of_maxL_frB hXF hp).1
    rw [hyA] at hyF hge
    have hyp : Le (.Psi .zero π A) p := le_of_not_ltY hpF hyF fun h => hge (ltB_iff.mpr h)
    by_cases hc : Carries m p (info (.Psi .zero π X)).seq
    · by_cases hsub : ∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p
      · exact absurd (h16 p he hc hsub) id
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hfi, he, hc, hsub⟩)))
    · rcases famSeq_chain_carries_y m hRF hyF hpF hyp π hπF hRF.psi.tgt (Chain.refl π) with hc' | hc'
      · rw [← he] at hc'
        exact absurd hc' hc
      · rw [← he] at hc'
        exact Or.inr (Or.inr (Or.inl ⟨p, hp, hfi, he, hc', hc⟩))
  have deadH : ∀ p, maxL (frB π X) = some p → ¬ ltB p s0.first = true →
      ((¬ ltB p (lastT (info X).sums) = true ∧ idxOK π p = true) ∨ ∃ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') ∧
        mkApp π (.psi0 π) pre' R' r' p .zero = none) →
      (info (.Psi .zero π X)).seq = deadSeq π (info π).fam π p (info X).sums →
      KeptFr m (.Psi .zero π X) ∨ LimResid m π X := by
    intro p hp hge hbr' he
    have hbr : ¬ ltB p (lastT (info X).sums) = true ∨ ∃ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') ∧
        mkApp π (.psi0 π) pre' R' r' p .zero = none := hbr'.imp_left And.left
    unfold deadSeq at he
    by_cases hi : idxOK π p = true
    · rw [if_pos hi] at he
      cases hmm : mkApp π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero with
      | none =>
        simp only [hmm] at he
        exact famH p hp hge (Or.inr hbr) (Or.inr (Or.inl hmm)) he
      | some s =>
        simp only [hmm] at he
        by_cases hg : dom (lastT (info X).sums) = .omega ∧
            (∀ f, f ∈ fr (.K m) (lastT (info X).sums) → f ∈ fr (.K m) p) ∧
            ∃ c, WNF c ∧ Lt c (lastT (info X).sums) ∧
              s = .app π (.mahlo p π) (preT (info X).sums) (lastT (info X).sums) (info (lastT (info X).sums)).seq .zero c
        · exfalso
          obtain ⟨hdL, hfr, c, hcF, hcL, hse⟩ := hg
          exact h15 p c _ _ (summands_pre_last hX0) hdL hfr hcF hcL (by rw [he, hse])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, s, hp, hi, ⟨by rw [hpl]; exact hge, hbr⟩, hmm, he, hg⟩))))
    · rw [if_neg hi] at he
      have hfb : FamBr π X p := by
        rcases hbr' with ⟨-, hi'⟩ | ⟨pre', R', r', h1, h2⟩
        · exact absurd hi' hi
        · exact Or.inr (Or.inr ⟨pre', R', r', h1, h2, by simpa using hi⟩)
      exact famH p hp hge (Or.inr hbr) hfb he
  have e : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0, cs_lim hRF hX0 hs]
  unfold limitSeq at e
  dsimp only at e
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  rw [hmo, hpl] at e
  cases hm' : maxL (frB π X) with
  | none =>
    rw [hm'] at e
    exact absurd e plainF
  | some p =>
    rw [hm'] at e
    dsimp only at e
    by_cases hl : ltB p s0.first = true
    · rw [if_pos hl] at e
      exact absurd e plainF
    rw [if_neg hl] at e
    by_cases hfe : s0.first = p
    · exact Or.inr (Or.inl ⟨p, s0, hs0, hm', hfe⟩)
    rw [if_neg hfe] at e
    unfold insertAtL at e
    cases hsp : splitGtD p (info X).sums with
    | none =>
      rw [hsp] at e
      exact famH p hm' hl (Or.inl hsp) (Or.inl hsp) e
    | some t =>
      obtain ⟨pre', R', r'⟩ := t
      rw [hsp] at e
      dsimp only at e
      by_cases hc : (!ltB p (lastT (info X).sums) && idxOK π p) = true
      · rw [if_pos hc] at e
        have hbr : ¬ ltB p (lastT (info X).sums) = true := by
          intro h'; simp [h'] at hc
        have hix : idxOK π p = true := by
          cases h' : idxOK π p
          · simp [h'] at hc
          · rfl
        exact deadH p hm' hl (Or.inl ⟨hbr, hix⟩) e
      · rw [if_neg hc] at e
        cases hmk : mkApp π (.psi0 π) pre' R' r' p .zero with
        | none =>
          rw [hmk] at e
          exact deadH p hm' hl (Or.inr ⟨pre', R', r', hsp, hmk⟩) e
        | some s =>
          rw [hmk] at e
          rcases lostFr_seeded hm hBK hRF hd hX0 hs hRK hR0 hm' hsp hmk e h10 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, pre', R', r', s, hm', hsp, hmk, e, Or.inl h⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, pre', R', r', s, hm', hsp, hmk, e, Or.inr h⟩))))

/-- 葉：`LostFrPsiRest40` の後者の引数の場合 -/
def LostFrPsiSucc : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ False) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        False) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums) ∧
        (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = p) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums) ∧
        ((SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = p ∨
          splitGtD p (info ζ).sums = none)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        ((p = lastT (info X).sums ∧ ∀ pre' R' r', splitGtD p (info X).sums = some (pre', R', r') →
          idxOK π p = true ∨ dom R' ≠ .omega ∨ mkApp π (.psi0 π) pre' R' r' p .zero = none) ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L rest c P, summands X = pre ++ L :: rest → (∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) P) →
      dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    (∀ p, summands X = [p] → maxL (frB π X) = some p →
      (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = true →
      ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none).first = .Psi .zero π (fund p .zero) → WNF (.Psi .zero π (fund p .zero)) → False) →
    (∀ s0 t, ¬ isSucc X = true →
      mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero = some s0 →
      (info (.Psi .zero π X)).seq = s0 → s0 = .shift t → False) →
    (∀ n p R' c pre' rest, summands X = pre' ++ R' :: rest → (∀ x, x ∈ rest → x = p) → WNF p → Lt p R' →
      dom R' = .big (.K n) → WNF c → Lt c R' →
      (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre' R' (info R').seq p c → False) →
    (∀ ζ c L pre, summands X = pre ++ [L] → dom L = .omega → (∀ f, f ∈ fr (.K m) L → f ∈ fr (.K m) ζ) →
      WNF c → Lt c L → (info (.Psi .zero π X)).seq = .app π (.mahlo ζ π) pre L (info L).seq .zero c → False) →
    (∀ p, (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p) → Carries m p (info (.Psi .zero π X)).seq →
      (∀ f, f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p) → False) →
    KeptOr m π X

/-- 葉：極限の引数で `LimResid` の形では前線が保たれる -/
def LimResidKept : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ isSucc X = true → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    LimResid m π X → KeptFr m (.Psi .zero π X)

theorem rest40_of_succ (hBK : ∀ L, BigKeepKAt L) (hS : LostFrPsiSucc) (hL : LimResidKept) : LostFrPsiRest40 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  by_cases hs : isSucc X = true
  · exact hS m π X hm hRF hd hX hs hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  · have h9' : dom (lastT (info X).sums) ≠ .omega → ∀ c, WNF c → Lt c (lastT (info X).sums) →
        (info (.Psi .zero π X)).seq ≠
          .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c := by
      intro hne
      rcases h9 hs with ⟨-, hd1⟩ | ⟨p, -, -, hdω, -⟩
      · exact hd1
      · exact absurd hdω hne
    rcases lostFr_limit hm hBK hRF hd hX hs hRK hR0 h1 h9' h10 h12 h14 h15 with hk | hr
    · exact Or.inl hk
    · exact Or.inl (hL m π X hm hRF hd hX hs hRK hR0 hr)

theorem ladderLB_of_leaves173 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : LostFrPsiSucc) (hLR : LimResidKept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves172 hI hD hS hSA hSD hSI hFL (rest40_of_succ (bigKeepK_of_21 hBK) hLS hLR) hB hBK hFM

end RTKA.Fund
