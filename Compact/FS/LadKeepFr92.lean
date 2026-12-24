import Compact.FS.LadKeepFr91

/-!
# K_n の対角化のずらしの列で前線が保たれる

床 `Ψ^0_{Ψ^ζ_κ(γ)}(γ+1)` で、種 `p` を γ の最後の加数 `L`（共終数 `K_n ≥ π`、正準な塔）に挿入した列が
ずらし `shift (app …)` のとき（`Ξ_3(K_3+K_3+K_3)` などで実在する）、0 番目は元の列の 1 番目
`Ψ^0_κ(pre ⊕ (c + L[γ₁]) # P')`。`κ` の前線は目標から、`p` の前線は種を運ぶ性質から、`pre` の前線は和から、
`L` の前線は `BigKeepKAt L`（`L[γ₁]` に入る）から入るので、前線は保たれる。
-/

namespace RTKA.Fund
open RTKA RTKA.W Tm

/-- 目標つきの生成のずらしの結果の調整は `kAdj` -/
theorem mkApp_shift_c {ceil τ P c : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} (hg : g.tgt? = some τ)
    (h : mkApp ceil g pre R r P .zero = some (.shift (.app ceil g pre R r P c))) :
    c = kAdj τ ceil g pre R r := by
  unfold mkApp at h
  rw [hg] at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h; rfl
          · cases h

/-- K_n の対角化のずらしの列（`γ = pre ⊕ L`）では前線が保たれる -/
theorem keptFr_ins_shiftK {m n : Nat} {ζ κ γ p L c : Tm} {pre' : List Tm} (hm : 1 ≤ m)
    (hRF : WNF (.Psi .zero (.Psi ζ κ γ) (succT γ))) (hd : dom (.Psi .zero (.Psi ζ κ γ) (succT γ)) = .omega)
    (hRK : ¬ Lt (.Psi .zero (.Psi ζ κ γ) (succT γ)) (.K m))
    (hR0 : ¬ Lt ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) (.K m))
    (hsumL : summands γ = pre' ++ [L])
    (hζp : ∀ f, f ∈ fr (.K m) ζ → f ∈ fr (.K m) p)
    (hcar : Carries m p (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq)
    (hpF : WNF p) (hpL : Lt p L)
    (hdL : dom L = .big (.K n)) (hB : BigKeepKAt L) (hcF : WNF c) (hcL : Lt c L)
    (hcan : canonK (.K n) (.psi0 κ) pre' L = true)
    (he : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq =
      .shift (.app (.Psi ζ κ γ) (.psi0 κ) pre' L (info L).seq p c)) :
    KeptFr m (.Psi .zero (.Psi ζ κ γ) (succT γ)) := by
  have hπF := hRF.psi.piF
  have hPπ := hπF.psi
  have hγF : WNF γ := hPπ.aF
  have hκF : WNF κ := hPπ.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  have hLm : L ∈ summands γ := by rw [hsumL]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hγF L hLm
  have hdr : (info L).seq.dom = .big (.K n) := hdL
  have hd' : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.dom = .omega := hd
  have hl : ltB (.K n) (.Psi ζ κ γ) = false := by
    cases h : ltB (.K n) (.Psi ζ κ γ) with
    | false => rfl
    | true => rw [he] at hd'; simp [SeqD.dom, hdr, h] at hd'
  have hKnF : WNF (.K n) := dom_big_wnf hLF hdL
  have hn : 1 ≤ n := hKnF.k
  have hceilK : Le (.Psi ζ κ γ) (.K n) :=
    le_of_not_ltY hKnF hπF fun h => by rw [ltB_iff.mpr h] at hl; cases hl
  have hKc : Lt (.K m) (.Psi ζ κ γ) :=
    lt_of_le_of_ltY hKF hRF hπF (le_of_not_ltY hRF hKF hRK) (lt_psi_targetY hRF)
  have hKmn : Lt (.K m) (.K n) := lt_of_lt_of_leY hKF hπF hKnF hKc hceilK
  have hκK := chain_le_K hn hπF hκF (Chain.step (Chain.refl κ)) hceilK
  have hXCK : inC γ γ (.K n) = true := inC_mono_d hκF hKnF hκK hγF hPπ.Ca
  have hN : NFL (pre' ++ L :: []) := hsumL ▸ nfl_summands hγF
  have hpreF : WNF (ofSummands pre') := wnf_ofSummands (nfl_append_left hN)
  have hBI : BigInv L (.K n) (info L).seq := by
    refine ⟨(seqI_dom_big hLF hdL).1, ?_⟩
    have h := seqI_all L hLF
    unfold SeqI at h
    rw [hdr] at h
    exact h.2.1 hLp
  have hT : Lt (oadd (ofSummands pre') L) (succK n) := by
    have h1 : ¬ leB (succK n) (oadd (ofSummands pre') L) = true := by
      intro h
      have h2 : kOld n pre' L = true := h
      rw [kOld_false_of_canon hcan] at h2
      cases h2
    refine lt_of_gtY (WNF.succK hn) (wnf_oadd hpreF hLF) ?_
    rw [leB_iff] at h1
    simpa using h1
  obtain ⟨hG0F, hG0K, -⟩ := start_spec (m := n) (T := oadd (ofSummands pre') L) (gn := .psi0 κ) hn hcF hpF
  have H : KCanon n γ pre' [] L (info L).seq (kStart n (oadd (ofSummands pre') L) (.psi0 κ) c p) :=
    ⟨hn, hγF, hXCK, hsumL, hBI, hT, hG0F, hG0K⟩
  obtain ⟨hγ1F, hγ1K⟩ := H.tower 1
  have hg1 := gam_canon (τ := .Psi ζ κ γ) (c := c) (P := p) (r := (info L).seq) hcan 1
  rw [← hg1] at hγ1F hγ1K
  -- 0 番目
  generalize hγ1 : gam (.Psi ζ κ γ) (.K n) (.psi0 κ) pre' L (info L).seq c p 1 = γ1 at hγ1F hγ1K
  generalize hP' : seedN (.Psi ζ κ γ) (.K n) (.psi0 κ) pre' L (info L).seq c p = P'
  have hP'F : WNF P' ∧ Lt P' L := by
    rw [← hP']
    unfold seedN
    split
    · exact ⟨WNF.zero, lt_of_le_of_ltY WNF.zero hpF hLF (zero_le p) hpL⟩
    · exact ⟨hpF, hpL⟩
  have he0 : (info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0 =
      .Psi .zero κ (oadd (ofSummands pre') (nsum (oadd c ((info L).seq.big γ1)) P')) := by
    rw [he]
    show (SeqD.app (.Psi ζ κ γ) (.psi0 κ) pre' L (info L).seq p c).nat 1 = _
    rw [app_nat_bigS hdr hl 1 (Or.inr (by decide)), argOf_canon hcan, hγ1, hP']
    rfl
  have hR0' := hR0
  rw [he0] at hR0'
  obtain ⟨hbF, hbL⟩ := (seqI_dom_big hLF hdL).1.good.1 γ1 hγ1F hγ1K
  have hcbF := wnf_oadd hcF hbF
  have hcbL : Lt (oadd c ((info L).seq.big γ1)) L := oadd_lt_prin hcF hbF hLp hcL hbL
  have hyF := wnf_nsum hcbF hP'F.1
  have hyL : Lt (nsum (oadd c ((info L).seq.big γ1)) P') L := nsum_lt_prin hcbF hP'F.1 hLp hcbL hP'F.2
  have hkeep := head_le_pre hN hyF hyL
  have hinA : ∀ f, f ∈ fr (.K m) (oadd (ofSummands pre') (nsum (oadd c ((info L).seq.big γ1)) P')) →
      f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) := fun f hf => by
    rw [he0]; exact (mem_fr_psi0_K hR0').mpr (Or.inr hf)
  have hpN : ∀ f, f ∈ fr (.K m) p → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) := by
    intro f hf
    have h1 := hcar (by rw [first_of_nat hd']; exact hR0) f hf
    rwa [first_of_nat hd'] at h1
  have hγN : ∀ f, f ∈ fr (.K m) γ → f ∈ fr (.K m) ((info (.Psi .zero (.Psi ζ κ γ) (succT γ))).seq.nat 0) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hγF).mp hf
    rw [hsumL] at hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · have hpre' : f ∈ fr (.K m) (ofSummands pre') := by
        rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hfs⟩
      exact hinA f (fr_oadd_of_left hpreF hyF (fun s hd r hs e => hkeep s hd r
        (by rw [summands_ofSummands _ (nfl_principal (nfl_append_left hN))] at hs; exact hs) e) hpre')
    · rw [List.mem_singleton] at hs'
      subst hs'
      exact hinA f (fr_oadd_of_right hpreF hyF (fr_nsum_of_left hcbF hP'F.1
        (fr_oadd_of_right hcF hbF (hB m n γ1 hm hLF hdL hKmn hγ1F hγ1K f (Or.inl hfs)))))
  intro f hf
  rcases (mem_fr_psi0_K hRK).mp hf with hf | hf
  · rcases (mem_fr_psi_K hπK).mp hf with h | h | h
    · exact hpN f (hζp f h)
    · rw [he0]; exact (mem_fr_psi0_K hR0').mpr (Or.inl h)
    · exact hγN f h
  · rw [fr_succT] at hf; exact hγN f hf

/-- 後者の引数の残りの形（`SuccResid7o` の第 3 形から、K_n の対角化のずらしの枝を除いたもの） -/
def SuccResid7p (m : Nat) (π X : Tm) : Prop :=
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
        (lastS (info γ).sums).dom = .one → (leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = true → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        ∀ σ, dom (lastT (info γ).sums) = .big σ → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom ≠ .one → False) ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → idxOK κ p = true →
        (lastS (info γ).sums).dom = .one → validR κ (pred γ) = false) ∧
      idxOK κ p = true ∧
      (∀ t, splitGtD p (info γ).sums = some t → ¬ ltB p (lastT (info γ).sums) = true → False) ∧
      (∀ pre R r, splitGtD p (info γ).sums = some (pre, R, r) → ltB p (lastT (info γ).sums) = true → ∀ c,
        mkApp π (.psi0 κ) pre R r p .zero ≠ some (.shift (.app π (.psi0 κ) pre R r p c))) ∧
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

/-- 葉：`SuccResid27Or` で、残りの形を `SuccResid7p` に狭めたもの -/
def SuccResid28Or : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → isSucc X = true →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) → SuccExcl π X →
    validR π (pred X) = false → DeadOneNot m π X → InsNot π X → InsCNot π X → InsBigNot π X → InsBigKNot π X →
    SuccResid7p m π X → KeptOr m π X

theorem succResid27Or_of (hBA : ∀ L, BigKeepKAt L) (h : SuccResid28Or) : SuccResid27Or := by
  intro m π X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik hr
  rcases hr with h1 | h2 | ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hNo, hVf, hIdx, hLt, hmk, he, hcar, hnc⟩ | h4
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inl h1)
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inl h2))
  · by_cases hSh : ∃ pre R r, splitGtD p (info γ).sums = some (pre, R, r) ∧ ltB p (lastT (info γ).sums) = true ∧
        ∃ c, mkApp (.Psi ζ κ γ) (.psi0 κ) pre R r p .zero = some (.shift (.app (.Psi ζ κ γ) (.psi0 κ) pre R r p c))
    · obtain ⟨pre, R, r, hsg, hlt, c, hm'⟩ := hSh
      left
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
      have hc : (!ltB p (lastT (info γ).sums) && idxOK κ p) = false := by rw [hlt]; rfl
      have hfam := famSeq_psi_ins hz1 hzs hge' hne hsn hsg hc hm'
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
      obtain ⟨hsγ, hr⟩ := split_last_of_lt hγF hγ0 hpF hsg (ltB_iff.mp hlt)
      subst hr
      obtain ⟨-, -, -, -, hpR, -, -⟩ := splitGtD_spec hsg
      have hRm : R ∈ summands γ := by rw [hsγ]; simp
      obtain ⟨hRF', hRp⟩ := summands_WNF _ hγF R hRm
      obtain ⟨c', e' | ⟨e', n, hdK, hcan⟩⟩ := mkApp_form2 hm'
      · cases e'
      · have hcc : c = c' := by cases e'; rfl
        subst hcc
        have hR0' : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
        have hck := mkApp_shift_c rfl hm'
        have hAd : AdjHyp κ R (kAdj κ (.Psi ζ κ γ) (.psi0 κ) pre R (info R).seq) :=
          kAdj_spec hκF hR0' hRF' fun σ hσ => ⟨dom_big_wnf hRF' hσ, (seqI_dom_big hRF' hσ).1.hσle⟩
        rw [← hck] at hAd
        exact keptFr_ins_shiftK hm hRF hd hRK hR0 hsγ (fun f hf => (fr_iff_of_all_eq hζF hζ0 hall f).mp hf)
          hcar hpF (ltB_iff.mp hpR) hdK (hBA R) hAd.hF hAd.hR hcan (he.trans hfam)
    · apply h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik
      refine Or.inr (Or.inr (Or.inl ⟨ζ, κ, γ, p, rfl, hz1, hzs, hP, hl, hsn, hpL, hsome, hins, hdm, hC, hT, hD1, hBg, hNo, hVf, hIdx, hLt, ?_, hmk, he, hcar, hnc⟩))
      intro pre R r hsg hlt c hm'
      exact hSh ⟨pre, R, r, hsg, hlt, c, hm'⟩
  · exact h m _ X hm hRF hd hs hRK hR0 hE hv hdo hin hic hib hik (Or.inr (Or.inr (Or.inr h4)))

theorem ladderLB_of_leaves208 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLS : SuccResid28Or) (hLR : LimResid9Kept) (hB : BigKeepRest23)
    (hBK : BigKeepKRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves207 hI hD hS hSA hSD hSI hFL (succResid27Or_of (bigKeepK_of_21 hBK) hLS) hLR hB hBK hFM

end RTKA.Fund
