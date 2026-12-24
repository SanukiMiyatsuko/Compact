import Compact.FS.LadKeepFr106

/-! 後者の引数の族の閉包（`π = Ψ^ζ_κ(γ)`、`X = γ + 1`、`ζ = p·k`）。塞がった挿入から族の閉包に落ちる枝は
`κ` の引数の下限が無効な場合だけで、そこでは `Ψ^0_π(X)` の前線は種 `p` の前線に入る。 -/

namespace RTKA.Fund

open Tm W

/-- `p` の分岐の種：`p` は `κ` へ鎖でつながる崩壊で、基本列の 0 番目 `Ψ^A_κ(γ)` 以上かつ極小 -/
theorem pcase_seed {ζ κ γ X p : Tm} (hRF : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hζ0 : ζ ≠ .zero)
    (hzs : ¬ isSucc ζ = true) (hall : ∀ s, s ∈ summands ζ → s = p)
    (hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p)
    (hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true) :
    WNF p ∧ Lt p (.Psi ζ κ γ) ∧ Lt p κ ∧ ∃ A, (s0Of (.Psi ζ κ γ) κ γ ζ).first = .Psi A κ γ ∧
      WNF (.Psi A κ γ) ∧ ¬ Lt p (.Psi A κ γ) ∧ MinOver (.Psi A κ γ) p ∧
      ∃ s ρ a, p = .Psi s ρ a ∧ Chain ρ κ := by
  have hρ := hRF.psi.piF
  have hPρ := hρ.psi
  have hζF := hPρ.xiF
  have hκF := hPρ.piF
  have ht' := wnf_base_psi hρ hζ0
  have hpX : p ∈ fr (.Psi ζ κ γ) (.Psi ζ κ γ) := by have := maxL_mem hP; rwa [frB_eq_fr] at this
  have hpF : WNF p := hρ.of_mem_subs (fr_spec hpX).1
  have hpπ : Lt p (.Psi ζ κ γ) := (fr_spec hpX).2
  have hpκ : Lt p κ := lt_transY hpF hρ hκF hpπ (lt_psi_targetY hρ)
  have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
  have hpe : lastT (info ζ).sums = p := hall _ hζL
  obtain ⟨A, hfe, hfF, -⟩ := psi_key hRF hζ0 hzs hge
  have hmin := psi_seed_minOver ht' hζ0 hzs hpe hpκ
  rw [hfe] at hmin hge
  have hyp : ¬ Lt p (.Psi A κ γ) := fun h => hge (ltB_iff.mpr h)
  refine ⟨hpF, hpπ, hpκ, A, hfe, hfF, hyp, hmin, ?_⟩
  have hc : Chain p κ := by
    rcases triY hfF hpF with h | h | h
    · rcases fr_shape hpX with ⟨j, a, rfl⟩ | ⟨s, τ, a, rfl⟩
      · exact chain_of_minM hfF _ _ (Nat.le_refl _) hpF (Or.inr (Or.inl ⟨j, a, rfl⟩)) h hpκ hmin
      · by_cases hs : s = .zero
        · subst hs
          by_cases hτ : τ = κ
          · subst hτ; exact Chain.step (Chain.refl _)
          · obtain ⟨hyτ, hτκ, hminτ⟩ := min_tgtM hfF hpF hτ h hpκ hmin
            exact Chain.step (chain_of_minM hfF _ τ (Nat.le_refl _) hpF.psi.piF hpF.psi.tgt hyτ hτκ hminτ)
        · exact chain_of_minM hfF _ _ (Nat.le_refl _) hpF (Or.inr (Or.inr ⟨s, τ, a, rfl, hs⟩)) h hpκ hmin
    · rw [← h]; exact Chain.step (Chain.refl κ)
    · exact absurd h hyp
  cases hc with
  | refl => exact absurd hpκ (Lt.irrefl _)
  | @step s ρ a _ hc' => exact ⟨s, ρ, a, rfl, hc'⟩

/-- 鎖の上の種 `p` は、目標 `κ` の Mahlo 添字が `κ` 未満なら、その添字より大きい（`idxOK` と両立しない） -/
theorem mOfT_lt_tgt_false {κ s ρ a : Tm} (hκF : WNF κ) (ht : IsTgt κ) (hpF : WNF (.Psi s ρ a))
    (hc : Chain ρ κ) (hid : idxOK κ (.Psi s ρ a) = true) (hle : leB κ (mOfT κ) = false) : False := by
  rw [mOfT_tgt ht] at hle
  unfold idxOK at hid
  rw [mOfT_tgt ht, Bool.and_eq_true] at hid
  have hpm : Lt (.Psi s ρ a) (mi κ) := ltB_iff.mp hid.1
  have hmF : WNF (mi κ) := wnf_mi hκF ht
  have hmκ : Lt (mi κ) κ := lt_of_gtY hκF hmF (by unfold leB at hle; simpa using hle)
  have hcomp : ∀ b q, WNF b → WNF q → inC κ b q = true → Lt q κ → inC (mi κ) b q = true := by
    intro b q _ hq hκC hqκ
    rcases ht with ⟨c, rfl, -⟩ | ⟨n, q0, rfl⟩ | ⟨ζ, k, b0, rfl, -⟩
    · exact inC_one _ _
    · rcases inC_xi_iff.mp hκC with h | ⟨h, -⟩
      · exact absurd h (Lt.asymmY hq hκF hqκ)
      · exact h
    · rcases inC_psi_iff.mp hκC with h | ⟨-, h, -, -⟩
      · exact absurd h (Lt.asymmY hq hκF hqκ)
      · exact h
  have := chain_coll hmF hmκ hcomp hc s a hpF
  exact Lt.asymmY hmF hpF this hpm

/-- `p` の分岐で、`γ - 1 < κ` は起きない（`γ - 1` は基本列の 0 番目の閉包に入り、0 番目は `p` 以下） -/
theorem pred_lt_tgt_false {A κ γ p : Tm} (hy : WNF (.Psi A κ γ)) (hpF : WNF p) (hyp : ¬ Lt p (.Psi A κ γ))
    (hγs : isSucc γ = true) (hpγ : Lt p γ) (hlt : leB κ (pred γ) = false) : False := by
  have hγF := hy.psi.aF
  have hκF := hy.psi.piF
  have hqF : WNF (pred γ) := wnf_pred hγF
  have hqκ : Lt (pred γ) κ := lt_of_gtY hκF hqF (by unfold leB at hlt; simpa using hlt)
  have hC : inC (pred γ) γ (.Psi A κ γ) = true := by
    unfold pred
    rw [inC_ofSummands]
    intro s hs
    exact inC_of_mem_summands hγF (inC_arg_psi hy) (List.dropLast_subset _ hs)
  have hqy : Lt (pred γ) (.Psi A κ γ) := coll_psiY hy _ hqF hC hqκ
  have hle : Le p (pred γ) := le_of_lt_succT hpF hqF (by rw [succT_pred hγF hγs]; exact hpγ)
  exact hyp (lt_of_le_of_ltY hpF hqF hy hle hqy)

/-- `p` の分岐で、`κ` の Mahlo 添字に `p` より大きい加数がないことは起きない（`p` が `κ` の部分項になる） -/
theorem mdl_none_false {κ s ρ a : Tm} (hκF : WNF κ) (ht : IsTgt κ) (hpF : WNF (.Psi s ρ a))
    (hc : Chain ρ κ) (hid : idxOK κ (.Psi s ρ a) = true)
    (hsn : splitGtD (.Psi s ρ a) (info κ).fam.mdl = none) : False := by
  unfold idxOK at hid
  rw [mOfT_tgt ht, Bool.and_eq_true] at hid
  have hpm : Lt (.Psi s ρ a) (mi κ) := ltB_iff.mp hid.1
  have hρp : ρ ∈ subs (.Psi s ρ a) := mem_subs_psi_iff.mpr (Or.inr (Or.inr (Or.inl (self_mem_subs ρ))))
  have hsz : κ.size < (Tm.Psi s ρ a).size := by
    have h1 := size_le_of_mem_subs hc.subs
    simp only [Tm.size] at h1 ⊢; omega
  have hpp : isPrincipal (Tm.Psi s ρ a) = true := rfl
  have key : ∀ T, WNF T → (info κ).fam.mdl = (info T).sums → mi κ = T → T ∈ subs κ → False := by
    intro T hTF hmd hmi hTκ
    rw [hmd] at hsn
    rw [hmi] at hpm
    have hall := split_none_le hTF hpF hsn
    by_cases hmem : Tm.Psi s ρ a ∈ summands T
    · have h1 := size_le_of_mem_subs (subs_trans hTκ (mem_subs_of_mem_summands hmem))
      omega
    · have hlt : Lt T (.Psi s ρ a) := lt_prin_of_summands hTF hpF hpp fun u hu => by
        rcases hall u hu with e | h
        · exact absurd (e ▸ hu) hmem
        · exact h
      exact Lt.asymmY hpF hTF hpm hlt
  rcases ht with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨t, k, b, rfl, -⟩
  · have := lt_oneY hpF hpm
    cases this
  · exact key q hκF.xi.2.1 rfl rfl (mem_subs_xi n q)
  · exact key t hκF.psi.xiF rfl rfl (mem_subs_psi_iff.mpr (Or.inr (Or.inl (self_mem_subs t))))

/-- 後者の `γ` への種 `p` の挿入（`γ` の分割あり）の行き先：一般形か、塞がった挿入から族の閉包に落ちる枝
（`κ` の添字の条件が偽か、`κ` の Mahlo 添字に `p` より大きい加数がない） -/
theorem ins_fam_cases {π X p κ γ σ : Tm} {t : List Tm × Tm × SeqD} (G : InsQ π X p κ γ)
    (hτs : κ.size < (Tm.Psi .zero π X).size)
    (he : (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)
    (hγs : isSucc γ = true) (hsp : splitGtD p (info γ).sums = some t) (hp0 : p ≠ .zero)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm2 π X (info (.Psi .zero π X)).seq ∨
      ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∧
        ((leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = false ∨
          splitGtD p (info κ).fam.mdl = none)) := by
  have hγF := G.hYF
  have hγ0 : γ ≠ .zero := fun e => by rw [e] at hγs; simp [isSucc, summands] at hγs
  have hdom : (lastS (info γ).sums).dom = .one := by
    rw [lastS_dom hγF hγ0]; exact (dom_eq_one_iff hγF).mpr hγs
  have hLm : lastT (info γ).sums ∈ summands γ := by rw [summands_pre_last hγ0]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hγF _ hLm
  have hlast : lastS (info γ).sums = (info (lastT (info γ).sums)).seq := lastS_coh (coh_sums γ)
  have hdL : dom (lastT (info γ).sums) = .one := by rw [hlast] at hdom; exact hdom
  have hL1 : lastT (info γ).sums = .one := by
    have := (dom_eq_one_iff hLF).mp hdL
    rw [isSucc_principal hLp] at this
    simpa using this
  have hp1 : ltB p .one = false := by
    cases h : ltB p .one with
    | false => rfl
    | true => exact absurd (lt_oneY G.hpF (ltB_iff.mp h)) hp0
  have hc0 : (!ltB p (lastT (info γ).sums) && idxOK κ p) = true := by
    rw [hL1, hp1, G.hidx]; rfl
  obtain ⟨pre, R, r⟩ := t
  have he1 : (info (.Psi .zero π X)).seq = deadSeqM κ (info κ).fam π p γ (info γ).sums := by
    rw [he]; unfold insertAtM; simp only [hsp]; rw [if_pos hc0]
  by_cases hc : (leB κ (mOfT κ) && leB κ (pred γ) && validR κ (pred γ)) = true
  · cases hsm : splitGtD p (info κ).fam.mdl with
    | none =>
      right
      refine ⟨?_, Or.inr rfl⟩
      rw [he1]; unfold deadSeqM; simp [G.hidx, hdom, hc, hsm]
    | some t' =>
      obtain ⟨pre', R', r'⟩ := t'
      left
      exact deadIdxQ_genform2 G hγs hτs hsm (by rw [he1]; unfold deadSeqM; simp [G.hidx, hdom, hc, hsm]) hd
  · right
    refine ⟨?_, Or.inl (by simpa using hc)⟩
    rw [he1]; unfold deadSeqM; simp [G.hidx, hdom, hc]

/-- 後者の引数の族の閉包（`π = Ψ^ζ_κ(γ)`、`X = γ + 1`、引数の下限が無効）は、定義域が `K_n` 型なら
一般形しかない（族の閉包は鎖の一般形か葉で、葉は起きない） -/
theorem psiSucc_fam_K_false {ζ κ γ X : Tm} {n : Nat} (hRF : WNF (.Psi .zero (.Psi ζ κ γ) X))
    (hs : isSucc X = true) (hv : validR (.Psi ζ κ γ) (pred X) = false)
    (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big (.K n))
    (hg : ¬ GenForm2 (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq)
    (h3 : X = succT γ → (info (.Psi .zero (.Psi ζ κ γ) X)).seq ≠
      .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) :
    False := by
  have hπF := hRF.psi.piF
  have hP := hπF.psi
  have hκF := hP.piF
  have hγF := hP.aF
  have hζF := hP.xiF
  have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
  rcases psi_false_cases4 hRF hs hv hd with g | pl | ⟨hζs, hζ0, p, hP', hall, hge, he⟩ | ⟨hζs, hf⟩
  · exact hg g.to2
  · exact h3 hXe pl
  · obtain ⟨hpF, -, -, A, -, hfF, hyp, -, s, ρ, a, rfl, hc⟩ := pcase_seed hRF hζ0 hζs hall hP' hge
    cases hsp : splitGtD (.Psi s ρ a) (info γ).sums with
    | none => exact psi_none_false hRF hζ0 hζs hP' hge hsp
    | some t =>
    have G := insQ_psi hRF hXe hζ0 hall
    have hτs : κ.size < (Tm.Psi .zero (.Psi ζ κ γ) X).size := by simp only [Tm.size]; omega
    rcases insMQ_cases3 G hτs (arg_tgt_lt hπF) he hd ⟨t, hsp⟩ with g | ⟨hγs, -⟩
    · exact hg g
    have hp0 : Tm.Psi s ρ a ≠ .zero := fun e => by cases e
    rcases ins_fam_cases G hτs he hγs hsp hp0 hd with g | ⟨hseq, hcond⟩
    · exact hg g
    obtain ⟨pre, R, r⟩ := t
    obtain ⟨-, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hγF ⟨[], by simp⟩ hsp
    have hRm : R ∈ summands γ := by rw [hsum]; simp
    have hRF' := (summands_WNF _ hγF _ hRm).1
    have hpγ : Lt (.Psi s ρ a) γ := lt_of_lt_of_leY hpF hRF' hγF hpR (summand_le hγF hRm)
    rcases hcond with hc0 | hsn
    · cases ha : leB κ (mOfT κ) with
      | false => exact mOfT_lt_tgt_false hκF hP.tgt hpF hc G.hidx ha
      | true =>
      cases hb : leB κ (pred γ) with
      | false => exact pred_lt_tgt_false hfF hpF hyp hγs hpγ hb
      | true =>
      have hvκ : validR κ (pred γ) = false := by rw [ha, hb] at hc0; simpa using hc0
      have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hpm : Tm.Psi s ρ a ∈ summands ζ := by rw [← hall _ hζL]; exact hζL
      have hpsz := size_le_of_mem_summands ζ _ hpm
      have hlevp : lev (Tm.Psi s ρ a) = lev κ := by simp only [lev]; exact hc.lev_eq
      have C : FamCtx (.Psi ζ κ γ) X s ρ a (.K n) :=
        { ht := hRF, hp := hpF, hlev := by simp only [lev]; exact hc.lev_eq,
          hκs := by simp only [Tm.size] at hpsz ⊢; omega,
          hcov := fun m f hm hLK hf => by
            have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h =>
              hLK (lt_transY hRF hπF (WNF.K' hm) (lt_psi_targetY hRF) h)
            have hκK : ¬ Lt κ (.K m) := fun h => hπK (lt_transY hπF hκF (WNF.K' hm) (lt_psi_targetY hπF) h)
            have hlevκ : m < lev κ := by
              apply Classical.byContradiction; intro hcn
              exact hκK ((lt_K_iffY hκF hm).mpr (by omega))
            have hκp : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) (.Psi s ρ a) := fun f h =>
              fr_chain (Chain.step hc) hpF hm (by rw [hlevp]; exact hlevκ) h
            rcases G.hcov m f hm hLK hf with h | h | h
            · exact hκp f (fr_pred_sub_tgt hπF hγs hvκ hκK f h)
            · exact h
            · exact hκp f h,
          hd := hd }
      rcases famChainL C _ κ (Nat.le_refl _) hc hseq with g | ⟨τ1, hcρ, hcκ, hl⟩
      · exact hg g.to2
      · have hτF := hcκ.wnf hκF
        exact famLeaf_Kdom_absurd hRF hpF hcρ
          (Or.inr (lt_of_lt_of_leY hπF hκF hτF (lt_psi_targetY hπF) (hcκ.le hκF))) hl hd
    · exact mdl_none_false hκF hP.tgt hpF hc G.hidx hsn
  · exact famL5' hRF hs hv hd hζs hf (fun g => hg g.to2)

/-- 後者の引数の族の閉包（`π = Ψ^ζ_κ(γ)`、`X = γ + 1`、引数の下限が無効）は、一般形でなければ鎖の末端の葉で、
`Ψ^0_π(X)` の前線は種の前線に入る -/
theorem psiSucc_fam_leaf {ζ κ γ X σ : Tm} (hRF : WNF (.Psi .zero (.Psi ζ κ γ) X))
    (hs : isSucc X = true) (hv : validR (.Psi ζ κ γ) (pred X) = false)
    (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ)
    (hg : ¬ GenForm2 (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq)
    (h3 : X = succT γ → (info (.Psi .zero (.Psi ζ κ γ) X)).seq ≠
      .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero) :
    ∃ s ρ a τ, Chain ρ τ ∧ Le (.Psi ζ κ γ) τ ∧ WNF (.Psi s ρ a) ∧
      (∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero (.Psi ζ κ γ) X) (.K m) → f ∈ fr (.K m) (.Psi .zero (.Psi ζ κ γ) X) →
        f ∈ fr (.K m) (.Psi s ρ a)) ∧
      FamLeafAt (.Psi ζ κ γ) (.Psi s ρ a) τ (info (.Psi .zero (.Psi ζ κ γ) X)).seq := by
  have hπF := hRF.psi.piF
  have hP := hπF.psi
  have hκF := hP.piF
  have hγF := hP.aF
  have hζF := hP.xiF
  have hpe : pred X = γ := pred_eq_arg hRF hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred hRF.psi.aF hs]
  rcases psi_false_cases4 hRF hs hv hd with g | pl | ⟨hζs, hζ0, p, hP', hall, hge, he⟩ | ⟨hζs, hf⟩
  · exact absurd g.to2 hg
  · exact absurd pl (h3 hXe)
  · obtain ⟨hpF, -, -, A, -, hfF, hyp, -, s, ρ, a, rfl, hc⟩ := pcase_seed hRF hζ0 hζs hall hP' hge
    cases hsp : splitGtD (.Psi s ρ a) (info γ).sums with
    | none => exact (psi_none_false hRF hζ0 hζs hP' hge hsp).elim
    | some t =>
    have G := insQ_psi hRF hXe hζ0 hall
    have hτs : κ.size < (Tm.Psi .zero (.Psi ζ κ γ) X).size := by simp only [Tm.size]; omega
    rcases insMQ_cases3 G hτs (arg_tgt_lt hπF) he hd ⟨t, hsp⟩ with g | ⟨hγs, -⟩
    · exact absurd g hg
    have hp0 : Tm.Psi s ρ a ≠ .zero := fun e => by cases e
    rcases ins_fam_cases G hτs he hγs hsp hp0 hd with g | ⟨hseq, hcond⟩
    · exact absurd g hg
    obtain ⟨pre, R, r⟩ := t
    obtain ⟨-, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hγF ⟨[], by simp⟩ hsp
    have hRm : R ∈ summands γ := by rw [hsum]; simp
    have hRF' := (summands_WNF _ hγF _ hRm).1
    have hpγ : Lt (.Psi s ρ a) γ := lt_of_lt_of_leY hpF hRF' hγF hpR (summand_le hγF hRm)
    rcases hcond with hc0 | hsn
    · cases ha : leB κ (mOfT κ) with
      | false => exact (mOfT_lt_tgt_false hκF hP.tgt hpF hc G.hidx ha).elim
      | true =>
      cases hb : leB κ (pred γ) with
      | false => exact (pred_lt_tgt_false hfF hpF hyp hγs hpγ hb).elim
      | true =>
      have hvκ : validR κ (pred γ) = false := by rw [ha, hb] at hc0; simpa using hc0
      have hζL : lastT (info ζ).sums ∈ summands ζ := by rw [summands_pre_last hζ0]; simp
      have hpm : Tm.Psi s ρ a ∈ summands ζ := by rw [← hall _ hζL]; exact hζL
      have hpsz := size_le_of_mem_summands ζ _ hpm
      have hlevp : lev (Tm.Psi s ρ a) = lev κ := by simp only [lev]; exact hc.lev_eq
      have C : FamCtx (.Psi ζ κ γ) X s ρ a σ :=
        { ht := hRF, hp := hpF, hlev := by simp only [lev]; exact hc.lev_eq,
          hκs := by simp only [Tm.size] at hpsz ⊢; omega,
          hcov := fun m f hm hLK hf => by
            have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h =>
              hLK (lt_transY hRF hπF (WNF.K' hm) (lt_psi_targetY hRF) h)
            have hκK : ¬ Lt κ (.K m) := fun h => hπK (lt_transY hπF hκF (WNF.K' hm) (lt_psi_targetY hπF) h)
            have hlevκ : m < lev κ := by
              apply Classical.byContradiction; intro hcn
              exact hκK ((lt_K_iffY hκF hm).mpr (by omega))
            have hκp : ∀ f, f ∈ fr (.K m) κ → f ∈ fr (.K m) (.Psi s ρ a) := fun f h =>
              fr_chain (Chain.step hc) hpF hm (by rw [hlevp]; exact hlevκ) h
            rcases G.hcov m f hm hLK hf with h | h | h
            · exact hκp f (fr_pred_sub_tgt hπF hγs hvκ hκK f h)
            · exact h
            · exact hκp f h,
          hd := hd }
      rcases famChainL C _ κ (Nat.le_refl _) hc hseq with g | ⟨τ1, hcρ, hcκ, hl⟩
      · exact absurd g.to2 hg
      · have hτF := hcκ.wnf hκF
        exact ⟨s, ρ, a, τ1, hcρ, Or.inr (lt_of_lt_of_leY hπF hκF hτF (lt_psi_targetY hπF) (hcκ.le hκF)),
          hpF, C.hcov, hl⟩
    · exact (mdl_none_false hκF hP.tgt hpF hc G.hidx hsn).elim
  · exact (famL5' hRF hs hv hd hζs hf (fun g => hg g.to2)).elim

/-- 葉：`BigKeepKRest24` で、後者の引数で引数の下限が無効な `Ψ^ζ_κ(γ)` の場合を除いたもの -/
def BigKeepKRest25 : Prop :=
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
    (¬ isSucc X = true → X = .zero) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    ¬ (∃ ζ κ γ, π = .Psi ζ κ γ ∧ isSucc X = true ∧ validR π (pred X) = false) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepKRest24_of_25 (h : BigKeepKRest25) : BigKeepKRest24 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hreg : ∃ ζ κ γ, π = .Psi ζ κ γ ∧ isSucc X = true ∧ validR π (pred X) = false
  · obtain ⟨ζ, κ, γ, rfl, hs, hv⟩ := hreg
    intro m n ξ hm hRF hd
    exact (psiSucc_fam_K_false hRF hs hv hd h7 (h3 ζ κ γ rfl)).elim
  · exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 hreg

/-- `LadderLB` への帰着（葉 225） -/
theorem ladderLB_of_leaves225 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest24)
    (hBK : BigKeepKRest25) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves224 hI hD hS hSA hSD hSI hFL hB (bigKeepKRest24_of_25 hBK) hFM


/-- `chain_coll` の、閉包の条件に鎖の情報を渡す版 -/
theorem chain_coll2 {τ y : Tm} (hyF : WNF y) (hyτ : Lt y τ)
    (hcomp : ∀ s' k b, Chain k τ → WNF (.Psi s' k b) → inC τ b (.Psi s' k b) = true →
      Lt (.Psi s' k b) τ → inC y b (.Psi s' k b) = true) :
    ∀ {k : Tm}, Chain k τ → ∀ s b, WNF (.Psi s k b) → Lt y (.Psi s k b) := by
  intro k hc
  induction hc with
  | refl =>
    intro s b hq
    exact coll_psiY hq y hyF (hcomp s _ b (Chain.refl _) hq (inC_tgt_psi hq) (lt_psi_targetY hq)) hyτ
  | @step ζ κ γ ρ hc' ih =>
    intro s b hq
    have hk := hq.psi.piF
    have hyk := ih hyτ (fun s' k b hck => hcomp s' k b hck) ζ γ hk
    obtain ⟨h1, h2⟩ := chain_inC_desc hq (Chain.step hc') hk (inC_tgt_psi hq) (lt_psi_targetY hq)
    exact coll_psiY hq y hyF (hcomp s _ b (Chain.step hc') hq h1 h2) hyk

/-- 大きな共終数の素の近似の分解：最後の加数 `R`（定義域 `σ < π`）と、最初の項の引数 `x = R[0]` -/
theorem plainApp_big {π Y c σ : Tm} {g : Gen} (hYF : WNF Y) {s : SeqD}
    (hs : s = .app π g (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero c)
    (hd : s.dom = .big σ) :
    Y ≠ .zero ∧ summands Y = preT (info Y).sums ++ [lastT (info Y).sums] ∧
      WNF (lastT (info Y).sums) ∧ isPrincipal (lastT (info Y).sums) = true ∧
      (info (lastT (info Y).sums)).seq.dom = .big σ ∧ ltB σ π = true ∧
      s.first = g.ap (combine g (preT (info Y).sums) c .zero
        (fund (lastT (info Y).sums) .zero)) := by
  have hr : lastS (info Y).sums = (info (lastT (info Y).sums)).seq := lastS_coh (coh_sums Y)
  have hrd2 : (info (lastT (info Y).sums)).seq.dom = .big σ ∧ ltB σ π = true := by
    rw [hs] at hd
    simp only [SeqD.dom] at hd
    rw [hr] at hd
    revert hd
    cases (info (lastT (info Y).sums)).seq.dom with
    | big σ' =>
      simp only
      split
      · intro h; cases h; exact ⟨rfl, by assumption⟩
      · intro h; cases h
    | _ => intro h; cases h
  have hrd := hrd2.1
  have hY0 : Y ≠ .zero := by
    intro e; subst e
    have : (info (lastT (info Tm.zero).sums)).seq.dom = .zero := rfl
    rw [this] at hrd; cases hrd
  have hsum := summands_pre_last hY0
  have hRm : lastT (info Y).sums ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF Y hYF _ hRm
  refine ⟨hY0, hsum, hRF, hRp, hrd, hrd2.2, ?_⟩
  have hfst : s.first = s.big .zero := by unfold SeqD.first; rw [hd]
  have hfund : fund (lastT (info Y).sums) .zero = (info (lastT (info Y).sums)).seq.big .zero := by
    unfold fund; simp only [hrd]; split <;> rfl
  rw [hfst, hs, hfund, ← hr]; rfl

/-- 鎖の末端の素の近似の葉は起きない（一般の大きな共終数） -/
theorem famLeaf_big_absurd {π X s ρ a τ σ : Tm} (hRF : WNF (.Psi .zero π X))
    (hpF : WNF (.Psi s ρ a)) (hc : Chain ρ τ) (hπτ : Le π τ)
    (hL : FamLeafAt π (.Psi s ρ a) τ (info (.Psi .zero π X)).seq)
    (hd : dom (.Psi .zero π X) = .big σ) : False := by
  have hπF := hRF.psi.piF
  have hτF : WNF τ := hc.wnf hpF.psi.piF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  have hfst : (info (.Psi .zero π X)).seq.first = fund (.Psi .zero π X) .zero := by
    unfold SeqD.first fund; simp only [hd']; split <;> rfl
  have hyF : WNF (info (.Psi .zero π X)).seq.first := by rw [hfst]; exact fund_wnf hRF WNF.zero
  have hyL : Lt (info (.Psi .zero π X)).seq.first (.Psi .zero π X) := by
    rw [hfst]; exact fund_zero_lt hRF (by intro e; cases e)
  have hyπ : Lt (info (.Psi .zero π X)).seq.first π := lt_transY hyF hRF hπF hyL (lt_psi_targetY hRF)
  have hyτ : Lt (info (.Psi .zero π X)).seq.first τ := lt_of_lt_of_leY hyF hπF hτF hyπ hπτ
  have hpy : Lt (.Psi s ρ a) (info (.Psi .zero π X)).seq.first := ltB_iff.mp hL.1
  have hσF : WNF σ := dom_big_wnf hRF hd
  suffices hcomp : ∀ s' k b, Chain k τ → WNF (.Psi s' k b) → inC τ b (.Psi s' k b) = true →
      Lt (.Psi s' k b) τ → inC (info (.Psi .zero π X)).seq.first b (.Psi s' k b) = true by
    have hyp := chain_coll2 hyF hyτ hcomp hc s a hpF
    exact Lt.asymmY hyF hpF hyp hpy
  intro s' k b hck hq hτC hqτ
  have hbF : WNF b := hq.psi.aF
  rcases hL.2 with ⟨ζ', κ', γ', rfl, hseq⟩ | ⟨j, q0, rfl, hseq⟩
  · have hP := hτF.psi
    obtain ⟨-, hsum, hRF', hRp, hrd, hσπ, hfirst⟩ := plainApp_big hP.xiF hseq hd'
    have hdR : dom (lastT (info ζ').sums) = .big σ := hrd
    have hστ : Lt σ (.Psi ζ' κ' γ') := lt_of_lt_of_leY hσF hπF hτF (ltB_iff.mp hσπ) hπτ
    have hσq : Lt σ (.Psi s' k b) := chain_coll hσF hστ (fun b' q' hb' hq' hτC' hqτ' => by
      rcases inC_psi_iff.mp hτC' with h | ⟨-, hζ'', -, -⟩
      · exact absurd h (Lt.asymmY hq' hτF hqτ')
      · exact (seqI_dom_big hRF' hdR).1.hσC b' q' hb' hq'
          (inC_of_mem_summands hP.xiF hζ'' (by rw [hsum]; simp))) hck s' b hq
    rcases inC_psi_iff.mp hτC with h | ⟨hκ', hζ', hγ', hγb⟩
    · exact absurd h (Lt.asymmY hq hτF hqτ)
    have hb0 : Lt .zero b := zero_lt (fun e => by subst e; exact not_lt_zero _ hγb)
    have hRC : inC (lastT (info ζ').sums) b (Tm.Psi s' k b) = true :=
      inC_of_mem_summands hP.xiF hζ' (by rw [hsum]; simp)
    have hxF := fund_wnf hRF' WNF.zero
    have hxC : inC (fund (lastT (info ζ').sums) .zero) b (Tm.Psi s' k b) = true :=
      inC_fund0 hRF' hbF hq hb0 (fun σ e => by
        rw [show dom (lastT (info ζ').sums) = (info (lastT (info ζ').sums)).seq.dom from rfl, hrd] at e
        cases e; exact Or.inl (Or.inr hσq)) hRC
    have hN := nfl_summands hP.xiF
    rw [hsum] at hN
    have hpreF : WNF (ofSummands (preT (info ζ').sums)) := wnf_ofSummands (nfl_append_left hN)
    have hpreC : inC (ofSummands (preT (info ζ').sums)) b (Tm.Psi s' k b) = true :=
      (inC_ofSummands _).mpr fun x hx => inC_of_mem_summands hP.xiF hζ' (by rw [hsum]; simp [hx])
    rw [hfirst]
    show inC (.Psi (oadd (ofSummands (preT (info ζ').sums)) (nsum .zero (nsum .zero
      (fund (lastT (info ζ').sums) .zero)))) κ' γ') b (Tm.Psi s' k b) = true
    rw [zero_nsum _ hxF, zero_nsum _ hxF]
    exact inC_psi_iff.mpr (Or.inr ⟨hκ', inC_oadd hpreF hxF hpreC hxC, hγ', hγb⟩)
  · have hX := hτF.xi
    obtain ⟨-, hsum, hRF', hRp, hrd, hσπ, hfirst⟩ := plainApp_big hX.2.1 hseq hd'
    have hdR : dom (lastT (info q0).sums) = .big σ := hrd
    have hστ : Lt σ (.Xi j q0) := lt_of_lt_of_leY hσF hπF hτF (ltB_iff.mp hσπ) hπτ
    have hσq : Lt σ (.Psi s' k b) := chain_coll hσF hστ (fun b' q' hb' hq' hτC' hqτ' => by
      rcases inC_xi_iff.mp hτC' with h | ⟨hq0', -⟩
      · exact absurd h (Lt.asymmY hq' hτF hqτ')
      · exact (seqI_dom_big hRF' hdR).1.hσC b' q' hb' hq'
          (inC_of_mem_summands hX.2.1 hq0' (by rw [hsum]; simp))) hck s' b hq
    rcases inC_xi_iff.mp hτC with h | ⟨hq0, hq0b⟩
    · exact absurd h (Lt.asymmY hq hτF hqτ)
    have hb0 : Lt .zero b := zero_lt (fun e => by subst e; exact not_lt_zero _ hq0b)
    have hRC : inC (lastT (info q0).sums) b (Tm.Psi s' k b) = true :=
      inC_of_mem_summands hX.2.1 hq0 (by rw [hsum]; simp)
    have hxF := fund_wnf hRF' WNF.zero
    have hxC : inC (fund (lastT (info q0).sums) .zero) b (Tm.Psi s' k b) = true :=
      inC_fund0 hRF' hbF hq hb0 (fun σ e => by
        rw [show dom (lastT (info q0).sums) = (info (lastT (info q0).sums)).seq.dom from rfl, hrd] at e
        cases e; exact Or.inl (Or.inr hσq)) hRC
    have hN := nfl_summands hX.2.1
    rw [hsum] at hN
    have hpreF : WNF (ofSummands (preT (info q0).sums)) := wnf_ofSummands (nfl_append_left hN)
    have hpreC : inC (ofSummands (preT (info q0).sums)) b (Tm.Psi s' k b) = true :=
      (inC_ofSummands _).mpr fun x hx => inC_of_mem_summands hX.2.1 hq0 (by rw [hsum]; simp [hx])
    have hR0 : lastT (info q0).sums ≠ .zero := fun e => by
      rw [e] at hrd; cases hrd
    have hxR : Lt (fund (lastT (info q0).sums) .zero) (lastT (info q0).sums) := fund_zero_lt hRF' hR0
    have h1R : Lt .one (lastT (info q0).sums) := one_lt_of_big hRF' hrd
    have hwF : WNF (nsum .one (nsum .zero (fund (lastT (info q0).sums) .zero))) := by
      rw [zero_nsum _ hxF]; exact wnf_nsum WNF.one hxF
    have hwR : Lt (nsum .one (nsum .zero (fund (lastT (info q0).sums) .zero))) (lastT (info q0).sums) := by
      rw [zero_nsum _ hxF]; exact nsum_lt_prin WNF.one hxF hRp h1R hxR
    have hq0e : oadd (ofSummands (preT (info q0).sums)) (lastT (info q0).sums) = q0 := by
      calc oadd (ofSummands (preT (info q0).sums)) (lastT (info q0).sums)
          = ofSummands (preT (info q0).sums ++ [lastT (info q0).sums]) := (ofSummands_append_eq hN).symm
        _ = ofSummands (summands q0) := by rw [hsum]
        _ = q0 := ofSummands_summands q0 hX.2.1
    have hZq : Lt (oadd (ofSummands (preT (info q0).sums)) (nsum .one (nsum .zero (fund (lastT (info q0).sums) .zero)))) q0 := by
      have h := oadd_lt_oadd hpreF hwF hRF' hwR
      rwa [hq0e] at h
    have hZF := wnf_oadd hpreF hwF
    rw [hfirst]
    show inC (.Xi j (oadd (ofSummands (preT (info q0).sums)) (nsum .one (nsum .zero
      (fund (lastT (info q0).sums) .zero))))) b (Tm.Psi s' k b) = true
    refine inC_xi_iff.mpr (Or.inr ⟨?_, lt_transY hZF hX.2.1 hbF hZq hq0b⟩)
    refine inC_oadd hpreF hwF hpreC ?_
    rw [zero_nsum _ hxF]
    exact inC_nsum WNF.one hxF (inC_one _ _) hxC

/-- 葉：`BigKeepRest24` の後者の引数の族の閉包を、鎖の末端の葉に絞ったもの -/
def BigKeepRest25 : Prop :=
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
    (¬ isSucc X = true → X = .zero) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ∃ s ρ a τ, Chain ρ τ ∧ Le π τ ∧ WNF (.Psi s ρ a) ∧
          (∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) →
            f ∈ fr (.K m) (.Psi s ρ a)) ∧
          FamLeafAt π (.Psi s ρ a) τ (info (.Psi .zero π X)).seq) →
    BigKeepAt (.Psi .zero π X)

theorem bigKeepRest24_of_25 (h : BigKeepRest25) : BigKeepRest24 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 ?_
  intro ζ κ γ e hs hv hRF ⟨σ, hd⟩
  subst e
  exact psiSucc_fam_leaf hRF hs hv hd h7 (h3 ζ κ γ rfl)

/-- `LadderLB` への帰着（葉 226） -/
theorem ladderLB_of_leaves226 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest25)
    (hBK : BigKeepKRest25) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves225 hI hD hS hSA hSD hSI hFL (bigKeepRest24_of_25 hB) hBK hFM

/-- 葉：`BigKeepRest25` で、後者の引数で引数の下限が無効な `Ψ^ζ_κ(γ)` の場合を除いたもの -/
def BigKeepRest26 : Prop :=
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
    (¬ isSucc X = true → X = .zero) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    ¬ (∃ ζ κ γ, π = .Psi ζ κ γ ∧ isSucc X = true ∧ validR π (pred X) = false) →
    BigKeepAt (.Psi .zero π X)

theorem bigKeepRest25_of_26 (h : BigKeepRest26) : BigKeepRest25 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hreg : ∃ ζ κ γ, π = .Psi ζ κ γ ∧ isSucc X = true ∧ validR π (pred X) = false
  · obtain ⟨ζ, κ, γ, rfl, hs, hv⟩ := hreg
    intro m σ hm hRF hd
    obtain ⟨s, ρ, a, τ, hc, hπτ, hpF, -, hl⟩ := h10 ζ κ γ rfl hs hv hRF ⟨σ, hd⟩
    exact (famLeaf_big_absurd hRF hpF hc hπτ hl hd).elim
  · exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 hreg

/-- `LadderLB` への帰着（葉 227） -/
theorem ladderLB_of_leaves227 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest26)
    (hBK : BigKeepKRest25) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves226 hI hD hS hSA hSD hSI hFL (bigKeepRest25_of_26 hB) hBK hFM

/-- 引数 `0` の崩壊の共終数は大きな共終数でない -/
theorem dom_psi0_zero_ne_big {π σ : Tm} (ht : WNF (.Psi .zero π .zero)) :
    dom (.Psi .zero π .zero) ≠ .big σ := by
  intro hd
  have hd' : (info (.Psi .zero π .zero)).seq.dom = .big σ := hd
  rw [info_seq_psi0] at hd'
  cases π with
  | Om c => rw [cs_om_zero] at hd'; simp [SeqD.dom] at hd'
  | _ => unfold cs cseq at hd'; simp [SeqD.dom] at hd'

/-- `BigKeepRest26` は成り立つ -/
theorem bigKeepRest26_holds : BigKeepRest26 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
  intro m σ hm hRF hd
  exfalso
  by_cases hs : isSucc X = true
  · by_cases hv : validR π (pred X) = true
    · exact h9 hs hv hRF ⟨σ, hd⟩
    have hv' : validR π (pred X) = false := by simpa using hv
    rcases hRF.psi.tgt with ⟨c, rfl, -⟩ | ⟨j, q, rfl⟩ | ⟨ζ, κ, γ, rfl, -⟩
    · exact hv (by simp [validR, argR?])
    · have hpe : pred X = q := pred_eq_arg hRF hs hv' rfl
      have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
      rcases xi_false_cases2 hRF hs hv' hd with g | pl
      · exact h7 g.to2
      · exact h2 j q rfl hXe pl
    · exact h11 ⟨ζ, κ, γ, rfl, hs, hv'⟩
  · have hX0 := h8 hs
    subst hX0
    exact dom_psi0_zero_ne_big hRF hd

/-- `LadderLB` への帰着（葉 228：`BigKeepRest` は解決） -/
theorem ladderLB_of_leaves228 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hBK : BigKeepKRest25) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves227 hI hD hS hSA hSD hSI hFL bigKeepRest26_holds hBK hFM

theorem succ_true_cases3 {π X σ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hv : validR π (pred X) = true) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (∃ ceil pre R P c, WNF R ∧ R.size < (Tm.Psi .zero π X).size ∧ (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R (info R).seq P c) ∨
      ∃ z, WNF (.Psi z π (pred X)) ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))) := by
  have he0 : (info (.Psi .zero π X)).seq = mahloSeq π (info π).fam π (pred X) (info (pred X)).sums (mi π)
      (info (mi π)).sums none := by rw [info_seq_psi0, cs_succ ht hs hv]
  have C := mctx_succ ht hs hv
  have hins : ∀ z, WNF (.Psi z π (pred X)) → (info (.Psi .zero π X)).seq =
      insertAtM π (info π).fam π (.Psi z π (pred X)) (pred X) (info (pred X)).sums →
      GenForm π X (info (.Psi .zero π X)).seq ∨
      (∃ ceil pre R P c, WNF R ∧ R.size < (Tm.Psi .zero π X).size ∧ (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R (info R).seq P c) ∨
      ∃ z, WNF (.Psi z π (pred X)) ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))) := by
    intro z hzF hI
    rcases insM_cases ht hs hzF hI hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨z, hzF, h⟩)
  have hidx : ∀ pre R r P c s, r = (info R).seq → WNF R → R.size < (Tm.Psi .zero π X).size →
      mkApp π (.idx π (pred X)) pre R r P c = some s →
      (info (.Psi .zero π X)).seq = s →
      ∃ ceil pre R P c, WNF R ∧ R.size < (Tm.Psi .zero π X).size ∧
        (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R (info R).seq P c := by
    intro pre R r P c s hr hRF hRs hm he
    subst hr
    obtain ⟨c', e | ⟨e, n, -, hcK⟩⟩ := mkApp_form2 hm
    · exact ⟨_, _, _, _, _, hRF, hRs, he.trans e⟩
    · obtain ⟨τ, hτ⟩ := tgt_of_canonK hcK
      simp [Gen.tgt?] at hτ
  have hμsz : ∀ R, R ∈ summands (mi π) → R.size < (Tm.Psi .zero π X).size := by
    intro R hR
    have h1 := size_le_of_mem_summands _ _ hR
    rcases ht.psi.tgt with ⟨c, rfl, -⟩ | ⟨n, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩
    · have : mi (Tm.Om c) = .one := rfl
      rw [this] at h1; simp only [Tm.size] at h1 ⊢; omega
    · have : mi (Tm.Xi n q) = q := rfl
      rw [this] at h1; simp only [Tm.size] at h1 ⊢; omega
    · have : mi (Tm.Psi ζ κ b) = ζ := rfl
      rw [this] at h1; simp only [Tm.size] at h1 ⊢; omega
  by_cases hμ1 : mi π = .one
  · have he : (info (.Psi .zero π X)).seq =
        insertAtM π (info π).fam π (.Psi .zero π (pred X)) (pred X) (info (pred X)).sums := by
      rw [he0]; unfold mahloSeq; simp [hμ1, maxO]
    exact hins _ (zside_succ_gen ht hs hv).1 he
  by_cases hμs : isSucc (mi π) = true
  · have hzF : WNF (.Psi (pred (mi π)) π (pred X)) :=
      C.nfI (wnf_pred C.hμF) (pred_lt C.hμF hμs) hμ1 (inC_pred_of C.hμF C.hμ1) (inC_pred_of C.hμF C.hμ2)
    cases hsp : splitPosD π (info (mi π)).sums.dropLast with
    | none =>
      exact hins _ hzF (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hsp, maxO])
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      cases hm : mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero with
      | none => exact hins _ hzF (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hsp, hm, maxO])
      | some s =>
        obtain ⟨hr, hRF⟩ := dlok_splitPosD (dlok_dropLast (dlok_info _ C.hμF)) hsp
        obtain ⟨L, rest, hys, -, -⟩ := splitPosD_spec hsp
        have hRm : R ∈ summands (mi π) := by
          rw [← info_sums_fst]
          have : (R, r) ∈ (info (mi π)).sums := List.dropLast_subset _ (by rw [hys]; simp)
          exact List.mem_map.mpr ⟨_, this, rfl⟩
        exact Or.inr (Or.inl (hidx _ _ _ _ _ _ hr hRF (hμsz R hRm) hm
          (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hsp, hm, maxO])))
  · cases hm : mkApp π (.idx π (pred X)) (preT (info (mi π)).sums) (lastT (info (mi π)).sums)
        (lastS (info (mi π)).sums) .zero .zero with
    | none =>
      exfalso
      have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
      rw [he0] at hd'; unfold mahloSeq at hd'; simp [hμ1, hμs, hm, SeqD.dom] at hd'
    | some s =>
      have hμ0 : mi π ≠ .zero := fun e => by have h := ht.psi.mlt; rw [e] at h; exact not_lt_zero _ h
      have hLm : lastT (info (mi π)).sums ∈ summands (mi π) := by rw [summands_pre_last hμ0]; simp
      have hLF := (summands_WNF _ C.hμF _ hLm).1
      exact Or.inr (Or.inl (hidx _ _ _ _ _ _ (lastS_coh (coh_sums _)) hLF (hμsz _ hLm) hm
        (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hm])))

/-- `BigKeepKRest25` は成り立つ -/
theorem bigKeepKRest25_holds : BigKeepKRest25 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
  intro m n ξ hm hRF hd
  exfalso
  by_cases hs : isSucc X = true
  · by_cases hv : validR π (pred X) = true
    · rcases succ_true_cases3 hRF hs hv hd with g | ⟨ceil, pre, R, P, c, hRF', hRs, he⟩ | ⟨z, hzF, hf⟩
      · exact h7 g.to2
      · exact h6 hs ceil pre R P c hRF' hRs he
      · exact famL2' hRF hs hd hzF hf (fun g => h7 g.to2)
    have hv' : validR π (pred X) = false := by simpa using hv
    rcases hRF.psi.tgt with ⟨c, rfl, -⟩ | ⟨j, q, rfl⟩ | ⟨ζ, κ, γ, rfl, -⟩
    · exact hv (by simp [validR, argR?])
    · have hpe : pred X = q := pred_eq_arg hRF hs hv' rfl
      have hXe : X = succT q := by rw [← hpe, succT_pred hRF.psi.aF hs]
      rcases xi_false_cases2 hRF hs hv' hd with g | pl
      · exact h7 g.to2
      · exact h2 j q rfl hXe pl
    · exact h11 ⟨ζ, κ, γ, rfl, hs, hv'⟩
  · have hX0 := h8 hs
    subst hX0
    exact dom_psi0_zero_ne_big hRF hd

/-- `LadderLB` への帰着（葉 229：`BigKeepKRest` も解決、残り 8 葉） -/
theorem ladderLB_of_leaves229 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves228 hI hD hS hSA hSD hSI hFL bigKeepKRest25_holds hFM

end RTKA.Fund
