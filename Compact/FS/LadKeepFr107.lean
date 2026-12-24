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

end RTKA.Fund
