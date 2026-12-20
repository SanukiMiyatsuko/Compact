import Compact.FS.LadKeepFr36

/-! 一般の種 `p` の挿入（後者、目標 `τ`、値の上限 `π`）：`Ψ^0_π(X)` の前線が `Y'`・`p`・`τ` に入り、
`Y'`・`τ` の前線が `p` に入るなら、分割の種つきの近似・塞がりの Mahlo 型・Mahlo 添字の閉包は一般形。
また鎖の上の後者の添字の上限は種 `Ψ^z_κ(γ)` 未満（`C` の閉包）。 -/

namespace RTKA.Fund

open Tm W

/-- 一般の種の挿入の前提 -/
structure InsP (π X p τ Y : Tm) : Prop where
  ht : WNF (.Psi .zero π X)
  hpF : WNF p
  hτF : WNF τ
  hYF : WNF Y
  hlevτ : lev τ = lev π
  hYs : Y.size < (Tm.Psi .zero π X).size
  hτs : τ.size < (Tm.Psi .zero π X).size
  hcov : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) →
    f ∈ fr (.K m) Y ∨ f ∈ fr (.K m) p ∨ f ∈ fr (.K m) τ
  hYp : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) Y → f ∈ fr (.K m) p
  hτp : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) τ → f ∈ fr (.K m) p

theorem seededP_genform {π X p τ Y σ R : Tm} {pre : List Tm} {r s : SeqD} (G : InsP π X p τ Y)
    (hsp : splitGtD p (info Y).sums = some (pre, R, r))
    (hm : mkApp π (.psi0 τ) pre R r p .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hτF := G.hτF
  have hYF := G.hYF
  obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hYF ⟨[], by simp⟩ hsp
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hRm : R ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hYF _ hRm
  subst hr
  have hR1 : R ≠ .one := fun e => by
    have := one_lt_of_big hRF hrd; rw [e] at this; exact Lt.irrefl _ this
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hτF hRF hRp hR1 hrd hl hm
  refine ⟨Y, pre, R, (info R).seq, rest, _, c, π, .psi0 τ, ⟨rfl, fun _ => rfl⟩, hYF, ?_, hsum,
    ?_, hcF, hcL, G.hpF, hpR, fun _ => G.hlevτ, ?_, rfl⟩
  · have := size_le_of_mem_summands Y R hRm; have := G.hYs; omega
  · intro m hm1 hLK s hs' f hf
    exact G.hYp m f hm1 hLK (fr_of_summand hYF (by rw [hsum]; simp [hs']) hf)
  · intro m f hm1 hLK hf
    rcases G.hcov m f hm1 hLK hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi0_K hZ).mpr (Or.inl h))

theorem deadIdxP_genform {π X p τ Y σ R : Tm} {pre : List Tm} {r : SeqD} (G : InsP π X p τ Y)
    (hs2 : isSucc Y = true)
    (hsp : splitGtD p (info τ).fam.mdl = some (pre, R, r))
    (he : (info (.Psi .zero π X)).seq = .app π (.idx τ (pred Y)) pre R r p .zero)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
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
    · have := size_le_of_mem_summands T R hRm; have := G.hτs; omega
    · intro m hm1 hLK s hs' f hf
      have hlR : m < lev (.Psi .zero π X) := by
        apply Classical.byContradiction; intro hc
        exact hLK ((lt_K_iffY G.ht hm1).mpr (by omega))
      have hτK : ¬ Lt τ (.K m) := not_lt_K_of_lev hm1 hτF (by have := G.hlevτ; simp only [lev] at hlR; omega)
      exact G.hτp m f hm1 hLK (hTτ m f hτK (fr_of_summand hTF (by rw [hsum]; simp [hs']) hf))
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

theorem deadMahloP_genform {π X p τ Y σ : Tm} {s : SeqD} (G : InsP π X p τ Y) (hY0 : Y ≠ .zero)
    (hm : mkApp π (.mahlo p τ) (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums)
      .zero .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hτF := G.hτF
  have hYF := G.hYF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hsum := summands_pre_last hY0
  have hLm : lastT (info Y).sums ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hYF _ hLm
  have hrs : lastS (info Y).sums = (info (lastT (info Y).sums)).seq := lastS_coh (coh_sums Y)
  have hdL : dom (lastT (info Y).sums) = .big σ := by
    show (info (lastT (info Y).sums)).seq.dom = _; rw [← hrs]; exact hrd
  have hL1 : lastT (info Y).sums ≠ .one := fun e => by
    have := one_lt_of_big hLF hdL; rw [e] at this; exact Lt.irrefl _ this
  have hL0 : lastT (info Y).sums ≠ .zero := fun e => by rw [e] at hLp; cases hLp
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hτF hLF hLp hL1 hrd hl hm
  refine ⟨Y, preT (info Y).sums, lastT (info Y).sums, lastS (info Y).sums, [], .zero, c, π,
    .mahlo p τ, ⟨by rw [hrs]; rfl, fun ξ => by rw [hrs]⟩, hYF, ?_, hsum, ?_, hcF, hcL,
    WNF.zero, zero_lt hL0, fun _ => G.hlevτ, ?_, rfl⟩
  · have := lastT_size Y; have := G.hYs; omega
  · intro _ _ _ _ h; cases h
  · intro m f hm1 hLK hf
    rcases G.hcov m f hm1 hLK hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inl h))
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))


theorem deadMP_cases {π X p τ Y σ : Tm} (G : InsP π X p τ Y)
    (he : (info (.Psi .zero π X)).seq = deadSeqM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p) := by
  have hYF := G.hYF
  by_cases hi : idxOK τ p = true
  · cases hdom : (lastS (info Y).sums).dom with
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
          exact deadIdxP_genform G hs2 hsp (by rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]) hd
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
        exact deadMahloP_genform G hY0 hm he' hd
  · right; rw [he]; unfold deadSeqM; simp [hi]

theorem insMP_cases {π X p τ Y σ : Tm} (G : InsP π X p τ Y)
    (he : (info (.Psi .zero π X)).seq = insertAtM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p) := by
  cases hsp : splitGtD p (info Y).sums with
  | none => right; rw [he]; unfold insertAtM; simp [hsp]
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    by_cases hc : (!ltB p (lastT (info Y).sums) && idxOK τ p) = true
    · exact deadMP_cases G (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_pos hc]) hd
    cases hm : mkApp π (.psi0 τ) pre R r p .zero with
    | none => exact deadMP_cases G (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd
    | some s =>
      left
      exact seededP_genform G hsp hm (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd



/-- 添字だけ一つ小さい崩壊は小さい -/
theorem psi_lt_psi_pred_idx {ζ κ γ : Tm} (hb : WNF (.Psi ζ κ γ)) (hs : isSucc ζ = true) :
    Lt (.Psi (pred ζ) κ γ) (.Psi ζ κ γ) := by
  have hPb := hb.psi
  have ha : WNF (.Psi (pred ζ) κ γ) := wnf_psi_pred_of hb hs
  have hlt : Lt (pred ζ) ζ := pred_lt hPb.xiF hs
  have hne : Tm.Psi (pred ζ) κ γ ≠ .Psi ζ κ γ := fun e => by
    injection e with e1; rw [e1] at hlt; exact Lt.irrefl _ hlt
  have hbτ : Lt (.Psi ζ κ γ) κ := lt_psi_targetY hb
  rw [lt_psi_psiY rfl hne]
  refine Or.inr ⟨hbτ, lt_psi_targetY ha, Or.inr (Or.inr (Or.inl ⟨cmp_self γ, rfl, hlt, ?_⟩))⟩
  exact inC_pred_of hPb.xiF (inC_of_fr_lt hPb.xiF hPb.piF hb hPb.aF hPb.aF hPb.Cxi (Or.inr hbτ) (Or.inl rfl)
    (fun w hw => FWOrder.k2s hb w hw))

theorem xi_lt_xi_pred {j : Nat} {q : Tm} (hb : WNF (.Xi j q)) (hs : isSucc q = true) :
    Lt (.Xi j (pred q)) (.Xi j q) := by
  have hqF : WNF q := hb.xi.2.1
  have hlt : Lt (pred q) q := pred_lt hqF hs
  have hne : pred q ≠ q := fun e => by rw [e] at hlt; exact Lt.irrefl _ hlt
  rw [lt_xi_xi0 hne]
  exact Or.inl ⟨hlt, inC_pred_of hqF (inC_arg_xi hb)⟩

/-- 鎖の上の後者の添字の上限は種 `Ψ^z_κ(γ)` 未満（Ψ） -/
theorem chain_cand_lt_psi {z κ γ ζ' κ' γ' : Tm} (hp : WNF (.Psi z κ γ)) (hc : Chain κ (.Psi ζ' κ' γ'))
    (hs : isSucc ζ' = true) : Lt (.Psi (pred ζ') κ' γ') (.Psi z κ γ) := by
  have hκF := hp.psi.piF
  have hρ : WNF (.Psi ζ' κ' γ') := hc.wnf hκF
  have hcF : WNF (.Psi (pred ζ') κ' γ') := wnf_psi_pred_of hρ hs
  have hcρ := psi_lt_psi_pred_idx hρ hs
  have hcκ : Lt (.Psi (pred ζ') κ' γ') κ := hc.lt_base hκF hcF hcρ (fun g d _ _ _ hn hC => by
    rcases inC_psi_iff.mp hC with h | ⟨hk, hz, ha, hlt⟩
    · exact absurd h hn
    · exact inC_psi_iff.mpr (Or.inr ⟨hk, inC_pred_of hρ.psi.xiF hz, ha, hlt⟩))
  have hu := hc.up hκF hp (Lt.asymmY hp hκF (lt_psi_targetY hp))
    (inC_tgt_of_k2t hp fun w hw => FWOrder.k2t hp w hw)
  refine coll_psiY hp _ hcF ?_ hcκ
  rcases inC_psi_iff.mp hu.1 with h | ⟨hk, hz, ha, hlt⟩
  · exact absurd h hu.2
  · exact inC_psi_iff.mpr (Or.inr ⟨hk, inC_pred_of hρ.psi.xiF hz, ha, hlt⟩)

/-- 鎖の上の後者の添字の上限は種 `Ψ^z_κ(γ)` 未満（Ξ） -/
theorem chain_cand_lt_xi {z κ γ q : Tm} {j : Nat} (hp : WNF (.Psi z κ γ)) (hc : Chain κ (.Xi j q))
    (hs : isSucc q = true) (h1 : q ≠ .one) : Lt (.Xi j (pred q)) (.Psi z κ γ) := by
  have hκF := hp.psi.piF
  have hρ : WNF (.Xi j q) := hc.wnf hκF
  have hqF : WNF q := hρ.xi.2.1
  have hcF : WNF (.Xi j (pred q)) := wnf_xi_pred_of hρ hs h1
  have hcρ := xi_lt_xi_pred hρ hs
  have hpq : Lt (pred q) q := pred_lt hqF hs
  have hcC : ∀ g d, WNF g → ¬ Lt (.Xi j q) d → inC (.Xi j q) g d = true → inC (.Xi j (pred q)) g d = true := by
    intro g d hg hn hC
    rcases inC_xi_iff.mp hC with h | ⟨ha, hlt⟩
    · exact absurd h hn
    · exact inC_xi_iff.mpr (Or.inr ⟨inC_pred_of hqF ha, lt_transY (wnf_pred hqF) hqF hg hpq hlt⟩)
  have hcκ : Lt (.Xi j (pred q)) κ := hc.lt_base hκF hcF hcρ (fun g d hg _ _ hn hC => hcC g d hg hn hC)
  have hu := hc.up hκF hp (Lt.asymmY hp hκF (lt_psi_targetY hp))
    (inC_tgt_of_k2t hp fun w hw => FWOrder.k2t hp w hw)
  exact coll_psiY hp _ hcF (hcC γ _ hp.psi.aF hu.2 hu.1) hcκ


/-- 鎖の上の目標の前線は根の前線に入る（段が `m` より上） -/
theorem fr_chain {κ τ : Tm} (hc : Chain κ τ) : WNF κ → ∀ {m : Nat} {f : Tm}, 1 ≤ m → m < lev κ →
    f ∈ fr (.K m) τ → f ∈ fr (.K m) κ := by
  induction hc with
  | refl _ => exact fun _ _ _ _ _ h => h
  | @step ζ κ1 γ ρ _ ih =>
    intro hF m f hm hl h
    have hP := hF.psi
    have hK : ¬ Lt (.Psi ζ κ1 γ) (.K m) := not_lt_K_of_lev hm hF hl
    exact (mem_fr_psi_K hK).mpr (Or.inr (Or.inl (ih hP.piF hm (by simpa [lev] using hl) h)))

/-- 鎖をたどる族の閉包の文脈：種 `p = Ψ^z_κ(γ)`、`Ψ^0_π(X)` の前線は `p` に入る -/
structure FamCtx (π X z κ γ σ : Tm) : Prop where
  ht : WNF (.Psi .zero π X)
  hp : WNF (.Psi z κ γ)
  hlev : lev κ = lev π
  hκs : κ.size < (Tm.Psi .zero π X).size
  hcov : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) (.Psi z κ γ)
  hd : dom (.Psi .zero π X) = .big σ

theorem FamCtx.mlt {π X z κ γ σ : Tm} (C : FamCtx π X z κ γ σ) {m : Nat} (hm : 1 ≤ m)
    (hLK : ¬ Lt (.Psi .zero π X) (.K m)) : m < lev κ := by
  have : m < lev (.Psi .zero π X) := by
    apply Classical.byContradiction; intro hc
    exact hLK ((lt_K_iffY C.ht hm).mpr (by omega))
  rw [C.hlev]; simpa [lev] using this

/-- 鎖の上の目標の前線は種に入る -/
theorem FamCtx.frp {π X z κ γ σ τ : Tm} (C : FamCtx π X z κ γ σ) (hc : Chain κ τ) {m : Nat} {f : Tm}
    (hm : 1 ≤ m) (hLK : ¬ Lt (.Psi .zero π X) (.K m)) (h : f ∈ fr (.K m) τ) : f ∈ fr (.K m) (.Psi z κ γ) := by
  have hl := C.mlt hm hLK
  have hpK : ¬ Lt (.Psi z κ γ) (.K m) := not_lt_K_of_lev hm C.hp (by simpa [lev] using hl)
  exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inl (fr_chain hc C.hp.psi.piF hm hl h)))

/-- 分割の近似（値の上限 `π`、種 `p`）は一般形 -/
theorem genform_split {π X Y R p c : Tm} {pre rest : List Tm} {g : Gen} {s : SeqD} (hYF : WNF Y)
    (hRs : R.size < (Tm.Psi .zero π X).size) (hsum : summands Y = pre ++ R :: rest)
    (hrest : ∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ∀ s, s ∈ rest → ∀ f, f ∈ fr (.K m) s → f ∈ fr (.K m) p)
    (hcF : WNF c) (hcR : Lt c R) (hpF : WNF p) (hpR : Lt p R) (hlev : ∀ Z, lev (Gen.ap g Z) = lev π)
    (hcov : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) → f ∈ fr (.K m) p)
    (he : s = .app π g pre R (info R).seq p c) : GenForm π X s :=
  ⟨Y, pre, R, (info R).seq, rest, p, c, π, g, ⟨rfl, fun _ => rfl⟩, hYF, hRs, hsum, hrest, hcF, hcR, hpF, hpR,
    hlev, fun m f hm hLK hf => Or.inr (Or.inl (hcov m f hm hLK hf)), he⟩

/-- 鎖の末端の族の素の近似で、種が最初の項より小さいもの（残りの葉） -/
def FamLimLeaf (π p : Tm) (s : SeqD) : Prop :=
  ltB p s.first = true ∧ ∃ g Y c, s = .app π g (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero c

theorem not_ltB_of_lt {a b : Tm} (ha : WNF a) (hb : WNF b) (h : Lt a b) : ¬ ltB b a = true :=
  fun h' => Lt.asymmY ha hb h (ltB_iff.mp h')


set_option maxHeartbeats 1000000 in
/-- 鎖をたどる族の閉包（種 `p = Ψ^z_κ(γ)`）は、一般形か、鎖の末端の素の近似で種が最初の項より小さいものだけ -/
theorem famChain {π X z κ γ σ : Tm} (C : FamCtx π X z κ γ σ) :
    ∀ n τ, τ.size ≤ n → Chain κ τ →
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some (.Psi z κ γ)) →
      GenForm π X (info (.Psi .zero π X)).seq ∨ FamLimLeaf π (.Psi z κ γ) (info (.Psi .zero π X)).seq := by
  have hpF := C.hp
  have hd0 : (info (.Psi .zero π X)).seq.dom = .big σ := C.hd
  have htow : ∀ t, (info (.Psi .zero π X)).seq ≠ .tower t := fun t e => by rw [e] at hd0; cases hd0
  intro n
  induction n with
  | zero => intro τ hs; cases τ <;> simp [Tm.size] at hs
  | succ n ih =>
  intro τ hsz hc he
  have hτs : τ.size < (Tm.Psi .zero π X).size := Nat.lt_of_le_of_lt (size_le_of_mem_subs hc.subs) C.hκs
  have hτlev : lev τ = lev π := by rw [← C.hlev, hc.lev_eq]
  cases τ with
  | zero | one | K _ | plus _ _ => rw [he] at hd0; simp [info, famSeq, SeqD.dom] at hd0
  | Om c => rw [he] at hd0; simp [info, famSeq, SeqD.dom] at hd0
  | Xi j q =>
    have hτF : WNF (.Xi j q) := hc.wnf hpF.psi.piF
    have hqF : WNF q := hτF.xi.2.1
    have hfrq : ∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ∀ f, f ∈ fr (.K m) q → f ∈ fr (.K m) (.Psi z κ γ) :=
      fun m hm hLK f h => by
        have hl := C.mlt hm hLK
        rw [hc.lev_eq] at hl
        exact C.frp hc hm hLK ((mem_fr_xi_K (not_lt_K_of_lev hm hτF hl)).mpr h)
    have he1 : (info (.Psi .zero π X)).seq = mahloVK j q (info q).sums π (some (.Psi z κ γ)) := by
      rw [he, info_fam_xi]; unfold famSeq; rfl
    have hqs' : q.size < (Tm.Psi .zero π X).size := by simp only [Tm.size] at hτs ⊢; omega
    by_cases hq1 : q = .one
    · exfalso; apply htow (maxO (some (.Psi z κ γ)) (floorLev j)); rw [he1]; unfold mahloVK; simp [hq1]
    by_cases hqs : isSucc q = true
    · have hcp := chain_cand_lt_xi hpF hc hqs hq1
      have hmx : maxO (some (.Psi z κ γ)) (.Xi j (pred q)) = .Psi z κ γ :=
        maxO_some_of_not (not_ltB_of_lt (wnf_xi_pred_of hτF hqs hq1) hpF hcp)
      cases hsp : splitPosD π (info q).sums.dropLast with
      | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hsp, hmx]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.xi j) pre R r (.Psi z κ γ) .zero with
        | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hsp, hmx, hm]
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by rw [he1]; unfold mahloVK; simp [hq1, hqs, hsp, hmx, hm]
          obtain ⟨rfl, hPR⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, -⟩ := dlok_splitPosD (dlok_dropLast (dlok_info q hqF)) hsp
          subst hr
          obtain ⟨L, rest, hys, hpre, -⟩ := splitPosD_spec hsp
          have hpq : summands (pred q) = pre ++ R :: rest.map Prod.fst := by
            rw [summands_pred_sums hqF, hys]; simp [hpre]
          have hsq : summands q = pre ++ R :: (rest.map Prod.fst ++ [.one]) := by
            rw [summands_eq_dropLast_one hqs]
            have : (summands q).dropLast = summands (pred q) := by
              rw [summands_pred_sums hqF, ← info_sums_fst, List.map_dropLast]
            rw [this, hpq]; simp
          have hRm : R ∈ summands q := by rw [hsq]; simp
          have hRp := (summands_WNF _ hqF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          have hpR : Lt (.Psi z κ γ) R := hPR.resolve_left (fun e => by cases e)
          refine genform_split hqF ?_ hsq ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .xi j) (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands q R hRm; omega
          · intro m hm hLK s' hs' f hf
            exact hfrq m hm hLK f (fr_of_summand hqF (by rw [hsq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs')) hf)
    · by_cases hl : ltB (.Psi z κ γ) (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = true
      · right
        have hes : (info (.Psi .zero π X)).seq = SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
            (lastS (info q).sums) .zero .one := by rw [he1]; unfold mahloVK; simp [hq1, hqs, hl]
        rw [hes]; exact ⟨hl, .xi j, q, .one, rfl⟩
      have hf : ¬ (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one).first = .Psi z κ γ := by
        obtain ⟨z', hz'⟩ := app_first_ap π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one
        rw [hz']; simp [Gen.ap]
      cases hsp : splitGtD (.Psi z κ γ) (info q).sums with
      | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.xi j) pre R r (.Psi z κ γ) .zero with
        | none => exfalso; apply htow (.Psi z κ γ); rw [he1]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp, hm]
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by rw [he1]; unfold mahloVK; simp [hq1, hqs, hl, hf, hsp, hm]
          obtain ⟨rfl, -⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hqF ⟨[], by simp⟩ hsp
          subst hr
          have hRm : R ∈ summands q := by rw [hsum]; simp
          have hRp := (summands_WNF _ hqF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          refine genform_split hqF ?_ hsum ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .xi j) (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands q R hRm; omega
          · intro m hm hLK s' hs' f hf
            exact hfrq m hm hLK f (fr_of_summand hqF (by rw [hsum]; simp [hs']) hf)
  | Psi ζ' κ' γ' =>
    have hτF : WNF (.Psi ζ' κ' γ') := hc.wnf hpF.psi.piF
    have hP := hτF.psi
    have hζF := hP.xiF
    have hκF := hP.piF
    have hγF := hP.aF
    have hc' : Chain κ κ' := hc.snoc rfl
    have hτK : ∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt (.Psi ζ' κ' γ') (.K m) := fun m hm hLK => by
      have hl := C.mlt hm hLK
      rw [hc.lev_eq] at hl
      exact not_lt_K_of_lev hm hτF hl
    have hfrτ : ∀ m, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → ∀ f,
        (f ∈ fr (.K m) ζ' ∨ f ∈ fr (.K m) κ' ∨ f ∈ fr (.K m) γ') → f ∈ fr (.K m) (.Psi z κ γ) :=
      fun m hm hLK f h => C.frp hc hm hLK ((mem_fr_psi_K (hτK m hm hLK)).mpr h)
    have hI : InsP π X (.Psi z κ γ) κ' γ' :=
      { ht := C.ht, hpF := hpF, hτF := hκF, hYF := hγF, hlevτ := hτlev,
        hYs := by simp only [Tm.size] at hτs ⊢; omega,
        hτs := by simp only [Tm.size] at hτs ⊢; omega,
        hcov := fun m f hm hLK hf => Or.inr (Or.inl (C.hcov m f hm hLK hf)),
        hYp := fun m f hm hLK h => hfrτ m hm hLK f (Or.inr (Or.inr h)),
        hτp := fun m f hm hLK h => hfrτ m hm hLK f (Or.inr (Or.inl h)) }
    have hrec : (info (.Psi .zero π X)).seq = insertAtM κ' (info κ').fam π (.Psi z κ γ) γ' (info γ').sums →
        GenForm π X (info (.Psi .zero π X)).seq ∨ FamLimLeaf π (.Psi z κ γ) (info (.Psi .zero π X)).seq := by
      intro hI'
      rcases insMP_cases hI hI' C.hd with g | hf
      · exact Or.inl g
      · exact ih κ' (by simp only [Tm.size] at hsz; omega) hc' hf
    have he1 : (info (.Psi .zero π X)).seq =
        mahloSeq κ' (info κ').fam π γ' (info γ').sums ζ' (info ζ').sums (some (.Psi z κ γ)) := by
      rw [he, info_fam_psi]; unfold famSeq; rfl
    by_cases h1 : ζ' = .one
    · have hs1 : isSucc ζ' = true := by rw [h1]; rfl
      have hcp := chain_cand_lt_psi hpF hc hs1
      have hcF := wnf_psi_pred_of hτF hs1
      have e0 : pred ζ' = .zero := by rw [h1]; rfl
      rw [e0] at hcp hcF
      have hmx : maxO (some (.Psi z κ γ)) (.Psi .zero κ' γ') = .Psi z κ γ :=
        maxO_some_of_not (not_ltB_of_lt hcF hpF hcp)
      exact hrec (by rw [he1]; unfold mahloSeq; rw [if_pos h1, hmx])
    by_cases hζs : isSucc ζ' = true
    · have hcp := chain_cand_lt_psi hpF hc hζs
      have hmx : maxO (some (.Psi z κ γ)) (.Psi (pred ζ') κ' γ') = .Psi z κ γ :=
        maxO_some_of_not (not_ltB_of_lt (wnf_psi_pred_of hτF hζs) hpF hcp)
      cases hsp : splitPosD π (info ζ').sums.dropLast with
      | none => exact hrec (by rw [he1]; unfold mahloSeq; simp [h1, hζs, hsp, hmx])
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.idx κ' γ') pre R r (.Psi z κ γ) .zero with
        | none => exact hrec (by rw [he1]; unfold mahloSeq; simp [h1, hζs, hsp, hmx, hm])
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by rw [he1]; unfold mahloSeq; simp [h1, hζs, hsp, hmx, hm]
          obtain ⟨rfl, hPR⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, -⟩ := dlok_splitPosD (dlok_dropLast (dlok_info ζ' hζF)) hsp
          subst hr
          obtain ⟨L, rest, hys, hpre, -⟩ := splitPosD_spec hsp
          have hpq : summands (pred ζ') = pre ++ R :: rest.map Prod.fst := by
            rw [summands_pred_sums hζF, hys]; simp [hpre]
          have hsq : summands ζ' = pre ++ R :: (rest.map Prod.fst ++ [.one]) := by
            rw [summands_eq_dropLast_one hζs]
            have : (summands ζ').dropLast = summands (pred ζ') := by
              rw [summands_pred_sums hζF, ← info_sums_fst, List.map_dropLast]
            rw [this, hpq]; simp
          have hRm : R ∈ summands ζ' := by rw [hsq]; simp
          have hRp := (summands_WNF _ hζF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          have hpR : Lt (.Psi z κ γ) R := hPR.resolve_left (fun e => by cases e)
          refine genform_split hζF ?_ hsq ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .idx κ' γ') (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands ζ' R hRm; simp only [Tm.size] at hτs ⊢; omega
          · intro m hm hLK s' hs' f hf
            exact hfrτ m hm hLK f (Or.inl (fr_of_summand hζF (by rw [hsq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs')) hf))
    · have hs0 := mkApp_idx_zero π κ' γ' (preT (info ζ').sums) (lastT (info ζ').sums) (lastS (info ζ').sums) .zero
      by_cases hl : ltB (.Psi z κ γ) (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
          (lastS (info ζ').sums) .zero .zero).first = true
      · right
        have hes : (info (.Psi .zero π X)).seq = SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
            (lastS (info ζ').sums) .zero .zero := by
          rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]; rw [if_pos hl]
        rw [hes]; exact ⟨hl, .idx κ' γ', ζ', .zero, rfl⟩
      have hκκ : Lt κ κ' := lt_of_le_of_ltY hpF.psi.piF hτF hκF (hc.le hpF.psi.piF) (lt_psi_targetY hτF)
      have hf : ¬ (SeqD.app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
          (lastS (info ζ').sums) .zero .zero).first = .Psi z κ γ := by
        obtain ⟨z', hz'⟩ := app_first_ap π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums)
          (lastS (info ζ').sums) .zero .zero
        rw [hz']; simp only [Gen.ap]; intro e
        injection e with _ e2
        rw [e2] at hκκ; exact Lt.irrefl _ hκκ
      cases hsp : splitGtD (.Psi z κ γ) (info ζ').sums with
      | none =>
        exact hrec (by rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]
                       rw [if_neg hl, if_neg hf, hsp])
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp π (.idx κ' γ') pre R r (.Psi z κ γ) .zero with
        | none =>
          exact hrec (by rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]
                         rw [if_neg hl, if_neg hf, hsp]; simp only [hm])
        | some s =>
          left
          have hes : (info (.Psi .zero π X)).seq = s := by
            rw [he1]; unfold mahloSeq; simp only [if_neg h1, if_neg hζs, hs0, Option.getD]
            rw [if_neg hl, if_neg hf, hsp]; simp only [hm]
          obtain ⟨rfl, -⟩ := mkApp_noTgt rfl hm
          obtain ⟨hr, ⟨rest, hsum⟩, hpR⟩ := splitGtD_sums hζF ⟨[], by simp⟩ hsp
          subst hr
          have hRm : R ∈ summands ζ' := by rw [hsum]; simp
          have hRp := (summands_WNF _ hζF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          refine genform_split hζF ?_ hsum ?_ WNF.zero (zero_lt hR0) hpF hpR (g := .idx κ' γ') (fun _ => hτlev) C.hcov hes
          · have := size_le_of_mem_summands ζ' R hRm; simp only [Tm.size] at hτs ⊢; omega
          · intro m hm hLK s' hs' f hf
            exact hfrτ m hm hLK f (Or.inl (fr_of_summand hζF (by rw [hsum]; simp [hs']) hf))

theorem succ_true_cases2 {π X σ : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hv : validR π (pred X) = true) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
      ∃ z, WNF (.Psi z π (pred X)) ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))) := by
  have he0 : (info (.Psi .zero π X)).seq = mahloSeq π (info π).fam π (pred X) (info (pred X)).sums (mi π)
      (info (mi π)).sums none := by rw [info_seq_psi0, cs_succ ht hs hv]
  have C := mctx_succ ht hs hv
  have hins : ∀ z, WNF (.Psi z π (pred X)) → (info (.Psi .zero π X)).seq =
      insertAtM π (info π).fam π (.Psi z π (pred X)) (pred X) (info (pred X)).sums →
      GenForm π X (info (.Psi .zero π X)).seq ∨
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
      ∃ z, WNF (.Psi z π (pred X)) ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))) := by
    intro z hzF hI
    rcases insM_cases ht hs hzF hI hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨z, hzF, h⟩)
  have hidx : ∀ pre R r P c s, mkApp π (.idx π (pred X)) pre R r P c = some s →
      (info (.Psi .zero π X)).seq = s →
      ∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c := by
    intro pre R r P c s hm he
    obtain ⟨c', e | ⟨e, n, -, hcK⟩⟩ := mkApp_form2 hm
    · exact ⟨_, _, _, _, _, _, he.trans e⟩
    · obtain ⟨τ, hτ⟩ := tgt_of_canonK hcK
      simp [Gen.tgt?] at hτ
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
        exact Or.inr (Or.inl (hidx _ _ _ _ _ _ hm (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hsp, hm, maxO])))
  · cases hm : mkApp π (.idx π (pred X)) (preT (info (mi π)).sums) (lastT (info (mi π)).sums)
        (lastS (info (mi π)).sums) .zero .zero with
    | none =>
      exfalso
      have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
      rw [he0] at hd'; unfold mahloSeq at hd'; simp [hμ1, hμs, hm, SeqD.dom] at hd'
    | some s =>
      exact Or.inr (Or.inl (hidx _ _ _ _ _ _ hm (by rw [he0]; unfold mahloSeq; simp [hμ1, hμs, hm])))

/-- 後者の引数・`X - 1` 有効で種 `Ψ^z_π(X - 1)` の族の閉包は、一般形か残りの葉 -/
theorem famL2 {π X σ z : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hd : dom (.Psi .zero π X) = .big σ) (hzF : WNF (.Psi z π (pred X)))
    (hf : (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi z π (pred X))))
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    FamLimLeaf π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq := by
  have hXF := ht.psi.aF
  have C : FamCtx π X z π (pred X) σ :=
    { ht := ht, hp := hzF, hlev := rfl, hκs := by simp only [Tm.size]; omega,
      hcov := fun m f hm hLK hf => by
        have hl : m < lev (.Psi .zero π X) := by
          apply Classical.byContradiction; intro hc
          exact hLK ((lt_K_iffY ht hm).mpr (by omega))
        have hpK : ¬ Lt (.Psi z π (pred X)) (.K m) := not_lt_K_of_lev hm hzF (by simpa [lev] using hl)
        rcases (mem_fr_psi0_K hLK).mp hf with h | h
        · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inl h))
        · rw [← succT_pred hXF hs, fr_succT] at h
          exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inr h)),
      hd := hd }
  rcases famChain C _ π (Nat.le_refl _) (Chain.refl π) hf with g | l
  · exact absurd g hg
  · exact l

/-- 目標 `Ψ^ζ_κ(γ)`・`X - 1` 無効で種 `Ψ^{ζ-1}_κ(γ)` の族の閉包は、一般形か残りの葉 -/
theorem famL5 {ζ κ γ X σ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true)
    (hv : validR (.Psi ζ κ γ) (pred X) = false) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ)
    (hζs : isSucc ζ = true)
    (hf : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)))
    (hg : ¬ GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq) :
    FamLimLeaf (.Psi ζ κ γ) (.Psi (pred ζ) κ γ) (info (.Psi .zero (.Psi ζ κ γ) X)).seq := by
  have hπF := ht.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  have hpF : WNF (.Psi (pred ζ) κ γ) := wnf_psi_pred_of hπF hζs
  have G := insG_psi ht hXe hpF (fun m f h => fr_pred_of_succ hζF hζs h)
  have C : FamCtx (.Psi ζ κ γ) X (pred ζ) κ γ σ :=
    { ht := ht, hp := hpF, hlev := rfl, hκs := by simp only [Tm.size]; omega,
      hcov := fun m f hm hLK hf => by
        have hl : m < lev (.Psi .zero (.Psi ζ κ γ) X) := by
          apply Classical.byContradiction; intro hc
          exact hLK ((lt_K_iffY ht hm).mpr (by omega))
        have hpK : ¬ Lt (.Psi (pred ζ) κ γ) (.K m) := not_lt_K_of_lev hm hpF (by simpa [lev] using hl)
        rcases G.hcov m f hm hLK hf with h | h | h
        · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inr h))
        · exact h
        · exact (mem_fr_psi_K hpK).mpr (Or.inr (Or.inl h)),
      hd := hd }
  rcases famChain C _ κ (Nat.le_refl _) (Chain.refl κ) hf with g | l
  · exact absurd g hg
  · exact l

/-- 葉：`BigKeepRest12` で、種 `Ψ^z_τ(Y')` の族の閉包を鎖の末端の葉に絞る -/
def BigKeepRest13 : Prop :=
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
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      SeedRestBad π X (info (.Psi .zero π X)).seq ∨
        ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      ∃ p, FamLimLeaf π p (info (.Psi .zero π X)).seq) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        FamLimLeaf π (.Psi (pred ζ) κ γ) (info (.Psi .zero π X)).seq) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest10` で、種 `Ψ^z_τ(Y')` の族の閉包を鎖の末端の葉に絞る -/
def BigKeepKRest11 : Prop :=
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
    ¬ GenForm π X (info (.Psi .zero π X)).seq →
    (¬ isSucc X = true → X ≠ .zero → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      SeedRestBad π X (info (.Psi .zero π X)).seq ∨
        ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        ∃ p, FamLimLeaf π p (info (.Psi .zero π X)).seq) →
    (∀ j q, π = .Xi j q → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) → ∃ p, maxL (frB π π) = some p ∧
        ∃ pre R r c, (info (.Psi .zero π X)).seq = .app π (.xi j) pre R r p c) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        FamLimLeaf π (.Psi (pred ζ) κ γ) (info (.Psi .zero π X)).seq) →
    BigKeepKAt (.Psi .zero π X)

theorem psi_hyp2 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        (∃ p, maxL (frB π π) = some p ∧
          ((∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ γ) pre R r p .zero) ∨
            (info (.Psi .zero π X)).seq = insertAtM κ (info κ).fam π p γ (info γ).sums)) ∨
        FamLimLeaf π (.Psi (pred ζ) κ γ) (info (.Psi .zero π X)).seq := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  rcases psi_hyp h3 hg ζ κ γ e hs hv ht ⟨σ, hd⟩ with h | ⟨hζs, hf⟩
  · exact Or.inl h
  · subst e
    exact Or.inr (famL5 ht hs hv hd hζs hf hg)

theorem bigKeepRest12_of_13 (h : BigKeepRest13) : BigKeepRest12 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 ?_ h10 (psi_hyp2 h3 h7)
  intro hs hv ht ⟨σ, hd⟩
  rcases succ_true_cases2 ht hs hv hd with g | hi | ⟨z, hzF, hf⟩
  · exact absurd g h7
  · obtain ⟨ceil, pre, R, r, P, c, e⟩ := hi
    exact absurd e (h6 hs ceil pre R r P c)
  · exact ⟨_, famL2 ht hs hd hzF hf h7⟩

theorem bigKeepKRest10_of_11 (h : BigKeepKRest11) : BigKeepKRest10 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 ?_ h10 (psi_hyp2 h3 h7)
  intro hs hv ht ⟨σ, hd⟩
  rcases succ_true_cases2 ht hs hv hd with g | hi | ⟨z, hzF, hf⟩
  · exact absurd g h7
  · exact Or.inl hi
  · exact Or.inr ⟨_, famL2 ht hs hd hzF hf h7⟩

theorem ladderLB_of_leaves157 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest13) (hBK : BigKeepKRest11)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves156 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest12_of_13 hB) (bigKeepKRest10_of_11 hBK) hFM

end RTKA.Fund
