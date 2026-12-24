import Compact.FS.LadKeepFr105

/-! 族の閉包の鎖の末端の素の近似（葉）で、近似の節点を記録したもの。
定義域が `K_n` 型の大きな共終数なら、最初の近似は種の崩壊の閉包に入り種より小さいので、葉は起きない。 -/

namespace RTKA.Fund

open Tm W

/-- 鎖の末端の素の近似：種が最初の項より小さく、列は節点 `τ` の添字（または `Ξ` の引数）の素の近似 -/
def FamLeafAt (π p τ : Tm) (s : SeqD) : Prop :=
  ltB p s.first = true ∧
    ((∃ ζ' κ' γ', τ = .Psi ζ' κ' γ' ∧
        s = .app π (.idx κ' γ') (preT (info ζ').sums) (lastT (info ζ').sums) (lastS (info ζ').sums) .zero .zero) ∨
      (∃ j q, τ = .Xi j q ∧
        s = .app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one))

set_option maxHeartbeats 1000000 in
/-- 鎖をたどる族の閉包（種 `p = Ψ^z_κ(γ)`）は、一般形か、鎖の末端の素の近似で種が最初の項より小さいものだけ -/
theorem famChainL {π X z κ γ σ : Tm} (C : FamCtx π X z κ γ σ) :
    ∀ n τ, τ.size ≤ n → Chain κ τ →
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some (.Psi z κ γ)) →
      GenForm π X (info (.Psi .zero π X)).seq ∨ (∃ τ₁, Chain κ τ₁ ∧ Chain τ τ₁ ∧ FamLeafAt π (.Psi z κ γ) τ₁ (info (.Psi .zero π X)).seq) := by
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
        exact ⟨_, hc, Chain.refl _, by rw [hes]; exact hl, Or.inr ⟨j, q, rfl, hes⟩⟩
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
        GenForm π X (info (.Psi .zero π X)).seq ∨ (∃ τ₁, Chain κ τ₁ ∧ Chain (.Psi ζ' κ' γ') τ₁ ∧ FamLeafAt π (.Psi z κ γ) τ₁ (info (.Psi .zero π X)).seq) := by
      intro hI'
      rcases insMP_cases hI hI' C.hd with g | hf
      · exact Or.inl g
      · rcases ih κ' (by simp only [Tm.size] at hsz; omega) hc' hf with g | ⟨τ₁, h1, h2, h3⟩
        · exact Or.inl g
        · exact Or.inr ⟨τ₁, h1, Chain.step h2, h3⟩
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
        exact ⟨_, hc, Chain.refl _, by rw [hes]; exact hl, Or.inl ⟨ζ', κ', γ', rfl, hes⟩⟩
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


/-- 鎖を下る `C` の所属：`k ∈ C(b, q)` で `q < k` なら、鎖の先の `τ` も `C(b, q)` に入り `q < τ` -/
theorem chain_inC_desc {b q : Tm} (hq : WNF q) : ∀ {k τ : Tm}, Chain k τ → WNF k → inC k b q = true → Lt q k →
    inC τ b q = true ∧ Lt q τ := by
  intro k τ hc
  induction hc with
  | refl => intro _ h1 h2; exact ⟨h1, h2⟩
  | @step ζ κ γ ρ _ ih =>
    intro hk h1 h2
    have hκF := hk.psi.piF
    rcases inC_psi_iff.mp h1 with h | ⟨hκ, -, -, -⟩
    · exact absurd h (Lt.asymmY hq hk h2)
    · exact ih hκF hκ (lt_transY hq hk hκF h2 (lt_psi_targetY hk))

/-- 崩壊の目標はその崩壊の閉包に入る -/
theorem inC_tgt_psi {ξ π a : Tm} (h : WNF (.Psi ξ π a)) : inC π a (.Psi ξ π a) = true :=
  inC_tgt_of_k2t h (FWOrder.k2t h)

/-- 鎖の上の崩壊の閉包：`y < τ` で、`τ` が `C(b, q)` に入る（`q < τ`）なら `y` も入るとき、
`τ` へ鎖でつながる目標の崩壊はすべて `y` より大きい -/
theorem chain_coll {τ y : Tm} (hyF : WNF y) (hyτ : Lt y τ)
    (hcomp : ∀ b q, WNF b → WNF q → inC τ b q = true → Lt q τ → inC y b q = true) :
    ∀ {k : Tm}, Chain k τ → ∀ s b, WNF (.Psi s k b) → Lt y (.Psi s k b) := by
  intro k hc
  induction hc with
  | refl =>
    intro s b hq
    exact coll_psiY hq y hyF (hcomp b _ hq.psi.aF hq (inC_tgt_psi hq) (lt_psi_targetY hq)) hyτ
  | @step ζ κ γ ρ hc' ih =>
    intro s b hq
    have hk := hq.psi.piF
    have hyk := ih hyτ hcomp ζ γ hk
    obtain ⟨h1, h2⟩ := chain_inC_desc hq (Chain.step hc') hk (inC_tgt_psi hq) (lt_psi_targetY hq)
    exact coll_psiY hq y hyF (hcomp b _ hq.psi.aF hq h1 h2) hyk

/-- `K_n` 型の大きな共終数の素の近似の分解：最後の加数 `R`（定義域 `K_n`）と、最初の項の引数 `x = R[0]` -/
theorem plainApp_Kdom {π Y c : Tm} {g : Gen} {n : Nat} (hYF : WNF Y) {s : SeqD}
    (hs : s = .app π g (preT (info Y).sums) (lastT (info Y).sums) (lastS (info Y).sums) .zero c)
    (hd : s.dom = .big (.K n)) :
    Y ≠ .zero ∧ summands Y = preT (info Y).sums ++ [lastT (info Y).sums] ∧
      WNF (lastT (info Y).sums) ∧ isPrincipal (lastT (info Y).sums) = true ∧
      (info (lastT (info Y).sums)).seq.dom = .big (.K n) ∧
      s.first = g.ap (combine g (preT (info Y).sums) c .zero
        (fund (lastT (info Y).sums) .zero)) := by
  have hr : lastS (info Y).sums = (info (lastT (info Y).sums)).seq := lastS_coh (coh_sums Y)
  have hrd : (info (lastT (info Y).sums)).seq.dom = .big (.K n) := by
    rw [hs] at hd
    simp only [SeqD.dom] at hd
    rw [hr] at hd
    revert hd
    cases (info (lastT (info Y).sums)).seq.dom with
    | big σ => simp only; split <;> intro h <;> cases h; rfl
    | _ => intro h; cases h
  have hY0 : Y ≠ .zero := by
    intro e; subst e
    have : (info (lastT (info Tm.zero).sums)).seq.dom = .zero := rfl
    rw [this] at hrd; cases hrd
  have hsum := summands_pre_last hY0
  have hRm : lastT (info Y).sums ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF Y hYF _ hRm
  refine ⟨hY0, hsum, hRF, hRp, hrd, ?_⟩
  have hfst : s.first = s.big .zero := by unfold SeqD.first; rw [hd]
  have hfund : fund (lastT (info Y).sums) .zero = (info (lastT (info Y).sums)).seq.big .zero := by
    unfold fund; simp only [hrd]; split <;> rfl
  rw [hfst, hs, hfund, ← hr]; rfl

/-- 鎖の末端の素の近似の葉は、定義域が `K_n` 型なら起きない -/
theorem famLeaf_Kdom_absurd {π X s ρ a τ : Tm} {n : Nat} (hRF : WNF (.Psi .zero π X))
    (hpF : WNF (.Psi s ρ a)) (hc : Chain ρ τ) (hπτ : Le π τ)
    (hL : FamLeafAt π (.Psi s ρ a) τ (info (.Psi .zero π X)).seq)
    (hd : dom (.Psi .zero π X) = .big (.K n)) : False := by
  have hπF := hRF.psi.piF
  have hτF : WNF τ := hc.wnf hpF.psi.piF
  have hd' : (info (.Psi .zero π X)).seq.dom = .big (.K n) := hd
  have hfst : (info (.Psi .zero π X)).seq.first = fund (.Psi .zero π X) .zero := by
    unfold SeqD.first fund; simp only [hd']; split <;> rfl
  have hyF : WNF (info (.Psi .zero π X)).seq.first := by rw [hfst]; exact fund_wnf hRF WNF.zero
  have hyL : Lt (info (.Psi .zero π X)).seq.first (.Psi .zero π X) := by
    rw [hfst]; exact fund_zero_lt hRF (by intro e; cases e)
  have hyπ : Lt (info (.Psi .zero π X)).seq.first π := lt_transY hyF hRF hπF hyL (lt_psi_targetY hRF)
  have hyτ : Lt (info (.Psi .zero π X)).seq.first τ := lt_of_lt_of_leY hyF hπF hτF hyπ hπτ
  have hpy : Lt (.Psi s ρ a) (info (.Psi .zero π X)).seq.first := ltB_iff.mp hL.1
  suffices hcomp : ∀ b q, WNF b → WNF q → inC τ b q = true → Lt q τ →
      inC (info (.Psi .zero π X)).seq.first b q = true by
    have hyp := chain_coll hyF hyτ hcomp hc s a hpF
    exact Lt.asymmY hyF hpF hyp hpy
  intro b q hbF hq hτC hqτ
  rcases hL.2 with ⟨ζ', κ', γ', rfl, hseq⟩ | ⟨j, q0, rfl, hseq⟩
  · have hP := hτF.psi
    obtain ⟨-, hsum, hRF', hRp, hrd, hfirst⟩ := plainApp_Kdom hP.xiF hseq hd'
    rcases inC_psi_iff.mp hτC with h | ⟨hκ', hζ', hγ', hγb⟩
    · exact absurd h (Lt.asymmY hq hτF hqτ)
    have hb0 : Lt .zero b := zero_lt (fun e => by subst e; exact not_lt_zero _ hγb)
    have hRC : inC (lastT (info ζ').sums) b q = true :=
      inC_of_mem_summands hP.xiF hζ' (by rw [hsum]; simp)
    have hxF := fund_wnf hRF' WNF.zero
    have hxC : inC (fund (lastT (info ζ').sums) .zero) b q = true :=
      inC_fund0 hRF' hbF hq hb0 (fun σ e => by
        rw [show dom (lastT (info ζ').sums) = (info (lastT (info ζ').sums)).seq.dom from rfl, hrd] at e
        cases e; exact bigOK_none rfl) hRC
    have hN := nfl_summands hP.xiF
    rw [hsum] at hN
    have hpreF : WNF (ofSummands (preT (info ζ').sums)) := wnf_ofSummands (nfl_append_left hN)
    have hpreC : inC (ofSummands (preT (info ζ').sums)) b q = true :=
      (inC_ofSummands _).mpr fun x hx => inC_of_mem_summands hP.xiF hζ' (by rw [hsum]; simp [hx])
    rw [hfirst]
    show inC (.Psi (oadd (ofSummands (preT (info ζ').sums)) (nsum .zero (nsum .zero
      (fund (lastT (info ζ').sums) .zero)))) κ' γ') b q = true
    rw [zero_nsum _ hxF, zero_nsum _ hxF]
    exact inC_psi_iff.mpr (Or.inr ⟨hκ', inC_oadd hpreF hxF hpreC hxC, hγ', hγb⟩)
  · have hX := hτF.xi
    obtain ⟨-, hsum, hRF', hRp, hrd, hfirst⟩ := plainApp_Kdom hX.2.1 hseq hd'
    rcases inC_xi_iff.mp hτC with h | ⟨hq0, hq0b⟩
    · exact absurd h (Lt.asymmY hq hτF hqτ)
    have hb0 : Lt .zero b := zero_lt (fun e => by subst e; exact not_lt_zero _ hq0b)
    have hRC : inC (lastT (info q0).sums) b q = true :=
      inC_of_mem_summands hX.2.1 hq0 (by rw [hsum]; simp)
    have hxF := fund_wnf hRF' WNF.zero
    have hxC : inC (fund (lastT (info q0).sums) .zero) b q = true :=
      inC_fund0 hRF' hbF hq hb0 (fun σ e => by
        rw [show dom (lastT (info q0).sums) = (info (lastT (info q0).sums)).seq.dom from rfl, hrd] at e
        cases e; exact bigOK_none rfl) hRC
    have hN := nfl_summands hX.2.1
    rw [hsum] at hN
    have hpreF : WNF (ofSummands (preT (info q0).sums)) := wnf_ofSummands (nfl_append_left hN)
    have hpreC : inC (ofSummands (preT (info q0).sums)) b q = true :=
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
      (fund (lastT (info q0).sums) .zero))))) b q = true
    refine inC_xi_iff.mpr (Or.inr ⟨?_, lt_transY hZF hX.2.1 hbF hZq hq0b⟩)
    refine inC_oadd hpreF hwF hpreC ?_
    rw [zero_nsum _ hxF]
    exact inC_nsum WNF.one hxF (inC_one _ _) hxC

/-- 葉：`BigKeepKRest22` で、極限の引数の族の閉包の形を除いたもの -/
def BigKeepKRest24 : Prop :=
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
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          (∃ t, splitGtD p (info γ).sums = some t) ∧ isSucc γ = true ∧
          (info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepKRest22_of_24 (h : BigKeepKRest24) : BigKeepKRest22 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hlim : ¬ isSucc X = true ∧ X ≠ .zero
  · intro m n ξ hm hRF hd hKn hξF hξ f hf
    obtain ⟨p, s, ρ, a, hp, hdi, hpe, -, hc, hseq⟩ := h8 hlim.1 hlim.2 hRF ⟨_, hd⟩
    have hXF := hRF.psi.aF
    have hpX : p ∈ fr π X := by have := maxL_mem hp; rwa [frB_eq_fr] at this
    have hpF : WNF p := hXF.of_mem_subs (fr_spec hpX).1
    have hpsX : p.size ≤ X.size := size_le_of_mem_subs (fr_spec hpX).1
    subst hpe
    have C : FamCtx π X s ρ a (.K n) :=
      { ht := hRF, hp := hpF, hlev := hc.lev_eq,
        hκs := by simp only [Tm.size] at hpsX ⊢; omega,
        hcov := fun m f hm hLK hf => famInfo_fr_sub hm hRF hlim.2 hlim.1 hLK hp hdi f hf,
        hd := hd }
    rcases famChainL C _ π (Nat.le_refl _) hc hseq with g | ⟨τ, hcρ, hcπ, hl⟩
    · exact absurd g.to2 h7
    · exact (famLeaf_Kdom_absurd hRF hpF hcρ (hcπ.le hRF.psi.piF) hl hd).elim
  · refine h π X hIH h1 h2 h3 h4 h5 h6 h7 ?_ h9 h10
    intro hs
    apply Classical.byContradiction; intro hX0
    exact hlim ⟨hs, hX0⟩

/-- `LadderLB` への帰着（葉 224） -/
theorem ladderLB_of_leaves224 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hB : BigKeepRest24)
    (hBK : BigKeepKRest24) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves222 hI hD hS hSA hSD hSI hFL hB (bigKeepKRest22_of_24 hBK) hFM

end RTKA.Fund
