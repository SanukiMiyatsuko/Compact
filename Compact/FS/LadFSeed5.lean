import Compact.FS.LadFSeed4

/-! `FSeedFloor`（鎖の端 `T = Ψ^ζ_κ(c)` の底の列の 0 番目の下界）の分解。

底の列の 0 番目 `F` は種（`T` の前線の最大 `p`）より大きい。`p ≥ P`（`P` は ψ0 の種）なら、`F` が目標 `κ` の
崩壊 `Ψ^s_κ(e)`（`A ≤ e`）のとき `Ψ^0_κ(A) ≤ F`。添字が極限の素の近似・添字の生成の分岐、および挿入が塞がる
`Y - 1` の添字の生成の分岐はこの形。残りは葉に残す。 -/

namespace RTKA.Fund

open Tm W

/-- Mahlo 型の目標の底の列の項は種（前線の最大）より大きい -/
theorem floor_psi_seed {ζ κ γ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) (sc γ))) :
    ∀ y, InSeq (famSeq (info (.Psi ζ κ γ)).fam (.Psi ζ κ γ) (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)))) y →
      WNF y ∧ ∀ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p → Lt p y := by
  have hIH : ∀ u, u ∈ subs (.Psi .zero (.Psi ζ κ γ) (sc γ)) → u ≠ .Psi .zero (.Psi ζ κ γ) (sc γ) →
      SeqI u (info u).seq := fun u hu _ => seqI_all u (ht.of_mem_subs hu)
  have hρ := ht.psi.piF
  have hP := hρ.psi
  have hζF := hP.xiF
  have hζ0 : ζ ≠ .zero := by
    rcases ht.psi.tgt with ⟨c, e, -⟩ | ⟨n, p', e⟩ | ⟨ζ', κ', b, e, h⟩
    · cases e
    · cases e
    · cases e
      exact h
  have hc : Chain (.Psi ζ κ γ) (.Psi ζ κ γ) := .refl _
  have C := mctx_chain (X := sc γ) ht hc
  have M := mpar_chain ht hIH (hc.snoc rfl) hP.tgt
  obtain ⟨hSY, hSμ, hμs⟩ := psi_parts hIH hc
  have hfam : ∀ p', SeedP (.Psi ζ κ γ) (sc γ) p' → Le (.Psi .zero κ γ) p' →
      SeedBelow (famSeq (info κ).fam (.Psi ζ κ γ) (some p')) p' :=
    fun p' S' hle' => fam_below ht hIH κ (hc.snoc rfl) (tgt_not_om hρ hζ0) p' γ S' C.hw0 hle'
  have e : (info (.Psi ζ κ γ)).fam = .psi ζ (info ζ).sums κ (info κ).fam γ (info γ).sums := rfl
  rw [e, famSeq]
  by_cases h1 : ζ = .one
  · have h := mahlo_below C M hζ0 hSY hSμ hμs (fun p hm => (maxL_frt ht hm).1) (fun _ _ _ h' => absurd h1 h') hfam
    exact fun y hy => ⟨(h y hy).1, fun p hp => (h y hy).2.2 p hp⟩
  by_cases hs : isSucc ζ = true
  · have h := mahlo_below C M hζ0 hSY hSμ hμs (fun p hm => (maxL_frt ht hm).1) (fun _ _ h' _ => absurd hs h') hfam
    exact fun y hy => ⟨(h y hy).1, fun p hp => (h y hy).2.2 p hp⟩
  -- 極限
  obtain ⟨pre, R, hsum, hR1, -, -, -, o0⟩ := s0_out C hSμ hμs hζ0 hs
  obtain ⟨P₀, x₀, hP₀, hz₀, hfF, hx₀F, hyR, hz₀μ, -, -, hx₀0, hx₀g⟩ := o0.form _ o0.mem
  have e0 : P₀ = .zero := by
    rcases hP₀ with h | h <;> exact h
  subst e0
  have hN : NFL (pre ++ R :: []) := hsum ▸ nfl_summands hζF
  have hζe : ζ = ofSummands (pre ++ R :: []) := by rw [← hsum, ofSummands_summands ζ hζF]
  have hI : ∀ s, Tm.Psi s κ γ ∈ subs ζ → Lt s ζ → Lt s (approx pre .zero x₀) := fun s hn hsζ => by
    obtain ⟨S, hSm, hnS⟩ := mem_subs_summand rfl hn
    rw [hsum] at hSm
    have hsne : s ≠ S := by
      refine ne_of_size_lt ?_
      have h3 := size_le_of_mem_subs hnS
      simp only [Tm.size] at h3
      omega
    exact lt_approx_summand hN hx₀F WNF.zero hyR hx₀0 hx₀g hSm
      (subs_trans hnS (subs_psi_s (self_mem_subs s))) hsne (by rw [← hζe]; exact hsζ)
  have hnefirst : ∀ p, p ∈ fr (.Psi ζ κ γ) (.Psi ζ κ γ) → (s0Of (.Psi ζ κ γ) κ γ ζ).first ≠ p := by
    intro p hp e'
    rw [hz₀] at e'
    subst e'
    have hps := (fr_spec hp).1
    have hsz := size_lt_of_mem_subs_ne hps (fr_spec hp).2.ne
    simp only [subs, List.mem_cons, List.mem_append] at hps
    rcases hps with e' | (h | h) | h
    · exact (fr_spec hp).2.ne e'
    · exact Lt.irrefl _ (hI _ h hz₀μ)
    · have h3 := size_le_of_mem_subs h
      simp only [Tm.size] at h3
      omega
    · have h3 := size_le_of_mem_subs h
      simp only [Tm.size] at h3
      omega
  have h := mahlo_below C M hζ0 hSY hSμ hμs (fun p' hm' => (maxL_frt ht hm').1)
    (fun p' hm' _ _ _ e' => hnefirst p' (maxL_frt ht hm').2.1 e') hfam
  exact fun y hy => ⟨(h y hy).1, fun p hp => (h y hy).2.2 p hp⟩

/-- `app` の 0 番目は生成関数の値 -/
theorem app_first_ap (τ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (P c : Tm) :
    ∃ z, (SeqD.app τ g pre R r P c).first = g.ap z := by
  unfold SeqD.first
  split
  · exact ⟨_, rfl⟩
  · rename_i hd
    show ∃ z, SeqD.nat (.app τ g pre R r P c) 0 = g.ap z
    unfold SeqD.nat
    split
    · rename_i σ hσ
      split
      · rename_i hl
        exfalso
        apply hd σ
        simp [SeqD.dom, hσ, hl]
      · split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- 添字の生成の `mkApp` は `app` そのもの -/
theorem mkApp_idx_some {ceil τ Y : Tm} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} {s : SeqD}
    (h : mkApp ceil (.idx τ Y) pre R r P c = some s) : s = .app ceil (.idx τ Y) pre R r P c := by
  unfold mkApp at h
  split at h
  · cases h
  · simp only [Gen.tgt?] at h
    cases h
    rfl

/-- 添字の生成の `mkApp` の結果の 0 番目は `Ψ^z_τ(Y)` -/
theorem idx_first_of_some {ceil τ Y : Tm} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} {s : SeqD}
    (h : mkApp ceil (.idx τ Y) pre R r P c = some s) : ∃ z, s.first = .Psi z τ Y := by
  rw [mkApp_idx_some h]
  exact app_first_ap _ _ _ _ _ _ _

/-- Mahlo の上限つきの閉包（種 `p`）は、0 番目が `Ψ^z_τ(Y')` の添字の生成か、`p` 以上の種の挿入 -/
theorem mahlo_first_cases (τ : Tm) (τf : Fam) (ceil Y' : Tm) (ys : DL) (μ : Tm) (ms : DL) (p : Tm) :
    (∃ z, (mahloSeq τ τf ceil Y' ys μ ms (some p)).first = .Psi z τ Y') ∨
      ∃ q, Le p q ∧ mahloSeq τ τf ceil Y' ys μ ms (some p) = insertAtM τ τf ceil q Y' ys := by
  rw [mahloSeq]
  by_cases h1 : μ = one
  · rw [ite_eq_left h1]
    exact Or.inr ⟨_, le_maxO_some, rfl⟩
  rw [ite_eq_right h1]
  by_cases hs : isSucc μ = true
  · rw [ite_eq_left hs]
    cases hsp : splitPosD ceil ms.dropLast with
    | none => exact Or.inr ⟨_, le_maxO_some, rfl⟩
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      simp only []
      cases hm : mkApp ceil (.idx τ Y') pre R r (maxO (some p) (Psi (pred μ) τ Y')) zero with
      | none => exact Or.inr ⟨_, le_maxO_some, rfl⟩
      | some s => exact Or.inl (idx_first_of_some hm)
  rw [ite_eq_right hs]
  simp only []
  rw [mkApp_idx_zero]
  simp only [Option.getD_some]
  by_cases hl : ltB p (SeqD.app ceil (.idx τ Y') (preT ms) (lastT ms) (lastS ms) zero zero).first = true
  · rw [ite_eq_left hl]
    exact Or.inl (app_first_ap _ _ _ _ _ _ _)
  rw [ite_eq_right hl]
  by_cases he : (SeqD.app ceil (.idx τ Y') (preT ms) (lastT ms) (lastS ms) zero zero).first = p
  · rw [ite_eq_left he, mkApp_idx_zero]
    exact Or.inl (app_first_ap _ _ _ _ _ _ _)
  rw [ite_eq_right he]
  cases hsp : splitGtD p ms with
  | none => exact Or.inr ⟨p, Or.inl rfl, rfl⟩
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    simp only []
    cases hm : mkApp ceil (.idx τ Y') pre R r p zero with
    | none => exact Or.inr ⟨p, Or.inl rfl, rfl⟩
    | some s => exact Or.inl (idx_first_of_some hm)

/-- 目標 `κ` の崩壊 `Ψ^s_κ(e)`（`A ≤ e`、`A` の前線はそれ未満）は `Ψ^0_κ(A)` 以上 -/
theorem psi0_le_of_form {κ A s e : Tm} (hy : WNF (.Psi .zero κ A)) (hF : WNF (.Psi s κ e)) (hAe : Le A e)
    (hfr : ∀ f, f ∈ fr κ A → Lt f (.Psi s κ e)) : Le (.Psi .zero κ A) (.Psi s κ e) := by
  rcases hAe with h | h
  · subst h
    by_cases hs : s = .zero
    · subst hs
      exact Or.inl rfl
    · exact Or.inr (psi0_lt_idx hy hF hs)
  · exact Or.inr (psi0_lt_psi_of_arg hy hF h hfr)

/-- 端 `T = Ψ^ζ_κ(c)` の底の列の 0 番目：族の閉包の 0 番目で、種より大きい -/
theorem base_fund0 {ζ κ c : Tm} (hk : WNF (.Psi ζ κ c)) (hζ : ζ ≠ .zero) :
    fund (base (.Psi ζ κ c)) .zero =
        (mahloSeq κ (info κ).fam (.Psi ζ κ c) c (info c).sums ζ (info ζ).sums
          (maxL (frB (.Psi ζ κ c) (.Psi ζ κ c)))).first ∧
      WNF (fund (base (.Psi ζ κ c)) .zero) ∧
      ∀ p, maxL (frB (.Psi ζ κ c) (.Psi ζ κ c)) = some p → Lt p (fund (base (.Psi ζ κ c)) .zero) := by
  have hb := wnf_base_psi hk hζ
  have eb : base (.Psi ζ κ c) = .Psi .zero (.Psi ζ κ c) (sc c) := rfl
  rw [eb]
  have hcF := hk.psi.aF
  have hs : isSucc (sc c) = true := isSucc_succT c
  have hv : validR (.Psi ζ κ c) (pred (sc c)) = false := by
    show validR (.Psi ζ κ c) (pred (succT c)) = false
    rw [pred_succT hcF]
    unfold validR
    simp only [argR?]
    exact Bool.eq_false_iff.mpr fun h => Lt.irrefl _ (ltB_iff.mp h)
  have hfl := cs_floor hb hs hv
  have hd := dom_psi0_ne hb
  have hmem := inSeq_first hb hd.1 hd.2
  have e1 : (info (.Psi .zero (.Psi ζ κ c) (sc c))).seq = cs (.Psi ζ κ c) (sc c) := by simp [info, cs]
  rw [e1, hfl] at hmem
  obtain ⟨hF, hp⟩ := floor_psi_seed hb _ hmem
  have e : (info (.Psi ζ κ c)).fam = .psi ζ (info ζ).sums κ (info κ).fam c (info c).sums := rfl
  rw [fund_psi0_first hb, hfl]
  refine ⟨?_, hF, hp⟩
  rw [e, famSeq]

/-- 葉：`FSeedFloor` に、端 `T` の前線が全て種 `P` 未満であるか、底の列が `P` 以上の種の挿入で 0 番目が
    `Ψ^s_κ(e)`（`A ≤ e`）の形でない、という仮定を足したもの -/
def FSeedFloor2 : Prop :=
  ∀ π X ξ κ ζπ γ (m : Nat) (pre rest : List Tm), WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FSeedCase π X ξ κ ζπ γ m pre rest →
    ∀ n, (∀ f, f ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) → (.Psi ξ π (pred X)) ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → WNF (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsA m pre (.Psi ξ π (pred X)) n) c → Lt c (fsA m pre (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      ((∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))) ∨
        ∃ p q, Le (.Psi ξ π (pred X)) p ∧ Le p q ∧ (fund (base (.Psi ζ κ c)) .zero) = (insertAtM κ (info κ).fam (.Psi ζ κ c) q c (info c).sums).first ∧
          ¬ ∃ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e ∧ Le (fsA m pre (.Psi ξ π (pred X)) n) e) →
      Le (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)

theorem fSeedFloor_of (h : FSeedFloor2) : FSeedFloor := by
  intro π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk
  have hAF := hyF.psi.aF
  have hPF : WNF (.Psi ξ π (pred X)) := hAF.of_mem_subs (fr_spec hPm).1
  have hb := wnf_base_psi hk hζ
  obtain ⟨e0, hF0F, hseed⟩ := base_fund0 hk hζ
  by_cases hsm : ∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))
  · exact h π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk (Or.inl hsm)
  have hex : ∃ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) ∧ Le (.Psi ξ π (pred X)) f := Classical.byContradiction fun hn =>
    hsm fun f hf => Classical.byContradiction fun hlt =>
      hn ⟨f, hf, le_of_not_ltY (hk.of_mem_subs (fr_spec hf).1) hPF hlt⟩
  obtain ⟨f, hf, hPf⟩ := hex
  cases hm : maxL (frB (.Psi ζ κ c) (.Psi ζ κ c)) with
  | none =>
    have e := maxL_none hm
    rw [frB_eq_fr] at e
    rw [e] at hf
    cases hf
  | some p =>
    obtain ⟨Sp, -, hle⟩ := maxL_frt hb hm
    have hpF : WNF p := Sp.hF
    have hPp : Le (.Psi ξ π (pred X)) p := le_transY hPF (hk.of_mem_subs (fr_spec hf).1) hpF hPf (hle f hf)
    have hpF0 : Lt p (fund (base (.Psi ζ κ c)) .zero) := hseed p hm
    have hfrF0 : ∀ g, g ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → Lt g (fund (base (.Psi ζ κ c)) .zero) := fun g hg =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hg).1) hpF hF0F
        (le_transY (hAF.of_mem_subs (fr_spec hg).1) hPF hpF (hfrA g hg) hPp) hpF0
    have key : ∀ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e → Le (fsA m pre (.Psi ξ π (pred X)) n) e → Le (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero) := by
      intro s e he hAe
      rw [he] at hF0F hfrF0 ⊢
      exact psi0_le_of_form hyF hF0F hAe hfrF0
    rw [hm] at e0
    rcases mahlo_first_cases κ (info κ).fam (.Psi ζ κ c) c (info c).sums ζ (info ζ).sums p with ⟨z, hz⟩ | ⟨q, hpq, heq⟩
    · exact key z c (e0.trans hz) hAc
    · by_cases hform : ∃ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e ∧ Le (fsA m pre (.Psi ξ π (pred X)) n) e
      · obtain ⟨s, e, he, hAe⟩ := hform
        exact key s e he hAe
      · refine h π X ξ κ ζπ γ m pre rest ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk
          (Or.inr ⟨p, q, hPp, hpq, ?_, hform⟩)
        rw [e0, heq]

theorem ladderLB_of_leaves76 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest6) (hFSF : FSeedFloor2) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves75 hI hD hS hSA hSD (fSeedFloor_of hFSF) hSI hFS hFL hFM

end RTKA.Fund
