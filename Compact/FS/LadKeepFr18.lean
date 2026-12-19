import Compact.FS.LadKeepFr17

/-! 極限の引数で種 `p` が最後の加数 `L` の真の前線にあるとき、種の挿入は種つきの近似になる。 -/

namespace RTKA.Fund

open Tm W

theorem takeWhile_all' {α : Type} (P : α → Bool) : ∀ (l : List α), (∀ x, x ∈ l → P x = true) → l.takeWhile P = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons, if_pos (h a (by simp))]
    rw [takeWhile_all' P l (fun x hx => h x (by simp [hx]))]

/-- 全ての加数が `th` より大きければ、分割は最後の加数 -/
theorem splitGtD_all {th : Tm} {xs : DL} (hne : xs ≠ []) (h : ∀ x, x ∈ xs → ltB th x.1 = true) :
    splitGtD th xs = some (preT xs, lastT xs, lastS xs) := by
  unfold splitGtD
  rw [takeWhile_all' _ xs (fun x hx => h x hx)]
  obtain ⟨a, ha⟩ : ∃ a, xs.getLast? = some a := Option.isSome_iff_exists.mp (by
    cases e : xs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp e) hne
    | some _ => rfl)
  rw [ha]
  simp [preT, lastT, lastS, ha]

/-- `π` の前線の点 `p`（`K_m` 以上）の `K_m` の前線は、`x` の `K_m` の前線 -/
theorem fr_trans_K {m : Nat} {π : Tm} (hm : 1 ≤ m) (hπF : WNF π) (hKπ : Le (.K m) π) :
    ∀ {x p f : Tm}, WNF x → p ∈ fr π x → f ∈ fr (.K m) p → f ∈ fr (.K m) x
  | .zero, _, _, _, h, _ | .one, _, _, _, h, _ | .K _, _, _, _, h, _ => by simp [fr] at h
  | .plus a b, p, f, hx, h, hf => by
    obtain ⟨ha, hb, -, -⟩ := hx.plus
    rw [fr, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (fr_trans_K hm hπF hKπ ha h hf)
    · exact Or.inr (fr_trans_K hm hπF hKπ hb h hf)
  | .Om a, p, f, hx, h, hf => by
    rw [fr] at h ⊢
    exact fr_trans_K hm hπF hKπ hx.om.1 h hf
  | .Xi j a, p, f, hx, h, hf => by
    by_cases hl : Lt (.Xi j a) π
    · rw [fr, if_pos hl, List.mem_singleton] at h
      subst h; exact hf
    · rw [fr, if_neg hl] at h
      have hK : ¬ Lt (.Xi j a) (.K m) := fun h' => hl (lt_of_lt_of_leY hx (WNF.K' hm) hπF h' hKπ)
      rw [fr, if_neg hK]
      exact fr_trans_K hm hπF hKπ hx.xi.2.1 h hf
  | .Psi s q a, p, f, hx, h, hf => by
    by_cases hl : Lt (.Psi s q a) π
    · rw [fr, if_pos hl, List.mem_singleton] at h
      subst h; exact hf
    · rw [fr, if_neg hl] at h
      have hK : ¬ Lt (.Psi s q a) (.K m) := fun h' => hl (lt_of_lt_of_leY hx (WNF.K' hm) hπF h' hKπ)
      rw [fr, if_neg hK]
      have hP := hx.psi
      simp only [List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (fr_trans_K hm hπF hKπ hP.xiF h hf))
      · exact Or.inl (Or.inr (fr_trans_K hm hπF hKπ hP.piF h hf))
      · exact Or.inr (fr_trans_K hm hπF hKπ hP.aF h hf)

/-- 最後の加数の共終数が ω の、種 `P` つきの `mkApp`：調整は 0 か、`π` の引数の下限の後ろ `rt` の接頭辞か `rt + 1` -/
theorem mkApp_omega_seed {π L P : Tm} {pre : List Tm} {r s : SeqD} (hπF : WNF π) (hLF : WNF L)
    (hrd : r.dom = .omega) (h : mkApp π (.psi0 π) pre L r P .zero = some s) :
    ∃ c, s = .app π (.psi0 π) pre L r P c ∧ (c = .zero ∨ ∃ q rt, argR? π = some q ∧
      summands q = pre ++ summands rt ∧ WNF rt ∧ Lt rt L ∧
      ((∃ k, c = ofSummands ((summands rt).take k)) ∨ c = sc rt)) := by
  have hk0 : kAdj π π (.psi0 π) pre L r = .zero := by unfold kAdj; rw [hrd]
  have hcs : ∀ k, canonSecondValid π π (.psi0 π) pre L r P k = false := by
    intro k; unfold canonSecondValid; rw [hrd]
  unfold mkApp at h
  rw [show (Gen.psi0 π).tgt? = some π from rfl] at h
  dsimp only at h
  split at h
  · cases h
  rw [hk0] at h
  cases htl : tailRaw (argR? π) pre with
  | none =>
    rw [htl] at h
    exact ⟨.zero, (Option.some.inj h).symm, Or.inl rfl⟩
  | some rt =>
    rw [htl] at h
    dsimp only at h
    obtain ⟨q, hq, hsq, hrtF⟩ := tailRaw_some hπF htl
    by_cases hle : leB L rt = true
    · rw [ite_eq_left hle] at h; cases h
    rw [ite_eq_right hle] at h
    have hrtL : Lt rt L := by
      apply lt_of_gtY hLF hrtF
      rw [leB_iff] at hle
      simpa using hle
    split at h
    · exact ⟨.zero, (Option.some.inj h).symm, Or.inl rfl⟩
    rw [hcs] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    refine ⟨_, h.symm, Or.inr ⟨q, rt, hq, hsq, hrtF, hrtL, ?_⟩⟩
    rw [oadd_zero]
    rcases adjC_spec2 π (fun c => combine (.psi0 π) pre (oadd c .zero) P r.first) rt with ⟨k, hk⟩ | ⟨hk, -⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr hk

/-- `mkApp` の調整の性質：標準形で `L` 未満、前線は `π` の前線 -/
theorem adj_props {m : Nat} {π L c q rt : Tm} {pre : List Tm} (hπF : WNF π) (hπK : ¬ Lt π (.K m))
    (hLF : WNF L) (hLp : isPrincipal L = true) (hL1 : L ≠ .one) (hq : argR? π = some q)
    (hsq : summands q = pre ++ summands rt) (hrtF : WNF rt) (hrtL : Lt rt L)
    (hc : (∃ k, c = ofSummands ((summands rt).take k)) ∨ c = sc rt) :
    WNF c ∧ Lt c L ∧ ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π := by
  have hqF : WNF q := by
    cases π with
    | Xi _ q' => simp [argR?] at hq; subst hq; exact hπF.xi.2.1
    | Psi _ _ γ => simp [argR?] at hq; subst hq; exact hπF.psi.aF
    | _ => simp [argR?] at hq
  have hrtq : ∀ f, f ∈ fr (.K m) rt → f ∈ fr (.K m) π := by
    intro f hf
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hrtF).mp hf
    have hfq : f ∈ fr (.K m) q := (mem_fr_iff hqF).mpr ⟨s, by rw [hsq]; exact List.mem_append_right _ hs, hfs⟩
    cases π with
    | Xi _ q' => simp [argR?] at hq; subst hq; rw [fr, if_neg hπK]; exact hfq
    | Psi _ _ γ => simp [argR?] at hq; subst hq; rw [fr, if_neg hπK]; simp [hfq]
    | _ => simp [argR?] at hq
  rcases hc with ⟨k, rfl⟩ | rfl
  · have hN := nfl_summands hrtF
    obtain ⟨hT, hle⟩ := ofSummands_take_le hN k
    rw [ofSummands_summands rt hrtF] at hle
    have hcF := wnf_ofSummands hT
    refine ⟨hcF, lt_of_le_of_ltY hcF hrtF hLF hle hrtL, fun f hf => hrtq f ?_⟩
    obtain ⟨s, hs, hfs⟩ := (mem_fr_iff hcF).mp hf
    rw [summands_ofSummands _ (nfl_principal hT)] at hs
    exact (mem_fr_iff hrtF).mpr ⟨s, List.mem_of_mem_take hs, hfs⟩
  · refine ⟨succT_WNF hrtF, succT_lt_prin hLp hL1 hLF hrtF hrtL, fun f hf => hrtq f ?_⟩
    rw [sc, fr_succT] at hf; exact hf

def LostFrPsiRest27 : Prop :=
  ∀ (m : Nat) (π X : Tm), 1 ≤ m → WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega → X ≠ .zero →
    ¬ Lt (.Psi .zero π X) (.K m) → ¬ Lt ((info (.Psi .zero π X)).seq.nat 0) (.K m) →
    (∀ pre L, summands X = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ (mkApp π (.psi0 π) pre L (info L).seq .zero .zero).getD .none) →
    (∀ j q pre L, π = .Xi j q → X = succT q → summands q = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.xi j) pre L (info L).seq .zero .one) →
    (∀ ζ κ γ pre L, π = .Psi ζ κ γ → X = succT γ → summands ζ = pre ++ [L] → dom L = .omega →
      (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) pre L (info L).seq .zero .zero) →
    (isSucc X = true → validR π (pred X) = true → ∃ z, WNF (.Psi z π (pred X)) ∧
      DiagRes π (.Psi z π (pred X)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q →
      (q ≠ .one ∧ ¬ isSucc q = true) ∨ DiagRes π (.Xi j (pred q)) (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ →
      (ζ ≠ .one ∧ ¬ isSucc ζ = true) ∨ ∃ x, WNF x ∧
        ((ζ = .one ∧ x = .Psi .zero κ γ) ∨ (ζ ≠ .one ∧ isSucc ζ = true ∧ x = .Psi (pred ζ) κ γ)) ∧
        DiagRes π x (info (.Psi .zero π X)).seq) →
    (isSucc X = true → validR π (pred X) = false → ∀ j q, π = .Xi j q → q ≠ .one → ¬ isSucc q = true →
      ((∃ σ, dom (lastT (info q).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.xi j) (preT (info q).sums) (lastT (info q).sums)
          (lastS (info q).sums) .zero .one) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      ((∃ σ, dom (lastT (info ζ).sums) = .big σ) ∧ 
        (info (.Psi .zero π X)).seq ≠ .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
    (¬ isSucc X = true → ((∃ σ, dom (lastT (info X).sums) = .big σ) ∧
      ∀ c, WNF c → Lt c (lastT (info X).sums) → (info (.Psi .zero π X)).seq ≠
        .app π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero c) ∨
      ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums) ∧
        (p = lastT (info X).sums ∨ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums)
          (lastS (info X).sums) .zero .zero).getD .none).first = p ∨
         mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero = none)) →
    (∀ pre L c P, summands X = pre ++ [L] → dom L = .omega → WNF c → WNF P → Lt c L → Lt P L →
      (∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π) → (∀ f, f ∈ fr (.K m) P → f ∈ fr (.K m) X) →
      (info (.Psi .zero π X)).seq ≠ .app π (.psi0 π) pre L (info L).seq P c) →
    KeptOr m π X

theorem rest26_of_rest27 (h : LostFrPsiRest27) : LostFrPsiRest26 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 (fun hs => ?_) h10
  rcases h9 hs with hb | ⟨p, hP, hl, hdω, hpL⟩
  · exact Or.inl hb
  refine Or.inr ⟨p, hP, hl, hdω, hpL, ?_⟩
  apply Classical.byContradiction
  intro hn
  have hpe : p ≠ lastT (info X).sums := fun e => hn (Or.inl e)
  have hfe : ¬ ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
      .none).first = p := fun e => hn (Or.inr (Or.inl e))
  obtain ⟨s, hmk⟩ : ∃ s, mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums)
      p .zero = some s := by
    cases e : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) p .zero with
    | none => exact absurd (Or.inr (Or.inr e)) hn
    | some s => exact ⟨s, rfl⟩
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  have hKF : WNF (.K m) := WNF.K' hm
  have hπK : ¬ Lt π (.K m) := fun h => hRK (lt_transY hRF hπF hKF (lt_psi_targetY hRF) h)
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info X).sums := ⟨_, rfl⟩
  have hrs : lastS (info X).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hX
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hLF, hLp⟩ := summands_WNF _ hXF L hLm
  rw [← hL] at hdω hpL hpe
  have hL1 : L ≠ .one := fun e => by rw [e] at hdω; cases hdω
  have hpX : p ∈ fr π X := by have := maxL_mem hP; rwa [frB_eq_fr] at this
  have hpF : WNF p := WNF.of_mem_subs hXF (fr_spec hpX).1
  -- 種は L 未満
  have hpLt : Lt p L := by
    by_cases hLπ : Lt L π
    · rcases fr_le_of_lt hπF L.size L (Nat.le_refl _) hLF hLπ p hpL with e | h'
      · exact absurd e hpe
      · exact h'
    · exact lt_of_lt_of_leY hpF hπF hLF (fr_spec hpL).2 (le_of_not_ltY hLF hπF hLπ)
  -- 全ての加数は種より大きい
  have hall : ∀ x, x ∈ (info X).sums → ltB p x.1 = true := by
    intro x hx
    have hxm : x.1 ∈ summands X := by rw [← info_sums_fst X]; exact List.mem_map_of_mem hx
    have hxF := (summands_WNF _ hXF x.1 hxm).1
    rw [hsum] at hxm
    rcases List.mem_append.mp hxm with hxm | hxm
    · have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
      have hle : Le L x.1 := le_of_ne_gtY hLF hxF (le_of_nfl_append (rest := []) hXN x.1 hxm)
      exact ltB_iff.mpr (lt_of_lt_of_leY hpF hLF hxF hpLt hle)
    · rw [List.mem_singleton] at hxm; rw [hxm]; exact ltB_iff.mpr hpLt
  have hne : (info X).sums ≠ [] := by
    intro e
    have := info_sums_fst X
    rw [e] at this
    exact summands_ne_nil hX this.symm
  -- 列は種の挿入の mkApp
  have e : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0, cs_lim hRF hX hs]
  unfold limitSeq at e
  dsimp only at e
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  rw [hmo, hP] at e
  dsimp only at e
  rw [if_neg hl, if_neg hfe] at e
  unfold insertAtL at e
  rw [splitGtD_all hne hall] at e
  dsimp only at e
  have hlL : ltB p (lastT (info X).sums) = true := by rw [← hL]; exact ltB_iff.mpr hpLt
  rw [hlL] at e
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at e
  rw [hmk] at e
  dsimp only at e
  rw [← hpre, ← hL, hrs] at hmk
  have hrd : (info L).seq.dom = .omega := hdω
  obtain ⟨c, hsc, hc⟩ := mkApp_omega_seed hπF hLF hrd hmk
  rw [hsc] at e
  obtain ⟨hcF, hcL, hcπ⟩ : WNF c ∧ Lt c L ∧ ∀ f, f ∈ fr (.K m) c → f ∈ fr (.K m) π := by
    rcases hc with rfl | ⟨q, rt, hq, hsq, hrtF, hrtL, hc⟩
    · exact ⟨WNF.zero, zero_lt (fun e => by rw [e] at hdω; cases hdω), fun f hf => by simp [fr] at hf⟩
    · exact adj_props hπF hπK hLF hLp hL1 hq hsq hrtF hrtL hc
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
  exact h10 pre L c p hsum hdω hcF hpF hcL hpLt hcπ hpXK e

theorem ladderLB_of_leaves139 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest27) (hB : BigKeepRest3) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves138 hI hD hS hSA hSD hSI hFL (rest26_of_rest27 hLP) hB hFM

end RTKA.Fund

