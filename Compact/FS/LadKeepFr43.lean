import Compact.FS.LadKeepFr42

/-! 目標 `Ψ^ζ_κ(γ)`（`ζ` 極限）の前線の最大 `p` を種とする `κ` への挿入：`ζ` の加数はすべて `p`。
挿入は Mahlo の生成（引数は `γ` 全体）か、`p` が `γ` の最後の加数未満の種つき近似（後ろの加数なし）になり、一般形。
残るのは族の閉包・添字の生成の場合だけ。 -/

namespace RTKA.Fund

open Tm W

/-- 目標 `Ψ^ζ_κ(γ)`、`X - 1` 無効：前線の最大を種とするのは `ζ` が極限で `κ` への挿入のときだけ -/
theorem psi_false_cases4 {ζ κ γ X σ : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hs : isSucc X = true)
    (hv : validR (.Psi ζ κ γ) (pred X) = false) (hd : dom (.Psi .zero (.Psi ζ κ γ) X) = .big σ) :
    GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero ∨
      (¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
        ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true ∧
        (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums) ∨
      isSucc ζ = true ∧ (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)) := by
  have hπF := ht.psi.piF
  have hζF : WNF ζ := hπF.psi.xiF
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  have he0 : (info (.Psi .zero (.Psi ζ κ γ) X)).seq =
      mahloSeq κ (info κ).fam (.Psi ζ κ γ) γ (info γ).sums ζ (info ζ).sums (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) := by
    rw [info_seq_psi0, cs_fam ht hs hv, info_fam_psi]; unfold famSeq; rfl
  have hcand : isSucc ζ = true →
      maxO (maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ))) (.Psi (pred ζ) κ γ) = .Psi (pred ζ) κ γ := by
    intro hs'
    cases hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
    | none => rfl
    | some p => simp [maxO, ltB_iff.mpr (maxL_frB_lt_psi_pred hπF hs' hP)]
  have hins : isSucc ζ = true →
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) (.Psi (pred ζ) κ γ) γ (info γ).sums →
      GenForm (.Psi ζ κ γ) X (info (.Psi .zero (.Psi ζ κ γ) X)).seq ∨
      (info (.Psi .zero (.Psi ζ κ γ) X)).seq = .app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums)
        (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero ∨
      (¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
        ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true ∧
        (info (.Psi .zero (.Psi ζ κ γ) X)).seq = insertAtM κ (info κ).fam (.Psi ζ κ γ) p γ (info γ).sums) ∨
      isSucc ζ = true ∧ (info (.Psi .zero (.Psi ζ κ γ) X)).seq = famSeq (info κ).fam (.Psi ζ κ γ) (some (.Psi (pred ζ) κ γ)) := by
    intro hζs he
    have G := insG_psi ht hXe (wnf_psi_pred_of hπF hζs) (fun m f h => fr_pred_of_succ hζF hζs h)
    rcases insMG_cases G he hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨hζs, h⟩))
  by_cases h1 : ζ = .one
  · have hζs : isSucc ζ = true := by rw [h1]; rfl
    have hz : pred ζ = .zero := by rw [h1]; rfl
    have hc := hcand hζs
    rw [hz] at hc
    exact hins hζs (by rw [he0]; unfold mahloSeq; rw [if_pos h1, hc, hz])
  by_cases hζs : isSucc ζ = true
  · have hc := hcand hζs
    cases hsp : splitPosD (.Psi ζ κ γ) (info ζ).sums.dropLast with
    | none => exact hins hζs (by rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hc])
    | some t =>
      obtain ⟨pre, R, r⟩ := t
      cases hm : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r (.Psi (pred ζ) κ γ) .zero with
      | none => exact hins hζs (by rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hc, hm])
      | some s =>
        exact Or.inl (psiIdx_genform ht hXe hζs hsp hm
          (by rw [he0]; unfold mahloSeq; simp [h1, hζs, hsp, hc, hm]) hd)
  · have hs0 := mkApp_idx_zero (Tm.Psi ζ κ γ) κ γ (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) Tm.zero
    have hs1 := mkApp_idx_zero (Tm.Psi ζ κ γ) κ γ (preT (info ζ).sums) (lastT (info ζ).sums)
      (.shift (lastS (info ζ).sums)) Tm.zero
    cases hP : maxL (frB (.Psi ζ κ γ) (.Psi ζ κ γ)) with
    | none =>
      right; left
      rw [he0, hP]; unfold mahloSeq; rw [if_neg h1, if_neg hζs]; simp only [hs0]; rfl
    | some p =>
      by_cases hl : ltB p (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero).first = true
      · right; left
        rw [he0, hP]; unfold mahloSeq; rw [if_neg h1, if_neg hζs]; simp only [hs0, Option.getD]; rw [if_pos hl]
      by_cases hf : (SeqD.app (.Psi ζ κ γ) (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums)
          (lastS (info ζ).sums) .zero .zero).first = p
      · left
        exact psiShift_genform ht hXe (by
          rw [he0, hP]; unfold mahloSeq; rw [if_neg h1, if_neg hζs]; simp only [hs0, hs1, Option.getD]
          rw [if_neg hl, if_pos hf]) hd
      have hpF' := (wnf_of_maxL_frB hπF hP).1
      have hge' : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by
        unfold s0Of; rw [hs0]; exact hl
      have hζ0' : ζ ≠ .zero := by
        intro e0; subst e0
        apply hl
        have hpX : p ∈ fr (.Psi .zero κ γ) (.Psi .zero κ γ) := by have := maxL_mem hP; rwa [frB_eq_fr] at this
        rw [show (SeqD.app (.Psi .zero κ γ) (.idx κ γ) (preT (info .zero).sums) (lastT (info .zero).sums)
            (lastS (info .zero).sums) .zero .zero).first = .Psi .zero κ γ by
          simp [SeqD.first, SeqD.dom, SeqD.nat, info, preT, lastS, combine, Gen.ap, ofSummands, nsum, oadd,
            summands, merge]]
        exact ltB_iff.mpr (fr_spec hpX).2
      have hle'' : ζ ≠ .zero → Le p (lastT (info ζ).sums) := fun hζ0' => by
        have hpL' := psi_seed_from_last ht hζ0' hζs hP hge'
        have hsum' := summands_pre_last hζ0'
        have hLm' : lastT (info ζ).sums ∈ summands ζ := by rw [hsum']; simp
        have hLF' := (summands_WNF _ hζF _ hLm').1
        exact le_last_of_fr hπF hLF' hpF' hpL'
      cases hsp : splitGtD p (info ζ).sums with
      | none =>
        right; right; left
        refine ⟨hζs, hζ0', p, rfl, split_none_all_p hζF hζ0' hpF' (hle'' hζ0') hsp, hge', ?_⟩
        rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        cases hm : mkApp (.Psi ζ κ γ) (.idx κ γ) pre R r p .zero with
        | none =>
          exfalso
          obtain ⟨-, -, -, hpR, -⟩ := split_rest_p hζF hζ0' hpF' (hle'' hζ0') hsp
          rw [mkApp_notgt_some (by rfl) (ltB_iff.mpr hpR)] at hm
          cases hm
        | some s =>
          obtain ⟨e, hPR⟩ := mkApp_noTgt rfl hm
          left
          have hes : (info (.Psi .zero (.Psi ζ κ γ) X)).seq = s := by
            rw [he0, hP]; unfold mahloSeq; simp [h1, hζs, hs0, hl, hf, hsp, hm]
          have hζ0 : ζ ≠ .zero := fun e0 => by subst e0; simp [info, splitGtD] at hsp
          have hpF := (wnf_of_maxL_frB hπF hP).1
          have hge : ¬ ltB p (s0Of (.Psi ζ κ γ) κ γ ζ).first = true := by
            unfold s0Of; rw [hs0]; exact hl
          have hpL := psi_seed_from_last ht hζ0 hζs hP hge
          have hsum := summands_pre_last hζ0
          have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [hsum]; simp
          have hLF := (summands_WNF _ hζF _ hLm).1
          have hle := le_last_of_fr hπF hLF hpF hpL
          obtain ⟨restL, hsumR, hall, hpR, hr'⟩ := split_rest_p hζF hζ0 hpF hle hsp
          subst hr'
          have hRm : R ∈ summands ζ := by rw [hsumR]; simp
          have hRp := (summands_WNF _ hζF _ hRm).2
          have hR0 : R ≠ .zero := fun e => by rw [e] at hRp; cases hRp
          rw [hes, e]
          refine ⟨ζ, pre, R, (info R).seq, restL, p, .zero, _, .idx κ γ, ⟨rfl, fun _ => rfl⟩, hζF, ?_, hsumR,
            ?_, WNF.zero, zero_lt hR0, hpF, hpR, fun _ => rfl, ?_, rfl⟩
          · have := size_le_of_mem_summands ζ R hRm; simp only [Tm.size]; omega
          · intro m _ _ s' hs' f hf
            rw [hall s' hs'] at hf; exact hf
          · intro m f hm1 hLK hf
            have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h =>
              hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
            rcases (mem_fr_psi0_K hLK).mp hf with h | h
            · rcases (mem_fr_psi_K hπK).mp h with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))
            · rw [hXe, fr_succT] at h
              exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi_K hZ).mpr (Or.inr (Or.inr h)))

/-- `p` が最後の加数未満なら、分割の後ろに加数はない -/
theorem split_rest_nil {q p : Tm} (hqF : WNF q) (hq0 : q ≠ .zero) (hpF : WNF p) (hpL : Lt p (lastT (info q).sums))
    {pre' : List Tm} {R' : Tm} {r' : SeqD} (hsplit : splitGtD p (info q).sums = some (pre', R', r')) :
    summands q = pre' ++ [R'] := by
  obtain ⟨L0, restD, hys, hL0, -, -, hrst⟩ := splitGtD_spec hsplit
  have hsumR : summands q = pre' ++ R' :: restD.map Prod.fst := by
    rw [← info_sums_fst q, hys, ← hL0]; simp
  cases hrd : restD with
  | nil => rw [hsumR, hrd]; rfl
  | cons q' tl =>
    exfalso
    have hq := hrst q' tl hrd
    have hsum := summands_pre_last hq0
    have hXN : NFL (preT (info q).sums ++ [lastT (info q).sums]) := by rw [← hsum]; exact nfl_summands hqF
    have hLm : lastT (info q).sums ∈ summands q := by rw [hsum]; simp
    have hLF := (summands_WNF _ hqF _ hLm).1
    have hqX : q'.1 ∈ summands q := by rw [hsumR, hrd]; simp
    have hqF' := (summands_WNF _ hqF q'.1 hqX).1
    have hle : Le (lastT (info q).sums) q'.1 := by
      rw [hsum] at hqX
      rcases List.mem_append.mp hqX with hx | hx
      · exact le_of_ne_gtY hLF hqF' (le_of_nfl_append (rest := []) hXN _ hx)
      · rw [List.mem_singleton] at hx; rw [hx]; exact Le.refl _
    have : Lt p q'.1 := lt_of_lt_of_leY hpF hLF hqF' hpL hle
    rw [ltB_iff.mpr this] at hq; cases hq

/-- 一般の種 `p`（添字として使える）の挿入の文脈。`Y` の前線は種に入らなくてよい -/
structure InsQ (π X p τ Y : Tm) : Prop where
  ht : WNF (.Psi .zero π X)
  hpF : WNF p
  hτF : WNF τ
  hYF : WNF Y
  hlevτ : lev τ = lev π
  hYs : Y.size < (Tm.Psi .zero π X).size
  hcov : ∀ m f, 1 ≤ m → ¬ Lt (.Psi .zero π X) (.K m) → f ∈ fr (.K m) (.Psi .zero π X) →
    f ∈ fr (.K m) Y ∨ f ∈ fr (.K m) p ∨ f ∈ fr (.K m) τ
  hidx : idxOK τ p = true

theorem seededQ_genform {π X p τ Y σ R : Tm} {pre : List Tm} {r s : SeqD} (G : InsQ π X p τ Y)
    (hpL : Lt p (lastT (info Y).sums))
    (hsp : splitGtD p (info Y).sums = some (pre, R, r))
    (hm : mkApp π (.psi0 τ) pre R r p .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq := by
  have hτF := G.hτF
  have hYF := G.hYF
  have hY0 : Y ≠ .zero := fun e => by subst e; simp [info, splitGtD] at hsp
  obtain ⟨hr, -, hpR⟩ := splitGtD_sums hYF ⟨[], by simp⟩ hsp
  have hsum := split_rest_nil hYF hY0 G.hpF hpL hsp
  have hd' : (info (.Psi .zero π X)).seq.dom = .big σ := hd
  rw [he] at hd' ⊢
  obtain ⟨hrd, hl⟩ := mkApp_dom_big_lt hm hd'
  have hRm : R ∈ summands Y := by rw [hsum]; simp
  obtain ⟨hRF, hRp⟩ := summands_WNF _ hYF _ hRm
  subst hr
  have hR1 : R ≠ .one := fun e => by
    have := one_lt_of_big hRF hrd; rw [e] at this; exact Lt.irrefl _ this
  obtain ⟨c, rfl, hcF, hcL⟩ := mkApp_big_lt rfl hτF hRF hRp hR1 hrd hl hm
  refine ⟨Y, pre, R, (info R).seq, [], _, c, π, .psi0 τ, ⟨rfl, fun _ => rfl⟩, hYF, ?_, hsum,
    ?_, hcF, hcL, G.hpF, hpR, fun _ => G.hlevτ, ?_, rfl⟩
  · have := size_le_of_mem_summands Y R hRm; have := G.hYs; omega
  · intro _ _ _ _ h; cases h
  · intro m f hm1 hLK hf
    rcases G.hcov m f hm1 hLK hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun Z hZ => (mem_fr_psi0_K hZ).mpr (Or.inl h))

theorem deadMahloQ_genform {π X p τ Y σ : Tm} {s : SeqD} (G : InsQ π X p τ Y) (hY0 : Y ≠ .zero)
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

/-- 塞がった挿入：Mahlo の生成は一般形、残りは族の閉包か添字の生成 -/
theorem deadMQ_cases {π X p τ Y σ : Tm} (G : InsQ π X p τ Y)
    (he : (info (.Psi .zero π X)).seq = deadSeqM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p) ∨
      ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx τ (pred Y)) pre R r p .zero := by
  have hi := G.hidx
  cases hdom : (lastS (info Y).sums).dom with
  | one =>
    by_cases hc : (leB τ (mOfT τ) && leB τ (pred Y) && validR τ (pred Y)) = true
    · cases hsp : splitGtD p (info τ).fam.mdl with
      | none => right; left; rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]
      | some t =>
        obtain ⟨pre, R, r⟩ := t
        right; right
        exact ⟨pre, R, r, by rw [he]; unfold deadSeqM; simp [hi, hdom, hc, hsp]⟩
    · right; left; rw [he]; unfold deadSeqM; simp [hi, hdom, hc]
  | zero | omega | big _ =>
    all_goals
    cases hm : mkApp π (.mahlo p τ) (preT (info Y).sums) (lastT (info Y).sums)
        (lastS (info Y).sums) .zero .zero with
    | none => right; left; rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
    | some s =>
      left
      have he' : (info (.Psi .zero π X)).seq = s := by rw [he]; unfold deadSeqM; simp [hi, hdom, hm]
      have hY0 : Y ≠ .zero := by
        intro e
        have hd' : (info (.Psi .zero π X)).seq.dom = _ := hd
        rw [he'] at hd'
        have := (mkApp_dom_big_lt hm hd').1
        rw [e] at this; simp [info, lastS, SeqD.dom] at this
      exact deadMahloQ_genform G hY0 hm he' hd

theorem insMQ_cases {π X p τ Y σ : Tm} (G : InsQ π X p τ Y)
    (he : (info (.Psi .zero π X)).seq = insertAtM τ (info τ).fam π p Y (info Y).sums)
    (hd : dom (.Psi .zero π X) = .big σ) :
    GenForm π X (info (.Psi .zero π X)).seq ∨
      (info (.Psi .zero π X)).seq = famSeq (info τ).fam π (some p) ∨
      ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx τ (pred Y)) pre R r p .zero := by
  cases hsp : splitGtD p (info Y).sums with
  | none => right; left; rw [he]; unfold insertAtM; simp [hsp]
  | some t =>
    obtain ⟨pre, R, r⟩ := t
    by_cases hc : (!ltB p (lastT (info Y).sums) && idxOK τ p) = true
    · exact deadMQ_cases G (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_pos hc]) hd
    cases hm : mkApp π (.psi0 τ) pre R r p .zero with
    | none => exact deadMQ_cases G (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd
    | some s =>
      left
      have hpL : ltB p (lastT (info Y).sums) = true := by
        rw [G.hidx] at hc; simpa using hc
      exact seededQ_genform G (ltB_iff.mp hpL) hsp hm
        (by rw [he]; unfold insertAtM; simp only [hsp]; rw [if_neg hc, hm]) hd

theorem insQ_psi {ζ κ γ X p : Tm} (ht : WNF (.Psi .zero (.Psi ζ κ γ) X)) (hXe : X = succT γ)
    (hζ0 : ζ ≠ .zero) (hall : ∀ s, s ∈ summands ζ → s = p) :
    InsQ (.Psi ζ κ γ) X p κ γ := by
  have hπF := ht.psi.piF
  have hP := hπF.psi
  have hζF := hP.xiF
  have hpm : p ∈ summands ζ := by
    have hsum := summands_pre_last hζ0
    have hLm : lastT (info ζ).sums ∈ summands ζ := by rw [hsum]; simp
    rw [← hall _ hLm]; exact hLm
  have hpF := (summands_WNF _ hζF _ hpm).1
  have hmF : WNF (mi κ) := wnf_mi hP.piF hP.tgt
  refine ⟨ht, hpF, hP.piF, hP.aF, rfl, by simp only [Tm.size]; omega, ?_, ?_⟩
  · intro m f hm1 hLK hf
    have hπK : ¬ Lt (.Psi ζ κ γ) (.K m) := fun h => hLK (lt_transY ht hπF (WNF.K' hm1) (lt_psi_targetY ht) h)
    rcases (mem_fr_psi0_K hLK).mp hf with h | h
    · rcases (mem_fr_psi_K hπK).mp h with h | h | h
      · obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hζF).mp h
        rw [hall s hs'] at hfs
        exact Or.inr (Or.inl hfs)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rw [hXe, fr_succT] at h; exact Or.inl h
  · unfold idxOK
    rw [mOfT_tgt hP.tgt]
    have hlt : Lt p (mi κ) := lt_of_le_of_ltY hpF hζF hmF (summand_le hζF hpm) hP.mlt
    simp [ltB_iff.mpr hlt, inC_of_mem_summands hζF hP.mC hpm]

theorem psi_hyp6 {π X : Tm} (h3 : ∀ ζ κ γ, π = .Psi ζ κ γ → X = succT γ → (info (.Psi .zero π X)).seq ≠
      .app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero)
    (hg : ¬ GenForm π X (info (.Psi .zero π X)).seq) :
    ∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∨
            ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ (pred γ)) pre R r p .zero) := by
  intro ζ κ γ e hs hv ht ⟨σ, hd⟩
  subst e
  have hpe : pred X = γ := pred_eq_arg ht hs hv rfl
  have hXe : X = succT γ := by rw [← hpe, succT_pred ht.psi.aF hs]
  rcases psi_false_cases4 ht hs hv hd with g | pl | ⟨hζs, hζ0, p, hP, hall, -, he⟩ | ⟨hζs, hf⟩
  · exact absurd g hg
  · exact absurd pl (h3 ζ κ γ rfl hXe)
  · refine ⟨hζs, hζ0, p, hP, hall, ?_⟩
    rcases insMQ_cases (insQ_psi ht hXe hζ0 hall) he hd with g | f | i
    · exact absurd g hg
    · exact Or.inl f
    · exact Or.inr i
  · exact (famL5' ht hs hv hd hζs hf hg).elim

/-- 葉：`BigKeepRest18` で、`κ` への挿入の Mahlo の生成・種つき近似の場合はない（`ζ` の加数はすべて種） -/
def BigKeepRest19 : Prop :=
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
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∨
            ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ (pred γ)) pre R r p .zero)) →
    BigKeepAt (.Psi .zero π X)

/-- 葉：`BigKeepKRest16` で、同上 -/
def BigKeepKRest17 : Prop :=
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
      ∃ p, maxL (frB π X) = some p ∧ (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some p)) →
    (isSucc X = true → validR π (pred X) = true → WNF (.Psi .zero π X) → (∃ σ, dom (.Psi .zero π X) = .big σ) →
      (∃ ceil pre R r P c, (info (.Psi .zero π X)).seq = .app ceil (.idx π (pred X)) pre R r P c) ∨
        False) →
    (∀ ζ κ γ, π = .Psi ζ κ γ → isSucc X = true → validR π (pred X) = false → WNF (.Psi .zero π X) →
      (∃ σ, dom (.Psi .zero π X) = .big σ) →
        ¬ isSucc ζ = true ∧ ζ ≠ .zero ∧ ∃ p, maxL (frB π π) = some p ∧ (∀ s, s ∈ summands ζ → s = p) ∧
          ((info (.Psi .zero π X)).seq = famSeq (info κ).fam π (some p) ∨
            ∃ pre R r, (info (.Psi .zero π X)).seq = .app π (.idx κ (pred γ)) pre R r p .zero)) →
    BigKeepKAt (.Psi .zero π X)

theorem bigKeepRest18_of_19 (h : BigKeepRest19) : BigKeepRest18 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp6 h3 h7)

theorem bigKeepKRest16_of_17 (h : BigKeepKRest17) : BigKeepKRest16 := by
  intro π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 _
  exact h π X hIH h1 h2 h3 h4 h5 h6 h7 h8 h9 (psi_hyp6 h3 h7)

theorem ladderLB_of_leaves163 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest35) (hB : BigKeepRest19) (hBK : BigKeepKRest17)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves162 hI hD hS hSA hSD hSI hFL hLP (bigKeepRest18_of_19 hB) (bigKeepKRest16_of_17 hBK) hFM

end RTKA.Fund
