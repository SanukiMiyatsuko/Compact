import Compact.FS.LadKeepFr10

/-! 極限の引数：素の近似の 0 番目は、最後の加数の外にある `X` の前線（`π` について）の点より大きい。 -/

namespace RTKA.Fund

open Tm W

theorem keep_of_lt {X L x : Tm} {H : List Tm} (hXF : WNF X) (hX : summands X = H ++ [L]) (hLF : WNF L)
    (hxF : WNF x) (hxL : Lt x L) :
    ∀ s hd r, s ∈ summands (ofSummands H) → summands x = hd :: r → leB hd s = true := by
  have hXN : NFL (H ++ [L]) := by rw [← hX]; exact nfl_summands hXF
  have hHs : summands (ofSummands H) = H :=
    summands_ofSummands H fun s hs => (summands_WNF _ hXF s (by rw [hX]; simp [hs])).2
  intro s hd r hs hsr
  rw [hHs] at hs
  have hsX : s ∈ summands X := by rw [hX]; simp [hs]
  have hsF := (summands_WNF _ hXF s hsX).1
  have hdm : hd ∈ summands x := by rw [hsr]; simp
  have hdF := (summands_WNF _ hxF hd hdm).1
  have hps : Le L s := le_of_ne_gtY hLF hsF (le_of_nfl_append (rest := []) hXN s hs)
  have hdp : Lt hd L := lt_of_le_of_ltY hdF hxF hLF (summand_le hxF hdm) hxL
  exact le_leB (Or.inr (lt_of_lt_of_leY hdF hLF hsF hdp hps))

/-- 極限の引数：`X` の前線の点が最後の加数の前線になければ、素の近似の 0 番目より小さい -/
theorem plain_gt {π X p : Tm} (hRF : WNF (.Psi .zero π X)) (hX0 : X ≠ .zero) (hs : ¬ isSucc X = true)
    (hdω : dom (lastT (info X).sums) = .omega)
    (hp : p ∈ fr π X) (hpL : p ∉ fr π (lastT (info X).sums)) :
    Lt p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
      .none).first := by
  have hXF := hRF.psi.aF
  have hπF := hRF.psi.piF
  cases hmk : mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero with
  | none => exact absurd hmk (mkApp_plain_ne_none hXF hX0 hRF.psi π _)
  | some s0 =>
  simp only [Option.getD_some]
  obtain ⟨hfF, -⟩ := plain_first_wnf hRF hX0 hs hmk
  obtain ⟨pre, hpre⟩ : ∃ pre, pre = preT (info X).sums := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = lastT (info X).sums := ⟨_, rfl⟩
  have hr : lastS (info X).sums = (info L).seq := by rw [hL]; exact lastS_coh (coh_sums X)
  have hsum : summands X = pre ++ [L] := by rw [hpre, hL]; exact summands_pre_last hX0
  rw [← hpre, ← hL, hr] at hmk
  rw [← hL] at hdω hpL
  have hLm : L ∈ summands X := by rw [hsum]; simp
  obtain ⟨hLF, -⟩ := summands_WNF _ hXF L hLm
  have hR1 : L ≠ .one := fun e => by subst e; simp [dom, info, SeqD.dom] at hdω
  obtain ⟨c, i, hcF, hc⟩ := mkApp_plain_form hRF hsum hR1 0 (by omega) hmk
  have hLI := (seqI_dom_nat hLF hdω).1.good
  have hrd : (info L).seq.dom = .omega := hdω
  have hnb : ∀ σ, (info L).seq.dom ≠ .big σ := fun σ e => by rw [hrd] at e; cases e
  have hd0 : s0.dom = .omega := by
    rw [hc, shiftN_dom]; simp [shiftN, SeqD.dom, hrd]
  have hxF := (hLI i).1
  have hcx : WNF (oadd c ((info L).seq.nat i)) := wnf_oadd hcF hxF
  have hfirst : s0.first = .Psi .zero π (oadd (ofSummands pre) (oadd c ((info L).seq.nat i))) := by
    rw [first_of_nat hd0, hc, shiftN_nat, Nat.zero_add]
    show (SeqD.app π (.psi0 π) pre L (shiftN 0 (info L).seq) .zero c).nat i = _
    rw [show shiftN 0 (info L).seq = (info L).seq from rfl, app_nat_of_not_big hnb]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum (oadd c ((info L).seq.nat i)) .zero)) = _
    rw [nsum_zero _ hcx]
  rw [hfirst] at hfF ⊢
  have hXN : NFL (pre ++ [L]) := by rw [← hsum]; exact nfl_summands hXF
  have hpreF : WNF (ofSummands pre) := wnf_ofSummands (nfl_append_left hXN)
  have hpreS : summands (ofSummands pre) = pre :=
    summands_ofSummands pre fun x hx => (hXN.1 x (List.mem_append_left _ hx)).2
  -- 調整 `c` の加数は π の引数の下限の加数（`pre` の後ろ）
  have hkc : ∀ s' u, s' ∈ pre → u ∈ summands c → leB u s' = true := fun s' u hs' hu => by
    by_cases hc0 : c = .zero
    · subst hc0; simp [summands] at hu
    obtain ⟨r, T, k, hr', hsr, hck⟩ := mkApp_omega_adj hRF hsum hdω 0 (by omega) hmk (i := i) hc hc0
    have hrF : WNF r := wnf_argR hπF hr'
    have hrN := nfl_summands hrF
    rw [hsr] at hrN
    rw [hck, summands_ofSummands _ fun x hx =>
      (hrN.1 x (List.mem_append_right _ (List.mem_of_mem_take hx))).2] at hu
    exact leB_of_nfl_tail hrN (List.mem_of_mem_take hu) hs'
  have hkeepx := keep_of_lt hXF hsum hLF hxF (hLI i).2.1
  have hkeep : ∀ s' hd r', s' ∈ summands (ofSummands pre) →
      summands (oadd c ((info L).seq.nat i)) = hd :: r' → leB hd s' = true := by
    intro s' hd r' hs' hsum'
    have hs'' := hs'
    rw [hpreS] at hs''
    cases hxs : summands ((info L).seq.nat i) with
    | nil =>
      rw [eq_zero_of_summands_nil hxs, oadd_zero] at hsum'
      exact hkc s' hd hs'' (by rw [hsum']; simp)
    | cons h0 t0 =>
      rw [summands_oadd hxs (fun x hx => (summands_WNF _ hcF x hx).2)
        (fun x hx => (summands_WNF _ hxF x hx).2)] at hsum'
      cases htw : (summands c).takeWhile (fun s => leB h0 s) with
      | nil =>
        rw [htw, List.nil_append, hxs] at hsum'
        rw [← (List.cons.inj hsum').1]
        exact hkeepx s' h0 t0 hs' hxs
      | cons a t =>
        rw [htw, List.cons_append] at hsum'
        rw [← (List.cons.inj hsum').1]
        have ha : a ∈ summands c := (List.takeWhile_sublist _).subset (by rw [htw]; simp)
        exact hkc s' a hs'' ha
  obtain ⟨s, hs', hps⟩ := (mem_fr_iff hXF).mp hp
  rw [hsum] at hs'
  rcases List.mem_append.mp hs' with hs' | hs'
  · have hpre' : p ∈ fr π (ofSummands pre) := by
      rw [fr_ofSummands, List.mem_flatMap]; exact ⟨s, hs', hps⟩
    exact FWOrder.k2 hfF p (fr_oadd_of_left hpreF hcx hkeep hpre')
  · rw [List.mem_singleton] at hs'; subst hs'; exact absurd hps hpL

/-- 葉：`LostFrPsiRest20` で、極限の引数では最後の加数が対角化型か、種が素の近似の 0 番目以上で最後の加数の前線にある -/
def LostFrPsiRest21 : Prop :=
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
      (∃ σ, dom (lastT (info q).sums) = .big σ) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.xi j) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .one).first = true ∧
        dom (lastT (info q).sums) = .omega ∧ p ∈ fr (.K j) (lastT (info q).sums)) →
    (isSucc X = true → validR π (pred X) = false → ∀ ζ κ γ, π = .Psi ζ κ γ → ζ ≠ .one → ¬ isSucc ζ = true →
      (∃ σ, dom (lastT (info ζ).sums) = .big σ) ∨ ∃ p, maxL (frB π π) = some p ∧
        ¬ ltB p (SeqD.app π (.idx κ γ) (preT (info ζ).sums) (lastT (info ζ).sums) (lastS (info ζ).sums) .zero .zero).first = true ∧
        dom (lastT (info ζ).sums) = .omega ∧ p ∈ fr κ (lastT (info ζ).sums)) →
    (¬ isSucc X = true → (∃ σ, dom (lastT (info X).sums) = .big σ) ∨ ∃ p, maxL (frB π X) = some p ∧
      ¬ ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD
        .none).first = true ∧ dom (lastT (info X).sums) = .omega ∧ p ∈ fr π (lastT (info X).sums)) →
    KeptOr m π X

theorem rest20_of_rest21 (h : LostFrPsiRest21) : LostFrPsiRest20 := by
  intro m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8
  refine h m π X hm hRF hd hX hRK hR0 h1 h2 h3 h4 h5 h6 h7 h8 fun hs => ?_
  by_cases hb : ∃ σ, dom (lastT (info X).sums) = .big σ
  · exact Or.inl hb
  right
  have hXF := hRF.psi.aF
  have hdω := dom_last_omega hXF hX hs hb
  have hlast : lastS (info X).sums = (info (lastT (info X).sums)).seq := lastS_coh (coh_sums X)
  have hsum := summands_pre_last hX
  have hplain : (info (.Psi .zero π X)).seq ≠
      (mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums) .zero .zero).getD .none := by
    rw [hlast]; exact h1 _ _ hsum hdω
  have e : (info (.Psi .zero π X)).seq = limitSeq π (info π).fam π X (info X).sums none := by
    rw [info_seq_psi0, cs_lim hRF hX hs]
  unfold limitSeq at e
  dsimp only at e
  have hmo : ∀ q : Option Tm, maxOpt none q = q := fun q => by cases q <;> rfl
  rw [hmo] at e
  cases hP : maxL (frB π X) with
  | none => rw [hP] at e; exact absurd e hplain
  | some p =>
    rw [hP] at e
    dsimp only at e
    by_cases hl : ltB p ((mkApp π (.psi0 π) (preT (info X).sums) (lastT (info X).sums) (lastS (info X).sums)
        .zero .zero).getD .none).first = true
    · rw [if_pos hl] at e; exact absurd e hplain
    refine ⟨p, rfl, hl, hdω, Classical.byContradiction fun hpL => hl ?_⟩
    have hpX : p ∈ fr π X := by
      have := maxL_mem hP
      rwa [frB_eq_fr] at this
    exact ltB_iff.mpr (plain_gt hRF hX hs hdω hpX hpL)

theorem ladderLB_of_leaves132 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hSI : SuccIdxRest14)
    (hFL : FloorXiLimRest14) (hLP : LostFrPsiRest21) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves131 hI hD hS hSA hSD hSI hFL (rest20_of_rest21 hLP) hFM

end RTKA.Fund
