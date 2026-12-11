import Compact.FS.LadSeedGen

/-! 種つきの対角化の列の区間の下界。

* 目標そのものへの種つきの対角化（`lbi_diag_seed_in`、Mahlo 添字のない目標）：後者の引数 `X`、種
  `P = Ψ^0_π(X - 1)`、`X - 1` の加数は `pre ++ π :: rest`。列は `t[0] = Ψ^0_π(pre ⊕ (P + b))`（`b = base π`）、
  `t[n+1] = Ψ^0_π(pre ⊕ t[n])`。`n = 0` は引数の段の `lbi_seed_head`（種の厳密な戻り `seed_return_mi1`）、
  `n ≥ 1` は塔と同じ帰納法。
* `argR_lt_seed`：種つきの近似 `pre ⊕ (x # P)` は目標の引数の下限を越える（`mkApp` に調整が入らない）。
* `succApp_self`・`succAppCase_of`：`SuccAppCase` のうち `mi π = 1` で種より大きい最後の加数が目標そのものの
  場合を示し、残りを `SuccAppRest` とする。 -/

namespace RTKA.Fund

open Tm W

/-- 目標そのものへの種つきの対角化（後者の種、Mahlo 添字のない目標、調整なし）の列の区間の下界 -/
theorem lbi_diag_seed_in {π X : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    (hs : isSucc X = true) (hP : WNF (.Psi .zero π (pred X))) (hmi : mi π = .one)
    {pre rest : List Tm} (hsumY : summands (pred X) = pre ++ π :: rest)
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq (.Psi .zero π (pred X)) .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hπp : isPrincipal π = true := hπt.principal
  have hr := info_tgt_reg hπt
  have hdπ : (info π).seq.dom = .big π := by rw [hr]; rfl
  obtain ⟨hRU, -⟩ := seqI_dom_big hπF hdπ
  have hRG : BigGap π π (info π).seq := by
    have h := seqI_all π hπF
    unfold SeqI at h
    rw [hdπ] at h
    exact h.2.1 hπp
  have hπ0 : Lt .zero π := zero_lt hπt.ne_zero
  have hPπ : Lt (.Psi .zero π (pred X)) π := lt_psi_targetY hP
  have H : DiagHyp .zero π (pred X) .zero (.Psi .zero π (pred X)) pre rest π (info π).seq :=
    { ht := hP, hsum := hsumY, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := hP, hQR := hPπ, hQσ := hPπ,
      hI := IdxHyp.zero hP, hξ := zero_le _ }
  have hlt : ltB π π = false := by simp [ltB, cmp_self]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      gamT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) (n + 1) := by
    intro n
    rw [he]
    exact app_nat_in (genPsi0 π) H hdπ hlt n
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  have hN : NFL (pre ++ π :: rest) := hsumY ▸ nfl_summands hYF
  have hpreN := nfl_append_left hN
  have hxF : ∀ n, WNF (xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) n) :=
    fun n => (H.tower n).2.2.hx
  have hT : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) n)) := by
    intro n
    rw [hnat, gamT_succ]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF n)]
  have htF : ∀ n, WNF ((info (.Psi .zero π X)).seq.nat n) := fun n => (hG n).1
  have htπ : ∀ n, Lt ((info (.Psi .zero π X)).seq.nat n) π := fun n =>
    lt_transY (htF n) ht hπF (hG n).2.1 (lt_psi_targetY ht)
  have htp : ∀ n, isPrincipal ((info (.Psi .zero π X)).seq.nat n) = true := fun n => by rw [hT n]; rfl
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
  have hbp : isPrincipal (base π) = true := by rw [hbe]; rfl
  have hbF' : WNF (base π) := by rw [hbe]; exact hbF
  have hpreπ : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u π → Le u s := fun s hs' u huF hu => by
    have hsF := (hpreN.1 s hs').1
    have h1 : Le π s := le_of_ne_gtY hπF hsF (le_of_nfl_append hN s hs')
    exact Or.inr (lt_of_lt_of_leY huF hπF hsF hu h1)
  have hbP : Lt (base π) (.Psi .zero π (pred X)) :=
    base_lt_psi_of_mem hP (by rw [hsumY]; exact List.mem_append_right _ List.mem_cons_self)
  have hns : nsum (base π) (.Psi .zero π (pred X)) = oadd (.Psi .zero π (pred X)) (base π) :=
    nsum_eq_oadd_of_lt hbF' hP rfl fun u hu => by
      rw [summands_principal hbp, List.mem_singleton] at hu
      rw [hu]
      exact hbP
  have hbig : ∀ ξ, (info π).seq.big ξ = oadd (base π) ξ := fun ξ => by rw [hr]; rfl
  have hx0 : xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) 0 =
      oadd (.Psi .zero π (pred X)) (base π) := by
    show nsum ((info π).seq.big .zero) (.Psi .zero π (pred X)) = _
    rw [hbig, oadd_zero, hns]
  have hPbF := wnf_oadd hP hbF'
  -- `P < t[0]`
  have hPt0 : Lt (.Psi .zero π (pred X)) ((info (.Psi .zero π X)).seq.nat 0) := by
    have hy := htF 0
    rw [hT 0, hx0] at hy ⊢
    refine FWOrder.k2 hy _ (fr_oadd_of_right (wnf_ofSummands hpreN) hPbF ?_)
    refine (mem_fr_iff hPbF).mpr ⟨_, ?_, mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPπ⟩
    rw [show oadd (Tm.Psi .zero π (pred X)) (base π) = oadd (ofSummands [.Psi .zero π (pred X)]) (base π) from rfl,
      summands_oadd_le (nfl_of_wnf_principal hP rfl) hbF' fun s hs' u hu => by
        rw [List.mem_singleton] at hs'
        rw [summands_principal hbp, List.mem_singleton] at hu
        rw [hs', hu]
        exact Or.inr hbP]
    simp
  have hPt : ∀ k, Lt (.Psi .zero π (pred X)) ((info (.Psi .zero π X)).seq.nat k) := by
    intro k
    induction k with
    | zero => exact hPt0
    | succ k ih => exact lt_transY hP (htF k) (htF (k + 1)) ih (hG k).2.2
  have hxs : ∀ k, xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) (k + 1) =
      (info (.Psi .zero π X)).seq.nat k := by
    intro k
    show (info π).seq.big (gamT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) (k + 1)) = _
    rw [← hnat k, hbig]
    exact oadd_absorb hbp hbF' (htF k) (htp k) (lt_transY hbF' hP (htF k) hbP (hPt k))
  -- 一段
  have step : ∀ k, LBI (xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) k)
      (xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) (k + 1)) →
      Lt (xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) k)
        (xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) (k + 1)) →
      LBI ((info (.Psi .zero π X)).seq.nat k) ((info (.Psi .zero π X)).seq.nat (k + 1)) := by
    intro k hL hxlt
    have hge : ∀ s, s ∈ pre → ∀ u,
        u ∈ summands (xT .zero π pre (info π).seq .zero (.Psi .zero π (pred X)) (k + 1)) → Le u s := by
      intro s hs' u hu
      rw [hxs k, summands_principal (htp k), List.mem_singleton] at hu
      rw [hu]
      exact hpreπ s hs' _ (htF k) (htπ k)
    refine lbi_seq_coll ht hd k (hT k) (hT (k + 1))
      (oadd_lt_oadd (wnf_ofSummands hpreN) (hxF k) (hxF (k + 1)) hxlt) ?_
      (lbi_oadd_pre hpreN (hxF k) (hxF (k + 1)) (Or.inr hxlt) hge hL)
    intro f hf
    rw [← hT k]
    rcases mem_fr_oadd (wnf_ofSummands hpreN) (hxF (k + 1)) hf with h | h
    · obtain ⟨s, hsm, hfs⟩ := (mem_fr_iff (wnf_ofSummands hpreN)).mp h
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hsm
      have hfY : f ∈ fr π (pred X) :=
        (mem_fr_iff hYF).mpr ⟨s, by rw [hsumY]; exact List.mem_append_left _ hsm, hfs⟩
      have hfX : f ∈ fr π X := by
        rw [← succT_pred hXF hs, fr_succT]
        exact hfY
      have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
      have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
      have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
      exact Or.inr (hI.2 k f hfs' hne hft)
    · rw [hxs k] at h
      have hn : (∃ m a, (info (.Psi .zero π X)).seq.nat k = .Xi m a) ∨
          ∃ s q a, (info (.Psi .zero π X)).seq.nat k = .Psi s q a := by
        rw [hT k]
        exact Or.inr ⟨_, _, _, rfl⟩
      rw [eq_of_mem_fr_node hn (htπ k) h]
      exact Or.inl rfl
  intro n
  induction n with
  | zero =>
    refine step 0 ?_ ?_
    · rw [hx0, hxs 0]
      refine lbi_seed_head hπF hπt hP rfl rfl hbP (htF 0) (htπ 0) fun u hu hup h1 h2 => ?_
      exact seed_return_mi1 ht hs hP hmi u hu hup h1 (lt_of_le_of_ltY hu (htF 0) ht h2 (hG 0).2.1)
    · rw [hx0, hxs 0]
      exact oadd_lt_prin hP hbF' (htp 0) hPt0 (lt_transY hbF' hP (htF 0) hbP hPt0)
  | succ n ih =>
    refine step (n + 1) ?_ ?_
    · rw [hxs n, hxs (n + 1)]
      exact ih
    · rw [hxs n, hxs (n + 1)]
      exact (hG n).2.2

/-- 種つきの近似 `pre ⊕ (x # P)`（`P = Ψ^0_π(Y)`、`Y` の加数は `pre ++ π :: rest`、`x` の加数は `P` 未満）は
    目標の引数の下限を越える。越えなければ下限の加数に `[P, π)` のものがあり、崩壊の性質で `P` 未満になる -/
theorem argR_lt_seed {π Y x r : Tm} {pre rest : List Tm} (hP : WNF (.Psi .zero π Y))
    (hsum : summands Y = pre ++ π :: rest) (hxF : WNF x)
    (hxP : ∀ u, u ∈ summands x → Lt u (.Psi .zero π Y)) (hr : argR? π = some r) :
    Lt r (oadd (ofSummands pre) (nsum x (.Psi .zero π Y))) := by
  have hYF := hP.psi.aF
  have hπF := hP.psi.piF
  have hπt := hP.psi.tgt
  have hπp : isPrincipal π = true := hπt.principal
  have hN : NFL (pre ++ π :: rest) := hsum ▸ nfl_summands hYF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hrF := wnf_of_argR hπF hr
  have hrY : Lt r Y := arg_lt_of_psi hP hr
  have hrC : inC r Y (.Psi .zero π Y) = true := argR_inC hP hr
  have hPπ : Lt (.Psi .zero π Y) π := lt_psi_targetY hP
  have hPp : isPrincipal (Tm.Psi .zero π Y) = true := rfl
  have hns : nsum x (.Psi .zero π Y) = oadd (.Psi .zero π Y) x := nsum_eq_oadd_of_lt hxF hP hPp hxP
  have hpreπ : ∀ s, s ∈ pre → Le π s := fun s hs =>
    le_of_ne_gtY hπF (hpreN.1 s hs).1 (le_of_nfl_append hN s hs)
  have hA0F := wnf_oadd hpreF hP
  have hsA0 : summands (oadd (ofSummands pre) (.Psi .zero π Y)) = pre ++ [.Psi .zero π Y] :=
    summands_oadd_le hpreN hP fun s hs u hu => by
      rw [summands_principal hPp, List.mem_singleton] at hu
      rw [hu]
      exact Or.inr (lt_of_lt_of_leY hP hπF (hpreN.1 s hs).1 hPπ (hpreπ s hs))
  have hPN : NFL (pre ++ [.Psi .zero π Y]) := hsA0 ▸ nfl_summands hA0F
  have hAF := wnf_oadd hpreF (wnf_nsum hxF hP)
  have hA0A : Le (oadd (ofSummands pre) (.Psi .zero π Y)) (oadd (ofSummands pre) (nsum x (.Psi .zero π Y))) := by
    rw [hns]
    exact oadd_le_oadd hpreF hP (wnf_oadd hP hxF) (le_oadd_left hP hxF)
  refine Classical.byContradiction fun hn => ?_
  have hle : Le (oadd (ofSummands pre) (.Psi .zero π Y)) r :=
    le_transY hA0F hAF hrF hA0A (le_of_not_ltY hrF hAF hn)
  have hc1 : cmpList (pre ++ [.Psi .zero π Y]) (summands r) ≠ .gt := by
    rw [← hsA0, ← cmp_eq]
    exact ne_gt_of_le hle
  have hc2 : cmpList (summands r) (pre ++ π :: rest) = .lt := by
    have := hrY
    unfold Lt at this
    rwa [cmp_eq, hsum] at this
  obtain ⟨V', hV'⟩ := prefix_of_between hPN (nfl_summands hrF) hc1 hc2
  rw [hV', cmpList_append_same] at hc1 hc2
  cases V' with
  | nil =>
    rw [cmpList_cons_nil] at hc1
    exact hc1 rfl
  | cons u V'' =>
    have hum : u ∈ summands r := by rw [hV']; simp
    have huN := (nfl_summands hrF).1 u hum
    have huπ : u ≠ π := fun e => by
      have h1 := size_le_of_mem_summands r u hum
      have h2 := size_arg_lt hr
      rw [e] at h1
      omega
    have hult : Lt u π := by
      by_cases he : cmpP u π = .eq
      · exact absurd (eq_of_cmpP_eqY huN.1 hπF huN.2 hπp he) huπ
      · rw [cmpList_cons_cons_ne _ _ he] at hc2
        unfold Lt
        rw [cmp_principal huN.2 hπp]
        exact hc2
    have hPu : Le (.Psi .zero π Y) u := by
      by_cases he : cmpP (.Psi .zero π Y) u = .eq
      · exact Or.inl (eq_of_cmpP_eqY hP huN.1 hPp huN.2 he)
      · rw [cmpList_cons_cons_ne _ _ he] at hc1
        apply le_of_ne_gtY hP huN.1
        rw [cmp_principal hPp huN.2]
        exact hc1
    have huP := coll_psiY hP u huN.1 (inC_of_mem_summands hrF hrC hum) hult
    exact not_lt_of_leY hP huN.1 hPu huP

/-- 後者の引数で、種より大きい最後の加数が目標そのもの（`mi π = 1`）：`mkApp` の出力は調整・ずらしのない
    対角化で、`lbi_diag_seed_in` から下界 -/
theorem succApp_self {π X : Tm} {pre : List Tm} {R : Tm} {r s : SeqD} (ht : WNF (.Psi .zero π X))
    (hs : isSucc X = true) (hval : validR π (pred X) = true) (hmi : mi π = .one)
    (hsp : splitGtD (.Psi .zero π (pred X)) (info (pred X)).sums = some (pre, R, r))
    (hm : mkApp π (.psi0 π) pre R r (.Psi .zero π (pred X)) .zero = some s)
    (he : (info (.Psi .zero π X)).seq = s) (hRπ : R = π) : LadL s := by
  have C := mctx_succ ht hs hval
  have hP : WNF (.Psi .zero π (pred X)) := C.hw0
  have hπF := ht.psi.piF
  have hπt := ht.psi.tgt
  have hYF := wnf_pred ht.psi.aF
  obtain ⟨hr, ⟨rest, hsum⟩, hPR⟩ := splitGtD_sums hYF ⟨[], by simp⟩ hsp
  subst hRπ hr
  have hrg := info_tgt_reg hπt
  have hdπ : (info R).seq.dom = .big R := by rw [hrg]; rfl
  obtain ⟨B, hbe, hbF, -⟩ := base_psi_form hπF hπt
  have hx0e : (info R).seq.first = base R := by
    rw [first_of_big hdπ, hrg]
    show oadd (base R) .zero = base R
    exact oadd_zero _
  have hbF' : WNF (base R) := by rw [hbe]; exact hbF
  have hbπ : Lt (base R) R := by rw [hbe]; exact lt_psi_targetY hbF
  have hR0 : R ≠ .zero := hπt.ne_zero
  have hR1 : R ≠ .one := fun e => by
    rw [e] at hπt
    rcases hπt with ⟨c, h, -⟩ | ⟨m, q, h⟩ | ⟨ζ, κ, b, h, -⟩ <;> cases h
  -- 調整 `kAdj` は 0
  have hk0 : kAdj R R (.psi0 R) pre R (info R).seq = .zero := by
    unfold kAdj
    rw [hdπ]
    rcases hπt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩ <;> simp [outsideMode, Gen.tgt?]
  have hk : AdjHyp R R (kAdj R R (.psi0 R) pre R (info R).seq) := by
    rw [hk0]
    exact AdjHyp.zero hR0
  have S : SeedHyp R (pred X) (.Psi .zero R (pred X)) R :=
    ⟨hP, hPR, lt_psi_targetY hP, by simp [isSucc, summands]⟩
  obtain ⟨c, -, hv0, -, ⟨hse, -⟩ | ⟨hse, hcsv⟩⟩ :=
    mkApp_psi (genPsi0 R) hP hsum S hR1 (by rw [hx0e]; exact hbF') (by rw [hx0e]; exact hbπ) hk hm
  · -- 有効なので調整なし
    have hbP : ∀ u, u ∈ summands (base R) → Lt u (.Psi .zero R (pred X)) := fun u hu => by
      rw [summands_principal (by rw [hbe]; rfl), List.mem_singleton] at hu
      rw [hu]
      exact base_lt_psi_of_mem hP (by rw [hsum]; exact List.mem_append_right _ List.mem_cons_self)
    have hvalid : validR R (combine (.psi0 R) pre .zero (.Psi .zero R (pred X)) (info R).seq.first) = true := by
      unfold validR
      cases hra : argR? R with
      | none => rfl
      | some q =>
        simp only
        show ltB q (oadd (ofSummands pre) (nsum (oadd .zero (info R).seq.first) (.Psi .zero R (pred X)))) = true
        rw [hx0e, zero_oadd hbF']
        exact ltB_iff.mpr (argR_lt_seed hP hsum hbF' hbP hra)
    have hc0 : c = .zero := hv0 hk0 hvalid
    subst hc0
    have he' : (info (.Psi .zero R X)).seq =
        .app R (.psi0 R) pre R (info R).seq (.Psi .zero R (pred X)) .zero := he.trans hse
    have hd : dom (.Psi .zero R X) = .omega := by
      show (info (.Psi .zero R X)).seq.dom = .omega
      rw [he']
      simp only [SeqD.dom, hdπ, ltB_self]
      rfl
    refine ladL_of_nat fun _ n => ?_
    rw [← he]
    exact lbi_diag_seed_in ht hd hs hP hmi hsum he' n
  · -- ずらしは `K` の対角化だけ
    exfalso
    unfold canonSecondValid at hcsv
    rw [hdπ] at hcsv
    rcases hπt with ⟨c', rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩ <;> simp at hcsv

/-- 後者の引数の種の挿入の近似のうち、`mi π = 1` で種より大きい最後の加数が目標そのものである場合を除いたもの -/
def SuccAppRest : Prop :=
  ∀ π X ξ (pre : List Tm) R r s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = false →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = some s →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → ¬ (mi π = .one ∧ R = π) → LadL s

/-- `SuccAppCase` を、目標そのものへの場合（`succApp_self`）と残りに分ける -/
theorem succAppCase_of (h : SuccAppRest) : SuccAppCase := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH
  by_cases h1 : mi π = .one ∧ R = π
  · have hξ0 : ξ = .zero := by
      rcases hξ with ⟨-, h⟩ | ⟨h, -, -⟩
      · exact h
      · exact absurd h1.1 h
    subst hξ0
    exact succApp_self ht hs hval h1.1 hsp hm he h1.2
  · exact h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH h1

end RTKA.Fund
