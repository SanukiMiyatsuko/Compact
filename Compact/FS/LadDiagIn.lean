import Compact.FS.LadAbs

/-! 目標そのものへの対角化（最後の加数が目標 `π` そのもの、種なし）の列の区間の下界。

`X = pre ⊕ π`、`t[0] = Ψ^0_π(pre ⊕ base π)`、`t[n+1] = Ψ^0_π(pre ⊕ t[n])`（`app_nat_in`）。
`n` の帰納法で、崩壊の写し `lbi_coll` を使う：引数の下界は `n = 0` で底の補題 `lbi_floor`、`n ≥ 1` で前の段の下界。
`t[n+1]` の引数の前線は `pre` の前線（隙間で `t[n]` 未満）と `t[n]` 自身。 -/

namespace RTKA.Fund

open Tm W

/-- 和の接頭辞の写し：`LBI x y` で `y` の加数が `pre` の加数以下なら `LBI (pre ⊕ x) (pre ⊕ y)` -/
theorem lbi_oadd_pre : ∀ {pre : List Tm}, NFL pre → ∀ {x y : Tm}, WNF x → WNF y → Le x y →
    (∀ s, s ∈ pre → ∀ u, u ∈ summands y → Le u s) → LBI x y →
    LBI (oadd (ofSummands pre) x) (oadd (ofSummands pre) y)
  | [], _, x, y, hx, hy, _, _, h => by
    rw [show ofSummands [] = Tm.zero from rfl, zero_oadd hy, zero_oadd hx]
    exact h
  | a :: pre, hN, x, y, hxF, hy, hxy, hge, h => by
    have haN := hN.1 a List.mem_cons_self
    have hpreN := nfl_tail hN
    have hgex : ∀ s, s ∈ a :: pre → ∀ u, u ∈ summands x → Le u s := fun s hs u hu =>
      summands_le_of_le (hN.1 s hs).1 (hN.1 s hs).2 hy hxF (hge s hs) hxy u hu
    have ih := lbi_oadd_pre hpreN hxF hy hxy (fun s hs u hu => hge s (List.mem_cons_of_mem _ hs) u hu) h
    have hZF := wnf_oadd (wnf_ofSummands hpreN) hy
    have hZx := wnf_oadd (wnf_ofSummands hpreN) hxF
    have hsZ : ∀ u, u ∈ summands (oadd (ofSummands pre) y) → Le u a := by
      intro u hu
      rw [summands_oadd_le hpreN hy fun s hs u hu => hge s (List.mem_cons_of_mem _ hs) u hu] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact le_head_mem hN (List.mem_cons_of_mem _ hu)
      · exact hge a List.mem_cons_self u hu
    have h2 := lbi_oadd haN.1 haN.2 hZx hZF hsZ ih
    have e1 := oadd_assoc_pre (pre := [a]) (M := pre) (y := x) (by simpa using hN) hxF (by simpa using hgex)
    have e2 := oadd_assoc_pre (pre := [a]) (M := pre) (y := y) (by simpa using hN) hy (by simpa using hge)
    rw [show ofSummands [a] = a from rfl] at e1 e2
    rw [show a :: pre = [a] ++ pre from rfl, ← e1, ← e2]
    exact h2

/-- 主要項の吸収：`b < y`（`y` は主要項）なら `b ⊕ y = y` -/
theorem oadd_absorb {b y : Tm} (hbp : isPrincipal b = true) (hb : WNF b) (hy : WNF y)
    (hyp : isPrincipal y = true) (hlt : Lt b y) : oadd b y = y := by
  unfold oadd
  rw [summands_principal hyp, summands_principal hbp]
  have hnle : leB y b = false := by
    cases e : leB y b with
    | false => rfl
    | true => exact absurd hlt (not_lt_of_leY hy hb (le_of_ne_gtY hy hb (leB_iff.mp e)))
  simp [List.takeWhile, hnle, ofSummands]

/-- 目標の底は崩壊の形 -/
theorem base_psi_form {π : Tm} (hπF : WNF π) (hπt : IsTgt π) :
    ∃ B, base π = .Psi .zero π B ∧ WNF (.Psi .zero π B) ∧
      ∀ V, WNF (.Psi .zero π V) → Le (.Psi .zero π B) (.Psi .zero π V) := by
  rcases hπt with ⟨c, rfl, hs⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
  · have hb := wnf_base_om hπF hs
    exact ⟨.zero, rfl, hb, fun V hq => le_psi_of_inC hb hq (zero_le V) (inC_zero _ _)⟩
  · have hb := wnf_base_xi hπF
    exact ⟨sc q, rfl, hb, fun V hq => base_le_psi hb hq rfl⟩
  · have hb := wnf_base_psi hπF hζ
    exact ⟨sc b, rfl, hb, fun V hq => base_le_psi hb hq rfl⟩

/-- 目標の底から始まる区間の下界：`y' < π` なら `LBI (base π) y'` -/
theorem lbi_base {π y' : Tm} (hπF : WNF π) (hπt : IsTgt π) (hy'F : WNF y') (hy'π : Lt y' π) :
    LBI (base π) y' := by
  obtain ⟨B, hbe, hb, hfl⟩ := base_psi_form hπF hπt
  rw [hbe]
  have htg : TgtOK (· ∈ subs π) (.Psi .zero π B) := by
    have := tgtOK_base (S := (· ∈ subs π)) (self_mem_subs π) (tgtOK_self π)
    rwa [hbe] at this
  refine lbi_floor hb hy'F hy'π hfl (regLB_of_tgt hb hy'F (· ∈ subs π) htg fun ρ hρ hρF _ h1 h2 => ?_)
  have hρπ : Lt ρ π := lt_of_le_of_ltY hρF hy'F hπF h2 hy'π
  exact Lt.asymmY hb hρF h1 (lt_of_mem_tgt hb hρ hρπ)

/-- 目標の列の記述は正則項の列 -/
theorem info_tgt_reg {π : Tm} (hπt : IsTgt π) : (info π).seq = .reg π (base π) := by
  rcases hπt with ⟨c, rfl, hs⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, hζ⟩
  · simp [info, hs]
  · rfl
  · simp [info, hζ]

/-- 目標そのものへの対角化（`X = pre ⊕ π`、種なし、調整なし）の列の区間の下界 -/
theorem lbi_diag_self {π X : Tm} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [π])
    (he : (info (.Psi .zero π X)).seq = .app π (.psi0 π) pre π (info π).seq .zero .zero) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hπt := ht.psi.tgt
  have hπp : isPrincipal π = true := by
    rcases hπt with ⟨c, rfl, -⟩ | ⟨m, q, rfl⟩ | ⟨ζ, κ, b, rfl, -⟩ <;> rfl
  have hr := info_tgt_reg hπt
  have hdπ : (info π).seq.dom = .big π := by rw [hr]; rfl
  have hπ0 : Lt .zero π := zero_lt hπt.ne_zero
  obtain ⟨hRU, -⟩ := seqI_dom_big hπF hdπ
  have hRG : BigGap π π (info π).seq := by
    have h := seqI_all π hπF
    unfold SeqI at h
    rw [hdπ] at h
    exact h.2.1 hπp
  have H : DiagHyp .zero π X .zero .zero pre [] π (info π).seq :=
    { ht := ht, hsum := hsum, hRU := hRU, hRG := hRG, hGF := WNF.zero, hGσ := hπ0,
      hGs := by simp [isSucc, summands], hQF := WNF.zero, hQR := hπ0, hQσ := hπ0,
      hI := IdxHyp.zero ht, hξ := zero_le _ }
  have hlt : ltB π π = false := by simp [ltB, cmp_self]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      gamT .zero π pre (info π).seq .zero .zero (n + 1) := by
    intro n
    rw [he]
    exact app_nat_in (genPsi0 π) H hdπ hlt n
  have hI := seqI_dom_nat ht hd
  have hG := hI.1.good
  -- 引数の列
  have hN : NFL (pre ++ [π]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hxF : ∀ n, WNF (xT .zero π pre (info π).seq .zero .zero n) := fun n => (H.tower n).2.2.hx
  have hT : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero .zero n)) := by
    intro n
    rw [hnat, gamT_succ]
    show Tm.Psi .zero π (oadd (ofSummands pre) (nsum _ .zero)) = _
    rw [nsum_zero _ (hxF n)]
  have htF : ∀ n, WNF ((info (.Psi .zero π X)).seq.nat n) := fun n => (hG n).1
  have htπ : ∀ n, Lt ((info (.Psi .zero π X)).seq.nat n) π := fun n =>
    lt_transY (htF n) ht hπF (hG n).2.1 (lt_psi_targetY ht)
  have htp : ∀ n, isPrincipal ((info (.Psi .zero π X)).seq.nat n) = true := fun n => by rw [hT n]; rfl
  obtain ⟨B, hbe, hbF, hfl⟩ := base_psi_form hπF hπt
  have hbp : isPrincipal (base π) = true := by rw [hbe]; rfl
  have hbF' : WNF (base π) := by rw [hbe]; exact hbF
  have hbπ : Lt (base π) π := by rw [hbe]; exact lt_psi_targetY hbF
  -- `pre` の加数は `π` 以上
  have hpreπ : ∀ s, s ∈ pre → ∀ u, WNF u → Lt u π → Le u s := fun s hs u huF hu => by
    have hsF := (hpreN.1 s hs).1
    have h1 : Le π s := le_of_ne_gtY hπF hsF (le_of_nfl_append (rest := []) hN s hs)
    exact Or.inr (lt_of_lt_of_leY huF hπF hsF hu h1)
  -- `x 0 = base π`、`x (k+1) = t[k]`
  have hx0 : xT .zero π pre (info π).seq .zero .zero 0 = base π := by
    show nsum ((info π).seq.big .zero) .zero = base π
    rw [hr]
    show nsum (oadd (base π) .zero) .zero = base π
    rw [oadd_zero, nsum_zero _ hbF']
  -- `base π < t[0]`
  have hb0 : Lt (base π) ((info (.Psi .zero π X)).seq.nat 0) := by
    rw [hT 0, hx0]
    have hy := htF 0
    rw [hT 0, hx0] at hy
    refine FWOrder.k2 hy (base π) ((mem_fr_iff (wnf_oadd (wnf_ofSummands hpreN) hbF')).mpr ⟨base π, ?_, ?_⟩)
    · rw [summands_oadd_le hpreN hbF' fun s hs u hu => by
        rw [summands_principal hbp, List.mem_singleton] at hu
        rw [hu]
        exact hpreπ s hs _ hbF' hbπ]
      simp [summands_principal hbp]
    · exact mem_fr_self (by rw [hbe]; exact Or.inr ⟨_, _, _, rfl⟩) hbπ
  have hbt : ∀ k, Lt (base π) ((info (.Psi .zero π X)).seq.nat k) := by
    intro k
    induction k with
    | zero => exact hb0
    | succ k ih => exact lt_transY hbF' (htF k) (htF (k + 1)) ih (hG k).2.2
  have hxs : ∀ k, xT .zero π pre (info π).seq .zero .zero (k + 1) = (info (.Psi .zero π X)).seq.nat k := by
    intro k
    show (info π).seq.big (gamT .zero π pre (info π).seq .zero .zero (k + 1)) = _
    rw [← hnat k, hr]
    exact oadd_absorb hbp hbF' (htF k) (htp k) (hbt k)
  -- 一段：引数の下界から崩壊の下界へ（`lbi_coll`）
  have step : ∀ n, LBI (xT .zero π pre (info π).seq .zero .zero n) (xT .zero π pre (info π).seq .zero .zero (n + 1)) →
      Lt (xT .zero π pre (info π).seq .zero .zero n) (xT .zero π pre (info π).seq .zero .zero (n + 1)) →
      LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
    intro n hL hxlt
    have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands (xT .zero π pre (info π).seq .zero .zero (n + 1)) → Le u s := by
      intro s hs u hu
      rw [hxs n, summands_principal (htp n), List.mem_singleton] at hu
      rw [hu]
      exact hpreπ s hs _ (htF n) (htπ n)
    have hL' := lbi_oadd_pre hpreN (hxF n) (hxF (n + 1)) (Or.inr hxlt) hge hL
    have hAA' := oadd_lt_oadd (wnf_ofSummands hpreN) (hxF n) (hxF (n + 1)) hxlt
    have hyF := htF n
    have hy'F := htF (n + 1)
    rw [hT n] at hyF
    rw [hT (n + 1)] at hy'F
    have hR : RegLB (.Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero .zero n)))
        (.Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero .zero (n + 1)))) := by
      intro w hw hreg h1 h2
      rw [← hT n] at h1 ⊢
      rw [← hT (n + 1)] at h2
      exact lt_base_of_interval ht hd n hw hreg h1 h2
    have hfr' : ∀ f, f ∈ fr π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero .zero (n + 1))) →
        Le f (.Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero .zero n))) := by
      intro f hf
      rw [← hT n]
      rw [hxs n] at hf
      have hAF := wnf_oadd (wnf_ofSummands hpreN) (htF n)
      obtain ⟨s, hsm, hfs⟩ := (mem_fr_iff hAF).mp hf
      have hge' : ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info (.Psi .zero π X)).seq.nat n) → Le u s := by
        intro s hs u hu
        rw [summands_principal (htp n), List.mem_singleton] at hu
        rw [hu]
        exact hpreπ s hs _ (htF n) (htπ n)
      rw [summands_oadd_le hpreN (htF n) hge', summands_principal (htp n)] at hsm
      rcases List.mem_append.mp hsm with hsp | hst
      · -- `pre` の前線は `X` の前線：隙間で `t[n]` 未満
        have hfX : f ∈ fr π X := (mem_fr_iff hXF).mpr ⟨s, by rw [hsum]; exact List.mem_append_left _ hsp, hfs⟩
        have hfs' : f ∈ subs (.Psi .zero π X) := subs_psi_a (fr_spec hfX).1
        have hft : Lt f (.Psi .zero π X) := FWOrder.k2 ht f hfX
        have hne : f ≠ .Psi .zero π X := fun e => by rw [e] at hft; exact Lt.irrefl _ hft
        exact Or.inr (hI.2 n f hfs' hne hft)
      · rw [List.mem_singleton] at hst
        subst hst
        rw [← frB_eq_fr, hT n] at hfs
        have hlt' : ltB (.Psi .zero π (oadd (ofSummands pre) (xT .zero π pre (info π).seq .zero .zero n))) π = true := by
          rw [← hT n]
          exact ltB_iff.mpr (htπ n)
        simp only [frB, hlt', ↓reduceIte, List.mem_singleton] at hfs
        rw [hfs, hT n]
        exact Or.inl rfl
    rw [hT n, hT (n + 1)]
    exact lbi_coll hyF hy'F hAA' hfr' hR hL'
  -- 主張
  intro n
  induction n with
  | zero =>
    refine step 0 ?_ ?_
    · rw [hx0, hxs 0]
      exact lbi_base hπF hπt (htF 0) (htπ 0)
    · rw [hx0, hxs 0]
      exact hb0
  | succ n ih =>
    refine step (n + 1) ?_ ?_
    · rw [hxs n, hxs (n + 1)]
      exact ih
    · rw [hxs n, hxs (n + 1)]
      exact (hG n).2.2

end RTKA.Fund
