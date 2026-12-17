import Compact.FS.LadMFloorEq
import Compact.FS.LadKTowDiag

/-! 別の目標 `κ` の ψ0 の K_1 の正準な塔で、塔の始点が調整 `c = Ξ_1(w)`（種の下）の列
`s_0 = Ψ^0_κ(pre ⊕ P)`、`s_{n+1} = Ψ^0_κ(pre ⊕ (γ_{n+1} # P))`（`γ_0 = Ξ_1(w)`、`γ_{k+1} = Ξ_1(pre ⊕ γ_k)`）の区間の下界。 -/

namespace RTKA.Fund

open Tm W

/-- 始点が調整の塔の元（0 番目は切って 0） -/
def xcT (pre : List Tm) (w : Tm) : Nat → Tm
  | 0 => .zero
  | k + 1 => kTow 1 pre (info (.K 1)).seq (.Xi 1 w) (k + 1)

abbrev fsAc (pre : List Tm) (w P : Tm) (n : Nat) : Tm :=
  oadd (ofSummands pre) (nsum (xcT pre w n) P)

/-- 始点が調整 `Ξ_1(w)` の、別の目標 `κ` の ψ0 の K_1 の正準な塔の列 -/
def FSeedCCase (π X ξ κ ζπ γ : Tm) (pre rest : List Tm) (w : Tm) : Prop :=
  π = .Psi ζπ κ γ ∧ summands γ = pre ++ .K 1 :: rest ∧ (∀ s, s ∈ pre → s = .K 1) ∧
    ltB (.K 1) π = false ∧ canonK (.K 1) (.psi0 κ) pre (.K 1) = true ∧
    kStart 1 (oadd (ofSummands pre) (.K 1)) (.psi0 κ) (.Xi 1 w) (.Psi ξ π (pred X)) = .Xi 1 w ∧
    WNF (.Xi 1 w) ∧ Le (oadd (ofSummands pre) (.K 1)) w ∧ Lt (.Xi 1 w) (.Psi ξ π (pred X)) ∧
    adjCut (.psi0 κ) pre (.Psi ξ π (pred X)) ((info (.K 1)).seq.big .zero) (.Xi 1 w) = .zero ∧
    (info (.Psi .zero π X)).seq =
      .app π (.psi0 κ) pre (.K 1) (info (.K 1)).seq (.Psi ξ π (pred X)) (.Xi 1 w) ∧
    (∃ N, Lt (.Psi ξ π (pred X)) (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) N)) ∧
    inC κ (pred X) (.Psi ξ π (pred X)) = true

/-- 葉：始点が調整の塔の列の区間 `(s_n, s_{n+1}]` に入る、目標 `κ` の 0 でない添字の崩壊 `Ψ^ζ_κ(c)` について、
    `s_n` はその底の列の 0 番目以下（`FSeedFloor` の始点が調整の版） -/
def FSeedCFloor : Prop :=
  ∀ π X ξ κ ζπ γ (pre rest : List Tm) w, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FSeedCCase π X ξ κ ζπ γ pre rest w →
    ∀ n, (∀ f, f ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) →
      (.Psi ξ π (pred X)) ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) →
      WNF (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsAc pre w (.Psi ξ π (pred X)) n) c →
      Lt c (fsAc pre w (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      Le (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)

theorem lbi_fseed_Kc {π X ξ κ ζπ γ w : Tm} {pre rest : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hval : validR π (pred X) = true)
    (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π) (hcase : FSeedCCase π X ξ κ ζπ γ pre rest w)
    (hFL : ∀ n, (∀ f, f ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) →
      (.Psi ξ π (pred X)) ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) →
      WNF (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsAc pre w (.Psi ξ π (pred X)) n) c →
      Lt c (fsAc pre w (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      Le (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  obtain ⟨hπe, hsumγ, hpreK, hlt, hcan, hk, hG, hTw, hGP, hadj, he, hgtN, hκC⟩ := hcase
  obtain ⟨hmiξ, hξπ, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hPF := hP
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hκt := hπW.psi.tgt
  have hγF := hπW.psi.aF
  have hN0 : NFL (pre ++ .K 1 :: rest) := hsumγ ▸ nfl_summands hγF
  have hN : NFL (pre ++ [.K 1]) := nfl_append_left (by simpa using hN0 : NFL ((pre ++ [.K 1]) ++ rest))
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKm : Tm.K 1 ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ List.mem_cons_self
  have hKF : WNF (.K 1) := hγF.of_mem_subs (mem_subs_of_mem_summands hKm)
  have hπK : Lt π (.K 1) := by
    rcases triY hπF hKF with h | h | h
    · exact h
    · exact absurd h (IsTgt.ne_K ht.psi.tgt 1)
    · rw [ltB_iff.mpr h] at hlt
      cases hlt
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hPK : Lt (.Psi ξ π (pred X)) (.K 1) := lt_transY hP hπF hKF hPπ hπK
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  have hX'F : WNF (oadd (ofSummands pre) (.K 1)) := wnf_oadd hpreF hKF
  have hX'le : Le (oadd (ofSummands pre) (.K 1)) γ := top_le hγF hsumγ
  have hX'Y : Lt (oadd (ofSummands pre) (.K 1)) (pred X) := lt_of_le_of_ltY hX'F hγF hYF hX'le hγY
  have hKπ' : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) π := fun n hK h => by
    rw [hπe]; exact seed_hK hπW n hK h
  have hκK : Le κ (.K 1) := le_of_not_ltY hKF hκF fun h => by
    rcases hKπ' 1 hKF h with e | h'
    · exact IsTgt.ne_K ht.psi.tgt 1 e.symm
    · exact Lt.asymmY hKF hπF h' hπK
  have hK : ∀ n, WNF (.K n) → Lt (.K n) κ → Le (.K n) (.Psi ξ π (pred X)) := by
    intro n hK h
    rcases hKπ' n hK h with e | h'
    · exact absurd e.symm (IsTgt.ne_K ht.psi.tgt n)
    · exact seed_hK hP n hK h'
  have hΩ : ∀ e, WNF (.Om e) → Lt (.Psi ξ π (pred X)) (.Om e) → Lt (.Om e) κ →
      Le (.Psi ξ π (pred X)) e := by
    intro e hO h1 h2
    rcases triY hO hπF with h | h | h
    · exact seed_hΩ hP e hO h1 h
    · rw [hπe] at h; cases h
    · have h3 : Le (.Psi ζπ κ γ) e := seed_hΩ hπW e hO (by rw [← hπe]; exact h) h2
      rw [← hπe] at h3
      rcases h3 with e3 | h3
      · rw [← e3]; exact Or.inr hPπ
      · exact Or.inr (lt_transY hP hπF hO.om.1 hPπ h3)
  have hfrP0 : fr κ (Tm.Psi ξ π (pred X)) = [Tm.Psi ξ π (pred X)] := by simp [fr, hPκ]
  -- 塔
  have hdK : (info (.K 1)).seq.dom = .big (.K 1) := rfl
  have hγC : inC γ γ (.K 1) = true := inC_mono_d hκF hKF hκK hγF hπW.psi.Ca
  have hT : Lt (oadd (ofSummands pre) (.K 1)) (succK 1) := by
    have h1 : ¬ leB (succK 1) (oadd (ofSummands pre) (.K 1)) = true := by
      intro h
      have h2 : kOld 1 pre (.K 1) = true := h
      have h3 : canonK (.K 1) (.psi0 κ) pre (.K 1) = !kOld 1 pre (.K 1) := rfl
      rw [h3, h2] at hcan
      cases hcan
    refine lt_of_gtY (WNF.succK (Nat.le_refl 1)) hX'F ?_
    rw [leB_iff] at h1
    simpa using h1
  have hB : BigInv (.K 1) (.K 1) (info (.K 1)).seq := by
    refine ⟨(seqI_dom_big hKF hdK).1, ?_⟩
    have h := seqI_all (.K 1) hKF
    unfold SeqI at h
    rw [hdK] at h
    exact h.2.1 rfl
  have hsX : summands (oadd (ofSummands pre) (.K 1)) = pre ++ [.K 1] := by
    rw [summands_oadd_pre hpreN hKF (fun s h' r hs e => ?_), summands_principal rfl]
    rw [summands_principal rfl] at e
    injection e with e1
    subst e1
    exact leB_iff.mpr (le_of_nfl_append (rest := []) hN s hs)
  have hXC' := inC_prefix_K hγF hsumγ hγC
  have hGK : Lt (.Xi 1 w) (.K 1) := (lt_K_iffY hG (Nat.le_refl 1)).mpr (by simp only [lev]; exact Nat.le_refl _)
  have H : KCanon 1 (oadd (ofSummands pre) (.K 1)) pre [] (.K 1) (info (.K 1)).seq (.Xi 1 w) :=
    ⟨Nat.le_refl 1, hX'F, hXC', hsX, hB, hT, hG, hGK⟩
  have hγtF : ∀ k, WNF (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) := fun k => (H.tower k).1
  have hγK : ∀ k, Lt (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) (.K 1) := fun k => (H.tower k).2
  have hγX : ∀ k, ∃ b, kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k = .Xi 1 b := fun k => by
    cases k with
    | zero => exact ⟨w, rfl⟩
    | succ k => exact kTow_succ_xi _ _ _ _ k
  have hbig : ∀ k, (info (.K 1)).seq.big (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) =
      kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k := by
    intro k
    obtain ⟨b, hb⟩ := hγX k
    show oadd (base (.K 1)) _ = _
    rw [hb]
    exact oadd_base_xi (hb ▸ hγtF k)
  have hγs : ∀ k, kTow 1 pre (info (.K 1)).seq (.Xi 1 w) (k + 1) =
      .Xi 1 (oadd (ofSummands pre) (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k)) := by
    intro k
    obtain ⟨D, e, -, hD⟩ := H.form k
    rw [e, hbig k] at *
    rcases hD with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exfalso
      have h1 := le_oadd_right hpreF (hγtF k)
      rw [h0] at h1
      obtain ⟨b, hb⟩ := hγX k
      rw [hb] at h1
      rcases h1 with e1 | e1
      · cases e1
      · exact not_lt_zero _ e1
    · rfl
  have hγL := tow_lbi hpreK hpreN hG hTw rfl hγs hγtF hγK H.mono
  have hγp : ∀ k, isPrincipal (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) = true := fun k => by
    obtain ⟨b, hb⟩ := hγX k; rw [hb]; rfl
  -- 列の元 `x`
  have hb0 : (info (.K 1)).seq.big .zero = .zero := rfl
  have hxF : ∀ k, WNF (xcT pre w k) := fun k => by
    cases k with
    | zero => exact WNF.zero
    | succ k => exact hγtF _
  have hxK : ∀ k, Lt (xcT pre w k) (.K 1) := fun k => by
    cases k with
    | zero => exact zero_lt (by intro e; cases e)
    | succ k => exact hγK _
  have hxne : ∀ k, xcT pre w (k + 1) ≠ .zero := fun k => by
    show kTow 1 pre (info (.K 1)).seq (.Xi 1 w) (k + 1) ≠ .zero
    obtain ⟨b, hb⟩ := hγX (k + 1); rw [hb]; intro e; cases e
  have hxp : ∀ k, isPrincipal (xcT pre w (k + 1)) = true := fun k => hγp (k + 1)
  have hxm : ∀ k, Lt (xcT pre w k) (xcT pre w (k + 1)) := fun k => by
    cases k with
    | zero => exact zero_lt (hxne 0)
    | succ k => exact H.mono (k + 1)
  have hLx : ∀ k, LBI (xcT pre w k) (xcT pre w (k + 1)) := fun k => by
    cases k with
    | zero => exact lbi_zero _
    | succ k => exact hγL (k + 1)
  -- 列の項
  have hcut : startCut π (.K 1) (.psi0 κ) pre (.K 1) (info (.K 1)).seq (.Xi 1 w)
      (.Psi ξ π (pred X)) = true := by
    simp [startCut, hcan, gam_canon hcan, kTow, hk]
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n) := by
    intro n
    cases n with
    | zero =>
      rw [he, app_nat_cut hdK hlt hcut]
      show Tm.Psi .zero κ (oadd (ofSummands pre) (nsum (oadd _ _) _)) = _
      rw [hadj, hb0]
      rfl
    | succ k =>
      have hseed : seedN π (.K 1) (.psi0 κ) pre (.K 1) (info (.K 1)).seq (.Xi 1 w) (.Psi ξ π (pred X)) =
          .Psi ξ π (pred X) := by
        unfold seedN
        rw [hcut, gam_canon hcan 0]
        simp [kTow, hk]
      rw [he, app_nat_big hdK hlt _ (Or.inr ⟨Nat.succ_ne_zero k, hseed⟩), gam_canon hcan, argOf_canon hcan, hk,
        hbig]
      have hGlt : Lt (.Xi 1 w) (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) (k + 1)) :=
        lt_seq_of_lt hγtF H.mono (Nat.succ_pos k)
      show Tm.Psi .zero κ (oadd (ofSummands pre) (nsum (oadd (.Xi 1 w) _) _)) = _
      rw [oadd_absorb rfl hG (hγtF _) (hγp _) hGlt]
      rfl
  -- `pre` は全て `K_1`
  have hpreC : ∀ g d, inC (ofSummands pre) g d = true := fun g d =>
    (inC_iff_summands hpreF).mpr fun s hs' => by
      rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
      rw [hpreK s hs']; exact inC_K _ _ _
  have hfrH : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    exfalso
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    rw [hpreK s hs'] at hfs
    simp [fr] at hfs
  -- 塔の元は `C(g, d)` に入る
  have htowC : ∀ g d, WNF g → Le (oadd (ofSummands pre) (.K 1)) g → inC (.Xi 1 w) g d = true →
      ∀ k, inC (kTow 1 pre (info (.K 1)).seq (.Xi 1 w) k) g d = true := by
    intro g d hg hle h0 k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hγs k]
      refine inC_xi_iff.mpr (Or.inr ⟨inC_oadd hpreF (hγtF k) (hpreC _ _) ih, ?_⟩)
      exact lt_of_lt_of_leY (wnf_oadd hpreF (hγtF k)) hX'F hg
        (oadd_lt_oadd hpreF (hγtF k) hKF (hγK k)) hle
  have hCγ := htowC γ π hγF hX'le (WFY.inC_of_ltY _ hG hπF (lt_transY hG hP hπF hGP hPπ))
  have hCY := htowC (pred X) (.Psi ξ π (pred X)) hYF (Or.inr hX'Y) (WFY.inC_of_ltY _ hG hP hGP)
  have hfrx : ∀ n f, f ∈ fr κ (xcT pre w n) → Lt f (.Psi ξ π (pred X)) := by
    intro n f hf
    cases n with
    | zero => simp [xcT, fr] at hf
    | succ n =>
      have hxn : xcT pre w (n + 1) = kTow 1 pre (info (.K 1)).seq (.Xi 1 w) (n + 1) := rfl
      rw [hxn] at hf
      obtain ⟨hfs, hfκ⟩ := fr_spec hf
      have hfF := (hγtF _).of_mem_subs hfs
      have h1 : inC f γ π = true := fr_of_inC (R := κ) _
        (fun w' hw hn hlt' => hn (lt_transY ((hγtF _).of_mem_subs hw) hπF hκF hlt' hπκ)) (hCγ _) f hf
      have h2 : Lt f π := by
        rw [hπe] at h1 ⊢
        exact coll_psiY hπW f hfF h1 hfκ
      have h3 : inC f (pred X) (.Psi ξ π (pred X)) = true := fr_of_inC (R := κ) _
        (fun w' hw hn hlt' => hn (lt_transY ((hγtF _).of_mem_subs hw) hP hκF hlt' hPκ)) (hCY _) f hf
      exact coll_psiY hP f hfF h3 h2
  have hlow : ∀ V, WNF (.Psi .zero κ V) → Lt V (oadd (ofSummands pre) (.K 1)) →
      (∀ f, f ∈ fr κ V → Lt f (.Psi ξ π (pred X))) → Lt (.Psi .zero κ V) (.Psi ξ π (pred X)) := by
    intro V hw hV hfV
    have hVF := hw.psi.aF
    have hVγ : Lt V γ := lt_of_lt_of_leY hVF hX'F hγF hV hX'le
    have hVY : Lt V (pred X) := lt_transY hVF hγF hYF hVγ hγY
    have h1 : Lt (.Psi .zero κ V) π := by
      rw [hπe]
      exact psi0_lt_psi_of_arg hw hπW hVγ fun w' hw' =>
        lt_transY (hVF.of_mem_subs (fr_spec hw').1) hP hπW (hfV w' hw') (by rw [← hπe]; exact hPπ)
    have hVC : inC V (pred X) (.Psi ξ π (pred X)) = true :=
      inC_of_fr_lt hVF hκF hPF hVF hYF hw.psi.Ca (Or.inr hPκ) (Or.inr hVY) hfV
    have hC : inC (.Psi .zero κ V) (pred X) (.Psi ξ π (pred X)) = true :=
      inC_psi_iff.mpr (Or.inr ⟨hκC, inC_zero _ _, hVC, hVY⟩)
    exact coll_psiY hP _ hw hC h1
  have hPne : ∀ V, Tm.Psi ξ π (pred X) ≠ .Psi .zero κ V := by
    intro V e
    injection e with e1 e2 e3
    rw [e2] at hπκ
    exact Lt.irrefl _ hπκ
  have hsplit : ∀ n, (∀ u, u ∈ summands (xcT pre w n) → Lt (.Psi ξ π (pred X)) u) ∨
      ∀ u, u ∈ summands (xcT pre w n) → Lt u (.Psi ξ π (pred X)) := by
    intro n
    cases n with
    | zero => exact Or.inl fun u hu => by simp [xcT, summands] at hu
    | succ n =>
      obtain ⟨b, hb⟩ := hγX (n + 1)
      have hxn : xcT pre w (n + 1) = .Xi 1 b := hb
      rw [hxn]
      exact split_single (by rw [← hb]; exact hγtF _) hP (Or.inr rfl) (by intro e'; cases e')
  -- 降下列
  obtain ⟨N, hPN⟩ := hgtN
  have hPx : ∀ j, N + 1 ≤ j → Lt (.Psi ξ π (pred X)) (xcT pre w j) := by
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact lt_of_lt_of_leY hP (hγtF N) (hγtF _) hPN (mono_le_seq hγtF H.mono (by omega))
  have hD : ∀ n W₁, WNF W₁ → Lt (xcT pre w n) W₁ →
      Le W₁ (nsum (xcT pre w (n + 1)) (.Psi ξ π (pred X))) → DescT (xcT pre w n) W₁ := by
    intro n W₁ hW₁F h1 h2
    have hL := lbi_chain_seq hxF hxm hLx (N + 1) n
    have hlt : Lt (nsum (xcT pre w (n + 1)) (.Psi ξ π (pred X))) (xcT pre w (n + (N + 1) + 1)) := by
      have hp : isPrincipal (xcT pre w (n + (N + 1) + 1)) = true := hxp _
      exact nsum_lt_prin (hxF _) hP hp (lt_seq_of_lt hxF hxm (by omega)) (hPx _ (by omega))
    exact descT_of_LBI ⟨W₁, hW₁F⟩ (Or.inr h1)
      (LBI.mono hW₁F (hxF _) hL (Or.inr (lt_of_le_of_ltY hW₁F (wnf_nsum (hxF _) hP) (hxF _) h2 hlt)))
  -- 本体
  have hI := seqI_dom_nat ht hd
  intro n
  have hy := hnat n
  have hy' := hnat (n + 1)
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  have hyt := (hI.1.good n).2.1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hy] at hyF hyt
  rw [hy'] at hy'F
  rw [hy, hy'] at hR
  have hret : ∀ u, WNF u → isPrincipal u = true → Lt (.Psi ξ π (pred X)) u →
      Lt u (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) → Lt (.Psi ξ π (pred X)) (fund u .zero) := by
    intro u hu hup h1 h2
    have h2' := lt_transY hu hyF ht h2 hyt
    rcases hξ with ⟨hmi, hξ0⟩ | ⟨hmi, -, -⟩
    · subst hξ0
      exact seed_return_mi1 ht hs hP hmi u hu hup h1 h2'
    · have hξ0 : ξ ≠ .zero := fun e => hmi (by rw [hmiξ, e]; rfl)
      exact seed_return_M ht hs hP hξ0 hmiξ (fun c e => by rw [hπe] at e; cases e)
        (idxC4_of_lt hP hξπ) u hu hup h1 h2'
  have hxP := fun k => wnf_nsum (hxF k) hP
  have hfrA : ∀ k f, f ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) k) → Le f (.Psi ξ π (pred X)) := by
    intro k f hf
    rcases mem_fr_oadd hpreF (hxP k) hf with hf | hf
    · exact Or.inr (hfrH f hf)
    · rcases mem_fr_nsum (hxF k) hP hf with hf | hf
      · exact Or.inr (hfrx k f hf)
      · rw [hfrP0, List.mem_singleton] at hf
        exact Or.inl hf
  have hPm : (.Psi ξ π (pred X)) ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) :=
    fr_oadd_of_right hpreF (hxP n) (fr_nsum_of_right (hxF n) hP (mem_fr_self (Or.inr ⟨_, _, _, rfl⟩) hPκ))
  have hPy : Lt (.Psi ξ π (pred X)) (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) := FWOrder.k2 hyF _ hPm
  have hAA' : Lt (fsAc pre w (.Psi ξ π (pred X)) n) (fsAc pre w (.Psi ξ π (pred X)) (n + 1)) :=
    oadd_lt_oadd hpreF (hxP n) (hxP (n + 1)) (nsum_lt_left (hxF n) (hxF (n + 1)) hP (hxm n))
  have hO := other_fseed hyF hy'F hAA' hPF (hfrA n) (hfrA (n + 1)) hPy (hFL n (hfrA n) hPm hyF)
  rw [hy, hy']
  exact lbi_fseed_gen hP hκF hκt rfl (Or.inr ⟨_, _, _, rfl⟩) hPκ (by intro e; cases e) hΩ hK hfrP0 hN
    (hxF n) (hxF (n + 1)) (hxne n) (hxK n) (hxK (n + 1)) hPK hκK
    hlow hPne hfrH (hfrx n) (hfrx (n + 1)) (hsplit n) (hsplit (n + 1)) (hLx n) (hD n) hyF hy'F hret hR hO

/-- `SuccDeadRest9` から始点が調整の塔の列を除いたもの -/
def SuccDeadRest10 : Prop :=
  ∀ π X ξ (pre : List Tm) R r, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ → Lt (mi π) π →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = none →
    (info (.Psi .zero π X)).seq = famSeq (info π).fam π (some (.Psi ξ π (pred X))) →
    SubLad (.Psi .zero π X) → ¬ ((∃ c, π = .Om c) ∨ ∃ m, π = .Xi m .one) →
    ¬ (∃ (κ : Tm) (m : Nat) (A : Tm) (pre' : List Tm), XiCl m κ ∧ (∀ s, s ∈ pre' → s = .K m) ∧
      NFL (pre' ++ [.K m]) ∧ ltB (.K m) π = false ∧ Lt (.Psi ξ π (pred X)) κ ∧
      oadd (base (.K m)) (.Psi ξ π (pred X)) = .Psi ξ π (pred X) ∧
      (info (.Psi .zero π X)).seq = sKGmc π m κ A pre' (.Psi ξ π (pred X))) →
    ¬ (∃ (m : Nat) (pre' : List Tm), 1 ≤ m ∧ (∀ s, s ∈ pre' → s = .K m) ∧ NFL pre' ∧ ltB (.K m) π = false ∧
      Lt (.Psi ξ π (pred X)) (.K m) ∧ oadd (base (.K m)) (.Psi ξ π (pred X)) = .Psi ξ π (pred X) ∧
      (info (.Psi .zero π X)).seq = .app π (.xi m) pre' (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (∃ (κ ζπ γ : Tm) (m : Nat) (pre' rest : List Tm), FSeedCase π X ξ κ ζπ γ m pre' rest) →
    ¬ (∃ (κ ζπ γ σ : Tm) (pre' rest : List Tm), FSeedSCase π X ξ κ ζπ γ σ pre' rest) →
    ¬ (∃ (κ ζπ γ : Tm) (pre' rest : List Tm), FSeedBCase π X ξ κ ζπ γ pre' rest) →
    ¬ (∃ (κ ζπ γ R' : Tm) (pre' : List Tm), FMDeadCase π X ξ κ ζπ γ R' pre') →
    ¬ (∃ (κ ζπ γ : Tm) (pre' rest : List Tm) (w : Tm), FSeedCCase π X ξ κ ζπ γ pre' rest w) →
    LadL (info (.Psi .zero π X)).seq

theorem succDeadRest9_of (hF : FSeedCFloor) (h : SuccDeadRest10) : SuccDeadRest9 := by
  intro π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC hS hB hM
  by_cases hQ : ∃ (κ ζπ γ : Tm) (pre' rest : List Tm) (w : Tm), FSeedCCase π X ξ κ ζπ γ pre' rest w
  · obtain ⟨κ, ζπ, γ, pre', rest, w, hcase⟩ := hQ
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_fseed_Kc ht hd' hs hval hξ hμπ hcase
      (hF π X ξ κ ζπ γ pre' rest w ht hd' hs hval hξ hμπ hcase) n
  · exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC hS hB hM hQ

theorem ladderLB_of_leaves83 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hFC : FSeedCFloor) (hFSF : FSeedFloor2)
    (hFSS : FSeedFloorS) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves82 hI hD hS hSA (succDeadRest9_of hFC hSD) hFSF hFSS hSI hFS hFL hFM

/-- 葉：`FSeedCFloor` に `FSeedFloor2` と同じ仮定を足したもの -/
def FSeedCFloor2 : Prop :=
  ∀ π X ξ κ ζπ γ (pre rest : List Tm) w, WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FSeedCCase π X ξ κ ζπ γ pre rest w →
    ∀ n, (∀ f, f ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) → (.Psi ξ π (pred X)) ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → WNF (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsAc pre w (.Psi ξ π (pred X)) n) c → Lt c (fsAc pre w (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      ((∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))) ∨
        ∃ p q, Le (.Psi ξ π (pred X)) p ∧ Le p q ∧ (fund (base (.Psi ζ κ c)) .zero) = (insertAtM κ (info κ).fam (.Psi ζ κ c) q c (info c).sums).first ∧
          ¬ ∃ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e ∧ Le (fsAc pre w (.Psi ξ π (pred X)) n) e) →
      Le (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)

theorem fSeedCFloor_of (h : FSeedCFloor2) : FSeedCFloor := by
  intro π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk
  have hAF := hyF.psi.aF
  have hPF : WNF (.Psi ξ π (pred X)) := hAF.of_mem_subs (fr_spec hPm).1
  have hb := wnf_base_psi hk hζ
  obtain ⟨e0, hF0F, hseed⟩ := base_fund0 hk hζ
  by_cases hsm : ∀ f, f ∈ fr (.Psi ζ κ c) (.Psi ζ κ c) → Lt f (.Psi ξ π (pred X))
  · exact h π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk (Or.inl hsm)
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
    have hfrF0 : ∀ g, g ∈ fr κ (fsAc pre w (.Psi ξ π (pred X)) n) → Lt g (fund (base (.Psi ζ κ c)) .zero) := fun g hg =>
      lt_of_le_of_ltY (hAF.of_mem_subs (fr_spec hg).1) hpF hF0F
        (le_transY (hAF.of_mem_subs (fr_spec hg).1) hPF hpF (hfrA g hg) hPp) hpF0
    have key : ∀ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e → Le (fsAc pre w (.Psi ξ π (pred X)) n) e → Le (.Psi .zero κ (fsAc pre w (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero) := by
      intro s e he hAe
      rw [he] at hF0F hfrF0 ⊢
      exact psi0_le_of_form hyF hF0F hAe hfrF0
    rw [hm] at e0
    rcases mahlo_first_cases κ (info κ).fam (.Psi ζ κ c) c (info c).sums ζ (info ζ).sums p with ⟨z, hz⟩ | ⟨q, hpq, heq⟩
    · exact key z c (e0.trans hz) hAc
    · by_cases hform : ∃ s e, (fund (base (.Psi ζ κ c)) .zero) = .Psi s κ e ∧ Le (fsAc pre w (.Psi ξ π (pred X)) n) e
      · obtain ⟨s, e, he, hAe⟩ := hform
        exact key s e he hAe
      · refine h π X ξ κ ζπ γ pre rest w ht hd hs hval hξ hμπ hC n hfrA hPm hyF ζ c hk hζ hAc hcA' hfrc hyk
          (Or.inr ⟨p, q, hPp, hpq, ?_, hform⟩)
        rw [e0, heq]

theorem ladderLB_of_leaves84 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest10) (hFC : FSeedCFloor2) (hFSF : FSeedFloor2)
    (hFSS : FSeedFloorS) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5)
    (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves83 hI hD hS hSA hSD (fSeedCFloor_of hFC) hFSF hFSS hSI hFS hFL hFM

end RTKA.Fund
