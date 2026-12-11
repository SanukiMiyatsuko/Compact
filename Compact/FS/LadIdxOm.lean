import Compact.FS.LadIdxGr

/-! Mahlo 添字の塔で、添字の上限 `mi π` が極限、その最後の加数 `R` が ω 型で目標未満、前の加数が `K_m`
（`m = lev π`）の場合（例：`Ψ^0_{Ξ_1(ω)}(X)`（`X` は後者）の列 `Ψ^{n+2}_{Ξ_1(ω)}(X - 1)`、
`Ψ^0_{Ξ_1(K_1 + ω)}(X)` の列 `Ψ^{K_1 + n + 2}_{Ξ_1(K_1+ω)}(X - 1)`）。

* `idxOm_nat`：列の項は `Ψ^{pre ⊕ R[n]}_π(X - 1)`。
* 鎖の端の下界は、`R` の列の梯子（部分項の仮定 `SubLad`）から `idx_top_preM` で。
* 閉包の条件 `pre ⊕ R[n+1] ∈ C(X - 1, d)`（`d > y`）は、`R ∈ C(X - 1, π)`（`mi π` の加数）と、`R` の前線
  （`π` について）が `π` の前線で `y` 未満（`FWOrder.k2t`）なことから `inC_of_fr_lt`、列の上界の不変量で `R[n+1]` へ。
* `ladL_idxOm`。 -/

namespace RTKA.Fund

open Tm W

/-- `K_m` の並びの後に `K_m` を足した列は標準形の加数の列 -/
theorem nfl_preK {m : Nat} (hm : 1 ≤ m) {pre : List Tm} (hpreK : ∀ s, s ∈ pre → s = .K m) :
    NFL (pre ++ [.K m]) := by
  obtain ⟨j, rfl⟩ : ∃ j, pre = List.replicate j (.K m) := ⟨_, List.eq_replicate_iff.mpr ⟨rfl, hpreK⟩⟩
  rw [← List.replicate_succ']
  exact nfl_replicate (WNF.K' hm) rfl _

/-- `mi π` の部分項は `π` の部分項（`π` は `Ξ`・Mahlo 型） -/
theorem subs_mi_of_tgt {π u : Tm} (hπ : ∀ c, π ≠ .Om c) (hπt : IsTgt π) (hu : u ∈ subs (mi π)) :
    u ∈ subs π := by
  rcases hπt with ⟨c, e, -⟩ | ⟨n, p, e⟩ | ⟨ζ, κ, b, e, -⟩
  · exact absurd e (hπ c)
  · subst e
    exact subs_xi hu
  · subst e
    exact subs_psi_s hu

/-- 添字の生成で ω 型の列の項 -/
theorem idxOm_nat {π Y : Tm} {pre : List Tm} {R : Tm} {r : SeqD} (hdr : r.dom = .omega) (n : Nat)
    (hx : WNF (r.nat n)) :
    (SeqD.app π (.idx π Y) pre R r .zero .zero).nat n = .Psi (oadd (ofSummands pre) (r.nat n)) π Y := by
  simp only [SeqD.nat, hdr, Gen.ap, combine]
  rw [zero_nsum _ hx, zero_nsum _ hx]

/-- ω 型の添字の塔の梯子：`mi π = pre ⊕ R`（極限）、`R` は ω 型で `π` 未満、`pre` は `K_m` の並び -/
theorem ladL_idxOm {π X R : Tm} {pre : List Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hmi : mi π ≠ .one)
    (hsq : summands (mi π) = pre ++ [R]) (hdR : dom R = .omega) (hRπ : Lt R π)
    (hpreK : ∀ s, s ∈ pre → s = .K (lev π))
    (he : (info (.Psi .zero π X)).seq = .app π (.idx π (pred X)) pre R (info R).seq .zero .zero)
    (hsub : SubLad (.Psi .zero π X)) : LadL (info (.Psi .zero π X)).seq := by
  refine ladL_of_nat fun hd n => ?_
  have hd2 : dom (.Psi .zero π X) = .omega := hd
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have hπO : ∀ c, π ≠ .Om c := fun c e => hmi (by rw [e]; rfl)
  have hπ0 : π ≠ .zero := fun e => by
    rw [e] at hπt
    rcases hπt with ⟨c, h, -⟩ | ⟨m', q', h⟩ | ⟨s', ρ', a', h, -⟩ <;> cases h
  have hm : 1 ≤ lev π := lev_posY hπF hπ0
  have hK : WNF (.K (lev π)) := WNF.K' hm
  have hπK : Lt π (.K (lev π)) := lt_of_lev_lt' (by simp only [lev]; omega)
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have hYF : WNF (pred X) := C.hYF
  have hNμ : NFL (pre ++ [R]) := hsq ▸ nfl_summands hμF
  have hpreN : NFL pre := nfl_append_left hNμ
  have hpreF := wnf_ofSummands hpreN
  have hRmem : R ∈ summands (mi π) := by
    rw [hsq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hRF : WNF R := hμF.of_mem_subs (mem_subs_of_mem_summands hRmem)
  have hRK : Lt R (.K (lev π)) := lt_transY hRF hπF hK hRπ hπK
  have hIR := seqI_dom_nat hRF hdR
  have hRg := hIR.1.good
  have hnat : ∀ k, (info (.Psi .zero π X)).seq.nat k =
      .Psi (oadd (ofSummands pre) ((info R).seq.nat k)) π (pred X) := by
    intro k
    rw [he]
    exact idxOm_nat hdR k (hRg k).1
  have hI := seqI_dom_nat ht hd2
  have hyF := (hI.1.good n).1
  have hy'F := (hI.1.good (n + 1)).1
  rw [hnat n] at hyF
  rw [hnat (n + 1)] at hy'F
  -- `R` の列の梯子
  have hLR : LBI ((info R).seq.nat n) ((info R).seq.nat (n + 1)) := by
    have hRs : R ∈ subs (.Psi .zero π X) :=
      subs_psi_p (subs_mi_of_tgt hπO hπt (mem_subs_of_mem_summands hRmem))
    have hRne : R ≠ .Psi .zero π X := by
      refine ne_of_size_lt ?_
      have h1 := size_le_of_mem_subs (subs_mi_of_tgt hπO hπt (mem_subs_of_mem_summands hRmem))
      simp only [Tm.size]
      omega
    have h := hsub R hRs hRne
    unfold LadL at h
    rw [show (info R).seq.dom = dom R from rfl, hdR] at h
    exact h n
  obtain ⟨hγF, hγR, hγγ'⟩ := hRg n
  obtain ⟨hγ'F, hγ'R, -⟩ := hRg (n + 1)
  have hγK : Lt ((info R).seq.nat n) (.K (lev π)) := lt_transY hγF hRF hK hγR hRK
  have hγ'π : Lt ((info R).seq.nat (n + 1)) π := lt_transY hγ'F hRF hπF hγ'R hRπ
  have hγ'K : Lt ((info R).seq.nat (n + 1)) (.K (lev π)) := lt_transY hγ'F hπF hK hγ'π hπK
  obtain ⟨hKB, -⟩ := kbm_oadd_pre hm hpreK hpreN hγF hγK
  obtain ⟨-, hs'⟩ := kbm_oadd_pre hm hpreK hpreN hγ'F hγ'K
  rw [hnat n, hnat (n + 1)]
  refine lbi_idx_core hyF hy'F hπO ?_ ?_ ?_ (idxC4_of_KBm hm hyF rfl hKB)
    (idx_top_preM hm (nfl_preK hm hpreK) hpreK hyF hγF hγK hγ'F hγ'π hπK hLR)
  · -- 添字は 0 でない
    intro e
    have h0 : summands (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) = [] := by
      rw [e]
      rfl
    rw [hs'] at h0
    exact hIR.1.pos (n + 1) (eq_zero_of_summands_nil (List.append_eq_nil_iff.mp h0).2)
  · -- 正則項の下界
    intro w hw hreg h1 h2
    rw [← hnat n] at h1 ⊢
    rw [← hnat (n + 1)] at h2
    exact lt_base_of_interval ht hd2 n hw hreg h1 h2
  · -- 閉包の条件
    intro d hdF hyd
    have hRC : inC R (pred X) d = true := by
      have h0 : inC R (pred X) π = true := inC_of_mem_summands hμF C.hμ1 hRmem
      by_cases hdπ : Lt π d
      · exact inC_mono_d hπF hdF (Or.inr hdπ) hRF h0
      · refine inC_of_fr_lt hRF hπF hdF hYF hYF h0 (le_of_not_ltY hπF hdF hdπ) (Or.inl rfl) fun w hw => ?_
        have hwμ : w ∈ fr π (mi π) := (mem_fr_iff hμF).mpr ⟨R, hRmem, hw⟩
        have hwπ := fr_mi_sub hπt hwμ
        have hwF : WNF w := hπF.of_mem_subs (fr_spec hwπ).1
        exact lt_transY hwF hyF hdF (FWOrder.k2t hyF w hwπ) hyd
    have hγ'C : inC ((info R).seq.nat (n + 1)) (pred X) d = true := hIR.1.ub (pred X) d (n + 1) hYF hdF hRC
    refine (inC_iff_summands (wnf_oadd hpreF hγ'F)).mpr fun u hu => ?_
    rw [hs'] at hu
    rcases List.mem_append.mp hu with hu | hu
    · rw [hpreK u hu]
      exact inC_K _ _ _
    · exact inC_of_mem_summands hγ'F hγ'C hu


/-- `SuccIdxRest11` のうち、`mi π` が極限で最後の加数 `R` が ω 型・目標未満、前の加数が `K_m`（`m = lev π`）の
    場合も除いたもの -/
def SuccIdxRest12 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (m : Nat) (q : Tm) (pre : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ¬ (∃ (m : Nat) (q : Tm) (pre rest : List Tm), π = .Xi m q ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands q = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc q = true) →
    ¬ (∃ q γ, π = .Psi (.K 1) (.Xi 1 q) γ ∧ Le (.K 1) q) →
    ¬ (∃ (m : Nat) (q q' γ : Tm) (pre : List Tm), π = .Psi q (.Xi m q') γ ∧ Le (.K m) q' ∧
      (∀ s, s ∈ pre → s = .K m) ∧ (summands q = pre ++ [.K m] ∨ summands q = pre ++ [.K m, .one])) →
    ¬ (∃ (m : Nat) (pre rest : List Tm), XiCl m π ∧ (∀ s, s ∈ pre → s = .K m) ∧
      summands (mi π) = pre ++ .K m :: rest ∧ rest ≠ [] ∧ (∀ s, s ∈ rest → Lt s π) ∧ isSucc (mi π) = true) →
    ¬ (∃ (m : Nat) (pre : List Tm), XiCl m π ∧ (∀ s, s ∈ pre → s = .K m) ∧
      (summands (mi π) = pre ++ [.K m] ∨ summands (mi π) = pre ++ [.K m, .one])) →
    ¬ (¬ isSucc (mi π) = true ∧ ∃ (pre : List Tm) (R : Tm), summands (mi π) = pre ++ [R] ∧
      dom R = .omega ∧ Lt R π ∧ ∀ s, s ∈ pre → s = .K (lev π)) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest11_of (h : SuccIdxRest12) : SuccIdxRest11 := by
  intro π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hn6 hcase he hsub
  by_cases hc : ¬ isSucc (mi π) = true ∧ ∃ (pre : List Tm) (R : Tm), summands (mi π) = pre ++ [R] ∧
      dom R = .omega ∧ Lt R π ∧ ∀ s, s ∈ pre → s = .K (lev π)
  · obtain ⟨hns, pre, R, hsq, hdR, hRπ, hpreK⟩ := hc
    rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
    · exact absurd hsμ hns
    · have hpre : preT (info (mi π)).sums = pre := by
        rw [preT_info, hsq]
        simp
      have hR : lastT (info (mi π)).sums = R := by
        rw [lastT_info, hsq]
        simp
      have hr : lastS (info (mi π)).sums = (info R).seq := by
        rw [lastS_coh (coh_sums (mi π)), hR]
      rw [hpre, hR, hr, mkApp_idx_zero] at hse
      have hs1 : s = .app π (.idx π (pred X)) pre R (info R).seq .zero .zero := hse
      subst hs1
      have h := ladL_idxOm ht hs hval hmi hsq hdR hRπ hpreK he hsub
      rwa [he] at h
  · exact h π X s ht hs hval hmi hn1 hπS hn2 hn3 hn4 hn5 hn6 hc hcase he hsub

/-- 全体の帰着（ω 型の添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves62 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest22) (hSD : SuccDeadRest) (hSI : SuccIdxRest12) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves61 hI hD hS hSA hSD (succIdxRest11_of hSI) hSM hFS hFL hFM

end RTKA.Fund
