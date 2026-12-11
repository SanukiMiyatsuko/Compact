import Compact.FS.LadXiSeed

/-! K の対角化の旧方式（`kOld`：近似が `K_m⁺` を越えうる）。

塔は項によらない仮想的な崩壊の列 `virtK m k = Ξ_m((ψ₀ ⊕ g_k) ⊕ Ξ_m(K_m⁺))`（`K_m` で共終）。
* `lbi_virtK`：塔の区間の下界。種 `Ξ_m(K_m⁺)` の種つきの床の下界 `xiFB_seed`（種の厳密な戻りは `lbi_xi_top_K`）と、
  目標の不変量（崩壊の目標は `K_m⁺` だけ）による正則項の下界。
* `desc_of_tower`：区間の下界の鎖と共終性から、`(x_n, R)` の元は `x_n` を降下列に持つ。
* `lbi_diag_Kold`：調整なしの旧方式の列 `t[n] = Ψ^0_π(pre ⊕ K_m[γ_n])` は、列の側の性質が塔の下界の鎖から出るので
  `lbi_psi_of_tside`。 -/

namespace RTKA.Fund

open Tm W

/-! ### 仮想的な崩壊の塔 -/

/-- `ψ₀ ⊕ g_k` の加数は `K_m` より大 -/
theorem summands_virtE_K {m : Nat} (hm : 1 ≤ m) (k : Nat) :
    ∀ u, u ∈ summands (oadd (.Psi .zero (succK m) .zero) (virtG m k)) → Le (.K m) u := by
  intro u hu
  cases k with
  | zero =>
    rw [show virtG m 0 = .zero from rfl, oadd_zero, summands_principal rfl, List.mem_singleton] at hu
    subst hu
    exact Or.inr (K_lt_psiKp hm (wnf_psi0K hm))
  | succ k =>
    rw [virtE_succ hm k, summands_principal rfl, List.mem_singleton] at hu
    subst hu
    exact Or.inr (K_lt_psiKp hm (virtG_spec hm (k + 1)).1)

theorem nsum_virtE {m : Nat} (hm : 1 ≤ m) (k : Nat) :
    nsum (oadd (.Psi .zero (succK m) .zero) (virtG m k)) (.Xi m (succK m)) =
      oadd (oadd (.Psi .zero (succK m) .zero) (virtG m k)) (.Xi m (succK m)) := by
  have hEF := virtE_F hm k
  have e := nsum_oadd_pre (nfl_summands hEF) WNF.zero (wnf_xiS hm) rfl (fun s _ u hu => by simp [summands] at hu)
    (fun s hs => le_transY (wnf_xiS hm) (WNF.K' hm) ((nfl_summands hEF).1 s hs).1 (Or.inr (xiS_lt_K hm))
      (summands_virtE_K hm k s hs))
  rw [ofSummands_summands _ hEF, oadd_zero, zero_nsum _ (wnf_xiS hm)] at e
  exact e

/-- 仮想的な崩壊の塔の区間の下界 -/
theorem lbi_virtK {m : Nat} (hm : 1 ≤ m) (k : Nat) : LBI (virtK m k) (virtK m (k + 1)) := by
  have hP := wnf_xiS hm
  have hPK := xiS_lt_K hm
  have e : ∀ j, virtK m j =
      .Xi m (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m j)) (.Xi m (succK m))) := fun j => by
    unfold virtK
    rw [nsum_virtE hm j]
  have hy : ∀ j, WNF (.Xi m (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m j)) (.Xi m (succK m)))) :=
    fun j => by rw [← e j]; exact wnf_virtK hm j
  have hV : Lt (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m (k + 1))) (.Xi m (succK m))) (succK m) := by
    rw [← nsum_virtE hm (k + 1)]
    exact virtA_lt hm (k + 1)
  have hSR := lbi_xi_top_K hm (hy k) ((lt_K_iffY (hy k) hm).mpr (Nat.le_refl _))
  have hFB := xiFB_seed hP (hy k) (hy (k + 1)) (virtE_F hm k) (virtE_F hm (k + 1)) (summands_virtE_K hm k)
    (summands_virtE_K hm (k + 1)) (fun f hf => ((fr_virt_nil hm k).2 f hf).elim) (lbi_virtE hm k)
    (Or.inr (virtE_mono hm k)) hV hSR
  have hR : RegLB (.Xi m (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m k)) (.Xi m (succK m))))
      (.Xi m (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m (k + 1))) (.Xi m (succK m)))) :=
    regLB_of_tgt (hy k) (hy (k + 1)) (fun _ => False)
      (fun s ρ a hmem => by rw [← e k] at hmem; exact tgtOK_virtK (fun _ => False) m k s ρ a hmem) (fun ρ h => h.elim)
  have hPy : Lt (.Xi m (succK m)) (.Xi m (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m k)) (.Xi m (succK m)))) := by
    rw [← e k]
    exact xiS_lt_virtK hm k
  have hfr' : ∀ f, f ∈ fr (.K m) (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m (k + 1))) (.Xi m (succK m))) →
      Le f (.Xi m (oadd (oadd (.Psi .zero (succK m) .zero) (virtG m k)) (.Xi m (succK m)))) := by
    intro f hf
    rcases mem_fr_oadd (virtE_F hm (k + 1)) hP hf with h | h
    · exact ((fr_virt_nil hm (k + 1)).2 f h).elim
    · rw [eq_of_mem_fr_node (Or.inl ⟨m, succK m, rfl⟩) hPK h]
      exact Or.inr hPy
  rw [e k, e (k + 1)]
  exact lbi_xi_fb (hy k) (hy (k + 1)) hfr' hR hFB

/-! ### 一般の塔の降下列 -/

theorem mono_le_seq {x : Nat → Tm} (hxF : ∀ k, WNF (x k)) (hmono : ∀ k, Lt (x k) (x (k + 1))) :
    ∀ {a b : Nat}, a ≤ b → Le (x a) (x b) := by
  intro a b h
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih => exact le_transY (hxF a) (hxF (a + d)) (hxF (a + d + 1)) (ih (by omega)) (Or.inr (hmono (a + d)))

/-- 列 `x` の隣り合う項の区間の下界の鎖 -/
theorem lbi_chain_seq {x : Nat → Tm} (hxF : ∀ k, WNF (x k)) (hmono : ∀ k, Lt (x k) (x (k + 1)))
    (hL : ∀ k, LBI (x k) (x (k + 1))) : ∀ j n, LBI (x n) (x (n + j + 1)) := by
  intro j
  induction j with
  | zero => intro n; exact hL n
  | succ j ih =>
    intro n
    have hle : Le (x n) (x (n + j + 1)) := mono_le_seq hxF hmono (by omega)
    exact LBI.trans (hxF n) (hxF (n + j + 1)) hle (ih n) (hL (n + j + 1))

/-- 区間の下界の鎖と共終性から、`(x_n, R)` の元は `x_n` を降下列に持つ -/
theorem desc_of_tower {x : Nat → Tm} {R : Tm} (hxF : ∀ k, WNF (x k)) (hmono : ∀ k, Lt (x k) (x (k + 1)))
    (hL : ∀ k, LBI (x k) (x (k + 1))) (hcof : ∀ c, WNF c → Lt c R → ∃ k, Lt c (x k)) (n : Nat) :
    ∀ c, WNF c → Lt (x n) c → Lt c R → DescT (x n) c := by
  intro c hcF h1 h2
  obtain ⟨M, hM⟩ := hcof c hcF h2
  have hnM : n < M := by
    rcases Nat.lt_or_ge n M with h | h
    · exact h
    · exact absurd (lt_transY (hxF n) hcF (hxF n) h1
        (lt_of_lt_of_leY hcF (hxF M) (hxF n) hM (mono_le_seq hxF hmono h))) (Lt.irrefl _)
  obtain ⟨j, rfl⟩ : ∃ j, M = n + j + 1 := ⟨M - n - 1, by omega⟩
  have hLc : LBI (x n) c := LBI.mono hcF (hxF _) (lbi_chain_seq hxF hmono hL j n) (Or.inr hM)
  exact descT_of_LBI ⟨c, hcF⟩ (Or.inr h1) hLc

end RTKA.Fund

namespace RTKA.Fund

open Tm W

/-! ### 旧方式の塔の計算 -/

theorem kOld_canon {π : Tm} {m : Nat} {pre : List Tm} (hold : kOld m pre (.K m) = true) :
    canonK (.K m) (.psi0 π) pre (.K m) = false := by
  simp [canonK, hold]

theorem kOld_out {π : Tm} {m : Nat} {pre : List Tm} (hold : kOld m pre (.K m) = true) :
    outsideMode π (.K m) (.psi0 π) pre (.K m) = true := by
  simp [outsideMode, hold]

theorem argOf_Kold {π γ : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (hold : kOld m pre (.K m) = true)
    (hx : WNF (r.big γ)) :
    argOf π (.K m) (.psi0 π) pre (.K m) r .zero .zero γ = oadd (ofSummands pre) (r.big γ) := by
  unfold argOf
  rw [kOld_canon hold, kOld_out hold]
  simp only [Bool.false_eq_true, ↓reduceIte]
  show oadd (ofSummands pre) (nsum (oadd .zero (r.big γ)) .zero) = _
  rw [zero_oadd hx, nsum_zero _ hx]

theorem gam_Kold0 {π : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (hold : kOld m pre (.K m) = true) :
    gam π (.K m) (.psi0 π) pre (.K m) r .zero .zero 0 = .zero := by
  show (if canonK (.K m) (.psi0 π) pre (.K m) then _ else
    if outsideMode π (.K m) (.psi0 π) pre (.K m) then _ else _) = _
  rw [kOld_canon hold, kOld_out hold]
  rfl

theorem gam_Kold {π : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (hold : kOld m pre (.K m) = true) (k : Nat) :
    gam π (.K m) (.psi0 π) pre (.K m) r .zero .zero (k + 1) =
      col (.K m) (argOf π (.K m) (.psi0 π) pre (.K m) r .zero .zero
        (gam π (.K m) (.psi0 π) pre (.K m) r .zero .zero k)) k := by
  show (if canonK (.K m) (.psi0 π) pre (.K m) then _ else
    if outsideMode π (.K m) (.psi0 π) pre (.K m) then _ else _) = _
  rw [kOld_canon hold, kOld_out hold]
  rfl

/-- 調整なしの旧方式の K の対角化の列：`t[n] = Ψ^0_π(pre ⊕ K_m[γ_n])`、`γ_{k+1} = virtK m k`（`X = K_1⁺ + K_1` の
    最初の段だけ `Ξ_1(K_1⁺)`） -/
theorem lbi_diag_Kold {π X : Tm} {m : Nat} (ht : WNF (.Psi .zero π X)) (hd : dom (.Psi .zero π X) = .omega)
    {pre : List Tm} (hsum : summands X = pre ++ [.K m]) (hlt : ltB (.K m) π = false)
    (hold : kOld m pre (.K m) = true) (i j : Nat)
    (he : (info (.Psi .zero π X)).seq =
      shiftN i (.app π (.psi0 π) pre (.K m) (shiftN j (info (.K m)).seq) .zero .zero)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hXF := ht.psi.aF
  have hN : NFL (pre ++ [.K m]) := hsum ▸ nfl_summands hXF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hKF : WNF (.K m) := (hN.1 (.K m) (List.mem_append_right _ (List.mem_singleton.mpr rfl))).1
  have hm : 1 ≤ m := hKF.k
  have hS := WNF.succK hm
  have hbF : WNF (base (.K m)) := wnf_base_K m
  have hbK : Lt (base (.K m)) (.K m) := base_K_lt m
  -- `pre ≥ K_m⁺`
  have hpreS : Le (succK m) (ofSummands pre) := by
    refine le_of_not_ltY hpreF hS fun h => ?_
    have h1 : Lt (oadd (ofSummands pre) (.K m)) (succK m) := oadd_lt_prin hpreF hKF rfl h (WFY.K_lt_succK hm)
    have h2 : Le (succK m) (oadd (ofSummands pre) (.K m)) := le_of_ne_gtY hS (wnf_oadd hpreF hKF) (leB_iff.mp hold)
    exact not_lt_of_leY hS (wnf_oadd hpreF hKF) h2 h1
  -- 塔の項 `x_k = K_m[γ_k]`
  let γ : Nat → Tm := gam π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq .zero .zero
  have hbig : ∀ ξ, (info (.K m)).seq.big ξ = oadd (base (.K m)) ξ := fun _ => rfl
  have hγ0 : γ 0 = .zero := gam_Kold0 hold
  -- 各段の形
  have hstep : ∀ k, WNF ((info (.K m)).seq.big (γ k)) → Lt ((info (.K m)).seq.big (γ k)) (.K m) →
      γ (k + 1) = virtK m k ∨ (γ (k + 1) = .Xi m (succK m) ∧ oadd (ofSummands pre) ((info (.K m)).seq.big (γ k)) = succK m) := by
    intro k hxF _
    have e1 : γ (k + 1) = col (.K m) (oadd (ofSummands pre) ((info (.K m)).seq.big (γ k))) k := by
      show gam π (.K m) (.psi0 π) pre (.K m) (info (.K m)).seq .zero .zero (k + 1) = _
      rw [gam_Kold hold, argOf_Kold hold hxF]
    have hδF := wnf_oadd hpreF hxF
    have hδS : Le (succK m) (oadd (ofSummands pre) ((info (.K m)).seq.big (γ k))) :=
      le_transY hS hpreF hδF hpreS (le_oadd_left hpreF hxF)
    have hδ0 : oadd (ofSummands pre) ((info (.K m)).seq.big (γ k)) ≠ .zero := fun e => by
      rw [e] at hδS
      exact not_lt_zero _ (lt_of_lt_of_leY (WNF.K' hm) hS WNF.zero (WFY.K_lt_succK hm) hδS |> fun h => h)
    rcases hδS with e | hlt'
    · right
      refine ⟨?_, e.symm⟩
      rw [e1, col_K_le hδ0 (leB_iff.mpr (ne_gt_of_le (Or.inl e.symm))), ← e]
    · left
      rw [e1, col_K_gt hδ0 (fun h => not_lt_of_leY hδF hS (le_of_ne_gtY hδF hS (leB_iff.mp h)) hlt')]
  -- 塔の引数の列 `x_k`
  obtain ⟨xk, hxk⟩ : ∃ f : Nat → Tm, ∀ k, f k = (info (.K m)).seq.big (γ k) := ⟨_, fun _ => rfl⟩
  have hbv : ∀ k, oadd (base (.K m)) (virtK m k) = virtK m k := fun k => oadd_base_xi (wnf_virtK hm k)
  have hbS : oadd (base (.K m)) (.Xi m (succK m)) = .Xi m (succK m) := oadd_base_xi (wnf_xiS hm)
  have hpre_lt : ∀ y, WNF y → y ≠ .zero → Lt (ofSummands pre) (oadd (ofSummands pre) y) := fun y hy hy0 => by
    have := oadd_lt_oadd hpreF WNF.zero hy (zero_lt hy0)
    rwa [oadd_zero] at this
  have hQ : ∀ k, WNF (xk k) ∧ Lt (xk k) (.K m) ∧
      ∀ k', k = k' + 1 → (xk k = virtK m k' ∨ (k' = 0 ∧ xk k = .Xi m (succK m))) := by
    intro k
    induction k with
    | zero =>
      rw [hxk, hγ0, hbig, oadd_zero]
      exact ⟨hbF, hbK, fun k' e => absurd e (by omega)⟩
    | succ k ih =>
      obtain ⟨hxF', hxK', hsh⟩ := ih
      rw [hxk] at hxF' hxK'
      rcases hstep k hxF' hxK' with e | ⟨e, he'⟩
      · rw [hxk, e, hbig, hbv]
        exact ⟨wnf_virtK hm k, virtK_lt_K hm k, fun k' e' => by
          cases e'
          exact Or.inl rfl⟩
      · rw [hxk, e, hbig, hbS]
        refine ⟨wnf_xiS hm, xiS_lt_K hm, fun k' e' => ?_⟩
        cases e'
        refine Or.inr ⟨?_, rfl⟩
        rcases k with _ | k
        · rfl
        · exfalso
          have hx0 : (info (.K m)).seq.big (γ (k + 1)) ≠ .zero := by
            rw [← hxk]
            rcases hsh k rfl with h | ⟨-, h⟩ <;> rw [h] <;> intro e0 <;> cases e0
          have h1 := hpre_lt _ hxF' hx0
          rw [he'] at h1
          exact not_lt_of_leY hS hpreF hpreS h1
  have hxF : ∀ k, WNF (xk k) := fun k => (hQ k).1
  have hxK : ∀ k, Lt (xk k) (.K m) := fun k => (hQ k).2.1
  have hsh : ∀ k, xk (k + 1) = virtK m k ∨ (k = 0 ∧ xk (k + 1) = .Xi m (succK m)) := fun k => (hQ (k + 1)).2.2 k rfl
  have hx0 : xk 0 = base (.K m) := by rw [hxk, hγ0, hbig, oadd_zero]
  -- 塔の区間の下界・単調性・共終性
  have hL : ∀ k, LBI (xk k) (xk (k + 1)) := by
    intro k
    rcases k with _ | k
    · rw [hx0]
      exact lbi_baseK hm (hxF 1) (hxK 1)
    · rcases hsh (k + 1) with h2 | ⟨h2, -⟩
      · rw [h2]
        rcases hsh k with h1 | ⟨rfl, h1⟩
        · rw [h1]; exact lbi_virtK hm k
        · rw [h1]; exact lbi_xi_top_K hm (wnf_virtK hm 1) (virtK_lt_K hm 1)
      · exact absurd h2 (by omega)
  have hmono : ∀ k, Lt (xk k) (xk (k + 1)) := by
    intro k
    rcases k with _ | k
    · rw [hx0]
      rcases hsh 0 with h1 | ⟨-, h1⟩
      · rw [h1]; exact floorLev_lt_xi (wnf_virtK hm 0)
      · rw [h1]; exact floorLev_lt_xi (wnf_xiS hm)
    · rcases hsh (k + 1) with h2 | ⟨h2, -⟩
      · rw [h2]
        rcases hsh k with h1 | ⟨rfl, h1⟩
        · rw [h1]; exact virtK_mono hm k
        · rw [h1]; exact xiS_lt_virtK hm 1
      · exact absurd h2 (by omega)
  have hcof : ∀ c, WNF c → Lt c (.K m) → ∃ k, Lt c (xk k) := by
    intro c hcF hcK
    obtain ⟨n, hn⟩ := virt_all hm c hcF hcK
    refine ⟨n + 2, ?_⟩
    rcases hsh (n + 1) with h | ⟨h, -⟩
    · rw [h]
      exact lt_transY hcF (wnf_virtK hm n) (wnf_virtK hm (n + 1)) hn (virtK_mono hm n)
    · exact absurd h (by omega)
  -- 列の項は `Ψ^0_π(pre ⊕ x_{n+i})`
  have hrd : (info (.K m)).seq.dom = .big (.K m) := rfl
  have hval : ∀ n, (info (.Psi .zero π X)).seq.nat n = .Psi .zero π (oadd (ofSummands pre) (xk (n + i))) := by
    intro n
    have hxn := hxF (n + i)
    rw [hxk] at hxn
    rw [he, shiftN_nat, app_shiftN_nat j (n + i) hrd hlt, app_nat_big hrd hlt _ (Or.inl (startCut_old (genPsi0 _) hold)), argOf_Kold hold hxn, hxk]
    rfl
  have hXe : X = oadd (ofSummands pre) (.K m) := eq_oadd_of_sum hXF hsum
  intro n
  refine lbi_psi_of_tside ht hd n (hval n) fun c hcF h1 h2 _ => ?_
  rw [hXe] at h2
  obtain ⟨c', hc'F, hxc', hc'K, hce, hge⟩ := between_pre hN (hxF (n + i)) (hxK (n + i)) hcF (Or.inr h1) h2
  have hxc : Lt (xk (n + i)) c' := by
    rcases hxc' with e | h
    · rw [hce, ← e] at h1
      exact absurd h1 (Lt.irrefl _)
    · exact h
  have hD := desc_of_tower hxF hmono hL hcof (n + i) c' hc'F hxc hc'K
  rw [hce]
  exact desc_oadd_pre hpreN hD hc'F hge

end RTKA.Fund

namespace RTKA.Fund

open Tm W

/-- 対角化の残り（K の旧方式の調整なしを除く） -/
def DiagRestGen3 : Prop :=
  ∀ π X (pre : List Tm) R σ c i j, WNF (.Psi .zero π X) → ¬ isSucc X = true → summands X = pre ++ [R] →
    dom R = .big σ → ltB σ π = false →
    (info (.Psi .zero π X)).seq = shiftN i (.app π (.psi0 π) pre R (shiftN j (info R).seq) .zero c) →
    ¬ (R = σ ∧ IsTgt σ ∧ c = .zero) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ canonK (.K m) (.psi0 π) pre (.K m) = true) →
    ¬ (∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true) →
    SubLad (.Psi .zero π X) → LadL (info (.Psi .zero π X)).seq

theorem diagRestGen2_of (h : DiagRestGen3) : DiagRestGen2 := by
  intro π X pre R σ c i j ht hs hsum hdR hl he hself hK hIH
  by_cases hKo : ∃ m, R = .K m ∧ c = .zero ∧ kOld m pre (.K m) = true
  · obtain ⟨m, rfl, rfl, hold⟩ := hKo
    have e : (Cof.big (Tm.K m) : Cof Tm) = .big σ := hdR
    cases e
    exact ladL_of_nat fun hd n => lbi_diag_Kold ht hd hsum hl hold i j he n
  · exact h π X pre R σ c i j ht hs hsum hdR hl he hself hK hKo hIH

/-- 全体の帰着（K の旧方式の調整なしを証明した後の葉） -/
theorem ladderLB_of_leaves7 (hA : AdjCaseGen) (hD : DiagRestGen3) (hS : SeedLimCaseGen) (hSA : SuccAppRest4)
    (hSD : SuccDeadRest) (hSI : SuccIdxCase) (hSX : SuccXiCase) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest3) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves6 hA (diagRestGen2_of hD) hS hSA hSD hSI hSX hSM hFS hFL hFM

end RTKA.Fund
