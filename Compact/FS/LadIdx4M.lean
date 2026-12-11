import Compact.FS.LadKOldP

/-! Mahlo 添字の塔：目標 `Ξ_m(K_m^+)`（Mahlo 添字の上限 `σ = K_m^+ = Ω_{K_m+1}`、外側の型）。`LadIdx4`（`m = 1`）の
一般化。

添字の塔は `z_0 = Ψ^0_σ(0)`、`z_{n+1} = Ψ^0_σ(z_n)`（`zTm m`）。
* `prin_K_succK`：`(K_m, σ)` の主要項は `σ` への崩壊 `Ψ^0_σ(b)`（`(K_m, σ)` に目標はない）。
* `zTm_lt_arg`：`Ψ^0_σ(b) < z_{k+1}` なら `b < z_k`、`Ψ^0_σ(b) < z_0` は起きない。
* `idxC4_zTm`：塔の添字は比較の第 4 の場合を起こさない。`lbi_zTm`：添字の梯子。
* `lbi_sKSm`・`SuccIdxRest5`（目標 `Ξ_m(K_m^+)` を除く）・`ladderLB_of_leaves38`。 -/

namespace RTKA.Fund

open Tm W

/-! ### `K_m^+` と塔 -/

/-- 塔 `z_0 = Ψ^0_σ(0)`、`z_{n+1} = Ψ^0_σ(z_n)`（`σ = K_m^+`） -/
def zTm (m : Nat) : Nat → Tm
  | 0 => .Psi .zero (succK m) .zero
  | k + 1 => .Psi .zero (succK m) (zTm m k)

theorem zTm_facts {m : Nat} (hm : 1 ≤ m) :
    ∀ n, WNF (zTm m n) ∧ Lt (zTm m n) (succK m) ∧ Lt (.K m) (zTm m n) := by
  have hσF : WNF (succK m) := WNF.succK hm
  have hσt := succK_tgt m
  have hK1 : ∀ n, WNF (zTm m n) → Lt (.K m) (zTm m n) := fun n h => by
    cases n with
    | zero => exact bot_ltY rfl (by simp [zTm, lev, succK]) rfl rfl h
    | succ k => exact bot_ltY rfl (by simp [zTm, lev, succK]) rfl rfl h
  intro n
  induction n with
  | zero =>
    have hF : WNF (zTm m 0) := wnf_psi0 hσF hσt WNF.zero (inC_zero _ _) fun r h => by cases h
    exact ⟨hF, lt_psi_targetY hF, hK1 0 hF⟩
  | succ k ih =>
    have hF : WNF (zTm m (k + 1)) :=
      wnf_psi0 hσF hσt ih.1 (WFY.inC_of_ltY _ ih.1 hσF ih.2.1) fun r h => by cases h
    exact ⟨hF, lt_psi_targetY hF, hK1 (k + 1) hF⟩

/-- 塔は増加 -/
theorem zTm_lt_succ {m : Nat} (hm : 1 ≤ m) (n : Nat) : Lt (zTm m n) (zTm m (n + 1)) := by
  have h := (zTm_facts hm (n + 1)).1
  have hmem : zTm m n ∈ fr (succK m) (zTm m n) := by
    cases n with
    | zero => exact fr_mem_psi_self (s := .zero) (p := succK m) (a := .zero) (zTm_facts hm 0).2.1
    | succ k => exact fr_mem_psi_self (s := .zero) (p := succK m) (a := zTm m k) (zTm_facts hm (k + 1)).2.1
  exact FWOrder.k2 h (zTm m n) hmem

theorem zTm_mono {m : Nat} (hm : 1 ≤ m) {i n : Nat} (h : i < n) : Lt (zTm m i) (zTm m n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i n with h' | h'
    · exact lt_transY (zTm_facts hm i).1 (zTm_facts hm n).1 (zTm_facts hm (n + 1)).1 (ih h') (zTm_lt_succ hm n)
    · have e : i = n := by omega
      subst e
      exact zTm_lt_succ hm i

/-- 塔の元は、引数の上限が塔の元以上なら閉包に入る -/
theorem zTm_inC {m : Nat} (hm : 1 ≤ m) : ∀ n g d, WNF g → Le (zTm m n) g → inC (zTm m n) g d = true := by
  intro n
  induction n with
  | zero =>
    intro g d hgF hle
    have h0 : Lt .zero g := lt_of_lt_of_leY WNF.zero (zTm_facts hm 0).1 hgF
      (zero_lt (by intro e; cases e)) hle
    exact inC_psi_iff.mpr (Or.inr ⟨hSC m g d, inC_zero _ _, inC_zero _ _, h0⟩)
  | succ k ih =>
    intro g d hgF hle
    have hkg : Lt (zTm m k) g :=
      lt_of_lt_of_leY (zTm_facts hm k).1 (zTm_facts hm (k + 1)).1 hgF (zTm_lt_succ hm k) hle
    exact inC_psi_iff.mpr (Or.inr ⟨hSC m g d, inC_zero _ _, ih g d hgF (Or.inr hkg), hkg⟩)

/-- `(K_m, K_m^+)` の主要項は `K_m^+` への崩壊 -/
theorem prin_K_succK {m : Nat} (hm : 1 ≤ m) : ∀ (n : Nat) (s : Tm), s.size ≤ n → WNF s → isPrincipal s = true →
    Lt (.K m) s → Lt s (succK m) → ∃ b, s = .Psi .zero (succK m) b := by
  have hσF : WNF (succK m) := WNF.succK hm
  have hK : WNF (.K m) := WNF.K' hm
  intro n
  induction n with
  | zero =>
    intro s h
    have := Tm.size_pos s
    omega
  | succ n ih =>
    intro s hsz hs hsp h1 h2
    cases s with
    | zero => cases hsp
    | plus a b => cases hsp
    | one =>
      exfalso
      exact absurd (lt_oneY hK h1) (by intro e; cases e)
    | K n' =>
      exfalso
      have hl := lev_le_of_lt_gen h2
      have hl1 := lev_le_of_lt_gen h1
      simp only [lev, succK] at hl hl1
      have hn' : n' = m := by omega
      subst hn'
      exact Lt.irrefl _ h1
    | Om c =>
      exfalso
      have hcF := hs.om.1
      have hKc : Lt (.K m) c := (lt_K_omY hm hcF).mp h1
      have hc : Lt c (.plus (.K m) .one) := (lt_om_iffY hcF (succT_WNF hK)).mp h2
      have hcK : Le c (.K m) := le_of_lt_succT hcF hK hc
      exact not_lt_of_leY hcF hK hcK hKc
    | Xi n' q =>
      exfalso
      have hl := lev_le_of_lt_gen h2
      have hl1 := lev_le_of_lt_gen h1
      simp only [lev, succK] at hl hl1
      have hn' : n' = m + 1 := by omega
      subst hn'
      -- `Ω_{K_m+1} < Ξ_{m+1}(q)`
      have hlt : Lt (succK m) (.Xi (m + 1) q) := by
        have hKx : Lt (.K m) (.Xi (m + 1) q) := bot_ltY rfl (by simp [lev]) rfl rfl hs
        exact (lt_om_OFG (Or.inl ⟨m + 1, q, rfl⟩)).mpr ((lt_plus_prin_iffY (succT_WNF hK) rfl).mpr hKx)
      exact Lt.asymmY hs hσF h2 hlt
    | Psi ζ ρ a =>
      have hP := hs.psi
      have hρF := hP.piF
      have hsρ : Lt (.Psi ζ ρ a) ρ := lt_psi_targetY hs
      rcases triY hρF hσF with hρσ | hρσ | hσρ
      · exfalso
        have hKρ : Lt (.K m) ρ := lt_transY hK hs hρF h1 hsρ
        obtain ⟨b, hb⟩ := ih ρ (by simp only [Tm.size] at hsz; omega) hρF hP.tgt.principal hKρ hρσ
        have ht := hP.tgt
        rw [hb] at ht
        rcases ht with ⟨c, e, -⟩ | ⟨m', p, e⟩ | ⟨ζ', κ, b', e, hζ'⟩
        · cases e
        · cases e
        · cases e
          exact hζ' rfl
      · subst hρσ
        have hζ0 : ζ = .zero := (WNF.psiOm hs).2.2.2.2.2
        subst hζ0
        exact ⟨a, rfl⟩
      · exfalso
        exact Lt.asymmY hs hσF h2 (coll_psiY hs (succK m) hσF (hSC m a _) hσρ)

/-! ### 塔の比較 -/

/-- `Ψ^0_σ(b) < z_0` は起きない -/
theorem zTm_not_lt_zero {m : Nat} (hm : 1 ≤ m) {b : Tm} (_hs : WNF (.Psi .zero (succK m) b)) :
    ¬ Lt (.Psi .zero (succK m) b) (zTm m 0) := by
  intro h
  have hne : Tm.Psi .zero (succK m) b ≠ zTm m 0 := fun e => by
    rw [e] at h
    exact Lt.irrefl _ h
  rcases (lt_psi_psiY rfl hne).mp h with h' | ⟨-, -, h' | h' | h' | h'⟩
  · exact h' (lt_psi_targetY (zTm_facts hm 0).1)
  · exact not_lt_zero _ h'.1
  · exact h'.2 ⟨inC_zero _ _, inC_zero _ _, hSC m _ _⟩
  · exact not_lt_zero _ h'.2.2.1
  · exact not_lt_zero _ h'.1

/-- `Ψ^0_σ(b) < z_{k+1}` なら `b < z_k` -/
theorem zTm_lt_arg {m : Nat} (hm : 1 ≤ m) {b : Tm} {k : Nat} (hs : WNF (.Psi .zero (succK m) b))
    (h : Lt (.Psi .zero (succK m) b) (zTm m (k + 1))) : Lt b (zTm m k) := by
  have hbF := hs.psi.aF
  have hne : Tm.Psi .zero (succK m) b ≠ zTm m (k + 1) := fun e => by
    rw [e] at h
    exact Lt.irrefl _ h
  rcases (lt_psi_psiY rfl hne).mp h with h' | ⟨-, -, h' | h' | h' | h'⟩
  · exact absurd (lt_psi_targetY (zTm_facts hm (k + 1)).1) h'
  · exact h'.1
  · exfalso
    exact h'.2 ⟨zTm_inC hm k b _ hbF (le_of_ne_gtY (zTm_facts hm k).1 hbF h'.1), inC_zero _ _, hSC m _ _⟩
  · exact absurd h'.2.2.1 (not_lt_zero _)
  · exact absurd h'.1 (not_lt_zero _)


/-! ### 比較の第 4 の場合の除外 -/

/-- 塔の元未満の項（`κ` は階 `m` の目標、`C(m(κ), κ)` に入り前線は `y` 未満）は `C(z_n, y)` に入る -/
theorem zTm_inC_of_lt {m : Nat} (hm : 1 ≤ m) {κ y : Tm} (hκF : WNF κ) (hκt : IsTgt κ) (hκno : ∀ c, κ ≠ .Om c)
    (hlev : lev κ = m) (hyF : WNF y) (hyκ : Le y κ) :
    ∀ (N : Nat) (x : Tm), x.size ≤ N → ∀ n, WNF x → Lt x (zTm m n) → inC x (mi κ) κ = true →
      (∀ f, f ∈ fr κ x → Lt f y) → inC x (zTm m n) y = true := by
  have hK : WNF (.K m) := WNF.K' hm
  have hσF : WNF (succK m) := WNF.succK hm
  have hκK : Lt κ (.K m) := (lt_K_iffY hκF hm).mpr (by omega)
  intro N
  induction N with
  | zero =>
    intro x h
    have := Tm.size_pos x
    omega
  | succ N ih =>
    intro x hsz n hxF hxz hxC hfr
    refine (inC_iff_summands hxF).mpr fun s hs => ?_
    have hsN := (nfl_summands hxF).1 s hs
    have hsF := hsN.1
    have hsx : Le s x := summand_le hxF hs
    have hsC : inC s (mi κ) κ = true := inC_of_mem_summands hxF hxC hs
    have hzF := (zTm_facts hm n).1
    by_cases hsK : Lt s (.K m)
    · have hsκ : Lt s κ :=
        closure_mi _ κ (Nat.le_refl _) hκF hκt hκno s hsF hsC (by rw [hlev]; exact hsK)
      exact inC_of_fr_lt hsF hκF hyF WNF.zero hzF (WFY.inC_of_ltY _ hsF hκF hsκ) hyκ (zero_le _)
        fun f hf => hfr f ((mem_fr_iff hxF).mpr ⟨s, hs, hf⟩)
    · have hKs : Le (.K m) s := le_of_not_ltY hsF hK hsK
      rcases hKs with e | hKs
      · rw [← e]
        exact inC_K _ _ _
      · have hsz' : Lt s (zTm m n) := lt_of_le_of_ltY hsF hxF hzF hsx hxz
        have hsσ : Lt s (succK m) := lt_transY hsF hzF hσF hsz' (zTm_facts hm n).2.1
        obtain ⟨b, rfl⟩ := prin_K_succK hm _ s (Nat.le_refl _) hsF hsN.2 hKs hsσ
        have hbF := hsF.psi.aF
        have hsκ : ¬ Lt (.Psi .zero (succK m) b) κ := fun h =>
          Lt.asymmY hK hsF hKs (lt_transY hsF hκF hK h hκK)
        cases n with
        | zero => exact absurd hsz' (zTm_not_lt_zero hm hsF)
        | succ k =>
          have hbk : Lt b (zTm m k) := zTm_lt_arg hm hsF hsz'
          have hbC : inC b (mi κ) κ = true := by
            rcases inC_psi_iff.mp hsC with h | ⟨-, -, h, -⟩
            · exact absurd h hsκ
            · exact h
          have hfrb : ∀ f, f ∈ fr κ b → Lt f y := fun f hf =>
            hfr f ((mem_fr_iff hxF).mpr ⟨_, hs, fr_mem_psi_a hsκ hf⟩)
          have hbsz : b.size ≤ N := by
            have h1 := size_le_of_mem_summands x _ hs
            simp only [Tm.size] at h1
            omega
          have hb' : inC b (zTm m k) y = true := ih b hbsz k hbF hbk hbC hfrb
          have hb'' : inC b (zTm m (k + 1)) y = true :=
            inC_mono_g b (zTm m k) (zTm m (k + 1)) y hb' fun v hv _ hvz =>
              lt_transY (hbF.of_mem_subs hv) (zTm_facts hm k).1 (zTm_facts hm (k + 1)).1 hvz (zTm_lt_succ hm k)
          exact inC_psi_iff.mpr (Or.inr ⟨hSC m _ _, inC_zero _ _, hb'',
            lt_transY hbF (zTm_facts hm k).1 (zTm_facts hm (k + 1)).1 hbk (zTm_lt_succ hm k)⟩)

/-- 塔の添字（目標の階は `m`）は比較の第 4 の場合を起こさない -/
theorem idxC4_zTm {m : Nat} (hm : 1 ≤ m) {π A : Tm} {n : Nat} (hy : WNF (.Psi (zTm m n) π A)) (hlev : lev π = m) :
    IdxC4 π (zTm m n) (.Psi (zTm m n) π A) := by
  intro ζ κ c hk hπκ hζξ hfs
  have hπF := hy.psi.piF
  have hζF := hk.psi.xiF
  have hκF := hk.psi.piF
  have hzF := (zTm_facts hm n).1
  have hσF : WNF (succK m) := WNF.succK hm
  have hyκ : Le (.Psi (zTm m n) π A) κ := Or.inr (lt_of_lt_of_leY hy hπF hκF (lt_psi_targetY hy) hπκ)
  by_cases hom : ∃ d, κ = .Om d
  · obtain ⟨d, rfl⟩ := hom
    have h0 : ζ = .zero := lt_oneY hζF hk.psi.mlt
    rw [h0]
    exact inC_zero _ _
  · have hno : ∀ d, κ ≠ .Om d := fun d e => hom ⟨d, e⟩
    have hl : m ≤ lev κ := by
      have : lev π ≤ lev κ := by
        rcases hπκ with e | h
        · rw [e]
          exact Nat.le_refl _
        · exact lev_le_of_lt_gen h
      omega
    by_cases hl1 : lev κ = m
    · exact zTm_inC_of_lt hm hκF hk.psi.tgt hno hl1 hy hyκ _ ζ (Nat.le_refl _) n hζF hζξ hk.psi.mC hfs
    · -- 階 `m + 1` 以上の目標：`ζ < K_m^+ < K_{lev κ}` で閉包の性質から `ζ < κ`
      have hζσ : Lt ζ (succK m) := lt_transY hζF hzF hσF hζξ (zTm_facts hm n).2.1
      have hζl : lev ζ ≤ m + 1 := by
        have := lev_le_of_lt_gen hζσ
        simpa [succK, lev] using this
      have hζK : Lt ζ (.K (lev κ)) := (lt_K_iffY hζF (by omega)).mpr (by omega)
      have hζκ : Lt ζ κ := closure_mi _ κ (Nat.le_refl _) hκF hk.psi.tgt hno ζ hζF hk.psi.mC hζK
      exact inC_of_fr_lt hζF hκF hy WNF.zero hzF (WFY.inC_of_ltY _ hζF hκF hζκ) hyκ (zero_le _) hfs

/-! ### 添字の梯子 -/

/-- `(K_m, K_m^+)` に正則項はない -/
theorem regLB_zTm {m : Nat} (hm : 1 ≤ m) (y y' : Tm) (hy : Lt (.K m) y) (hy' : Lt y' (succK m)) (hyF : WNF y)
    (hy'F : WNF y') : RegLB y y' := by
  intro w hw hreg h1 h2
  exfalso
  have hK : WNF (.K m) := WNF.K' hm
  have hσF : WNF (succK m) := WNF.succK hm
  have hKw : Lt (.K m) w := lt_transY hK hyF hw hy h1
  have hwσ : Lt w (succK m) := lt_of_le_of_ltY hw hy'F hσF h2 hy'
  have hwp : isPrincipal w = true := by
    rcases hreg with ⟨m', q, rfl⟩ | ⟨s, ρ, a, rfl, -⟩ <;> rfl
  obtain ⟨b, rfl⟩ := prin_K_succK hm _ w (Nat.le_refl _) hw hwp hKw hwσ
  rcases hreg with ⟨m', q, e⟩ | ⟨s, ρ, a, e, hs⟩
  · cases e
  · cases e
    exact hs rfl

/-- 添字の梯子：`LBI(z_n, z_{n+1})`（`lbi_coll` の帰納法） -/
theorem lbi_zTm {m : Nat} (hm : 1 ≤ m) : ∀ n, LBI (zTm m n) (zTm m (n + 1)) := by
  have hfrz : ∀ n f, f ∈ fr (succK m) (zTm m n) → Le f (zTm m n) := by
    intro n f hf
    have hlt := (zTm_facts hm n).2.1
    cases n with
    | zero =>
      have hlt' : Lt (.Psi .zero (succK m) .zero) (succK m) := hlt
      simp only [zTm, fr, hlt', ↓reduceIte, List.mem_singleton] at hf
      rw [hf]
      exact Or.inl rfl
    | succ k =>
      have hlt' : Lt (.Psi .zero (succK m) (zTm m k)) (succK m) := hlt
      simp only [zTm, fr, hlt', ↓reduceIte, List.mem_singleton] at hf
      rw [hf]
      exact Or.inl rfl
  intro n
  induction n with
  | zero =>
    have h0 := (zTm_facts hm 0).1
    have h1 := (zTm_facts hm 1).1
    exact lbi_coll (A := .zero) (A' := zTm m 0) h0 h1 (zero_lt (by intro e; cases e))
      (fun f hf => hfrz 0 f hf)
      (regLB_zTm hm _ _ (zTm_facts hm 0).2.2 (zTm_facts hm 1).2.1 h0 h1) (lbi_zero _)
  | succ k ih =>
    have h0 := (zTm_facts hm (k + 1)).1
    have h1 := (zTm_facts hm (k + 2)).1
    exact lbi_coll (A := zTm m k) (A' := zTm m (k + 1)) h0 h1 (zTm_lt_succ hm k)
      (fun f hf => hfrz (k + 1) f hf)
      (regLB_zTm hm _ _ (zTm_facts hm (k + 1)).2.2 (zTm_facts hm (k + 2)).2.1 h0 h1) ih

/-! ### 列の閉じた形と梯子 -/

/-- 目標 `Ξ_m(K_m^+)` の後者の崩壊の列 -/
def sKSm (m : Nat) (Y : Tm) : SeqD :=
  .app (.Xi m (succK m)) (.idx (.Xi m (succK m)) Y) [] (succK m) (info (succK m)).seq .zero .zero

/-- その添字の塔 -/
abbrev gKSm (m : Nat) (Y : Tm) : Nat → Tm :=
  gam (.Xi m (succK m)) (succK m) (.idx (.Xi m (succK m)) Y) [] (succK m) (info (succK m)).seq .zero .zero

theorem base_succK (m : Nat) : base (succK m) = .Psi .zero (succK m) .zero := rfl

theorem gKSm_zero (m : Nat) (Y : Tm) : gKSm m Y 0 = .zero := rfl

theorem gKSm_argOf {m : Nat} (hm : 1 ≤ m) {Y γ : Tm} (hγ : WNF γ) :
    argOf (.Xi m (succK m)) (succK m) (.idx (.Xi m (succK m)) Y) [] (succK m) (info (succK m)).seq .zero .zero γ =
      oadd (base (succK m)) γ := by
  have hbF : WNF (base (succK m)) := (zTm_facts hm 0).1
  have hF := wnf_oadd hbF hγ
  show oadd (ofSummands []) (nsum .zero (nsum .zero (oadd (base (succK m)) γ))) = _
  rw [zero_nsum _ hF, zero_nsum _ hF]
  exact zero_oadd hF

theorem gKSm_succ {m : Nat} (hm : 1 ≤ m) {Y : Tm} (k : Nat) (hγ : WNF (gKSm m Y k)) :
    gKSm m Y (k + 1) = .Psi .zero (succK m) (oadd (base (succK m)) (gKSm m Y k)) := by
  have hbF : WNF (base (succK m)) := (zTm_facts hm 0).1
  have hF := wnf_oadd hbF hγ
  show Tm.Psi .zero (succK m) (oadd .zero (oadd (base (succK m)) (gKSm m Y k))) = _
  rw [zero_oadd hF]

/-- 列の添字は塔 `zTm`：`K_m^+[γ_n] = z_n` -/
theorem gKSm_form {m : Nat} (hm : 1 ≤ m) (Y : Tm) :
    ∀ n, WNF (gKSm m Y n) ∧ oadd (base (succK m)) (gKSm m Y n) = zTm m n := by
  have hbF : WNF (base (succK m)) := (zTm_facts hm 0).1
  intro n
  induction n with
  | zero =>
    rw [gKSm_zero, oadd_zero]
    exact ⟨WNF.zero, rfl⟩
  | succ k ih =>
    obtain ⟨hkF, hke⟩ := ih
    rw [gKSm_succ hm k hkF, hke]
    have hF := (zTm_facts hm (k + 1)).1
    refine ⟨hF, ?_⟩
    exact oadd_absorb rfl hbF hF rfl (zTm_mono hm (Nat.zero_lt_succ k))

theorem sKSm_nat {m : Nat} (hm : 1 ≤ m) (Y : Tm) (n : Nat) :
    (sKSm m Y).nat n = .Psi (zTm m n) (.Xi m (succK m)) Y := by
  have hd : (info (succK m)).seq.dom = .big (succK m) := rfl
  have hlt : ltB (succK m) (.Xi m (succK m)) = false := by
    have hπF : WNF (Tm.Xi m (succK m)) := wnf_xiS hm
    have hσF : WNF (succK m) := WNF.succK hm
    have hπσ : Lt (Tm.Xi m (succK m)) (succK m) := lt_of_lev_lt' (by simp [lev, succK])
    exact Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF hσF hπσ (ltB_iff.mp h)
  obtain ⟨hnF, hne⟩ := gKSm_form hm Y n
  have hsc : startCut (.Xi m (succK m)) (succK m) (.idx (.Xi m (succK m)) Y) [] (succK m) (info (succK m)).seq .zero .zero = false :=
    startCut_noseed rfl
  simp only [sKSm, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, and_false]
  rw [gKSm_argOf hm hnF, hne]

/-- 目標 `Ξ_m(K_m^+)` の Mahlo 添字の塔の梯子 -/
theorem lbi_sKSm {m : Nat} (hm : 1 ≤ m) {X : Tm} (ht : WNF (.Psi .zero (.Xi m (succK m)) X))
    (he : (info (.Psi .zero (.Xi m (succK m)) X)).seq = sKSm m (pred X))
    (hd : dom (.Psi .zero (.Xi m (succK m)) X) = .omega) (hσY : Lt (succK m) (pred X)) :
    ∀ n, LBI ((sKSm m (pred X)).nat n) ((sKSm m (pred X)).nat (n + 1)) := by
  have hYF := wnf_pred ht.psi.aF
  have hσF : WNF (succK m) := WNF.succK hm
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sKSm m (pred X)).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hRn : ∀ n, RegLB ((sKSm m (pred X)).nat n) ((sKSm m (pred X)).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  have hzC : ∀ n d, inC (zTm m n) (pred X) d = true := fun n d =>
    zTm_inC hm n (pred X) d hYF (Or.inr (lt_transY (zTm_facts hm n).1 hσF hYF (zTm_facts hm n).2.1 hσY))
  intro n
  have hyF := hW n
  rw [sKSm_nat hm] at hyF
  have hy'F := hW (n + 1)
  rw [sKSm_nat hm] at hy'F
  have hR := hRn n
  rw [sKSm_nat hm, sKSm_nat hm] at hR
  rw [sKSm_nat hm, sKSm_nat hm]
  exact lbi_idx_core hyF hy'F (fun c e => by cases e) (by intro e; cases e) hR
    (fun d _ _ => hzC (n + 1) d) (idxC4_zTm hm hyF rfl)
    (idx_top_of_lbi' hyF (lbi_zTm hm n) fun d _ => hzC n d)

/-! ### 葉の帰着 -/

/-- `SuccIdxRest4` のうち、目標が `Ξ_m(K_m^+)`（`m` は任意）の場合を除いたもの -/
def SuccIdxRest5 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (q : Tm) (pre : List Tm), π = .Xi 1 q ∧ (∀ s, s ∈ pre → s = .K 1) ∧
      (summands q = pre ++ [.K 1] ∨ summands q = pre ++ [.K 1, .one])) →
    (∀ m, π ≠ .Xi m (succK m)) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest4_of (h : SuccIdxRest5) : SuccIdxRest4 := by
  intro π X s ht hs hval hmi hn hπ1 hcase he hsub
  by_cases hπ : ∃ m, π = .Xi m (succK m)
  · obtain ⟨m, rfl⟩ := hπ
    have hm : 1 ≤ m := ht.psi.piF.xi.1
    have hns : ¬ isSucc (mi (Tm.Xi m (succK m))) = true := by
      show ¬ isSucc (succK m) = true
      simp [isSucc, succK, summands]
    rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
    · exact absurd hsμ hns
    · have hse' : s = (mkApp (.Xi m (succK m)) (.idx (.Xi m (succK m)) (pred X)) [] (succK m)
          (info (succK m)).seq .zero .zero).getD .none := hse
      rw [mkApp_idx_zero] at hse'
      have hs1 : s = sKSm m (pred X) := hse'
      subst hs1
      refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero (.Xi m (succK m)) X) = .omega := by
        show (info _).seq.dom = _
        rw [he]
        exact hd
      have C := mctx_succ ht hs hval
      exact lbi_sKSm hm ht he hd' (C.hτY (succK m) rfl) n
  · exact h π X s ht hs hval hmi hn (fun m e => hπ ⟨m, e⟩) hcase he hsub

/-- 全体の帰着（目標 `Ξ_m(K_m^+)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves38 (hI : InnerLadRest) (hD : DiagRestGen8) (hS : SeedLimRest2)
    (hSA : SuccAppRest18) (hSD : SuccDeadRest) (hSI : SuccIdxRest5) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves37 hI hD hS hSA hSD (succIdxRest4_of hSI) hSM hFS hFL hFM

end RTKA.Fund
