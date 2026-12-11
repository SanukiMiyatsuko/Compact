import Compact.FS.LadSeedOutNonreg

/-! Mahlo 添字の塔（続き）：目標 `Ξ_1(K_1^+)`（Mahlo 添字の上限 `σ = K_1^+ = Ω_{K_1+1}`、外側の型）。

添字の塔は `z_0 = Ψ^0_σ(0)`、`z_{n+1} = Ψ^0_σ(z_n)`（`zT`）。
* `prin_K1_succK`：`(K_1, σ)` の主要項は `σ` への崩壊 `Ψ^0_σ(b)`（`(K_1, σ)` に目標はない）。
* `zT_lt_arg`：`Ψ^0_σ(b) < z_{k+1}` なら `b < z_k`（塔の元は 0 から作られるので比較の第 2 の場合は起きない）、
  `Ψ^0_σ(b) < z_0` は起きない。 -/

namespace RTKA.Fund

open Tm W

/-! ### `K_1^+` と塔 -/

theorem succK1_tgt : IsTgt (succK 1) := Or.inl ⟨_, rfl, rfl⟩

theorem inC_succK1 (g d : Tm) : inC (succK 1) g d = true := by
  show inC (.Om (.plus (.K 1) .one)) g d = true
  rw [inC_om, inC_plus, inC_K, inC_one]
  rfl

/-- 塔 `z_0 = Ψ^0_σ(0)`、`z_{n+1} = Ψ^0_σ(z_n)`（`σ = K_1^+`） -/
def zT : Nat → Tm
  | 0 => .Psi .zero (succK 1) .zero
  | k + 1 => .Psi .zero (succK 1) (zT k)

theorem zT_facts : ∀ n, WNF (zT n) ∧ Lt (zT n) (succK 1) ∧ Lt (.K 1) (zT n) := by
  have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hσt := succK1_tgt
  have hK1 : ∀ n, WNF (zT n) → Lt (.K 1) (zT n) := fun n h => by
    cases n with
    | zero => exact bot_ltY rfl (by simp [zT, lev, succK]) rfl rfl h
    | succ k => exact bot_ltY rfl (by simp [zT, lev, succK]) rfl rfl h
  intro n
  induction n with
  | zero =>
    have hF : WNF (zT 0) := wnf_psi0 hσF hσt WNF.zero (inC_zero _ _) fun r h => by cases h
    exact ⟨hF, lt_psi_targetY hF, hK1 0 hF⟩
  | succ k ih =>
    have hF : WNF (zT (k + 1)) :=
      wnf_psi0 hσF hσt ih.1 (WFY.inC_of_ltY _ ih.1 hσF ih.2.1) fun r h => by cases h
    exact ⟨hF, lt_psi_targetY hF, hK1 (k + 1) hF⟩

/-- 塔は増加 -/
theorem zT_lt_succ (n : Nat) : Lt (zT n) (zT (n + 1)) := by
  have h := (zT_facts (n + 1)).1
  have hmem : zT n ∈ fr (succK 1) (zT n) := by
    cases n with
    | zero => exact fr_mem_psi_self (s := .zero) (p := succK 1) (a := .zero) (zT_facts 0).2.1
    | succ k => exact fr_mem_psi_self (s := .zero) (p := succK 1) (a := zT k) (zT_facts (k + 1)).2.1
  exact FWOrder.k2 h (zT n) hmem

theorem zT_mono {m n : Nat} (h : m < n) : Lt (zT m) (zT n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge m n with h' | h'
    · exact lt_transY (zT_facts m).1 (zT_facts n).1 (zT_facts (n + 1)).1 (ih h') (zT_lt_succ n)
    · have e : m = n := by omega
      subst e
      exact zT_lt_succ m

/-- 塔の元は、引数の上限が塔の元以上なら閉包に入る -/
theorem zT_inC : ∀ n g d, WNF g → Le (zT n) g → inC (zT n) g d = true := by
  intro n
  induction n with
  | zero =>
    intro g d hgF hle
    have h0 : Lt .zero g := lt_of_lt_of_leY WNF.zero (zT_facts 0).1 hgF
      (zero_lt (by intro e; cases e)) hle
    exact inC_psi_iff.mpr (Or.inr ⟨inC_succK1 g d, inC_zero _ _, inC_zero _ _, h0⟩)
  | succ k ih =>
    intro g d hgF hle
    have hkg : Lt (zT k) g := lt_of_lt_of_leY (zT_facts k).1 (zT_facts (k + 1)).1 hgF (zT_lt_succ k) hle
    exact inC_psi_iff.mpr (Or.inr ⟨inC_succK1 g d, inC_zero _ _, ih g d hgF (Or.inr hkg), hkg⟩)

/-- `(K_1, K_1^+)` の主要項は `K_1^+` への崩壊 -/
theorem prin_K1_succK : ∀ (n : Nat) (s : Tm), s.size ≤ n → WNF s → isPrincipal s = true →
    Lt (.K 1) s → Lt s (succK 1) → ∃ b, s = .Psi .zero (succK 1) b := by
  have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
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
    | K m =>
      exfalso
      have hl := lev_le_of_lt_gen h2
      have hl1 := lev_le_of_lt_gen h1
      simp only [lev, succK] at hl hl1
      have hm : m = 1 := by omega
      subst hm
      exact Lt.irrefl _ h1
    | Om c =>
      exfalso
      have hcF := hs.om.1
      have hKc : Lt (.K 1) c := (lt_K_omY (Nat.le_refl 1) hcF).mp h1
      have hc : Lt c (.plus (.K 1) .one) := (lt_om_iffY hcF (succT_WNF hK)).mp h2
      have hcK : Le c (.K 1) := le_of_lt_succT hcF hK hc
      exact not_lt_of_leY hcF hK hcK hKc
    | Xi m q =>
      exfalso
      have hl := lev_le_of_lt_gen h2
      have hl1 := lev_le_of_lt_gen h1
      simp only [lev, succK] at hl hl1
      have hm : m = 2 := by omega
      subst hm
      -- `Ω_{K_1+1} < Ξ_2(q)`
      have hlt : Lt (succK 1) (.Xi 2 q) := by
        have hKx : Lt (.K 1) (.Xi 2 q) := bot_ltY rfl (by simp [lev]) rfl rfl hs
        exact (lt_om_OFG (Or.inl ⟨2, q, rfl⟩)).mpr ((lt_plus_prin_iffY (succT_WNF hK) rfl).mpr hKx)
      exact Lt.asymmY hs hσF h2 hlt
    | Psi ζ ρ a =>
      have hP := hs.psi
      have hρF := hP.piF
      have hsρ : Lt (.Psi ζ ρ a) ρ := lt_psi_targetY hs
      rcases triY hρF hσF with hρσ | hρσ | hσρ
      · -- `ρ < σ`：`ρ` も `(K_1, σ)` の主要項で `σ` への崩壊になるが、目標でない
        exfalso
        have hKρ : Lt (.K 1) ρ := lt_transY hK hs hρF h1 hsρ
        obtain ⟨b, hb⟩ := ih ρ (by simp only [Tm.size] at hsz; omega) hρF hP.tgt.principal hKρ hρσ
        have ht := hP.tgt
        rw [hb] at ht
        rcases ht with ⟨c, e, -⟩ | ⟨m, p, e⟩ | ⟨ζ', κ, b', e, hζ'⟩
        · cases e
        · cases e
        · cases e
          exact hζ' rfl
      · subst hρσ
        have hζ0 : ζ = .zero := (WNF.psiOm hs).2.2.2.2.2
        subst hζ0
        exact ⟨a, rfl⟩
      · -- `σ < ρ`：`σ ∈ C(a, s)` なので `σ < s`
        exfalso
        exact Lt.asymmY hs hσF h2 (coll_psiY hs (succK 1) hσF (inC_succK1 a _) hσρ)


/-! ### 塔の比較 -/

/-- `Ψ^0_σ(b) < z_0` は起きない -/
theorem zT_not_lt_zero {b : Tm} (hs : WNF (.Psi .zero (succK 1) b)) : ¬ Lt (.Psi .zero (succK 1) b) (zT 0) := by
  intro h
  have hbF := hs.psi.aF
  have hne : Tm.Psi .zero (succK 1) b ≠ zT 0 := fun e => by
    rw [e] at h
    exact Lt.irrefl _ h
  rcases (lt_psi_psiY rfl hne).mp h with h' | ⟨-, -, h' | h' | h' | h'⟩
  · exact h' (lt_psi_targetY (zT_facts 0).1)
  · exact not_lt_zero _ h'.1
  · exact h'.2 ⟨inC_zero _ _, inC_zero _ _, inC_succK1 _ _⟩
  · exact not_lt_zero _ h'.2.2.1
  · exact not_lt_zero _ h'.1

/-- `Ψ^0_σ(b) < z_{k+1}` なら `b < z_k` -/
theorem zT_lt_arg {b : Tm} {k : Nat} (hs : WNF (.Psi .zero (succK 1) b))
    (h : Lt (.Psi .zero (succK 1) b) (zT (k + 1))) : Lt b (zT k) := by
  have hbF := hs.psi.aF
  have hne : Tm.Psi .zero (succK 1) b ≠ zT (k + 1) := fun e => by
    rw [e] at h
    exact Lt.irrefl _ h
  rcases (lt_psi_psiY rfl hne).mp h with h' | ⟨-, -, h' | h' | h' | h'⟩
  · exact absurd (lt_psi_targetY (zT_facts (k + 1)).1) h'
  · exact h'.1
  · exfalso
    exact h'.2 ⟨zT_inC k b _ hbF (le_of_ne_gtY (zT_facts k).1 hbF h'.1), inC_zero _ _, inC_succK1 _ _⟩
  · exact absurd h'.2.2.1 (not_lt_zero _)
  · exact absurd h'.1 (not_lt_zero _)

/-! ### 比較の第 4 の場合の除外 -/

/-- 塔の元未満の項（`κ` は階 1 の目標、`C(m(κ), κ)` に入り前線は `y` 未満）は `C(z_n, y)` に入る -/
theorem zT_inC_of_lt {κ y : Tm} (hκF : WNF κ) (hκt : IsTgt κ) (hκno : ∀ c, κ ≠ .Om c) (hlev : lev κ = 1)
    (hyF : WNF y) (hyκ : Le y κ) :
    ∀ (N : Nat) (x : Tm), x.size ≤ N → ∀ n, WNF x → Lt x (zT n) → inC x (mi κ) κ = true →
      (∀ f, f ∈ fr κ x → Lt f y) → inC x (zT n) y = true := by
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
  have hκK : Lt κ (.K 1) := (lt_K_iffY hκF (Nat.le_refl 1)).mpr (by omega)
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
    have hzF := (zT_facts n).1
    by_cases hsK : Lt s (.K 1)
    · have hsκ : Lt s κ :=
        closure_mi _ κ (Nat.le_refl _) hκF hκt hκno s hsF hsC (by rw [hlev]; exact hsK)
      exact inC_of_fr_lt hsF hκF hyF WNF.zero hzF (WFY.inC_of_ltY _ hsF hκF hsκ) hyκ (zero_le _)
        fun f hf => hfr f ((mem_fr_iff hxF).mpr ⟨s, hs, hf⟩)
    · have hKs : Le (.K 1) s := le_of_not_ltY hsF hK hsK
      rcases hKs with e | hKs
      · rw [← e]
        exact inC_K _ _ _
      · have hsz' : Lt s (zT n) := lt_of_le_of_ltY hsF hxF hzF hsx hxz
        have hsσ : Lt s (succK 1) := lt_transY hsF hzF hσF hsz' (zT_facts n).2.1
        obtain ⟨b, rfl⟩ := prin_K1_succK _ s (Nat.le_refl _) hsF hsN.2 hKs hsσ
        have hbF := hsF.psi.aF
        have hsκ : ¬ Lt (.Psi .zero (succK 1) b) κ := fun h =>
          Lt.asymmY hK hsF hKs (lt_transY hsF hκF hK h hκK)
        cases n with
        | zero => exact absurd hsz' (zT_not_lt_zero hsF)
        | succ k =>
          have hbk : Lt b (zT k) := zT_lt_arg hsF hsz'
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
          have hb' : inC b (zT k) y = true := ih b hbsz k hbF hbk hbC hfrb
          have hb'' : inC b (zT (k + 1)) y = true :=
            inC_mono_g b (zT k) (zT (k + 1)) y hb' fun v hv _ hvz =>
              lt_transY (hbF.of_mem_subs hv) (zT_facts k).1 (zT_facts (k + 1)).1 hvz (zT_lt_succ k)
          exact inC_psi_iff.mpr (Or.inr ⟨inC_succK1 _ _, inC_zero _ _, hb'',
            lt_transY hbF (zT_facts k).1 (zT_facts (k + 1)).1 hbk (zT_lt_succ k)⟩)

/-- 塔の添字（目標の階は 1）は比較の第 4 の場合を起こさない -/
theorem idxC4_zT {π A : Tm} {n : Nat} (hy : WNF (.Psi (zT n) π A)) (hlev : lev π = 1) :
    IdxC4 π (zT n) (.Psi (zT n) π A) := by
  intro ζ κ c hk hπκ hζξ hfs
  have hπF := hy.psi.piF
  have hζF := hk.psi.xiF
  have hκF := hk.psi.piF
  have hzF := (zT_facts n).1
  have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
  have hyκ : Le (.Psi (zT n) π A) κ := Or.inr (lt_of_lt_of_leY hy hπF hκF (lt_psi_targetY hy) hπκ)
  by_cases hom : ∃ d, κ = .Om d
  · obtain ⟨d, rfl⟩ := hom
    have h0 : ζ = .zero := lt_oneY hζF hk.psi.mlt
    rw [h0]
    exact inC_zero _ _
  · have hno : ∀ d, κ ≠ .Om d := fun d e => hom ⟨d, e⟩
    have hl : 1 ≤ lev κ := by
      have : lev π ≤ lev κ := by
        rcases hπκ with e | h
        · rw [e]
          exact Nat.le_refl _
        · exact lev_le_of_lt_gen h
      omega
    by_cases hl1 : lev κ = 1
    · exact zT_inC_of_lt hκF hk.psi.tgt hno hl1 hy hyκ _ ζ (Nat.le_refl _) n hζF hζξ hk.psi.mC hfs
    · -- 階 2 以上の目標：`ζ < K_1^+ < K_{lev κ}` で閉包の性質から `ζ < κ`
      have hζσ : Lt ζ (succK 1) := lt_transY hζF hzF hσF hζξ (zT_facts n).2.1
      have hζl : lev ζ ≤ 2 := by
        have := lev_le_of_lt_gen hζσ
        simpa [succK, lev] using this
      have hζK : Lt ζ (.K (lev κ)) := (lt_K_iffY hζF (by omega)).mpr (by omega)
      have hζκ : Lt ζ κ := closure_mi _ κ (Nat.le_refl _) hκF hk.psi.tgt hno ζ hζF hk.psi.mC hζK
      exact inC_of_fr_lt hζF hκF hy WNF.zero hzF (WFY.inC_of_ltY _ hζF hκF hζκ) hyκ (zero_le _) hfs

/-! ### 添字の梯子 -/

/-- `(K_1, K_1^+)` に正則項はない -/
theorem regLB_zT (y y' : Tm) (hy : Lt (.K 1) y) (hy' : Lt y' (succK 1)) (hyF : WNF y) (hy'F : WNF y') :
    RegLB y y' := by
  intro w hw hreg h1 h2
  exfalso
  have hK : WNF (.K 1) := WNF.K' (Nat.le_refl 1)
  have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
  have hKw : Lt (.K 1) w := lt_transY hK hyF hw hy h1
  have hwσ : Lt w (succK 1) := lt_of_le_of_ltY hw hy'F hσF h2 hy'
  have hwp : isPrincipal w = true := by
    rcases hreg with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, -⟩ <;> rfl
  obtain ⟨b, rfl⟩ := prin_K1_succK _ w (Nat.le_refl _) hw hwp hKw hwσ
  rcases hreg with ⟨m, q, e⟩ | ⟨s, ρ, a, e, hs⟩
  · cases e
  · cases e
    exact hs rfl

/-- 添字の梯子：`LBI(z_n, z_{n+1})`（`lbi_coll` の帰納法） -/
theorem lbi_zT : ∀ n, LBI (zT n) (zT (n + 1)) := by
  have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
  have hfrz : ∀ n f, f ∈ fr (succK 1) (zT n) → Le f (zT n) := by
    intro n f hf
    have hlt := (zT_facts n).2.1
    cases n with
    | zero =>
      have hlt' : Lt (.Psi .zero (succK 1) .zero) (succK 1) := hlt
      simp only [zT, fr, hlt', ↓reduceIte, List.mem_singleton] at hf
      rw [hf]
      exact Or.inl rfl
    | succ k =>
      have hlt' : Lt (.Psi .zero (succK 1) (zT k)) (succK 1) := hlt
      simp only [zT, fr, hlt', ↓reduceIte, List.mem_singleton] at hf
      rw [hf]
      exact Or.inl rfl
  intro n
  induction n with
  | zero =>
    have h0 := (zT_facts 0).1
    have h1 := (zT_facts 1).1
    exact lbi_coll (A := .zero) (A' := zT 0) h0 h1 (zero_lt (by intro e; cases e))
      (fun f hf => hfrz 0 f hf)
      (regLB_zT _ _ (zT_facts 0).2.2 (zT_facts 1).2.1 h0 h1) (lbi_zero _)
  | succ k ih =>
    have h0 := (zT_facts (k + 1)).1
    have h1 := (zT_facts (k + 2)).1
    exact lbi_coll (A := zT k) (A' := zT (k + 1)) h0 h1 (zT_lt_succ k)
      (fun f hf => hfrz (k + 1) f hf)
      (regLB_zT _ _ (zT_facts (k + 1)).2.2 (zT_facts (k + 2)).2.1 h0 h1) ih

/-! ### 鎖の端の下界（添字は全ての閉包に入る） -/

theorem idx_top_of_lbi' {π A z z' : Tm} (hyF : WNF (.Psi z π A)) (hL : LBI z z')
    (hzC : ∀ d, WNF d → inC z A d = true) :
    ∀ ζ₀, WNF (.Psi ζ₀ π A) → ζ₀ ≠ .zero → Lt z ζ₀ → Le ζ₀ z' →
      Le (.Psi z π A) (mcanon (.Psi ζ₀ π A) π A ζ₀) := by
  intro ζ₀ hk hζ₀0 hzζ hζz'
  have hzF := hyF.psi.xiF
  have hζ₀F : WNF ζ₀ := hk.psi.xiF
  have hcanF := (mcanon_le_fund0 (wnf_base_psi hk hζ₀0)).1
  by_cases h1' : ζ₀ = .one
  · rw [h1'] at hzζ
    have hz0 : z = .zero := lt_oneY hzF hzζ
    unfold mcanon
    rw [ite_eq_left h1', hz0]
    exact Or.inl rfl
  · by_cases hs : isSucc ζ₀ = true
    · have e : mcanon (.Psi ζ₀ π A) π A ζ₀ = .Psi (pred ζ₀) π A := by
        unfold mcanon
        rw [ite_eq_right h1', ite_eq_left hs]
      rw [e] at hcanF ⊢
      have hpF := wnf_pred hζ₀F
      have hzp : Le z (pred ζ₀) := le_of_lt_succT hzF hpF (by rw [succT_pred hζ₀F hs]; exact hzζ)
      exact le_psi_idx' hyF hcanF hzp (hzC _ hcanF)
    · rw [mcanon_lim hζ₀F hζ₀0 h1' hs] at hcanF ⊢
      have hzf : Le z (fund ζ₀ .zero) := hL ζ₀ hζ₀F hzζ hζz'
      exact le_psi_idx' hyF hcanF hzf (hzC _ hcanF)


/-! ### 列の閉じた形と梯子 -/

/-- 目標 `Ξ_1(K_1^+)` の後者の崩壊の列 -/
def sKS (Y : Tm) : SeqD :=
  .app (.Xi 1 (succK 1)) (.idx (.Xi 1 (succK 1)) Y) [] (succK 1) (info (succK 1)).seq .zero .zero

/-- その添字の塔 -/
abbrev gKS (Y : Tm) : Nat → Tm :=
  gam (.Xi 1 (succK 1)) (succK 1) (.idx (.Xi 1 (succK 1)) Y) [] (succK 1) (info (succK 1)).seq .zero .zero

theorem base_succK1 : base (succK 1) = .Psi .zero (succK 1) .zero := rfl

theorem gKS_zero (Y : Tm) : gKS Y 0 = .zero := rfl

theorem gKS_argOf {Y γ : Tm} (hγ : WNF γ) :
    argOf (.Xi 1 (succK 1)) (succK 1) (.idx (.Xi 1 (succK 1)) Y) [] (succK 1) (info (succK 1)).seq .zero .zero γ =
      oadd (base (succK 1)) γ := by
  have hbF : WNF (base (succK 1)) := (zT_facts 0).1
  have hF := wnf_oadd hbF hγ
  show oadd (ofSummands []) (nsum .zero (nsum .zero (oadd (base (succK 1)) γ))) = _
  rw [zero_nsum _ hF, zero_nsum _ hF]
  exact zero_oadd hF

theorem gKS_succ {Y : Tm} (k : Nat) (hγ : WNF (gKS Y k)) :
    gKS Y (k + 1) = .Psi .zero (succK 1) (oadd (base (succK 1)) (gKS Y k)) := by
  have hbF : WNF (base (succK 1)) := (zT_facts 0).1
  have hF := wnf_oadd hbF hγ
  show Tm.Psi .zero (succK 1) (oadd .zero (oadd (base (succK 1)) (gKS Y k))) = _
  rw [zero_oadd hF]

/-- 列の添字は塔 `zT`：`K_1^+[γ_n] = z_n` -/
theorem gKS_form (Y : Tm) : ∀ n, WNF (gKS Y n) ∧ oadd (base (succK 1)) (gKS Y n) = zT n := by
  have hbF : WNF (base (succK 1)) := (zT_facts 0).1
  intro n
  induction n with
  | zero =>
    rw [gKS_zero, oadd_zero]
    exact ⟨WNF.zero, rfl⟩
  | succ k ih =>
    obtain ⟨hkF, hke⟩ := ih
    rw [gKS_succ k hkF, hke]
    have hF := (zT_facts (k + 1)).1
    refine ⟨hF, ?_⟩
    exact oadd_absorb rfl hbF hF rfl (zT_mono (Nat.zero_lt_succ k))

theorem sKS_nat (Y : Tm) (n : Nat) : (sKS Y).nat n = .Psi (zT n) (.Xi 1 (succK 1)) Y := by
  have hd : (info (succK 1)).seq.dom = .big (succK 1) := rfl
  have hlt : ltB (succK 1) (.Xi 1 (succK 1)) = false := by
    have hπF : WNF (Tm.Xi 1 (succK 1)) :=
      wnf_xi_mk (Nat.le_refl 1) (WNF.succK (Nat.le_refl 1)) (by intro e; cases e) (ne_gt_of_le (Or.inl rfl))
        (by show inC (.Om (.plus (.K 1) .one)) _ _ = true; rw [inC_om, inC_plus, inC_K, inC_one]; rfl)
    have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
    have hπσ : Lt (Tm.Xi 1 (succK 1)) (succK 1) := lt_of_lev_lt' (by simp [lev, succK])
    exact Bool.eq_false_iff.mpr fun h => Lt.asymmY hπF hσF hπσ (ltB_iff.mp h)
  obtain ⟨hnF, hne⟩ := gKS_form Y n
  have hsc : startCut (.Xi 1 (succK 1)) (succK 1) (.idx (.Xi 1 (succK 1)) Y) [] (succK 1) (info (succK 1)).seq .zero .zero = false :=
    startCut_noseed rfl
  simp only [sKS, SeqD.nat, hd, hlt, Bool.false_eq_true, ↓reduceIte, Gen.ap, hsc, seedN_of_cut hsc, seedN_of_cut hsc, and_false]
  rw [gKS_argOf hnF, hne]

/-- 目標 `Ξ_1(K_1^+)` の Mahlo 添字の塔の梯子 -/
theorem lbi_sKS {X : Tm} (ht : WNF (.Psi .zero (.Xi 1 (succK 1)) X))
    (he : (info (.Psi .zero (.Xi 1 (succK 1)) X)).seq = sKS (pred X))
    (hd : dom (.Psi .zero (.Xi 1 (succK 1)) X) = .omega) (hσY : Lt (succK 1) (pred X)) :
    ∀ n, LBI ((sKS (pred X)).nat n) ((sKS (pred X)).nat (n + 1)) := by
  have hYF := wnf_pred ht.psi.aF
  have hσF : WNF (succK 1) := WNF.succK (Nat.le_refl 1)
  have hI := seqI_dom_nat ht hd
  have hW : ∀ n, WNF ((sKS (pred X)).nat n) := fun n => by
    have := (hI.1.good n).1
    rwa [he] at this
  have hRn : ∀ n, RegLB ((sKS (pred X)).nat n) ((sKS (pred X)).nat (n + 1)) := by
    intro n w hw hreg h1 h2
    rw [← he] at h1 h2 ⊢
    exact lt_base_of_interval ht hd n hw hreg h1 h2
  have hzC : ∀ n d, inC (zT n) (pred X) d = true := fun n d =>
    zT_inC n (pred X) d hYF (Or.inr (lt_transY (zT_facts n).1 hσF hYF (zT_facts n).2.1 hσY))
  intro n
  have hyF := hW n
  rw [sKS_nat] at hyF
  have hy'F := hW (n + 1)
  rw [sKS_nat] at hy'F
  have hR := hRn n
  rw [sKS_nat, sKS_nat] at hR
  rw [sKS_nat, sKS_nat]
  exact lbi_idx_core hyF hy'F (fun c e => by cases e) (by intro e; cases e) hR
    (fun d _ _ => hzC (n + 1) d) (idxC4_zT hyF rfl) (idx_top_of_lbi' hyF (lbi_zT n) fun d _ => hzC n d)

/-- `SuccIdxRest3` のうち、目標が `Ξ_1(K_1^+)` の場合を除いたもの -/
def SuccIdxRest4 : Prop :=
  ∀ π X s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true → mi π ≠ .one →
    ¬ (∃ (q : Tm) (pre : List Tm), π = .Xi 1 q ∧ (∀ s, s ∈ pre → s = .K 1) ∧
      (summands q = pre ++ [.K 1] ∨ summands q = pre ++ [.K 1, .one])) →
    π ≠ .Xi 1 (succK 1) →
    ((isSucc (mi π) = true ∧ ∃ pre R r, splitPosD π (info (mi π)).sums.dropLast = some (pre, R, r) ∧
        mkApp π (.idx π (pred X)) pre R r (.Psi (pred (mi π)) π (pred X)) .zero = some s) ∨
      (¬ isSucc (mi π) = true ∧ s = (mkApp π (.idx π (pred X)) (preT (info (mi π)).sums)
        (lastT (info (mi π)).sums) (lastS (info (mi π)).sums) .zero .zero).getD .none)) →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → LadL s

theorem succIdxRest3_of (h : SuccIdxRest4) : SuccIdxRest3 := by
  intro π X s ht hs hval hmi hn hcase he hsub
  by_cases hπ : π = .Xi 1 (succK 1)
  · subst hπ
    have hns : ¬ isSucc (mi (Tm.Xi 1 (succK 1))) = true := by decide
    rcases hcase with ⟨hsμ, -⟩ | ⟨-, hse⟩
    · exact absurd hsμ hns
    · have hse' : s = (mkApp (.Xi 1 (succK 1)) (.idx (.Xi 1 (succK 1)) (pred X)) [] (succK 1)
          (info (succK 1)).seq .zero .zero).getD .none := hse
      rw [mkApp_idx_zero] at hse'
      have hs1 : s = sKS (pred X) := hse'
      subst hs1
      refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero (.Xi 1 (succK 1)) X) = .omega := by
        show (info _).seq.dom = _
        rw [he]
        exact hd
      have C := mctx_succ ht hs hval
      exact lbi_sKS ht he hd' (C.hτY (succK 1) rfl) n
  · exact h π X s ht hs hval hmi hn hπ hcase he hsub

/-- 全体の帰着（目標 `Ξ_1(K_1^+)` の Mahlo 添字の塔を証明した後の葉） -/
theorem ladderLB_of_leaves24 (hI : InnerLadRest) (hD : DiagRestGen5) (hS : SeedLimRest2)
    (hSA : SuccAppRest8) (hSD : SuccDeadRest) (hSI : SuccIdxRest4) (hSM : SuccMahloFamCase)
    (hFS : FloorXiSuccApp4) (hFL : FloorXiLimRest5) (hFM : FloorMahloCase) : LadderLB :=
  ladderLB_of_leaves23 hI hD hS hSA hSD (succIdxRest3_of hSI) hSM hFS hFL hFM

end RTKA.Fund
