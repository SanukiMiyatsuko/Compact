import Compact.FS.FSNF

/-! 崩壊の目標の不変量。

列の元に現れる崩壊 `Ψ^s_ρ(a)` の目標 `ρ` は、元の項の部分項か `K_m⁺`（K の対角化の塔 `virtK` だけが作る）。
比較を使わない構文的な性質で、列の記述 `SeqD` に入っている項の目標から、列の元の目標を押さえる（`seqOK_val`）。 -/

namespace RTKA.Fund

open Tm

/-- `x` に現れる崩壊の目標は全て `S` を満たすか `K_m⁺` -/
def TgtOK (S : Tm → Prop) (x : Tm) : Prop :=
  ∀ s ρ a, Tm.Psi s ρ a ∈ subs x → S ρ ∨ ∃ m, ρ = succK m

theorem TgtOK.mono {S S' : Tm → Prop} (h : ∀ ρ, S ρ → S' ρ) {x : Tm} (hx : TgtOK S x) : TgtOK S' x :=
  fun s ρ a hm => (hx s ρ a hm).imp (h ρ) id

theorem TgtOK.sub {S : Tm → Prop} {x y : Tm} (hx : TgtOK S x) (hy : y ∈ subs x) : TgtOK S y :=
  fun s ρ a hm => hx s ρ a (subs_trans hy hm)

/-- 項の目標は自分の部分項 -/
theorem tgtOK_self (x : Tm) : TgtOK (· ∈ subs x) x := fun s ρ a hm =>
  Or.inl (subs_trans hm (by simp [subs, self_mem_subs]))

theorem tgtOK_zero (S : Tm → Prop) : TgtOK S .zero := fun s ρ a h => by simp [subs] at h

theorem tgtOK_one (S : Tm → Prop) : TgtOK S .one := fun s ρ a h => by simp [subs] at h

theorem tgtOK_K (S : Tm → Prop) (m : Nat) : TgtOK S (.K m) := fun s ρ a h => by simp [subs] at h

theorem tgtOK_plus {S : Tm → Prop} {a b : Tm} (ha : TgtOK S a) (hb : TgtOK S b) : TgtOK S (.plus a b) := by
  intro s ρ c h
  simp only [subs, List.mem_cons, List.mem_append] at h
  rcases h with h | h | h
  · cases h
  · exact ha s ρ c h
  · exact hb s ρ c h

theorem tgtOK_om {S : Tm → Prop} {a : Tm} (ha : TgtOK S a) : TgtOK S (.Om a) := by
  intro s ρ c h
  simp only [subs, List.mem_cons] at h
  rcases h with h | h
  · cases h
  · exact ha s ρ c h

theorem tgtOK_xi {S : Tm → Prop} {m : Nat} {a : Tm} (ha : TgtOK S a) : TgtOK S (.Xi m a) := by
  intro s ρ c h
  simp only [subs, List.mem_cons] at h
  rcases h with h | h
  · cases h
  · exact ha s ρ c h

theorem tgtOK_psi {S : Tm → Prop} {s ρ a : Tm} (hρ : S ρ ∨ ∃ m, ρ = succK m) (hs : TgtOK S s)
    (hρ' : TgtOK S ρ) (ha : TgtOK S a) : TgtOK S (.Psi s ρ a) := by
  intro s' ρ' a' h
  simp only [subs, List.mem_cons, List.mem_append] at h
  rcases h with h | (h | h) | h
  · cases h
    exact hρ
  · exact hs _ _ _ h
  · exact hρ' _ _ _ h
  · exact ha _ _ _ h

theorem tgtOK_ofSummands {S : Tm → Prop} : ∀ {l : List Tm}, (∀ x, x ∈ l → TgtOK S x) → TgtOK S (ofSummands l)
  | [], _ => tgtOK_zero S
  | [a], h => h a (List.mem_singleton.mpr rfl)
  | a :: b :: rest, h => by
    show TgtOK S (.plus a (ofSummands (b :: rest)))
    exact tgtOK_plus (h a List.mem_cons_self) (tgtOK_ofSummands fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem tgtOK_of_mem_summands {S : Tm → Prop} {x s : Tm} (hx : TgtOK S x) (hs : s ∈ summands x) :
    TgtOK S s :=
  hx.sub (mem_subs_of_mem_summands hs)

theorem tgtOK_oadd {S : Tm → Prop} {x y : Tm} (hx : TgtOK S x) (hy : TgtOK S y) : TgtOK S (oadd x y) := by
  unfold oadd
  split
  · exact hx
  · apply tgtOK_ofSummands
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact tgtOK_of_mem_summands hx ((List.takeWhile_sublist _).subset hz)
    · exact tgtOK_of_mem_summands hy hz

theorem tgtOK_nsum {S : Tm → Prop} {x y : Tm} (hx : TgtOK S x) (hy : TgtOK S y) : TgtOK S (nsum x y) := by
  unfold nsum
  apply tgtOK_ofSummands
  intro z hz
  rcases List.mem_append.mp ((merge_perm _ _).mem_iff.mp hz) with hz | hz
  · exact tgtOK_of_mem_summands hx hz
  · exact tgtOK_of_mem_summands hy hz

theorem tgtOK_mulNat {S : Tm → Prop} {x : Tm} (hx : TgtOK S x) (n : Nat) : TgtOK S (mulNat x n) := by
  unfold mulNat
  apply tgtOK_ofSummands
  intro z hz
  rw [List.eq_of_mem_replicate hz]
  exact hx

theorem tgtOK_pred {S : Tm → Prop} {x : Tm} (hx : TgtOK S x) : TgtOK S (pred x) := by
  unfold pred
  apply tgtOK_ofSummands
  intro z hz
  exact tgtOK_of_mem_summands hx (List.dropLast_subset _ hz)

theorem tgtOK_succT {S : Tm → Prop} : ∀ {x : Tm}, TgtOK S x → TgtOK S (succT x)
  | .zero, _ => tgtOK_one S
  | .plus a b, h => tgtOK_plus (h.sub (subs_plus_l (self_mem_subs a)))
      (tgtOK_succT (h.sub (subs_plus_r (self_mem_subs b))))
  | .one, h => tgtOK_plus h (tgtOK_one S)
  | .K _, h => tgtOK_plus h (tgtOK_one S)
  | .Om _, h => tgtOK_plus h (tgtOK_one S)
  | .Xi _ _, h => tgtOK_plus h (tgtOK_one S)
  | .Psi _ _ _, h => tgtOK_plus h (tgtOK_one S)

theorem tgtOK_omHat {S : Tm → Prop} {x : Tm} (hx : TgtOK S x) : TgtOK S (omHat x) := by
  unfold omHat
  split
  · exact tgtOK_zero S
  · split
    · exact hx
    · exact tgtOK_om hx

theorem tgtOK_succK (S : Tm → Prop) (m : Nat) : TgtOK S (succK m) :=
  tgtOK_om (tgtOK_plus (tgtOK_K S m) (tgtOK_one S))

theorem tgtOK_tower {S : Tm → Prop} {G : Tm} (hG : TgtOK S G) : ∀ k, TgtOK S (tower G k)
  | 0 => hG
  | k + 1 => tgtOK_om (tgtOK_succT (tgtOK_tower hG k))

theorem tgtOK_virtG (S : Tm → Prop) (m : Nat) : ∀ k, TgtOK S (virtG m k)
  | 0 => tgtOK_zero S
  | k + 1 => tgtOK_psi (Or.inr ⟨m, rfl⟩) (tgtOK_zero S) (tgtOK_succK S m)
      (tgtOK_oadd (tgtOK_psi (Or.inr ⟨m, rfl⟩) (tgtOK_zero S) (tgtOK_succK S m) (tgtOK_zero S))
        (tgtOK_virtG S m k))

theorem tgtOK_virtK (S : Tm → Prop) (m k : Nat) : TgtOK S (virtK m k) :=
  tgtOK_xi (tgtOK_nsum (tgtOK_oadd (tgtOK_psi (Or.inr ⟨m, rfl⟩) (tgtOK_zero S) (tgtOK_succK S m)
    (tgtOK_zero S)) (tgtOK_virtG S m k)) (tgtOK_xi (tgtOK_succK S m)))

theorem tgtOK_base {S : Tm → Prop} {σ : Tm} (hσ : S σ) (hσt : TgtOK S σ) : TgtOK S (base σ) := by
  cases σ with
  | Om c => exact tgtOK_psi (Or.inl hσ) (tgtOK_zero S) hσt (tgtOK_zero S)
  | K n =>
    show TgtOK S (if n ≤ 1 then Tm.zero else Tm.K (n - 1))
    split
    · exact tgtOK_zero S
    · exact tgtOK_K S _
  | Xi m q => exact tgtOK_psi (Or.inl hσ) (tgtOK_zero S) hσt (tgtOK_succT (hσt.sub (subs_xi (self_mem_subs q))))
  | Psi s k γ =>
    exact tgtOK_psi (Or.inl hσ) (tgtOK_zero S) hσt (tgtOK_succT (hσt.sub (subs_psi_a (self_mem_subs γ))))
  | zero => exact tgtOK_zero S
  | one => exact tgtOK_zero S
  | plus a b => exact tgtOK_zero S

theorem tgtOK_col {S : Tm → Prop} {σ δ : Tm} (k : Nat) (hσ : S σ) (hσt : TgtOK S σ) (hδ : TgtOK S δ) :
    TgtOK S (col σ δ k) := by
  unfold col
  split
  · split
    · exact tgtOK_xi (tgtOK_one S)
    · split
      · exact tgtOK_xi hδ
      · exact tgtOK_virtK S _ _
  · split
    · exact tgtOK_psi (Or.inl hσ) (tgtOK_zero S) hσt hδ
    · exact tgtOK_base hσ hσt

/-! ### 生成関数と近似 -/

/-- 生成関数の目標は `S` を満たす -/
def GenOK (S : Tm → Prop) : Gen → Prop
  | .psi0 π => S π ∧ TgtOK S π
  | .xi _ => True
  | .idx κ γ => S κ ∧ TgtOK S κ ∧ TgtOK S γ
  | .mahlo ζ π => S π ∧ TgtOK S π ∧ TgtOK S ζ

theorem GenOK.mono {S S' : Tm → Prop} (h : ∀ ρ, S ρ → S' ρ) : ∀ {g : Gen}, GenOK S g → GenOK S' g
  | .psi0 _, hg => ⟨h _ hg.1, hg.2.mono h⟩
  | .xi _, _ => True.intro
  | .idx _ _, hg => ⟨h _ hg.1, hg.2.1.mono h, hg.2.2.mono h⟩
  | .mahlo _ _, hg => ⟨h _ hg.1, hg.2.1.mono h, hg.2.2.mono h⟩

theorem tgtOK_gen_ap {S : Tm → Prop} {g : Gen} (hg : GenOK S g) {δ : Tm} (hδ : TgtOK S δ) :
    TgtOK S (g.ap δ) := by
  cases g with
  | psi0 π => exact tgtOK_psi (Or.inl hg.1) (tgtOK_zero S) hg.2 hδ
  | xi m => exact tgtOK_xi hδ
  | idx κ γ => exact tgtOK_psi (Or.inl hg.1) hδ hg.2.1 hg.2.2
  | mahlo ζ π => exact tgtOK_psi (Or.inl hg.1) hg.2.2 hg.2.1 hδ

theorem tgtOK_combine {S : Tm → Prop} (g : Gen) {pre : List Tm} {c P x : Tm}
    (hpre : ∀ y, y ∈ pre → TgtOK S y) (hc : TgtOK S c) (hP : TgtOK S P) (hx : TgtOK S x) :
    TgtOK S (combine g pre c P x) := by
  have hpreF : TgtOK S (ofSummands pre) := tgtOK_ofSummands hpre
  unfold combine
  split
  · exact tgtOK_oadd hpreF (tgtOK_nsum (tgtOK_oadd hc hx) hP)
  · exact tgtOK_oadd hpreF (tgtOK_nsum (tgtOK_oadd hc hx) hP)
  · exact tgtOK_oadd hpreF (tgtOK_nsum hc (tgtOK_nsum hP hx))

/-- `maxOpt` の結果はどちらかの値 -/
theorem tgtOK_maxOpt_getD {S : Tm → Prop} {P Q : Option Tm} (hP : ∀ x, P = some x → TgtOK S x)
    (hQ : ∀ x, Q = some x → TgtOK S x) : TgtOK S ((maxOpt P Q).getD .zero) := by
  cases h : maxOpt P Q with
  | none => exact tgtOK_zero S
  | some x =>
    rcases maxOpt_cases h with h' | h'
    · exact hP x h'
    · exact hQ x h'

theorem tgtOK_maxCl {S : Tm → Prop} {cl : Tm → Bool} {ub e : Tm} (he : TgtOK S e) :
    ∀ x, maxCl cl ub e = some x → TgtOK S x := fun _ h => he.sub (maxCl_spec h).1


theorem tgtOK_sStart {S : Tm → Prop} (σ T : Tm) {c P : Tm} (hc : TgtOK S c) (hP : TgtOK S P) :
    TgtOK S (sStart σ T c P) :=
  tgtOK_maxOpt_getD (tgtOK_maxCl hc) (tgtOK_maxCl hP)

theorem tgtOK_argOf {S : Tm → Prop} (τ σ : Tm) {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {c P γ : Tm}
    (hpre : ∀ y, y ∈ pre → TgtOK S y) (hc : TgtOK S c) (hP : TgtOK S P) (hx : TgtOK S (r.big γ)) :
    TgtOK S (argOf τ σ g pre R r c P γ) := by
  unfold argOf
  split
  · exact tgtOK_combine g hpre hc hP hx
  · split
    · exact tgtOK_combine g hpre hc hP hx
    · refine tgtOK_combine g hpre hc ?_ hx
      split
      · exact hP
      · exact tgtOK_zero S

theorem genOK_tgt {S : Tm → Prop} {g : Gen} {τ : Tm} (hg : GenOK S g) (h : g.tgt? = some τ) :
    S τ ∧ TgtOK S τ := by
  cases g with
  | psi0 π =>
    simp only [Gen.tgt?, Option.some.injEq] at h
    subst h
    exact hg
  | mahlo ζ π =>
    simp only [Gen.tgt?, Option.some.injEq] at h
    subst h
    exact ⟨hg.1, hg.2.1⟩
  | xi m => simp [Gen.tgt?] at h
  | idx κ γ => simp [Gen.tgt?] at h

theorem tgtOK_kStart {S : Tm → Prop} (m : Nat) {T : Tm} {g : Gen} {c P : Tm} (hg : GenOK S g) (hc : TgtOK S c)
    (hP : TgtOK S P) : TgtOK S (kStart m T g c P) := by
  rcases kStart_cases m T g c P with e | ⟨-, -, e⟩
  · rw [e]
    exact tgtOK_maxOpt_getD (tgtOK_maxCl hc) (tgtOK_maxCl hP)
  · rw [e]
    cases h : maxXiClosed m T c c with
    | none => exact tgtOK_zero S
    | some G => exact (tgtOK_maxCl hc) G h

/-- 対角化の添字の目標 -/
theorem tgtOK_gam {S : Tm → Prop} {τ σ : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {c P : Tm}
    (hσ : S σ) (hσt : TgtOK S σ) (hg : GenOK S g) (hpre : ∀ y, y ∈ pre → TgtOK S y)
    (hc : TgtOK S c) (hP : TgtOK S P) (hr : ∀ ξ, TgtOK S ξ → TgtOK S (r.big ξ)) :
    ∀ n, TgtOK S (gam τ σ g pre R r c P n)
  | 0 => by
    simp only [gam]
    split
    · split
      · exact tgtOK_kStart _ hg hc hP
      · exact tgtOK_zero S
    · split
      · split
        · exact tgtOK_zero S
        · split
          · exact tgtOK_sStart _ _ hc hP
          · exact tgtOK_zero S
      · split
        · exact hP
        · split
          · exact tgtOK_zero S
          · exact hP
  | n + 1 => by
    have ih := tgtOK_gam (τ := τ) (R := R) hσ hσt hg hpre hc hP hr n
    have hpreF : TgtOK S (ofSummands pre) := tgtOK_ofSummands hpre
    have hA := tgtOK_argOf τ σ (g := g) (R := R) hpre hc hP (hr _ ih)
    simp only [gam]
    split
    · exact tgtOK_col _ hσ hσt (tgtOK_oadd hpreF (hr _ ih))
    · split
      · split
        · exact tgtOK_col _ hσ hσt hA
        · exact tgtOK_col _ hσ hσt (tgtOK_oadd hpreF (hr _ ih))
      · split
        · exact tgtOK_gen_ap hg hA
        · exact tgtOK_col _ hσ hσt hA

/-! ### 列の記述 -/

/-- 列の記述に入っている項の目標は `S` を満たす（共終数が正則項なら共終数も `S` を満たす） -/
def SeqOK (S : Tm → Prop) : SeqD → Prop
  | .none => True
  | .one => True
  | .reg σ b => S σ ∧ TgtOK S σ ∧ TgtOK S b
  | .add a s => TgtOK S a ∧ SeqOK S s
  | .om s => SeqOK S s
  | .mul B _ => TgtOK S B
  | .tower G => TgtOK S G
  | .app _ g pre R r P c =>
    GenOK S g ∧ (∀ x, x ∈ pre → TgtOK S x) ∧ TgtOK S R ∧ SeqOK S r ∧ TgtOK S P ∧ TgtOK S c
  | .shift s => SeqOK S s

theorem SeqOK.mono {S S' : Tm → Prop} (h : ∀ ρ, S ρ → S' ρ) : ∀ {s : SeqD}, SeqOK S s → SeqOK S' s
  | .none, _ => True.intro
  | .one, _ => True.intro
  | .reg _ _, hs => ⟨h _ hs.1, hs.2.1.mono h, hs.2.2.mono h⟩
  | .add _ s, hs => ⟨hs.1.mono h, SeqOK.mono (s := s) h hs.2⟩
  | .om s, hs => SeqOK.mono (s := s) h hs
  | .mul _ _, hs => TgtOK.mono h hs
  | .tower _, hs => TgtOK.mono h hs
  | .app _ _ _ _ r _ _, hs =>
    ⟨hs.1.mono h, fun x hx => (hs.2.1 x hx).mono h, hs.2.2.1.mono h, SeqOK.mono (s := r) h hs.2.2.2.1,
      hs.2.2.2.2.1.mono h, hs.2.2.2.2.2.mono h⟩
  | .shift s, hs => SeqOK.mono (s := s) h hs

/-- 共終数が正則項 `σ` なら `σ` は `S` を満たす -/
theorem SeqOK.dom {S : Tm → Prop} : ∀ {s : SeqD}, SeqOK S s → ∀ σ, s.dom = .big σ → S σ ∧ TgtOK S σ
  | .none, _, _, h => by simp [SeqD.dom] at h
  | .one, _, _, h => by simp [SeqD.dom] at h
  | .reg σ' b, hs, σ, h => by
    simp only [SeqD.dom, Cof.big.injEq] at h
    subst h
    exact ⟨hs.1, hs.2.1⟩
  | .add _ s, hs, σ, h => SeqOK.dom (s := s) hs.2 σ h
  | .om s, hs, σ, h => SeqOK.dom (s := s) hs σ h
  | .mul _ _, _, _, h => by simp [SeqD.dom] at h
  | .tower _, _, _, h => by simp [SeqD.dom] at h
  | .app τ g pre R r P c, hs, σ, h => by
    simp only [SeqD.dom] at h
    split at h
    · rename_i σ' hd
      split at h
      · cases h
        exact SeqOK.dom (s := r) hs.2.2.2.1 _ hd
      · cases h
    · cases h
  | .shift s, hs, σ, h => SeqOK.dom (s := s) hs σ h

theorem tgtOK_of_argR {S : Tm → Prop} {τ q : Tm} (hτ : TgtOK S τ) (h : argR? τ = some q) : TgtOK S q := by
  cases τ with
  | Xi m a =>
    simp only [argR?, Option.some.injEq] at h
    subst h
    exact hτ.sub (subs_xi (self_mem_subs _))
  | Psi s k γ =>
    simp only [argR?, Option.some.injEq] at h
    subst h
    exact hτ.sub (subs_psi_a (self_mem_subs _))
  | zero => simp [argR?] at h
  | one => simp [argR?] at h
  | K m => simp [argR?] at h
  | plus a b => simp [argR?] at h
  | Om a => simp [argR?] at h

theorem tgtOK_tailRaw {S : Tm → Prop} {τ rt : Tm} {pre : List Tm} (hτ : TgtOK S τ)
    (h : tailRaw (argR? τ) pre = some rt) : TgtOK S rt := by
  cases hq : argR? τ with
  | none =>
    rw [hq] at h
    cases h
  | some q =>
    rw [hq] at h
    simp only [tailRaw] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      apply tgtOK_ofSummands
      intro x hx
      exact tgtOK_of_mem_summands (tgtOK_of_argR hτ hq) (List.mem_of_mem_drop hx)
    · cases h

theorem tgtOK_adjC {S : Tm → Prop} (τ : Tm) (approx : Tm → Tm) {rt : Tm} (h : TgtOK S rt) :
    TgtOK S (adjC τ approx rt) := by
  rcases adjC_spec τ approx rt with ⟨k, e, -⟩ | e
  · rw [e]
    apply tgtOK_ofSummands
    intro x hx
    exact tgtOK_of_mem_summands h (List.mem_of_mem_take hx)
  · rw [e]
    exact tgtOK_succT h

/-- 0 番目の調整 `adj0` の目標 -/
theorem tgtOK_adj0 {S : Tm → Prop} {g : Gen} (hg : GenOK S g) (pre : List Tm) (P x : Tm) :
    TgtOK S (adj0 g pre P x) := by
  unfold adj0
  cases hgt : g.tgt? with
  | none => exact tgtOK_zero S
  | some τ =>
    have hτ : TgtOK S τ := by
      cases g with
      | psi0 π =>
        simp only [Gen.tgt?, Option.some.injEq] at hgt
        subst hgt
        exact hg.2
      | mahlo ζ π =>
        simp only [Gen.tgt?, Option.some.injEq] at hgt
        subst hgt
        exact hg.2.1
      | xi m => simp [Gen.tgt?] at hgt
      | idx κ γ => simp [Gen.tgt?] at hgt
    dsimp only
    cases htl : tailRaw (argR? τ) pre with
    | none => exact tgtOK_zero S
    | some rt =>
      dsimp only
      split
      · exact tgtOK_zero S
      · exact tgtOK_adjC τ _ (tgtOK_tailRaw hτ htl)

/-- 0 番目の調整 `adjCut` の目標 -/
theorem tgtOK_adjCut {S : Tm → Prop} {g : Gen} (hg : GenOK S g) (pre : List Tm) (P x : Tm) {c : Tm}
    (hc : TgtOK S c) : TgtOK S (adjCut g pre P x c) := by
  unfold adjCut
  split
  · exact tgtOK_adj0 hg pre P x
  · exact hc

/-- 列の元の目標は `S` を満たすか `K_m⁺` -/
theorem seqOK_val {S : Tm → Prop} : ∀ {s : SeqD}, SeqOK S s →
    (∀ n, TgtOK S (s.nat n)) ∧ (∀ ξ, TgtOK S ξ → TgtOK S (s.big ξ))
  | .none, _ => ⟨fun _ => tgtOK_zero S, fun _ _ => tgtOK_zero S⟩
  | .one, _ => ⟨fun _ => tgtOK_zero S, fun _ _ => tgtOK_zero S⟩
  | .reg _ _, hs => ⟨fun _ => tgtOK_zero S, fun _ hξ => tgtOK_oadd hs.2.2 hξ⟩
  | .add _ s, hs =>
    have ih := seqOK_val (s := s) hs.2
    ⟨fun n => tgtOK_oadd hs.1 (ih.1 n), fun ξ hξ => tgtOK_oadd hs.1 (ih.2 ξ hξ)⟩
  | .om s, hs =>
    have ih := seqOK_val (s := s) hs
    ⟨fun n => tgtOK_om (tgtOK_succT (ih.1 n)), fun ξ hξ => tgtOK_om (tgtOK_succT (ih.2 ξ hξ))⟩
  | .mul _ _, hs => ⟨fun _ => tgtOK_mulNat hs _, fun _ _ => tgtOK_zero S⟩
  | .tower _, hs => ⟨fun n => tgtOK_tower hs _, fun _ _ => tgtOK_zero S⟩
  | .app τ g pre R r P c, hs => by
    obtain ⟨hg, hpre, -, hr, hP, hc⟩ := hs
    have ih := seqOK_val hr
    refine ⟨fun n => ?_, fun ξ hξ => tgtOK_gen_ap hg (tgtOK_combine g hpre hc hP (ih.2 ξ hξ))⟩
    show TgtOK S (match r.dom with
      | .big σ =>
        if ltB σ τ then Tm.zero
        else if n = 0 ∧ startCut τ σ g pre R r c P = true then
          g.ap (combine g pre (adjCut g pre P (r.big Tm.zero) c) P (r.big Tm.zero))
        else g.ap (argOf τ σ g pre R r c (seedN τ σ g pre R r c P) (gam τ σ g pre R r c P n))
      | _ => g.ap (combine g pre c P (r.nat n)))
    split
    · rename_i σ hd
      obtain ⟨hσ, hσt⟩ := SeqOK.dom hr σ hd
      split
      · exact tgtOK_zero S
      · split
        · exact tgtOK_gen_ap hg (tgtOK_combine g hpre (tgtOK_adjCut hg pre P _ hc) hP
            (ih.2 _ (tgtOK_zero S)))
        · have hS : TgtOK S (seedN τ σ g pre R r c P) := by
            unfold seedN
            split
            · exact tgtOK_zero S
            · exact hP
          exact tgtOK_gen_ap hg (tgtOK_argOf τ σ hpre hc hS
            (ih.2 _ (tgtOK_gam hσ hσt hg hpre hc hP ih.2 n)))
    · exact tgtOK_gen_ap hg (tgtOK_combine g hpre hc hP (ih.1 n))
  | .shift s, hs =>
    have ih := seqOK_val (s := s) hs
    ⟨fun n => ih.1 (n + 1), ih.2⟩


/-! ### 部品の目標 -/

/-- 加数とその列の記述の並びの、項と記述の目標 -/
def DLOK (S : Tm → Prop) (l : DL) : Prop := ∀ p, p ∈ l → TgtOK S p.1 ∧ SeqOK S p.2

/-- 目標の族の記述の項の目標 -/
def FamOK (S : Tm → Prop) : Fam → Prop
  | .om => True
  | .xi _ q qs => TgtOK S q ∧ DLOK S qs
  | .psi ζ ζs κ κf γ γs =>
    S κ ∧ TgtOK S κ ∧ TgtOK S ζ ∧ TgtOK S γ ∧ DLOK S ζs ∧ FamOK S κf ∧ DLOK S γs
  | .none => True

/-- 種（あれば）の目標 -/
def OptOK (S : Tm → Prop) (P : Option Tm) : Prop := ∀ p, P = some p → TgtOK S p

theorem DLOK.mono {S S' : Tm → Prop} (h : ∀ ρ, S ρ → S' ρ) {l : DL} (hl : DLOK S l) : DLOK S' l :=
  fun p hp => ⟨(hl p hp).1.mono h, (hl p hp).2.mono h⟩

theorem FamOK.mono {S S' : Tm → Prop} (h : ∀ ρ, S ρ → S' ρ) : ∀ {f : Fam}, FamOK S f → FamOK S' f
  | .om, _ => True.intro
  | .xi _ _ _, hf => ⟨hf.1.mono h, hf.2.mono h⟩
  | .psi _ _ _ κf _ _, hf =>
    ⟨h _ hf.1, hf.2.1.mono h, hf.2.2.1.mono h, hf.2.2.2.1.mono h, hf.2.2.2.2.1.mono h,
      FamOK.mono (f := κf) h hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.mono h⟩
  | .none, _ => True.intro

theorem dlOK_preT {S : Tm → Prop} {l : DL} (h : DLOK S l) : ∀ x, x ∈ preT l → TgtOK S x := by
  intro x hx
  unfold preT at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (h p (List.dropLast_subset _ hp)).1

theorem dlOK_lastT {S : Tm → Prop} {l : DL} (h : DLOK S l) : TgtOK S (lastT l) := by
  unfold lastT
  cases e : l.getLast? with
  | none => exact tgtOK_zero S
  | some p => exact (h p (List.mem_of_getLast? e)).1

theorem dlOK_lastS {S : Tm → Prop} {l : DL} (h : DLOK S l) : SeqOK S (lastS l) := by
  unfold lastS
  cases e : l.getLast? with
  | none => exact True.intro
  | some p => exact (h p (List.mem_of_getLast? e)).2

theorem dlOK_dropLast {S : Tm → Prop} {l : DL} (h : DLOK S l) : DLOK S l.dropLast :=
  fun p hp => h p (List.dropLast_subset _ hp)

theorem splitGtD_OK {S : Tm → Prop} {th : Tm} {ys : DL} {pre : List Tm} {R : Tm} {r : SeqD}
    (h : splitGtD th ys = some (pre, R, r)) (hys : DLOK S ys) :
    (∀ x, x ∈ pre → TgtOK S x) ∧ TgtOK S R ∧ SeqOK S r := by
  obtain ⟨L, rest, hys2, hL, -, -, -⟩ := splitGtD_spec h
  have hRm : (R, r) ∈ ys := by rw [hys2]; simp
  refine ⟨fun x hx => ?_, (hys _ hRm).1, (hys _ hRm).2⟩
  rw [← hL] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (hys p (by rw [hys2]; exact List.mem_append_left _ hp)).1

theorem splitPosD_OK {S : Tm → Prop} {th : Tm} {ys : DL} {pre : List Tm} {R : Tm} {r : SeqD}
    (h : splitPosD th ys = some (pre, R, r)) (hys : DLOK S ys) :
    (∀ x, x ∈ pre → TgtOK S x) ∧ TgtOK S R ∧ SeqOK S r := by
  obtain ⟨L, rest, hys2, hL, -⟩ := splitPosD_spec h
  have hRm : (R, r) ∈ ys := by rw [hys2]; simp
  refine ⟨fun x hx => ?_, (hys _ hRm).1, (hys _ hRm).2⟩
  rw [← hL] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (hys p (by rw [hys2]; exact List.mem_append_left _ hp)).1

theorem optOK_maxO {S : Tm → Prop} {P : Option Tm} {x : Tm} (hP : OptOK S P) (hx : TgtOK S x) :
    TgtOK S (maxO P x) := by
  cases P with
  | none => exact hx
  | some p =>
    show TgtOK S (if ltB p x = true then x else p)
    split
    · exact hx
    · exact hP p rfl

theorem optOK_maxOpt {S : Tm → Prop} {P Q : Option Tm} (hP : OptOK S P) (hQ : OptOK S Q) :
    OptOK S (maxOpt P Q) := fun x h => by
  rcases maxOpt_cases h with h | h
  · exact hP x h
  · exact hQ x h

theorem optOK_maxL {S : Tm → Prop} {l : List Tm} (h : ∀ x, x ∈ l → TgtOK S x) : OptOK S (maxL l) :=
  fun p hp => h p (maxL_mem hp)

theorem optOK_some {S : Tm → Prop} {p : Tm} (hp : TgtOK S p) : OptOK S (some p) := fun x h => by
  cases h
  exact hp

theorem optOK_none (S : Tm → Prop) : OptOK S none := fun x h => by cases h

theorem tgtOK_frB {S : Tm → Prop} {R x f : Tm} (hx : TgtOK S x) (hf : f ∈ frB R x) : TgtOK S f := by
  rw [frB_eq_fr] at hf
  exact hx.sub (fr_spec hf).1

theorem dlOK_mdl {S : Tm → Prop} {f : Fam} (h : FamOK S f) : DLOK S f.mdl := by
  cases f with
  | om =>
    intro p hp
    simp only [Fam.mdl, List.mem_singleton] at hp
    subst hp
    exact ⟨tgtOK_one S, True.intro⟩
  | xi m q qs => exact h.2
  | psi ζ ζs κ κf γ γs => exact h.2.2.2.2.1
  | none =>
    intro p hp
    simp only [Fam.mdl, List.mem_singleton] at hp
    subst hp
    exact ⟨tgtOK_one S, True.intro⟩

theorem tgtOK_mOfT {S : Tm → Prop} {π : Tm} (h : TgtOK S π) : TgtOK S (mOfT π) := by
  cases π with
  | Om c => exact tgtOK_one S
  | Xi m a => exact h.sub (subs_xi (self_mem_subs a))
  | Psi ξ k a =>
    show TgtOK S ξ
    exact h.sub (by simp [subs, self_mem_subs])
  | zero => exact tgtOK_one S
  | one => exact tgtOK_one S
  | K m => exact tgtOK_one S
  | plus a b => exact tgtOK_one S

theorem foldr_maxOpt_mem : ∀ {l : List (Option Tm)} {G : Tm}, l.foldr maxOpt none = some G → some G ∈ l
  | [], G, h => by simp at h
  | o :: l, G, h => by
    rcases maxOpt_cases h with h | h
    · rw [← h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (foldr_maxOpt_mem h)

theorem tgtOK_frCl {S : Tm → Prop} (cl : Tm → Bool) {τ : Tm} (h : TgtOK S τ) : TgtOK S (frCl cl τ) := by
  unfold frCl
  cases e : ((frB τ τ).map (fun e => maxCl cl e e)).foldr maxOpt none with
  | none => exact tgtOK_zero S
  | some G =>
    have hm := foldr_maxOpt_mem e
    obtain ⟨f, hf, hfG⟩ := List.mem_map.mp hm
    exact (tgtOK_frB h hf).sub (maxCl_spec hfG).1

theorem tgtOK_kAdj {S : Tm → Prop} (τ ceil : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD)
    (h : TgtOK S τ) : TgtOK S (kAdj τ ceil g pre R r) := by
  unfold kAdj
  split
  · split
    · exact tgtOK_frCl _ h
    · exact tgtOK_zero S
  · split
    · exact tgtOK_frCl _ h
    · exact tgtOK_zero S
  · exact tgtOK_zero S

theorem mkApp_OK {S : Tm → Prop} {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm}
    {s : SeqD} (h : mkApp ceil g pre R r P c = some s) (hg : GenOK S g) (hpre : ∀ x, x ∈ pre → TgtOK S x)
    (hR : TgtOK S R) (hr : SeqOK S r) (hP : TgtOK S P) (hc : TgtOK S c) : SeqOK S s := by
  unfold mkApp at h
  split at h
  · cases h
  · split at h
    · rename_i τ hτ
      have hτt := (genOK_tgt hg hτ).2
      have hk := tgtOK_kAdj τ ceil g pre R r hτt
      dsimp only at h
      split at h
      · cases h
        exact ⟨hg, hpre, hR, hr, hP, hk⟩
      · rename_i rt hrt
        have hrtF := tgtOK_tailRaw hτt hrt
        split at h
        · cases h
        · split at h
          · cases h
            exact ⟨hg, hpre, hR, hr, hP, hk⟩
          · split at h
            · cases h
              exact ⟨hg, hpre, hR, hr, hP, hk⟩
            · cases h
              exact ⟨hg, hpre, hR, hr, hP, tgtOK_oadd (tgtOK_adjC _ _ hrtF) hk⟩
    · cases h
      exact ⟨hg, hpre, hR, hr, hP, hc⟩

theorem mkApp_getD_OK {S : Tm → Prop} {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm}
    (hg : GenOK S g) (hpre : ∀ x, x ∈ pre → TgtOK S x) (hR : TgtOK S R) (hr : SeqOK S r) (hP : TgtOK S P)
    (hc : TgtOK S c) : SeqOK S ((mkApp ceil g pre R r P c).getD .none) := by
  cases e : mkApp ceil g pre R r P c with
  | none => exact True.intro
  | some s => exact mkApp_OK e hg hpre hR hr hP hc


/-! ### 族の閉包・挿入・崩壊の列 -/

theorem tgtOK_floorLev (S : Tm → Prop) (m : Nat) : TgtOK S (floorLev m) := by
  unfold floorLev
  split
  · exact tgtOK_zero S
  · exact tgtOK_K S _

theorem mahloVK_OK {S : Tm → Prop} (m : Nat) {q : Tm} {qs : DL} (ceil : Tm) {P : Option Tm}
    (hq : TgtOK S q) (hqs : DLOK S qs) (hP : OptOK S P) : SeqOK S (mahloVK m q qs ceil P) := by
  have hxi : TgtOK S (.Xi m (pred q)) := tgtOK_xi (tgtOK_pred hq)
  have hs0 : SeqOK S (SeqD.app ceil (.xi m) (preT qs) (lastT qs) (lastS qs) .zero .one) :=
    ⟨True.intro, dlOK_preT hqs, dlOK_lastT hqs, dlOK_lastS hqs, tgtOK_zero S, tgtOK_one S⟩
  unfold mahloVK
  split
  · exact optOK_maxO hP (tgtOK_floorLev S m)
  · split
    · split
      · rename_i pre R r hsp
        obtain ⟨hpre, hR, hr⟩ := splitPosD_OK hsp (dlOK_dropLast hqs)
        split
        · rename_i s hs
          exact mkApp_OK hs True.intro hpre hR hr (optOK_maxO hP hxi) (tgtOK_zero S)
        · exact optOK_maxO hP hxi
      · exact optOK_maxO hP hxi
    · cases P with
      | none => exact hs0
      | some p =>
        have hp := hP p rfl
        dsimp only
        split
        · exact hs0
        · split
          · exact hs0
          · split
            · rename_i pre R r hsp
              obtain ⟨hpre, hR, hr⟩ := splitGtD_OK hsp hqs
              split
              · rename_i s hs
                exact mkApp_OK hs True.intro hpre hR hr hp (tgtOK_zero S)
              · exact hp
            · exact hp

section Block

variable {S : Tm → Prop} {f : Fam} (hf : FamOK S f)
  (hfam : ∀ ceil P, OptOK S P → SeqOK S (famSeq f ceil P))
include hf hfam

theorem deadSeqM_OK_of (τ ceil p Y' : Tm) (ys : DL) (hτ : S τ) (hτt : TgtOK S τ) (hp : TgtOK S p)
    (hY : TgtOK S Y') (hys : DLOK S ys) : SeqOK S (deadSeqM τ f ceil p Y' ys) := by
  have hsome := optOK_some hp
  unfold deadSeqM
  split
  · split
    · split
      · split
        · rename_i pre R r hsp
          obtain ⟨hpre, hR, hr⟩ := splitGtD_OK hsp (dlOK_mdl hf)
          exact ⟨⟨hτ, hτt, tgtOK_pred hY⟩, hpre, hR, hr, hp, tgtOK_zero S⟩
        · exact hfam _ _ hsome
      · exact hfam _ _ hsome
    · split
      · rename_i s hs
        exact mkApp_OK hs ⟨hτ, hτt, hp⟩ (dlOK_preT hys) (dlOK_lastT hys) (dlOK_lastS hys)
          (tgtOK_zero S) (tgtOK_zero S)
      · exact hfam _ _ hsome
  · exact hfam _ _ hsome

theorem insertAtM_OK_of (τ ceil p Y' : Tm) (ys : DL) (hτ : S τ) (hτt : TgtOK S τ) (hp : TgtOK S p)
    (hY : TgtOK S Y') (hys : DLOK S ys) : SeqOK S (insertAtM τ f ceil p Y' ys) := by
  have hsome := optOK_some hp
  unfold insertAtM
  split
  · rename_i pre R r hsp
    obtain ⟨hpre, hR, hr⟩ := splitGtD_OK hsp hys
    split
    · exact deadSeqM_OK_of hf hfam τ ceil p Y' ys hτ hτt hp hY hys
    · split
      · rename_i s hs
        exact mkApp_OK hs ⟨hτ, hτt⟩ hpre hR hr hp (tgtOK_zero S)
      · exact deadSeqM_OK_of hf hfam τ ceil p Y' ys hτ hτt hp hY hys
  · exact hfam _ _ hsome

theorem mahloSeq_OK_of (τ ceil Y' : Tm) (ys : DL) (μ : Tm) (ms : DL) (P : Option Tm) (hτ : S τ)
    (hτt : TgtOK S τ) (hY : TgtOK S Y') (hys : DLOK S ys) (hμ : TgtOK S μ) (hms : DLOK S ms)
    (hP : OptOK S P) : SeqOK S (mahloSeq τ f ceil Y' ys μ ms P) := by
  have hseed0 : TgtOK S (maxO P (.Psi .zero τ Y')) :=
    optOK_maxO hP (tgtOK_psi (Or.inl hτ) (tgtOK_zero S) hτt hY)
  have hseed1 : TgtOK S (maxO P (.Psi (pred μ) τ Y')) :=
    optOK_maxO hP (tgtOK_psi (Or.inl hτ) (tgtOK_pred hμ) hτt hY)
  have hgen : GenOK S (.idx τ Y') := ⟨hτ, hτt, hY⟩
  have hs0 : SeqOK S ((mkApp ceil (.idx τ Y') (preT ms) (lastT ms) (lastS ms) .zero .zero).getD .none) :=
    mkApp_getD_OK hgen (dlOK_preT hms) (dlOK_lastT hms) (dlOK_lastS hms) (tgtOK_zero S) (tgtOK_zero S)
  have hs1 : SeqOK S ((mkApp ceil (.idx τ Y') (preT ms) (lastT ms) (.shift (lastS ms)) .zero .zero).getD .none) :=
    mkApp_getD_OK hgen (dlOK_preT hms) (dlOK_lastT hms) (dlOK_lastS hms) (tgtOK_zero S) (tgtOK_zero S)
  unfold mahloSeq
  split
  · exact insertAtM_OK_of hf hfam τ ceil _ Y' ys hτ hτt hseed0 hY hys
  · split
    · split
      · rename_i pre R r hsp
        obtain ⟨hpre, hR, hr⟩ := splitPosD_OK hsp (dlOK_dropLast hms)
        split
        · rename_i s hs
          exact mkApp_OK hs hgen hpre hR hr hseed1 (tgtOK_zero S)
        · exact insertAtM_OK_of hf hfam τ ceil _ Y' ys hτ hτt hseed1 hY hys
      · exact insertAtM_OK_of hf hfam τ ceil _ Y' ys hτ hτt hseed1 hY hys
    · cases P with
      | none => exact hs0
      | some p =>
        have hp := hP p rfl
        dsimp only
        split
        · exact hs0
        · split
          · exact hs1
          · split
            · rename_i pre R r hsp
              obtain ⟨hpre, hR, hr⟩ := splitGtD_OK hsp hms
              split
              · rename_i s hs
                exact mkApp_OK hs hgen hpre hR hr hp (tgtOK_zero S)
              · exact insertAtM_OK_of hf hfam τ ceil p Y' ys hτ hτt hp hY hys
            · exact insertAtM_OK_of hf hfam τ ceil p Y' ys hτ hτt hp hY hys

omit hf in
theorem deadSeq_OK_of (τ ceil p : Tm) (ys : DL) (hτ : S τ) (hτt : TgtOK S τ) (hp : TgtOK S p)
    (hys : DLOK S ys) : SeqOK S (deadSeq τ f ceil p ys) := by
  have hsome := optOK_some hp
  unfold deadSeq
  split
  · split
    · rename_i s hs
      exact mkApp_OK hs ⟨hτ, hτt, hp⟩ (dlOK_preT hys) (dlOK_lastT hys) (dlOK_lastS hys)
        (tgtOK_zero S) (tgtOK_zero S)
    · exact hfam _ _ hsome
  · exact hfam _ _ hsome

omit hf in
theorem insertAtL_OK_of (τ ceil p : Tm) (ys : DL) (hτ : S τ) (hτt : TgtOK S τ) (hp : TgtOK S p)
    (hys : DLOK S ys) : SeqOK S (insertAtL τ f ceil p ys) := by
  have hsome := optOK_some hp
  unfold insertAtL
  split
  · rename_i pre R r hsp
    obtain ⟨hpre, hR, hr⟩ := splitGtD_OK hsp hys
    split
    · exact deadSeq_OK_of hfam τ ceil p ys hτ hτt hp hys
    · split
      · rename_i s hs
        exact mkApp_OK hs ⟨hτ, hτt⟩ hpre hR hr hp (tgtOK_zero S)
      · exact deadSeq_OK_of hfam τ ceil p ys hτ hτt hp hys
  · exact hfam _ _ hsome

omit hf in
theorem limitSeq_OK_of (τ ceil X : Tm) (xs : DL) (P : Option Tm) (hτ : S τ) (hτt : TgtOK S τ)
    (hX : TgtOK S X) (hxs : DLOK S xs) (hP : OptOK S P) : SeqOK S (limitSeq τ f ceil X xs P) := by
  have hgen : GenOK S (.psi0 τ) := ⟨hτ, hτt⟩
  have hplain : SeqOK S ((mkApp ceil (.psi0 τ) (preT xs) (lastT xs) (lastS xs) .zero .zero).getD .none) :=
    mkApp_getD_OK hgen (dlOK_preT hxs) (dlOK_lastT hxs) (dlOK_lastS hxs) (tgtOK_zero S) (tgtOK_zero S)
  have hshift : SeqOK S ((mkApp ceil (.psi0 τ) (preT xs) (lastT xs) (.shift (lastS xs)) .zero .zero).getD .none) :=
    mkApp_getD_OK hgen (dlOK_preT hxs) (dlOK_lastT hxs) (dlOK_lastS hxs) (tgtOK_zero S) (tgtOK_zero S)
  have hQ : OptOK S (maxOpt P (maxL (frB τ X))) := optOK_maxOpt hP (optOK_maxL fun x hx => tgtOK_frB hX hx)
  unfold limitSeq
  dsimp only
  split
  · exact hplain
  · rename_i p hm
    have hp := hQ p hm
    split
    · exact hplain
    · split
      · exact hshift
      · exact insertAtL_OK_of hfam τ ceil p xs hτ hτt hp hxs

end Block

/-- 族の閉包の列の項の目標 -/
theorem famSeq_OK {S : Tm → Prop} : ∀ (f : Fam), FamOK S f → ∀ ceil P, OptOK S P → SeqOK S (famSeq f ceil P)
  | .om, _, ceil, P, hP => by
    unfold famSeq
    cases P with
    | none => exact True.intro
    | some p => exact hP p rfl
  | .xi m q qs, hf, ceil, P, hP => by
    unfold famSeq
    exact mahloVK_OK m ceil hf.1 hf.2 hP
  | .psi ζ ζs κ κf γ γs, hf, ceil, P, hP => by
    unfold famSeq
    exact mahloSeq_OK_of hf.2.2.2.2.2.1 (famSeq_OK κf hf.2.2.2.2.2.1) κ ceil γ γs ζ ζs P hf.1 hf.2.1
      hf.2.2.2.1 hf.2.2.2.2.2.2 hf.2.2.1 hf.2.2.2.2.1 hP
  | .none, _, _, _, _ => by
    unfold famSeq
    exact True.intro

/-- 崩壊の列の項の目標 -/
theorem cseq_OK {S : Tm → Prop} {π : Tm} {πf : Fam} {X : Tm} {xs : DL} (hπ : S π) (hπt : TgtOK S π)
    (hπf : FamOK S πf) (hX : TgtOK S X) (hxs : DLOK S xs) : SeqOK S (cseq π πf X xs) := by
  have hfam := famSeq_OK πf hπf
  unfold cseq
  split
  · split
    · rename_i c
      show TgtOK S (if c = .one then Tm.one else omHat (pred c))
      split
      · exact tgtOK_one S
      · exact tgtOK_omHat (tgtOK_pred (hπt.sub (subs_om (self_mem_subs c))))
    · exact True.intro
  · split
    · split
      · exact hfam _ _ (optOK_maxL fun x hx => tgtOK_frB hπt hx)
      · exact mahloSeq_OK_of hπf hfam π π (pred X) xs.dropLast (mOfT π) πf.mdl none hπ hπt (tgtOK_pred hX)
          (dlOK_dropLast hxs) (tgtOK_mOfT hπt) (dlOK_mdl hπf) (optOK_none S)
    · exact limitSeq_OK_of hfam π π X xs none hπ hπt hX hxs (optOK_none S)

/-- 項の解析の全ての記述の項の目標は、その項の部分項か `K_m⁺` -/
theorem info_OK : ∀ t : Tm,
    SeqOK (· ∈ subs t) (info t).seq ∧ DLOK (· ∈ subs t) (info t).sums ∧ FamOK (· ∈ subs t) (info t).fam
  | .zero => ⟨True.intro, fun p hp => by simp [info] at hp, True.intro⟩
  | .one => ⟨True.intro, fun p hp => by
      simp only [info, List.mem_singleton] at hp
      subst hp
      exact ⟨tgtOK_one _, True.intro⟩, True.intro⟩
  | .K m => by
    have hs : SeqOK (· ∈ subs (Tm.K m)) (.reg (.K m) (base (.K m))) :=
      ⟨self_mem_subs _, tgtOK_K _ m, tgtOK_base (self_mem_subs _) (tgtOK_K _ m)⟩
    refine ⟨hs, fun p hp => ?_, True.intro⟩
    simp only [info, List.mem_singleton] at hp
    subst hp
    exact ⟨tgtOK_K _ m, hs⟩
  | .plus a b => by
    obtain ⟨ha1, ha2, -⟩ := info_OK a
    obtain ⟨hb1, hb2, -⟩ := info_OK b
    have hma : ∀ ρ, ρ ∈ subs a → ρ ∈ subs (Tm.plus a b) := fun ρ h => subs_plus_l h
    have hmb : ∀ ρ, ρ ∈ subs b → ρ ∈ subs (Tm.plus a b) := fun ρ h => subs_plus_r h
    refine ⟨⟨(tgtOK_self a).mono hma, hb1.mono hmb⟩, fun p hp => ?_, True.intro⟩
    rcases List.mem_cons.mp hp with hp | hp
    · subst hp
      exact ⟨(tgtOK_self a).mono hma, ha1.mono hma⟩
    · exact (hb2.mono hmb) p hp
  | .Om c => by
    obtain ⟨hc1, -, -⟩ := info_OK c
    have hmc : ∀ ρ, ρ ∈ subs c → ρ ∈ subs (Tm.Om c) := fun ρ h => subs_om h
    have hs : SeqOK (· ∈ subs (Tm.Om c))
        (if isSucc c = true then .reg (.Om c) (base (.Om c)) else .om (info c).seq) := by
      split
      · exact ⟨self_mem_subs _, tgtOK_self _, tgtOK_base (self_mem_subs _) (tgtOK_self _)⟩
      · exact hc1.mono hmc
    refine ⟨hs, fun p hp => ?_, True.intro⟩
    simp only [info, List.mem_singleton] at hp
    subst hp
    exact ⟨tgtOK_self _, hs⟩
  | .Xi m q => by
    obtain ⟨-, hq2, -⟩ := info_OK q
    have hmq : ∀ ρ, ρ ∈ subs q → ρ ∈ subs (Tm.Xi m q) := fun ρ h => subs_xi h
    have hs : SeqOK (· ∈ subs (Tm.Xi m q)) (.reg (.Xi m q) (base (.Xi m q))) :=
      ⟨self_mem_subs _, tgtOK_self _, tgtOK_base (self_mem_subs _) (tgtOK_self _)⟩
    refine ⟨hs, fun p hp => ?_, ⟨(tgtOK_self q).mono hmq, hq2.mono hmq⟩⟩
    simp only [info, List.mem_singleton] at hp
    subst hp
    exact ⟨tgtOK_self _, hs⟩
  | .Psi ζ π X => by
    obtain ⟨-, hζ2, -⟩ := info_OK ζ
    obtain ⟨-, -, hπ3⟩ := info_OK π
    obtain ⟨-, hX2, -⟩ := info_OK X
    have hmζ : ∀ ρ, ρ ∈ subs ζ → ρ ∈ subs (Tm.Psi ζ π X) := fun ρ h => by simp [subs, h]
    have hmπ : ∀ ρ, ρ ∈ subs π → ρ ∈ subs (Tm.Psi ζ π X) := fun ρ h => by simp [subs, h]
    have hmX : ∀ ρ, ρ ∈ subs X → ρ ∈ subs (Tm.Psi ζ π X) := fun ρ h => subs_psi_a h
    have hπs : π ∈ subs (Tm.Psi ζ π X) := hmπ π (self_mem_subs π)
    have hs : SeqOK (· ∈ subs (Tm.Psi ζ π X))
        (if ζ = .zero then cseq π (info π).fam X (info X).sums
          else .reg (.Psi ζ π X) (base (.Psi ζ π X))) := by
      split
      · exact cseq_OK hπs ((tgtOK_self π).mono hmπ) (hπ3.mono hmπ) ((tgtOK_self X).mono hmX) (hX2.mono hmX)
      · exact ⟨self_mem_subs _, tgtOK_self _, tgtOK_base (self_mem_subs _) (tgtOK_self _)⟩
    refine ⟨hs, fun p hp => ?_, ⟨hπs, (tgtOK_self π).mono hmπ, (tgtOK_self ζ).mono hmζ,
      (tgtOK_self X).mono hmX, hζ2.mono hmζ, hπ3.mono hmπ, hX2.mono hmX⟩⟩
    simp only [info, List.mem_singleton] at hp
    subst hp
    exact ⟨tgtOK_self _, hs⟩

/-- 列の元に現れる崩壊の目標は、元の項の部分項か `K_m⁺` -/
theorem tgtInv_nat (t : Tm) (n : Nat) : TgtOK (· ∈ subs t) ((info t).seq.nat n) :=
  (seqOK_val (info_OK t).1).1 n

/-- 共終数が正則項の列の元に現れる崩壊の目標は、元の項か添字の部分項か `K_m⁺` -/
theorem tgtInv_big (t ξ : Tm) : TgtOK (fun ρ => ρ ∈ subs t ∨ ρ ∈ subs ξ) ((info t).seq.big ξ) :=
  (seqOK_val ((info_OK t).1.mono fun _ h => Or.inl h)).2 ξ ((tgtOK_self ξ).mono fun _ h => Or.inr h)

end RTKA.Fund
