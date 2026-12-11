import Compact.FS.LadOther

/-! 崩壊の区間の下界の抽象的な形：基本列の隣り合う項に限らない崩壊の組 `(Ψ^0_π(A), y')` について。

周りの項 `T = Ψ^0_π(X)`（`y' < T`）を固定して、次を仮定する：
* `X` の前線は `y = Ψ^0_π(A)` 未満（隙間）。
* 正則項の性質 `RegLB y y'`：区間の正則項の底は `y` より大きい。
* 押し込みの性質：`y'` は引数が `X` を越える崩壊 `d`（`y < d < π`）の閉包 `C(g, d)` に入る。
* 列の側の性質：`(A, X)` の元 `c`（前線は `y` 未満）は `A ∈ D(c)`。

`lbi_abs`：これらから `LBI y y'`。対角化の添字の塔や big 型の列の項の組に使う。 -/

namespace RTKA.Fund

open Tm W

/-- 区間 `(y, y']` の正則項（`Ξ`・Mahlo 型の崩壊）の底は `y` より大きい -/
def RegLB (y y' : Tm) : Prop :=
  ∀ w, WNF w → ((∃ m q, w = .Xi m q) ∨ ∃ s ρ a, w = .Psi s ρ a ∧ s ≠ .zero) → Lt y w → Le w y' →
    Lt y (base w)

/-- 抽象的な帰着：極小な `Ψ^0` 型の崩壊だけ調べればよい -/
theorem lbi_psi_reduce_abs {π A y' : Tm} (hyF : WNF (.Psi .zero π A)) (hy'F : WNF y') (hy'π : Lt y' π)
    (hR : RegLB (.Psi .zero π A) y')
    (hOther : ∀ ρ a, WNF (.Psi .zero ρ a) → ρ ≠ π → Lt (.Psi .zero π A) (.Psi .zero ρ a) →
      Le (.Psi .zero ρ a) y' →
      (∀ u, u ∈ subs (.Psi .zero ρ a) → u ≠ .Psi .zero ρ a → Lt u (.Psi .zero ρ a) →
        Lt u (.Psi .zero π A)) →
      Le (.Psi .zero π A) (fund (.Psi .zero ρ a) .zero))
    (hMain : ∀ W, WNF (.Psi .zero π W) → Lt (.Psi .zero π A) (.Psi .zero π W) →
      Le (.Psi .zero π W) y' →
      (∀ u, u ∈ subs (.Psi .zero π W) → u ≠ .Psi .zero π W → Lt u (.Psi .zero π W) →
        Lt u (.Psi .zero π A)) →
      Le (.Psi .zero π A) (fund (.Psi .zero π W) .zero)) :
    LBI (.Psi .zero π A) y' := by
  refine lbi_of_min hyF rfl fun w hw hwp h1 h2 hmin => ?_
  have hwπ : Lt w π := lt_of_le_of_ltY hw hy'F hyF.psi.piF h2 hy'π
  rcases min_shape hyF hw hwp h1 hwπ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩ | ⟨ρ, a, rfl⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨m, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨m, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, a, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, a, rfl, hs⟩) h1 h2)
  · by_cases hρ : ρ = π
    · subst hρ
      exact hMain a hw h1 h2 hmin
    · exact hOther ρ a hw hρ h1 h2 hmin

/-- 崩壊の組の区間の下界（抽象的な形） -/
theorem lbi_abs {π X A y' : Tm} (hT0 : WNF (.Psi .zero π X)) (hyF : WNF (.Psi .zero π A)) (hy'F : WNF y')
    (hyT : Lt (.Psi .zero π A) (.Psi .zero π X)) (hy'T : Lt y' (.Psi .zero π X))
    (hgapX : ∀ f, f ∈ fr π X → Lt f (.Psi .zero π A))
    (hR : RegLB (.Psi .zero π A) y')
    (hz : ∀ s κ g, WNF (.Psi s κ g) → Lt X g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC y' g (.Psi s κ g) = true)
    (hT : ∀ c, WNF c → Lt A c → Lt c X → (∀ f, f ∈ fr π c → Lt f (.Psi .zero π A)) → DescT A c) :
    LBI (.Psi .zero π A) y' := by
  have hπF := hT0.psi.piF
  have hXF := hT0.psi.aF
  have hAF := hyF.psi.aF
  have hTπ := lt_psi_targetY hT0
  have hy'π : Lt y' π := lt_transY hy'F hT0 hπF hy'T hTπ
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π X) → Lt y' (.Psi ζ π X) := by
    intro ζ _ hζF
    by_cases hζ : ζ = .zero
    · subst hζ
      exact hy'T
    · exact lt_transY hy'F hT0 hζF hy'T (psi0_lt_idx hT0 hζF hζ)
  refine lbi_psi_reduce_abs hyF hy'F hy'π hR
    (fun ρ a hw hρπ h1 h2 hmin => other_lb hyF hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hXF hy'F
      hy'π h2 hz htop hT) fun W hw h1 h2 hmin => ?_
  have hWF := hw.psi.aF
  have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
    hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
  have hAW : Lt A W := by
    rcases triY hAF hWF with h | h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
  have hwt : Lt (.Psi .zero π W) (.Psi .zero π X) := lt_of_le_of_ltY hw hy'F hT0 h2 hy'T
  have hWX : Lt W X := by
    rcases triY hWF hXF with h | h | h
    · exact h
    · rw [h] at hwt; exact absurd hwt (Lt.irrefl _)
    · exact absurd (psi_lt_psi_of_arg hT0 hw h fun f hf => lt_transY (hXF.of_mem_subs (fr_spec hf).1) hyF hw
        (hgapX f hf) h1) (Lt.asymmY hw hT0 hwt)
  have hW0 : W ≠ .zero := by
    rintro rfl
    exact not_lt_of_leY hw hyF (le_psi_of_inC hw hyF (zero_le A) (inC_zero _ _)) h1
  exact le_fund_of_desc_gen hyF hw hW0 ((hT W hWF hAW hWX hfrW).of_ne fun e => by
    rw [e] at hAW; exact Lt.irrefl _ hAW)

/-- 正則項の性質の十分条件：`y` に現れる目標が、`(y, T)` に入らない正則項（集合 `S`）か `K_m⁺` なら `RegLB y y'` -/
theorem regLB_of_tgt {y y' : Tm} (hyF : WNF y) (hy'F : WNF y') (S : Tm → Prop)
    (htg : ∀ s ρ a, Tm.Psi s ρ a ∈ subs y → S ρ ∨ ∃ m, ρ = succK m)
    (hS : ∀ ρ, S ρ → WNF ρ → ((∃ m q, ρ = .Xi m q) ∨ ∃ s κ a, ρ = .Psi s κ a ∧ s ≠ .zero) → Lt y ρ →
      Le ρ y' → False) :
    RegLB y y' := by
  intro w hw hreg h1 h2
  obtain ⟨r, hbe, hbF⟩ : ∃ r, base w = .Psi .zero w (sc r) ∧ WNF (.Psi .zero w (sc r)) := by
    rcases hreg with ⟨m, q, rfl⟩ | ⟨s, ρ, a, rfl, hs⟩
    · exact ⟨q, rfl, wnf_base_xi hw⟩
    · exact ⟨a, rfl, wnf_base_psi hw hs⟩
  rw [hbe]
  refine Classical.byContradiction fun hn => ?_
  have hle : Le (.Psi .zero w (sc r)) y := le_of_not_ltY hyF hbF hn
  obtain ⟨s, a, hm, -⟩ := above_coll hbF _ (Nat.le_refl _) hyF h1 hle
  rcases htg s w a hm with hws | ⟨m, e⟩
  · exact hS w hws hw hreg h1 h2
  · rcases hreg with ⟨m', q, rfl⟩ | ⟨s', ρ, a', rfl, -⟩ <;> cases e

/-! ### 目標の底から始まる区間 -/

/-- 目標の引数は、その目標への崩壊の閉包に入る -/
theorem argR_inC {π r V : Tm} (hq : WNF (.Psi .zero π V)) (hr : argR? π = some r) :
    inC r V (.Psi .zero π V) = true := by
  have hπF := hq.psi.piF
  have hπC : inC π V (.Psi .zero π V) = true := inC_tgt_of_k2t hq fun v hv => FWOrder.k2t hq v hv
  have hqπ : Lt (.Psi .zero π V) π := lt_psi_targetY hq
  cases π with
  | Xi m q =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    rcases inC_xi_iff.mp hπC with h' | ⟨h1, -⟩
    · exact absurd h' (Lt.asymmY hq hπF hqπ)
    · exact h1
  | Psi ζ κ b =>
    simp only [argR?, Option.some.injEq] at hr
    subst hr
    rcases inC_psi_iff.mp hπC with h' | ⟨-, -, h3, -⟩
    · exact absurd h' (Lt.asymmY hq hπF hqπ)
    · exact h3
  | _ => simp [argR?] at hr

/-- 目標の底は全ての標準形の崩壊以下 -/
theorem base_le_psi {π r V : Tm} (hb : WNF (.Psi .zero π (sc r))) (hq : WNF (.Psi .zero π V))
    (hr : argR? π = some r) : Le (.Psi .zero π (sc r)) (.Psi .zero π V) := by
  have hrF := wnf_of_argR hq.psi.piF hr
  have hrV : Lt r V := arg_lt_of_psi hq hr
  exact le_psi_of_inC hb hq (succT_le_of_lt hrF hq.psi.aF hrV) (inC_succT (argR_inC hq hr))

/-- 下の元が全ての崩壊以下（目標の底）なら、区間の下界は列の側の性質なしで成り立つ -/
theorem lbi_floor {π A y' : Tm} (hyF : WNF (.Psi .zero π A)) (hy'F : WNF y') (hy'π : Lt y' π)
    (hfl : ∀ V, WNF (.Psi .zero π V) → Le (.Psi .zero π A) (.Psi .zero π V))
    (hR : RegLB (.Psi .zero π A) y') : LBI (.Psi .zero π A) y' := by
  have hπF := hyF.psi.piF
  refine lbi_psi_reduce_abs hyF hy'F hy'π hR (fun ρ a hw hρπ h1 h2 hmin => ?_) fun W hw h1 h2 hmin => ?_
  · -- 別の目標：鎖の端の `mcanon` は `Ψ^0_π(c₀)` 以上
    have hρF := hw.psi.piF
    have hwπ : Lt (.Psi .zero ρ a) π := lt_of_le_of_ltY hw hy'F hπF h2 hy'π
    obtain ⟨hyρ, hρπ', hminρ⟩ := min_tgt hyF hw hρπ h1 hwπ hmin
    obtain ⟨c₀, hch⟩ := chain_of_min hyF _ ρ (Nat.le_refl _) hρF hw.psi.tgt hyρ hρπ' hminρ
    obtain ⟨ζ, hζ, hcan⟩ := chain_canon hch
    obtain ⟨hk, hcanF, hle⟩ := hcan a hw
    have hb := wnf_base_psi hk hζ
    obtain ⟨-, h0le, -⟩ := base_canon hb
    have hq : WNF (.Psi .zero π c₀) := (mctx_chain (X := sc c₀) hb (.refl _)).hw0
    have hf := fund_wnf hw WNF.zero
    exact le_transY hyF hq hf (hfl _ hq) (le_transY hq hcanF hf h0le hle)
  · -- 同じ目標：z 側の有効な崩壊は下の元以上
    have hWF := hw.psi.aF
    have hf := fund_wnf hw WNF.zero
    have hW0 : W ≠ .zero := by
      rintro rfl
      exact not_lt_of_leY hw hyF (le_psi_of_inC hw hyF (zero_le A) (inC_zero _ _)) h1
    by_cases hs : isSucc W = true
    · by_cases hv : validR π (pred W) = true
      · obtain ⟨hq, hle⟩ := zside_succ_gen hw hs hv
        exact le_transY hyF hq hf (hfl _ hq) hle
      · -- `W = r + 1`（底）は全ての崩壊以下で、下の元より大きくない
        exfalso
        cases hr : argR? π with
        | none =>
          unfold validR at hv
          rw [hr] at hv
          exact hv rfl
        | some r =>
          have hrF := wnf_of_argR hπF hr
          have hpF := wnf_pred hWF
          have hnc : ¬ Lt r (pred W) := fun h => hv (by
            unfold validR
            rw [hr]
            exact ltB_iff.mpr h)
          have h3 : Le r (pred W) := le_of_lt_succT hrF hpF (by rw [succT_pred hWF hs]; exact arg_lt_of_psi hw hr)
          have hre : r = pred W := h3.resolve_right hnc
          have hWe : W = sc r := by rw [hre]; exact (succT_pred hWF hs).symm
          subst hWe
          exact not_lt_of_leY hw hyF (base_le_psi hw hyF hr) h1
    · have hm := mkApp_plain_ne_none hWF hW0 hw.psi (ceil := π) (r := lastS (info W).sums)
      obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists'.mp hm
      obtain ⟨hs0F, A', hA'⟩ := plain_first_wnf hw hW0 hs hs0
      have hle := plain_le_first hw hW0 hs hs0
      rw [hA'] at hs0F hle
      exact le_transY hyF hs0F hf (hfl _ hs0F) hle

/-- 目標の底から始まる区間の正則項の性質 -/
theorem regLB_floor {π A y' : Tm} (hyF : WNF (.Psi .zero π A)) (hy'F : WNF y') (hy'π : Lt y' π)
    (hAπ : ∀ s ρ a, Tm.Psi s ρ a ∈ subs A → ρ ∈ subs π) : RegLB (.Psi .zero π A) y' := by
  have hπF := hyF.psi.piF
  refine regLB_of_tgt hyF hy'F (fun ρ => ρ ∈ subs π) (fun s ρ a hm => ?_) fun ρ hρ hρF _ h1 h2 => ?_
  · left
    simp only [subs, List.mem_cons, List.mem_append] at hm
    rcases hm with e | (h | h) | h
    · cases e
      exact self_mem_subs _
    · simp [subs] at h
    · exact subs_trans h (subs_psi_p (self_mem_subs ρ)) |> fun _ => by
        exact subs_trans h (by simp [subs, self_mem_subs])
    · exact hAπ s ρ a h
  · have hρπ : Lt ρ π := lt_of_le_of_ltY hρF hy'F hπF h2 hy'π
    exact Lt.asymmY hyF hρF h1 (lt_of_mem_tgt hyF hρ hρπ)

/-! ### 崩壊の写し -/

/-- 崩壊の写し：引数の区間の下界 `LBI A A'` から、崩壊の区間の下界 `LBI Ψ^0_π(A) Ψ^0_π(A')`
    （`A'` の前線は `Ψ^0_π(A)` 以下、正則項の性質を仮定） -/
theorem lbi_coll {π A A' : Tm} (hyF : WNF (.Psi .zero π A)) (hy'F : WNF (.Psi .zero π A'))
    (hAA' : Lt A A') (hfr' : ∀ f, f ∈ fr π A' → Le f (.Psi .zero π A))
    (hR : RegLB (.Psi .zero π A) (.Psi .zero π A')) (hL : LBI A A') :
    LBI (.Psi .zero π A) (.Psi .zero π A') := by
  have hπF := hyF.psi.piF
  have hAF := hyF.psi.aF
  have hA'F := hy'F.psi.aF
  have hy'π : Lt (.Psi .zero π A') π := lt_psi_targetY hy'F
  -- `y'` は引数が `A'` を越える崩壊の閉包に入る
  have hz : ∀ s κ g, WNF (.Psi s κ g) → Lt A' g → Lt (.Psi .zero π A) (.Psi s κ g) → Lt (.Psi s κ g) π →
      inC (.Psi .zero π A') g (.Psi s κ g) = true := by
    intro s κ g hdF hA'g hyd hdπ
    have hgF := hdF.psi.aF
    have hπC : inC π g (.Psi s κ g) = true :=
      inC_of_fr_lt hπF hπF hdF hAF hgF hyF.psi.Cpi (Or.inr hdπ) (Or.inr (lt_transY hAF hA'F hgF hAA' hA'g))
        fun f hf => lt_transY (hπF.of_mem_subs (fr_spec hf).1) hyF hdF (FWOrder.k2t hyF f hf) hyd
    have hA'C : inC A' g (.Psi s κ g) = true :=
      inC_of_fr_lt hA'F hπF hdF hA'F hgF hy'F.psi.Ca (Or.inr hdπ) (Or.inr hA'g)
        fun f hf => lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hyF hdF (hfr' f hf) hyd
    exact inC_psi_iff.mpr (Or.inr ⟨hπC, inC_zero _ _, hA'C, hA'g⟩)
  have htop : ∀ ζ, ζ ≠ .zero → WNF (.Psi ζ π A') → Lt (.Psi .zero π A') (.Psi ζ π A') :=
    fun ζ hζ hζF => psi0_lt_idx hy'F hζF hζ
  -- `(A, A']` の元は `A` を降下列に持つ
  have hD : ∀ c, WNF c → Lt A c → Le c A' → DescT A c := fun c hcF hAc hcA' =>
    descT_of_LBI ⟨c, hcF⟩ (Or.inr hAc) (LBI.mono hcF hA'F hL hcA')
  refine lbi_psi_reduce_abs hyF hy'F hy'π hR (fun ρ a hw hρπ h1 h2 hmin => ?_) fun W hw h1 h2 hmin => ?_
  · exact other_lb2 hyF hw hρπ h1 (lt_of_le_of_ltY hw hy'F hπF h2 hy'π) hmin hA'F hy'F hy'π h2 hz htop
      fun ζ c hk hζ hAc hcA' _ => le_mcanon_of_desc hyF hk hζ hAc fun hlt =>
        hD c hk.psi.aF hlt (Or.inr hcA')
  · have hWF := hw.psi.aF
    have hfrW : ∀ f, f ∈ fr π W → Lt f (.Psi .zero π A) := fun f hf =>
      hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
    have hAW : Lt A W := by
      rcases triY hAF hWF with h | h | h
      · exact h
      · rw [h] at h1; exact absurd h1 (Lt.irrefl _)
      · exact absurd (psi_lt_psi_of_arg hw hyF h hfrW) (Lt.asymmY hyF hw h1)
    have hWA' : Le W A' := by
      refine le_of_not_ltY hA'F hWF fun h => ?_
      have := psi_lt_psi_of_arg hy'F hw h fun f hf =>
        lt_of_le_of_ltY (hA'F.of_mem_subs (fr_spec hf).1) hyF hw (hfr' f hf) h1
      exact not_lt_of_leY hw hy'F h2 this
    have hW0 : W ≠ .zero := by
      rintro rfl
      exact not_lt_of_leY hw hyF (le_psi_of_inC hw hyF (zero_le A) (inC_zero _ _)) h1
    exact le_fund_of_desc_gen hyF hw hW0 ((hD W hWF hAW hWA').of_ne fun e => by
      rw [e] at hAW; exact Lt.irrefl _ hAW)

end RTKA.Fund
