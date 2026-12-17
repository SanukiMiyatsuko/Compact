import Compact.FS.LadFSeedB

/-! Mahlo 添字に種を持つ塞がった列（別の目標への崩壊の種）の区間の下界。

`lbi_dead_core` の一般化：`y = Ψ^P_κ(A)`、`y' = Ψ^P_κ(A')`、種 `P = Ψ^ξ_π(Y)`（`A' < Y`、`P < κ`）。
区間の極小な主要項は、正則項なら `RegLB`、`κ` への添字 0 の崩壊 `Ψ^0_κ(b)`（`A < b ≤ A'`）は `P` を閉包に
持てないので区間になく（仮定 `hlow`：前線が `P` 未満なら `Ψ^0_κ(b) < P`）、別の目標の崩壊は鎖の端
`T = Ψ^ζ_κ(c)`（`c ≤ A'` は押し込み）の底の 0 番目で押さえる（仮定 `hTop`）。 -/

namespace RTKA.Fund

open Tm W

theorem lbi_mdead_core {κ ξ π Y A A' : Tm}
    (hP : WNF (.Psi ξ π Y)) (hκO : ∀ c, κ ≠ .Om c) (hPκ : Lt (.Psi ξ π Y) κ)
    (hy : WNF (.Psi (.Psi ξ π Y) κ A)) (hy' : WNF (.Psi (.Psi ξ π Y) κ A'))
    (hA'Y : Lt A' Y) (hAA' : Le A A')
    (hfrB : ∀ v, WNF v → Le A v → Le v A' → ∀ f, f ∈ fr κ v → Lt f (.Psi ξ π Y))
    (hlow : ∀ b, WNF (.Psi .zero κ b) → Lt A b → Le b A' → (∀ f, f ∈ fr κ b → Lt f (.Psi ξ π Y)) →
      Lt (.Psi .zero κ b) (.Psi ξ π Y))
    (hR : RegLB (.Psi (.Psi ξ π Y) κ A) (.Psi (.Psi ξ π Y) κ A'))
    (hTop : ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero →
      Lt (.Psi (.Psi ξ π Y) κ A) (.Psi ζ κ c) →
      MinOver (.Psi (.Psi ξ π Y) κ A) (.Psi ζ κ c) →
      (Lt A c ∨ (c = A ∧ Lt (.Psi ξ π Y) ζ)) →
      Le c A' →
      Le (.Psi (.Psi ξ π Y) κ A) (fund (base (.Psi ζ κ c)) .zero)) :
    LBI (.Psi (.Psi ξ π Y) κ A) (.Psi (.Psi ξ π Y) κ A') := by
  have hκF := hy.psi.piF
  have hYF := hP.psi.aF
  have hAF := hy.psi.aF
  have hA'F := hy'.psi.aF
  have hyκ := lt_psi_targetY hy
  have hy'κ := lt_psi_targetY hy'
  have hPy : Lt (.Psi ξ π Y) (.Psi (.Psi ξ π Y) κ A) := idx_lt_psi hy hPκ
  have hfrA' : ∀ f, f ∈ fr κ A' → Lt f (.Psi ξ π Y) := hfrB A' hA'F hAA' (Or.inl rfl)
  have hκC : inC κ A (.Psi (.Psi ξ π Y) κ A) = true :=
    inC_tgt_of_k2t hy fun v hv => FWOrder.k2t hy v hv
  refine lbi_of_min hy rfl fun w hw hwp h1 h2 hmin => ?_
  have hwκ : Lt w κ := lt_of_le_of_ltY hw hy' hκF h2 hy'κ
  rcases min_shape_gen hy hw hwp h1 hwκ hmin with ⟨m, q, rfl⟩ | ⟨s, ρ, b, rfl, hs⟩ | ⟨ρ, b, rfl⟩
  · rw [fund_reg_zero (info_reg_of (Or.inl ⟨m, q, rfl⟩))]
    exact Or.inr (hR _ hw (Or.inl ⟨m, q, rfl⟩) h1 h2)
  · rw [fund_reg_zero (info_reg_of (Or.inr ⟨s, ρ, b, rfl, hs⟩))]
    exact Or.inr (hR _ hw (Or.inr ⟨s, ρ, b, rfl, hs⟩) h1 h2)
  · by_cases hρ : ρ = κ
    · -- `κ` への添字 0 の崩壊は区間にない
      exfalso
      rw [hρ] at hw h1 h2 hmin hwκ
      have hWF := hw.psi.aF
      have hfrW : ∀ f, f ∈ fr κ b → Lt f (.Psi (.Psi ξ π Y) κ A) := fun f hf =>
        hmin f (subs_psi_a (fr_spec hf).1) (ne_of_mem_comp (Or.inr (Or.inr (fr_spec hf).1))) (FWOrder.k2 hw f hf)
      have hne1 : Tm.Psi (.Psi ξ π Y) κ A ≠ .Psi .zero κ b := fun e => by
        injection e with e1
        rw [e1] at hPκ
        exact absurd hPκ (fun h => by cases e1)
      obtain ⟨hAb, hPC, hκCw⟩ : Lt A b ∧ inC (.Psi ξ π Y) b (.Psi .zero κ b) = true ∧
          inC κ b (.Psi .zero κ b) = true := by
        rcases (lt_psi_psiY rfl hne1).mp h1 with h | ⟨-, -, h | h | h | h⟩
        · exact absurd hwκ h
        · exact ⟨h.1, h.2.2.1, h.2.2.2⟩
        · exfalso
          apply h.2
          exact ⟨inC_of_fr_lt hWF hκF hy hWF hAF hw.psi.Ca (Or.inr hyκ) (le_of_ne_gtY hWF hAF h.1) hfrW,
            inC_zero _ _, hκC⟩
        · exact absurd h.2.2.1 (not_lt_zero _)
        · exact absurd ((inC_zero _ _).symm.trans h.2) (by decide)
      have hbA' : Le b A' := by
        have hne2 : Tm.Psi .zero κ b ≠ .Psi (.Psi ξ π Y) κ A' := fun e => by cases e
        have h2' := h2.resolve_left hne2
        rcases (lt_psi_psiY rfl hne2).mp h2' with h | ⟨-, -, h | h | h | h⟩
        · exact absurd hy'κ h
        · exact Or.inr h.1
        · exfalso
          apply h.2
          refine ⟨inC_of_fr_lt hA'F hκF hw hA'F hWF hy'.psi.Ca (Or.inr (lt_psi_targetY hw))
            (le_of_ne_gtY hA'F hWF h.1) fun f hf => ?_, hPC, hκCw⟩
          exact lt_transY (hA'F.of_mem_subs (fr_spec hf).1) hP hw (hfrA' f hf)
            (lt_transY hP hy hw hPy h1)
        · exact Or.inl (FWOrder.eq hWF hA'F h.1)
        · exact absurd h.1 (not_lt_zero _)
      have hbY : Lt b Y := lt_of_le_of_ltY hWF hA'F hYF hbA' hA'Y
      rcases inC_psi_iff.mp hPC with hPw | ⟨-, -, -, hYb⟩
      · exact Lt.asymmY hP hw hPw (hlow b hw hAb hbA' (hfrB b hWF (Or.inr hAb) hbA'))
      · exact Lt.asymmY hYF hWF hYb hbY
    · -- 別の目標：鎖の端
      obtain ⟨hyρ, hρκ', hminρ⟩ := min_tgt_gen hy hw hρ h1 hwκ hmin
      have hc4 := idxC4_of_lt hy hPκ
      obtain ⟨ζ₀, c₀, hch⟩ := chain_of_min_z hy hκO hc4 _ ρ (Nat.le_refl _) hw.psi.piF hw.psi.tgt hyρ hρκ' hminρ
      obtain ⟨hζ₀0, hk, hyk, hc, -⟩ := hch.top_info
      have hb0 := chainZ_base hch b hw
      have hc0F := hk.psi.aF
      obtain ⟨-, hc0b⟩ := chain_arg hch.toM _ _ hw
      have hf := fund_wnf hw WNF.zero
      have hbF0 := fund_wnf (wnf_base_psi hk hζ₀0) WNF.zero
      have hminT := chainZ_min hch hw.psi.piF hminρ
      have hy'C : ∀ s κ' g, WNF (.Psi s κ' g) → Lt A' g →
          Lt (.Psi (.Psi ξ π Y) κ A) (.Psi s κ' g) → Lt (.Psi s κ' g) κ →
          inC (.Psi (.Psi ξ π Y) κ A') g (.Psi s κ' g) = true := by
        intro s κ' g hdF hA'g hyd hdκ
        have hgF := hdF.psi.aF
        have hκC' : inC κ g (.Psi s κ' g) = true :=
          inC_of_fr_lt hκF hκF hdF hA'F hgF hy'.psi.Cpi (Or.inr hdκ) (Or.inr hA'g)
            fun f hf => lt_transY (hκF.of_mem_subs (fr_spec hf).1) hy hdF (FWOrder.k2t hy f hf) hyd
        have hA'C : inC A' g (.Psi s κ' g) = true :=
          inC_of_fr_lt hA'F hκF hdF hA'F hgF hy'.psi.Ca (Or.inr hdκ) (Or.inr hA'g)
            fun f hf => lt_transY (hA'F.of_mem_subs (fr_spec hf).1) hP hdF (hfrA' f hf)
              (lt_transY hP hy hdF hPy hyd)
        have hPC' : inC (.Psi ξ π Y) g (.Psi s κ' g) = true :=
          WFY.inC_of_ltY _ hP hdF (lt_transY hP hy hdF hPy hyd)
        exact inC_psi_iff.mpr (Or.inr ⟨hκC', hPC', hA'C, hA'g⟩)
      have hc0A' : Le c₀ A' := by
        refine le_of_not_ltY hA'F hc0F fun hlt => ?_
        have hy'ρ := chain_push_lt hy hA'F hy' hy'κ hy'C hch.toM hw.psi.piF hyρ hρκ' hlt
        have hA'b := lt_transY hA'F hc0F hw.psi.aF hlt hc0b
        exact not_lt_of_leY hw hy' h2 (coll_psiY hw _ hy' (hy'C _ _ _ hw hA'b h1 hwκ) hy'ρ)
      exact le_transY hy hbF0 hf (hTop ζ₀ c₀ hk hζ₀0 hyk hminT hc hc0A') hb0

/-- 列の `n` 番目の引数 -/
abbrev fmA (pre : List Tm) (R : Tm) (n : Nat) : Tm := oadd (ofSummands pre) ((info R).seq.nat n)

/-- 種 `P = Ψ^ξ_π(X - 1)`、`π = Ψ^ζ_κ(γ)`、`γ = pre ⊕ R`（`R` は ω 型、`R < P`）で、列が
    `Ψ^P_κ(pre ⊕ R[n])` の型 -/
def FMDeadCase (π X ξ κ ζπ γ R : Tm) (pre : List Tm) : Prop :=
  π = .Psi ζπ κ γ ∧ summands γ = pre ++ [R] ∧ dom R = .omega ∧ (∀ c, κ ≠ .Om c) ∧
    (info (.Psi .zero π X)).seq = .app π (.mahlo (.Psi ξ π (pred X)) κ) pre R (info R).seq .zero .zero ∧
    Lt R (.Psi ξ π (pred X)) ∧ inC κ (pred X) (.Psi ξ π (pred X)) = true ∧
    inC γ (pred X) (.Psi ξ π (pred X)) = true

/-- 葉：Mahlo 添字に種を持つ塞がった列の鎖の端の底の列の 0 番目の下界 -/
def FMDeadFloor : Prop :=
  ∀ π X ξ κ ζπ γ R (pre : List Tm), WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FMDeadCase π X ξ κ ζπ γ R pre → SubLad (.Psi .zero π X) →
    ∀ n ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero →
      Lt (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (.Psi ζ κ c) →
      MinOver (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (.Psi ζ κ c) →
      (Lt (fmA pre R n) c ∨ (c = fmA pre R n ∧ Lt (.Psi ξ π (pred X)) ζ)) →
      Le c (fmA pre R (n + 1)) →
      Le (.Psi (.Psi ξ π (pred X)) κ (fmA pre R n)) (fund (base (.Psi ζ κ c)) .zero)

theorem lbi_fmdead (hF : FMDeadFloor) {π X ξ κ ζπ γ R : Tm} {pre : List Tm} (ht : WNF (.Psi .zero π X))
    (hd : dom (.Psi .zero π X) = .omega) (hs : isSucc X = true) (hval : validR π (pred X) = true)
    (hξ : SeedIdx π ξ) (hμπ : Lt (mi π) π) (hC : FMDeadCase π X ξ κ ζπ γ R pre)
    (hIH : SubLad (.Psi .zero π X)) :
    ∀ n, LBI ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) := by
  have hC0 := hC
  obtain ⟨hπe, hsumγ, hdR, hκO, he, hRP, hκC, hγCY⟩ := hC
  obtain ⟨-, -, -, hP⟩ := seed_elem_facts ht hs hval hξ hμπ
  have hπF := ht.psi.piF
  have hXF := ht.psi.aF
  have hYF := wnf_pred hXF
  have hπW : WNF (.Psi ζπ κ γ) := hπe ▸ hπF
  have hκF := hπW.psi.piF
  have hγF := hπW.psi.aF
  have hN : NFL (pre ++ [R]) := hsumγ ▸ nfl_summands hγF
  have hpreN := nfl_append_left hN
  have hpreF := wnf_ofSummands hpreN
  have hRm : R ∈ summands γ := by
    rw [hsumγ]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hRF : WNF R := hγF.of_mem_subs (mem_subs_of_mem_summands hRm)
  have hPπ : Lt (.Psi ξ π (pred X)) π := lt_psi_targetY hP
  have hπκ : Lt π κ := by rw [hπe]; exact lt_psi_targetY hπW
  have hPκ : Lt (.Psi ξ π (pred X)) κ := lt_transY hP hπF hκF hPπ hπκ
  have hγY : Lt γ (pred X) := by
    have h := hP.psi.Cpi
    rw [hπe] at h
    rcases inC_psi_iff.mp h with h' | ⟨-, -, -, h'⟩
    · exact absurd h' (Lt.irrefl _)
    · exact h'
  -- `γ` の前線は種未満
  have hfrγ : ∀ f, f ∈ fr κ γ → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    have hfF := hγF.of_mem_subs (fr_spec hf).1
    have h2 : Lt f π := by rw [hπe]; exact FWOrder.k2 hπW f hf
    have h3 : inC f (pred X) (.Psi ξ π (pred X)) = true := fr_of_inC (R := κ) _
      (fun w hw hn hlt => hn (lt_transY (hγF.of_mem_subs hw) hP hκF hlt hPκ)) hγCY f hf
    exact coll_psiY hP f hfF h3 h2
  have hfrpre : ∀ f, f ∈ fr κ (ofSummands pre) → Lt f (.Psi ξ π (pred X)) := by
    intro f hf
    obtain ⟨s, hs', hfs⟩ := (mem_fr_iff hpreF).mp hf
    rw [summands_ofSummands _ (nfl_principal hpreN)] at hs'
    exact hfrγ f ((mem_fr_iff hγF).mpr ⟨s, by rw [hsumγ]; exact List.mem_append_left _ hs', hfs⟩)
  have hγle : Le (oadd (ofSummands pre) R) γ := top_le hγF (rest := []) hsumγ
  have hpRF := wnf_oadd hpreF hRF
  -- 列の項
  have hRI := seqI_dom_nat hRF hdR
  have hdr : ∀ σ, (info R).seq.dom ≠ .big σ := fun σ e => by
    have hdR' : (info R).seq.dom = .omega := hdR
    rw [hdR'] at e
    cases e
  have hnat : ∀ n, (info (.Psi .zero π X)).seq.nat n =
      .Psi (.Psi ξ π (pred X)) κ (fmA pre R n) := by
    intro n
    rw [he, app_nat_of_not_big hdr]
    show Tm.Psi (.Psi ξ π (pred X)) κ (oadd (ofSummands pre) (nsum (oadd .zero _) .zero)) = _
    rw [zero_oadd ((hRI.1.good n).1), nsum_zero _ ((hRI.1.good n).1)]
  have hI := seqI_dom_nat ht hd
  intro n
  obtain ⟨haF, haR⟩ := (hRI.1.good n).1, (hRI.1.good n).2.1
  obtain ⟨ha'F, ha'R⟩ := (hRI.1.good (n + 1)).1, (hRI.1.good (n + 1)).2.1
  have haa' := (hRI.1.good n).2.2
  have hAF := wnf_oadd hpreF haF
  have hA'F := wnf_oadd hpreF ha'F
  have hy := (hI.1.good n).1
  have hy' := (hI.1.good (n + 1)).1
  have hR : RegLB ((info (.Psi .zero π X)).seq.nat n) ((info (.Psi .zero π X)).seq.nat (n + 1)) :=
    fun w hw hreg h1 h2 => lt_base_of_interval ht hd n hw hreg h1 h2
  rw [hnat n] at hy
  rw [hnat (n + 1)] at hy'
  rw [hnat n, hnat (n + 1)] at hR
  rw [hnat n, hnat (n + 1)]
  have hA'pR : Lt (fmA pre R (n + 1)) (oadd (ofSummands pre) R) := oadd_lt_oadd hpreF ha'F hRF ha'R
  have hA'γ : Lt (fmA pre R (n + 1)) γ := lt_of_lt_of_leY hA'F hpRF hγF hA'pR hγle
  have hA'Y : Lt (fmA pre R (n + 1)) (pred X) := lt_transY hA'F hγF hYF hA'γ hγY
  have hAA' : Le (fmA pre R n) (fmA pre R (n + 1)) := Or.inr (oadd_lt_oadd hpreF haF ha'F haa')
  have hfrB : ∀ v, WNF v → Le (fmA pre R n) v → Le v (fmA pre R (n + 1)) →
      ∀ f, f ∈ fr κ v → Lt f (.Psi ξ π (pred X)) := by
    intro v hvF h1 h2
    obtain ⟨v₁, hv₁F, -, hv₁R, hve, -⟩ :=
      between_pre hN haF haR hvF h1 (lt_of_le_of_ltY hvF hA'F hpRF h2 hA'pR)
    rw [hve]
    intro f hf
    rcases mem_fr_oadd hpreF hv₁F hf with h | h
    · exact hfrpre f h
    · exact lt_transY (hv₁F.of_mem_subs (fr_spec h).1) hRF hP
        (lt_of_le_of_ltY (hv₁F.of_mem_subs (fr_spec h).1) hv₁F hRF (fr_leY hκF hv₁F h) hv₁R) hRP
  have hlow : ∀ b, WNF (.Psi .zero κ b) → Lt (fmA pre R n) b → Le b (fmA pre R (n + 1)) →
      (∀ f, f ∈ fr κ b → Lt f (.Psi ξ π (pred X))) → Lt (.Psi .zero κ b) (.Psi ξ π (pred X)) := by
    intro V hw _ hVA' hfV
    have hVF := hw.psi.aF
    have hVγ : Lt V γ := lt_of_le_of_ltY hVF hA'F hγF hVA' hA'γ
    have hVY : Lt V (pred X) := lt_transY hVF hγF hYF hVγ hγY
    have h1 : Lt (.Psi .zero κ V) π := by
      rw [hπe]
      exact psi0_lt_psi_of_arg hw hπW hVγ fun w hw' =>
        lt_transY (hVF.of_mem_subs (fr_spec hw').1) hP hπW (hfV w hw') (by rw [← hπe]; exact hPπ)
    have hVC : inC V (pred X) (.Psi ξ π (pred X)) = true :=
      inC_of_fr_lt hVF hκF hP hVF hYF hw.psi.Ca (Or.inr hPκ) (Or.inr hVY) hfV
    have hC : inC (.Psi .zero κ V) (pred X) (.Psi ξ π (pred X)) = true :=
      inC_psi_iff.mpr (Or.inr ⟨hκC, inC_zero _ _, hVC, hVY⟩)
    exact coll_psiY hP _ hw hC h1
  exact lbi_mdead_core hP hκO hPκ hy hy' hA'Y hAA' hfrB hlow hR
    fun ζ c hk hζ h1 h2 h3 h4 => hF π X ξ κ ζπ γ R pre ht hd hs hval hξ hμπ hC0 hIH n ζ c hk hζ h1 h2 h3 h4


/-- `SuccDeadRest8` から Mahlo 添字に種を持つ塞がった列を除いたもの -/
def SuccDeadRest9 : Prop :=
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
    LadL (info (.Psi .zero π X)).seq

theorem succDeadRest8_of (hF : FMDeadFloor) (h : SuccDeadRest9) : SuccDeadRest8 := by
  intro π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC hS hB
  by_cases hM : ∃ (κ ζπ γ R' : Tm) (pre' : List Tm), FMDeadCase π X ξ κ ζπ γ R' pre'
  · obtain ⟨κ, ζπ, γ, R', pre', hcase⟩ := hM
    refine ladL_of_nat fun hd n => ?_
    exact lbi_fmdead hF ht hd hs hval hξ hμπ hcase hIH n
  · exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC hS hB hM

theorem ladderLB_of_leaves79 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest9) (hFSF : FSeedFloor2) (hFSS : FSeedFloorS)
    (hFMD : FMDeadFloor) (hSI : SuccIdxRest14) (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6)
    (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves78 hI hD hS hSA (succDeadRest8_of hFMD hSD) hFSF hFSS hSI hFS hFL hFM

end RTKA.Fund
