import Compact.FS.LadKeepFr109

/-! Mahlo 添字の塔で `mi π` が極限、最後の加数 `R` が ω 型の場合を全て（前の加数も `R` の大きさも任意）。

`LadIdxOmL` は `mi π < π` か、加数が `K_m` の並びと `π` 未満のものに限っていた。第 4 の場合の除外は `idxC4_gen` で常に
成り立ち、鎖の端の下界に要る閉包の条件 `pre ⊕ R[n] ∈ C(X - 1, Ψ^w_π(X - 1))` は、`mi π` の加数の前線が `π` の前線で、
それが標準形の `Ψ^w_π(X - 1)` 未満（`FWOrder.k2t`）なことと、`R` の列の上界の不変量（`ub`）から出る。

* `inC_mi_at`：`mi π` の加数は標準形の `Ψ^w_π(X - 1)` の閉包に入る。
* `idx_top_at`：鎖の端の下界（閉包の条件は `d = Ψ^w_π(A)` だけ）。
* `ladL_idxOmG`：上限が極限で最後の加数が ω 型の場合の梯子。 -/

namespace RTKA.Fund

open Tm W

/-- `mi π` の加数は、標準形の `Ψ^w_π(X - 1)` の閉包 `C(X - 1, ·)` に入る -/
theorem inC_mi_at {π X u w : Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hu : u ∈ summands (mi π)) (hd : WNF (.Psi w π (pred X))) :
    inC u (pred X) (.Psi w π (pred X)) = true := by
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have huF : WNF u := hμF.of_mem_subs (mem_subs_of_mem_summands hu)
  have h0 : inC u (pred X) π = true := inC_of_mem_summands hμF C.hμ1 hu
  refine inC_of_fr_lt huF hπF hd C.hYF C.hYF h0 (Or.inr (lt_psi_targetY hd)) (Or.inl rfl) fun f hf => ?_
  have hfμ : f ∈ fr π (mi π) := (mem_fr_iff hμF).mpr ⟨u, hu, hf⟩
  exact FWOrder.k2t hd f (fr_mi_sub hπt hfμ)

/-- 鎖の端の下界：添字の区間の下界 `LBI z z'` と、標準形の `Ψ^w_π(A)`（`z ≤ w < z'`）について `z ∈ C(A, Ψ^w_π(A))` から -/
theorem idx_top_at {π A z z' : Tm} (hyF : WNF (.Psi z π A)) (hL : LBI z z')
    (hz'F : WNF z') (hzC : ∀ w, WNF (.Psi w π A) → Le z w → Lt w z' → inC z A (.Psi w π A) = true) :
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
      exact le_psi_idx' hyF hcanF hzp (hzC _ hcanF hzp (lt_of_lt_of_leY hpF hζ₀F hz'F (pred_lt hζ₀F hs) hζz'))
    · rw [mcanon_lim hζ₀F hζ₀0 h1' hs] at hcanF ⊢
      have hzf : Le z (fund ζ₀ .zero) := hL ζ₀ hζ₀F hzζ hζz'
      exact le_psi_idx' hyF hcanF hzf (hzC _ hcanF hzf
        (lt_of_lt_of_leY (fund_wnf hζ₀F WNF.zero) hζ₀F hz'F (fund_zero_lt hζ₀F hζ₀0) hζz'))

/-- ω 型の添字の塔の梯子：`mi π = pre ⊕ R`（極限）、`R` は ω 型（`pre`・`R` の大きさは任意） -/
theorem ladL_idxOmG {π X R : Tm} {pre : List Tm} (ht : WNF (.Psi .zero π X)) (hs : isSucc X = true)
    (hval : validR π (pred X) = true) (hmi : mi π ≠ .one)
    (hsq : summands (mi π) = pre ++ [R]) (hdR : dom R = .omega)
    (he : (info (.Psi .zero π X)).seq = .app π (.idx π (pred X)) pre R (info R).seq .zero .zero)
    (hsub : SubLad (.Psi .zero π X)) : LadL (info (.Psi .zero π X)).seq := by
  refine ladL_of_nat fun hd n => ?_
  have hd2 : dom (.Psi .zero π X) = .omega := hd
  have hπF := ht.psi.piF
  have hπt : IsTgt π := ht.psi.tgt
  have hπO : ∀ c, π ≠ .Om c := fun c e => hmi (by rw [e]; rfl)
  have C := mctx_succ ht hs hval
  have hμF : WNF (mi π) := C.hμF
  have hNμ : NFL (pre ++ [R]) := hsq ▸ nfl_summands hμF
  have hpreN : NFL pre := nfl_append_left hNμ
  have hpreF := wnf_ofSummands hpreN
  have hRmem : R ∈ summands (mi π) := by
    rw [hsq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hRF : WNF R := hμF.of_mem_subs (mem_subs_of_mem_summands hRmem)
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
  have hNμ' : NFL (pre ++ R :: []) := hNμ
  -- 接頭辞の写し
  have hge : ∀ s, s ∈ pre → ∀ u, u ∈ summands ((info R).seq.nat (n + 1)) → Le u s := fun s hs u hu => by
    have hRs : Le R s := le_of_ne_gtY hRF (hpreN.1 s hs).1 (le_of_nfl_append hNμ' s hs)
    have huF := ((nfl_summands hγ'F).1 u hu).1
    exact Or.inr (lt_of_lt_of_leY huF hRF (hpreN.1 s hs).1
      (lt_of_le_of_ltY huF hγ'F hRF (summand_le hγ'F hu) hγ'R) hRs)
  have hLz := lbi_oadd_pre hpreN hγF hγ'F (Or.inr hγγ') hge hLR
  rw [hnat n, hnat (n + 1)]
  refine lbi_idx_core hyF hy'F hπO ?_ ?_ ?_ (idxC4_gen hyF) (idx_top_at hyF hLz hy'F.psi.xiF ?_)
  · -- 添字は 0 でない
    intro e
    have h0 : summands (oadd (ofSummands pre) ((info R).seq.nat (n + 1))) = [] := by
      rw [e]
      rfl
    rw [summands_oadd_le hpreN hγ'F hge] at h0
    exact hIR.1.pos (n + 1) (eq_zero_of_summands_nil (List.append_eq_nil_iff.mp h0).2)
  · -- 正則項の下界
    intro w hw hreg h1 h2
    rw [← hnat n] at h1 ⊢
    rw [← hnat (n + 1)] at h2
    exact lt_base_of_interval ht hd2 n hw hreg h1 h2
  · -- 閉包の条件
    intro d hdF hyd
    have hk : ∀ w, w ∈ fr π π → Lt w (.Psi (oadd (ofSummands pre) ((info R).seq.nat n)) π (pred X)) :=
      fun w hw => FWOrder.k2t hyF w hw
    have hmC : ∀ u, u ∈ summands (mi π) → inC u (pred X) d = true := fun u hu =>
      inC_mi_summand ht hs hval hu hyF hk hdF hyd
    have hγ'C : inC ((info R).seq.nat (n + 1)) (pred X) d = true :=
      hIR.1.ub (pred X) d (n + 1) C.hYF hdF (hmC R hRmem)
    have hpreC : inC (ofSummands pre) (pred X) d = true := (inC_ofSummands pre).mpr fun u hu =>
      hmC u (by rw [hsq]; exact List.mem_append_left _ hu)
    exact inC_oadd hpreF hγ'F hpreC hγ'C
  · -- 鎖の端での閉包の条件
    intro w hwF _ _
    have hmC : ∀ u, u ∈ summands (mi π) → inC u (pred X) (.Psi w π (pred X)) = true := fun u hu =>
      inC_mi_at ht hs hval hu hwF
    have hγC : inC ((info R).seq.nat n) (pred X) (.Psi w π (pred X)) = true :=
      hIR.1.ub (pred X) _ n C.hYF hwF (hmC R hRmem)
    have hpreC : inC (ofSummands pre) (pred X) (.Psi w π (pred X)) = true := (inC_ofSummands pre).mpr fun u hu =>
      hmC u (by rw [hsq]; exact List.mem_append_left _ hu)
    exact inC_oadd hpreF hγF hpreC hγC

end RTKA.Fund
