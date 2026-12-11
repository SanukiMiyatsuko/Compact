import Compact.FS.LadZCase

/-! 種つきの近似の列の下界の道具（その 2）。

* `nf_eq_of_perm`：加数の並びが並べ替えで等しい標準形は等しい。`nsum_oadd_pre`：接頭辞と自然な和の入れ替え。
* `psi_front_ge`：崩壊の比較の逆向き（引数が小さいのに大きいなら、引数の前線が相手以上）。
* `built_over`・`seed_lt_first`：種 `P = Ψ^0(V_p)` の上の帯の節点は、引数に `P` 以上の前線を持ち、0 番目は `P` より大きい。
* `homog_gt`：均質な項は `P` より大きければ `P + z`（`z < P`）より大きい。`homog_nat`：ω 型の主要項の列の項は均質。 -/

namespace RTKA.Fund

open Tm W

/-! ### 加数の並び -/

/-- 加数の並びが並べ替えで等しい標準形は等しい -/
theorem nf_eq_of_perm {x y : Tm} (hx : WNF x) (hy : WNF y) (h : (summands x).Perm (summands y)) : x = y := by
  have e := eq_of_perm_nfl (nfl_summands hx) (nfl_summands hy) h
  rw [← ofSummands_summands x hx, ← ofSummands_summands y hy, e]

/-- 接頭辞と自然な和の入れ替え：`(H ⊕ z) # p = H ⊕ (z # p)`（`z` の加数と `p` は `H` の加数以下） -/
theorem nsum_oadd_pre {H : List Tm} {z p : Tm} (hH : NFL H) (hz : WNF z) (hp : WNF p)
    (hpp : isPrincipal p = true)
    (hge : ∀ s, s ∈ H → ∀ u, u ∈ summands z → Le u s) (hpH : ∀ s, s ∈ H → Le p s) :
    nsum (oadd (ofSummands H) z) p = oadd (ofSummands H) (nsum z p) := by
  have hHF := wnf_ofSummands hH
  have hzp := wnf_nsum hz hp
  have hge' : ∀ s, s ∈ H → ∀ u, u ∈ summands (nsum z p) → Le u s := by
    intro s hs u hu
    rw [summands_nsum hz hp] at hu
    rcases mem_merge hu with hu | hu
    · exact hge s hs u hu
    · rw [summands_principal hpp, List.mem_singleton] at hu
      rw [hu]
      exact hpH s hs
  refine nf_eq_of_perm (wnf_nsum (wnf_oadd hHF hz) hp) (wnf_oadd hHF hzp) ?_
  rw [summands_nsum (wnf_oadd hHF hz) hp, summands_oadd_le hH hz hge, summands_oadd_le hH hzp hge',
    summands_nsum hz hp]
  refine (merge_perm _ _).trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left H (merge_perm _ _).symm

/-- 自然な和の単調性 -/
theorem nsum_mono {a a' b b' : Tm} (ha : WNF a) (ha' : WNF a') (hb : WNF b) (hb' : WNF b')
    (h1 : Le a a') (h2 : Le b b') : Le (nsum a b) (nsum a' b') := by
  have h3 : Le (nsum a b) (nsum a' b) := by
    rcases h1 with e | h
    · rw [e]; exact Or.inl rfl
    · exact Or.inr (nsum_lt_left ha ha' hb h)
  have h4 : Le (nsum a' b) (nsum a' b') := by
    rcases h2 with e | h
    · rw [e]; exact Or.inl rfl
    · exact Or.inr (nsum_lt_right ha' hb hb' h)
  exact le_transY (wnf_nsum ha hb) (wnf_nsum ha' hb) (wnf_nsum ha' hb') h3 h4

/-! ### 崩壊の比較 -/

/-- 崩壊の比較の逆向き：`Ψ b < Ψ a`、`a < b` なら `a` のある前線は `Ψ b` 以上 -/
theorem psi_front_ge {ξ τ a b : Tm} (ha : WNF (.Psi ξ τ a)) (hb : WNF (.Psi ξ τ b)) (hab : Lt a b)
    (h : Lt (.Psi ξ τ b) (.Psi ξ τ a)) : ∃ f, f ∈ fr τ a ∧ Le (.Psi ξ τ b) f := by
  refine Classical.byContradiction fun hn => ?_
  have hfr : ∀ w, w ∈ fr τ a → Lt w (.Psi ξ τ b) := fun w hw =>
    Classical.byContradiction fun hn' =>
      hn ⟨w, hw, le_of_not_ltY (ha.psi.aF.of_mem_subs (fr_spec hw).1) hb hn'⟩
  exact Lt.asymmY hb ha h (psi_lt_psi_of_arg ha hb hab hfr)

/-- 種の上の帯の節点：`P = Ψ(V_p) < λ = Ψ(V) < y = Ψ(A)`、`A < V_p`、`A` の前線は `P` 以下なら、
    `V < A` で `V` のある前線は `P` 以上 -/
theorem built_over {c Vp A V : Tm} (hq : WNF (.Psi .zero (.Om c) Vp)) (hy : WNF (.Psi .zero (.Om c) A))
    (hl : WNF (.Psi .zero (.Om c) V)) (hAVp : Lt A Vp)
    (hfrA : ∀ f, f ∈ fr (.Om c) A → Le f (.Psi .zero (.Om c) Vp))
    (h1 : Lt (.Psi .zero (.Om c) Vp) (.Psi .zero (.Om c) V)) (h2 : Lt (.Psi .zero (.Om c) V) (.Psi .zero (.Om c) A)) :
    Lt V A ∧ ∃ f, f ∈ fr (.Om c) V ∧ Le (.Psi .zero (.Om c) Vp) f := by
  have hVA : Lt V A := by
    rcases triY hl.psi.aF hy.psi.aF with h | h | h
    · exact h
    · rw [h] at h2; exact absurd h2 (Lt.irrefl _)
    · obtain ⟨f, hf, hlf⟩ := psi_front_ge hy hl h h2
      have hfF := hy.psi.aF.of_mem_subs (fr_spec hf).1
      exact absurd (lt_of_lt_of_leY hq hl hfF h1 hlf) (not_lt_of_leY hfF hq (hfrA f hf))
  exact ⟨hVA, psi_front_ge hl hq (lt_transY hl.psi.aF hy.psi.aF hq.psi.aF hVA hAVp) h1⟩

/-- 種の上の帯の節点の 0 番目は種より大きい：`P = Ψ(V_p)`、`W < V_p`、`W` のある前線が `P` 以上なら `P < w[0]` -/
theorem seed_lt_first {c W Vp f : Tm} (hw : WNF (.Psi .zero (.Om c) W)) (hq : WNF (.Psi .zero (.Om c) Vp))
    (hW0 : W ≠ .zero) (hWV : Lt W Vp) (hf : f ∈ fr (.Om c) W) (hPf : Le (.Psi .zero (.Om c) Vp) f) :
    Lt (.Psi .zero (.Om c) Vp) (fund (.Psi .zero (.Om c) W) .zero) := by
  have hWF := hw.psi.aF
  have hfF := hWF.of_mem_subs (fr_spec hf).1
  have hw0F := fund_wnf hw WNF.zero
  by_cases hs : isSucc W = true
  · have hq' := wnf_psi_om_pred hw hs
    have hlt := zside_om_succ hw hs
    have hf' : f ∈ fr (.Om c) (pred W) := by
      rw [← fr_succT (.Om c) (pred W), succT_pred hWF hs]
      exact hf
    exact lt_of_le_of_ltY hq hfF hw0F hPf (lt_transY hfF hq' hw0F (FWOrder.k2 hq' f hf') hlt)
  · obtain ⟨V, hqV, -, -, -, hVW, hcase⟩ := zcase_om_lim hw hW0 hs
    rcases hcase with ⟨hle, hfr⟩ | ⟨p, hpm, hfp, -, hpw, -⟩
    · have hPV : Lt (.Psi .zero (.Om c) Vp) (.Psi .zero (.Om c) V) := by
        rcases le_transY hq hfF hqV hPf (hfr f hf) with e | h
        · exfalso
          cases e
          exact Lt.asymmY hWF hq.psi.aF hWV hVW
        · exact h
      exact lt_of_lt_of_leY hq hqV hw0F hPV hle
    · have hpF := hWF.of_mem_subs (fr_spec hpm).1
      exact lt_of_le_of_ltY hq hpF hw0F (le_transY hq hfF hpF hPf (hfp f hf)) hpw

/-! ### 均質性 -/

/-- 均質な項は主要項 `P` より大きければ `P ⊕ z`（`z < P`）より大きい -/
theorem homog_gt {x P z : Tm} (hx : Homog x) (hxF : WNF x) (hPF : WNF P) (hPp : isPrincipal P = true)
    (hzF : WNF z) (hzP : Lt z P) (h : Lt P x) : Lt (oadd P z) x := by
  rcases hx with rfl | hxp | ⟨B, hBp, rfl⟩
  · exact absurd h (not_lt_zero _)
  · exact oadd_lt_prin hPF hzF hxp h (lt_transY hzF hPF hxF hzP h)
  · have e : mulNat B 2 = .plus B B := rfl
    rw [e] at hxF h ⊢
    have hBF : WNF B := hxF.plus.1
    have hP0 : P ≠ .zero := fun e' => by rw [e'] at hPp; cases hPp
    rcases (lt_prin_plus_iffY hPF hPp hxF).mp h with rfl | hPB
    · have h1 := oadd_lt_oadd hPF hzF hPF hzP
      rwa [oadd_prin_eq hPp hPF hP0 (fun s hs => by
        rw [summands_principal hPp, List.mem_singleton] at hs
        rw [hs]; exact Or.inl rfl)] at h1
    · exact lt_transY (wnf_oadd hPF hzF) hBF hxF
        (oadd_lt_prin hPF hzF hBp hPB (lt_transY hzF hPF hBF hzP hPB)) (lt_plus_leftY hxF)

/-- 均質（加数が全て等しい） -/
def HomogN (x : Tm) : Prop := ∃ B k, isPrincipal B = true ∧ x = mulNat B k

theorem principal_of_mulNat {B : Tm} {k : Nat} (h : WNF (mulNat B (k + 2))) : isPrincipal B = true := by
  have e : mulNat B (k + 2) = .plus B (mulNat B (k + 1)) := rfl
  rw [e] at h
  exact h.plus.2.2.1

theorem homogN_of_principal {x : Tm} (h : isPrincipal x = true) : HomogN x := ⟨x, 1, h, rfl⟩

theorem homogN_zero : HomogN .zero := ⟨.one, 0, rfl, rfl⟩

/-- ω 型の主要項の列の項は均質 -/
theorem homog_nat {R : Tm} (hR : WNF R) (hp : isPrincipal R = true) (hd : dom R = .omega) (n : Nat) :
    HomogN ((info R).seq.nat n) := by
  have hdom : (info R).seq.dom = .omega := hd
  have hF : WNF ((info R).seq.nat n) := ((seqI_dom_nat hR hd).1.good n).1
  cases R with
  | zero => cases hp
  | one => simp [info, SeqD.dom] at hdom
  | plus a b => cases hp
  | K m => simp [info, SeqD.dom] at hdom
  | Om c =>
    by_cases hc : isSucc c = true
    · have e : (info (.Om c)).seq = .reg (.Om c) (base (.Om c)) := by simp [info, hc]
      rw [e] at hdom
      simp [SeqD.dom] at hdom
    · have e : (info (.Om c)).seq = .om (info c).seq := by simp [info, hc]
      rw [e]
      exact homogN_of_principal rfl
  | Xi m q => simp [info, SeqD.dom] at hdom
  | Psi ζ π X =>
    by_cases hζ : ζ = .zero
    · subst hζ
      rw [info_seq_psi0] at hF hdom ⊢
      have hC : (cs π X).isC2 = true := cseq_isC2 π (info π).fam X (info X).sums
      generalize cs π X = s at hF hdom hC ⊢
      cases s with
      | none => simp [SeqD.dom] at hdom
      | tower G => exact homogN_of_principal rfl
      | app τ g pre R r P c =>
        unfold SeqD.nat
        split
        · split
          · exact homogN_zero
          · split <;> exact homogN_of_principal (gen_ap_principal _ _)
        · exact homogN_of_principal (gen_ap_principal _ _)
      | mul B k =>
        have hk : k = 2 := by simpa [SeqD.isC2] using hC
        subst hk
        exact ⟨B, n + 2, principal_of_mulNat hF, rfl⟩
      | shift s =>
        cases s with
        | app τ g pre R r P c =>
          show HomogN (SeqD.nat (.app τ g pre R r P c) (n + 1))
          unfold SeqD.nat
          split
          · split
            · exact homogN_zero
            · split <;> exact homogN_of_principal (gen_ap_principal _ _)
          · exact homogN_of_principal (gen_ap_principal _ _)
        | _ => simp [SeqD.isC2] at hC
      | _ => simp [SeqD.isC2] at hC
    · have e : (info (.Psi ζ π X)).seq = .reg (.Psi ζ π X) (base (.Psi ζ π X)) := by simp [info, hζ]
      rw [e] at hdom
      simp [SeqD.dom] at hdom

end RTKA.Fund
