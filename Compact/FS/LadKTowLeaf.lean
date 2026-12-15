import Compact.FS.LadKTowSeed

/-! 調整 `c = Ξ_m(w)` が塔の始点になる `K_m` の正準な塔（後者の種つき、0 番目の調整が 0、`pre` は `K_m` だけ）を
`SuccAppRest22` から除く。 -/

namespace RTKA.Fund

open Tm W

/-- `SuccAppRest22` のうち、調整が塔の始点 `Ξ_m(w)` になる `K_m` の正準な塔（Mahlo 型の種・`mi π = 1` の種）の場合も
    除いたもの -/
def SuccAppRest23 : Prop :=
  ∀ π X ξ (pre : List Tm) R r s, WNF (.Psi .zero π X) → isSucc X = true → validR π (pred X) = true →
    SeedIdx π ξ →
    splitGtD (.Psi ξ π (pred X)) (info (pred X)).sums = some (pre, R, r) →
    (!ltB (.Psi ξ π (pred X)) (lastT (info (pred X)).sums) && idxOK π (.Psi ξ π (pred X))) = false →
    mkApp π (.psi0 π) pre R r (.Psi ξ π (pred X)) .zero = some s →
    (info (.Psi .zero π X)).seq = s → SubLad (.Psi .zero π X) → ¬ (mi π = .one ∧ R = π) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ ((∃ c, π = .Om c) ∧ dom R = .omega) →
    ¬ (mi π = .one ∧ dom R = .omega ∧ s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero (n + 1)))) →
    ¬ (mi π = .one ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big σ ∧ IsTgt σ ∧
      Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π = .one ∧ ∃ (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big π ∧ R ≠ π ∧
      PSpine π R ∧ Lt (.Psi .zero π (pred X)) R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), R = .K m ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧
      (∀ rest, summands (pred X) = pre ++ R :: rest → ∀ s, s ∈ rest → ∀ w, w ∈ subs s → Lt w (base R)) ∧
      Lt π (base R) ∧ Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ OSp m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ R = π ∧
      s = .app π (.psi0 π) pre π (info π).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ dom R = .omega ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (σ : Tm) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big σ ∧ IsTgt σ ∧ Lt π σ ∧ R ≠ σ ∧ PSpine σ R ∧ Lt π (base σ) ∧
      Tm.zero = sStart σ (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ canonK (.K m) (.psi0 π) pre R = true ∧ R ≠ .K m ∧ PSpine (.K m) R ∧
      kStart m (oadd (ofSummands pre) R) (.psi0 π) .zero (.Psi ξ π (pred X)) = .zero ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ PSpine (.K m) R ∧ (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ PSpine (.K m) R ∧
      (∀ f, f ∈ fr (.K m) R → Lt f (.Xi m (succK m))) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    ¬ (mi π = .one ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi .zero π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ IsTgt R ∧ R ≠ π ∧ ltB R π = false ∧ Lt π (base R) ∧
      Tm.zero = sStart R (oadd (ofSummands pre) R) .zero (.Psi ξ π (pred X)) ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (∃ m rest, R = .K m ∧ mi π = .one ∧ summands (pred X) = pre ++ .K m :: rest ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) .zero ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧ kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) .zero (.Psi .zero π (pred X)) = .zero ∧
      ∃ N, Lt (.Psi .zero π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big (.K m) ∧
      kOld m pre R = true ∧ KOldLad m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi .zero π (pred X)) .zero ∧
      ∀ n, Lt (.Psi .zero π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi .zero π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧
      dom R = .big (.K m) ∧ kOld m pre R = true ∧ KOldLad m R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero ∧
      ∀ n, Lt (.Psi ξ π (pred X))
        ((info R).seq.big (oT m pre (info R).seq .zero (.Psi ξ π (pred X)) (n + 1)))) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (rest : List Tm), summands (pred X) = pre ++ R :: rest ∧ dom R = .big π ∧ R ≠ π ∧
      PSpine π R ∧ Lt (.Psi ξ π (pred X)) R ∧
      s = .app π (.psi0 π) pre R (info R).seq (.Psi ξ π (pred X)) .zero) →
    ¬ (mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm) (w : Tm), R = .K m ∧
      summands (pred X) = pre ++ .K m :: rest ∧ (∀ q, q ∈ pre → q = .K m) ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) (.Xi m w) ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) (.Psi ξ π (pred X)) = .Xi m w ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧ inC (.Xi m w) (pred X) (.Psi ξ π (pred X)) = true ∧
      adjCut (.psi0 π) pre (.Psi ξ π (pred X)) ((info (.K m)).seq.big .zero) (.Xi m w) = .zero ∧
      ∃ N, Lt (.Psi ξ π (pred X)) (kTow m pre (info (.K m)).seq (.Xi m w) (N + 1))) →
    ¬ (mi π = .one ∧ ∃ (m : Nat) (rest : List Tm) (w : Tm), R = .K m ∧
      summands (pred X) = pre ++ .K m :: rest ∧ (∀ q, q ∈ pre → q = .K m) ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) (.Xi m w) ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) (.Psi .zero π (pred X)) = .Xi m w ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧ inC (.Xi m w) (pred X) (.Psi .zero π (pred X)) = true ∧
      adjCut (.psi0 π) pre (.Psi .zero π (pred X)) ((info (.K m)).seq.big .zero) (.Xi m w) = .zero ∧
      ∃ N, Lt (.Psi .zero π (pred X)) (kTow m pre (info (.K m)).seq (.Xi m w) (N + 1))) →
    LadL s

theorem succAppRest22_of (h : SuccAppRest23) : SuccAppRest22 := by
  intro π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH
  have h' := h π X ξ pre R r s ht hs hval hξ hsp hC hm he hIH
  by_cases hc1 : mi π ≠ .one ∧ Lt ξ π ∧ ∃ (m : Nat) (rest : List Tm) (w : Tm), R = .K m ∧
      summands (pred X) = pre ++ .K m :: rest ∧ (∀ q, q ∈ pre → q = .K m) ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) (.Xi m w) ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) (.Psi ξ π (pred X)) = .Xi m w ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧ inC (.Xi m w) (pred X) (.Psi ξ π (pred X)) = true ∧
      adjCut (.psi0 π) pre (.Psi ξ π (pred X)) ((info (.K m)).seq.big .zero) (.Xi m w) = .zero ∧
      ∃ N, Lt (.Psi ξ π (pred X)) (kTow m pre (info (.K m)).seq (.Xi m w) (N + 1))
  · intros
    obtain ⟨hmi, hξπ, m, rest, w, rfl, hsumY, hpreK, hse, hcan, hk, hGW, hTw, hGC, hadj, N, hPN⟩ := hc1
    obtain ⟨hmiξ, hξ0, hπ, hP⟩ := seedM_facts ht hs hval hξ hmi
    by_cases hlt : ltB (.K m) π = false
    · refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero π X) = .omega := by
        show (info (.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      obtain ⟨hxF, hxK, hxm, hLx, hxp, hx0, hxP, hxC, hnat⟩ :=
        kTowX_facts ht hP hsumY hlt hpreK hGW hTw hGC hcan hk hadj (he.trans hse)
      rw [← he]
      exact lbi_seedM_seq ht hd' hs hP hξ0 hmiξ hξπ hπ hsumY hlt hxF hxK hxm hLx hxp hx0 hxP hxC ⟨N + 1, hPN⟩
        hnat n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info (Tm.K m)).seq.dom = .big (.K m) from rfl, hlt', ↓reduceIte] at hd
      cases hd
  by_cases hc2 : mi π = .one ∧ ∃ (m : Nat) (rest : List Tm) (w : Tm), R = .K m ∧
      summands (pred X) = pre ++ .K m :: rest ∧ (∀ q, q ∈ pre → q = .K m) ∧
      s = .app π (.psi0 π) pre (.K m) (info (.K m)).seq (.Psi .zero π (pred X)) (.Xi m w) ∧
      canonK (.K m) (.psi0 π) pre (.K m) = true ∧
      kStart m (oadd (ofSummands pre) (.K m)) (.psi0 π) (.Xi m w) (.Psi .zero π (pred X)) = .Xi m w ∧
      WNF (.Xi m w) ∧ Le (oadd (ofSummands pre) (.K m)) w ∧ inC (.Xi m w) (pred X) (.Psi .zero π (pred X)) = true ∧
      adjCut (.psi0 π) pre (.Psi .zero π (pred X)) ((info (.K m)).seq.big .zero) (.Xi m w) = .zero ∧
      ∃ N, Lt (.Psi .zero π (pred X)) (kTow m pre (info (.K m)).seq (.Xi m w) (N + 1))
  · intros
    obtain ⟨hmi, m, rest, w, rfl, hsumY, hpreK, hse, hcan, hk, hGW, hTw, hGC, hadj, N, hPN⟩ := hc2
    have C := mctx_succ ht hs hval
    by_cases hlt : ltB (.K m) π = false
    · refine ladL_of_nat fun hd n => ?_
      have hd' : dom (.Psi .zero π X) = .omega := by
        show (info (.Psi .zero π X)).seq.dom = _
        rw [he]
        exact hd
      obtain ⟨hxF, hxK, hxm, hLx, hxp, hx0, hxP, hxC, hnat⟩ :=
        kTowX_facts ht C.hw0 hsumY hlt hpreK hGW hTw hGC hcan hk hadj (he.trans hse)
      rw [← he]
      exact lbi_seed_seq ht hd' hs C.hw0 hmi hsumY hlt hxF hxK hxm hLx hxp hx0 hxP hxC ⟨N + 1, hPN⟩ hnat n
    · have hlt' : ltB (.K m) π = true := by
        cases e : ltB (.K m) π with
        | false => exact absurd e hlt
        | true => rfl
      refine ladL_of_nat fun hd => ?_
      exfalso
      rw [hse] at hd
      simp only [SeqD.dom, show (info (Tm.K m)).seq.dom = .big (.K m) from rfl, hlt', ↓reduceIte] at hd
      cases hd
  intros
  apply h' <;> assumption

/-- 全体の帰着（調整が塔の始点になる `K_m` の正準な塔を証明した後の葉） -/
theorem ladderLB_of_leaves67 (hI : InnerLadRest) (hD : DiagRestGen10) (hS : SeedLimRest7)
    (hSA : SuccAppRest23) (hSD : SuccDeadRest3) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves66 hI hD hS (succAppRest22_of hSA) hSD hSI hFS hFL hFM

end RTKA.Fund
