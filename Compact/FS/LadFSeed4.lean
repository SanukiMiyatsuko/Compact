import Compact.FS.LadFSeed3

/-! 後者の引数の種の、近似が無い場合（`SuccDeadRest5`）から、別の目標 `κ` の ψ0 の K の正準な塔の列を除く。
    その列の別の目標の崩壊の下界は、新しい葉 `FSeedFloor`（鎖の端の底の列の 0 番目の下界）に残す。 -/

namespace RTKA.Fund

open Tm W

/-- 別の目標 `κ` の ψ0 の K の正準な塔の列の条件 -/
def FSeedCase (π X ξ κ ζπ γ : Tm) (m : Nat) (pre rest : List Tm) : Prop :=
  π = .Psi ζπ κ γ ∧ summands γ = pre ++ .K m :: rest ∧ (∀ s, s ∈ pre → s = .K m) ∧
    ltB (.K m) π = false ∧ canonK (.K m) (.psi0 κ) pre (.K m) = true ∧
    kStart m (oadd (ofSummands pre) (.K m)) (.psi0 κ) .zero (.Psi ξ π (pred X)) = .zero ∧
    (info (.Psi .zero π X)).seq =
      .app π (.psi0 κ) pre (.K m) (info (.K m)).seq (.Psi ξ π (pred X)) .zero ∧
    (∃ N, Lt (.Psi ξ π (pred X)) ((info (.K m)).seq.big (kTow m pre (info (.K m)).seq .zero N))) ∧
    inC κ (pred X) (.Psi ξ π (pred X)) = true

/-- 葉：別の目標 `κ` の ψ0 の K の正準な塔の列 `s_n = Ψ^0_κ(A_n)` の区間 `(s_n, s_{n+1}]` に入る、目標 `κ` の
    0 でない添字の崩壊 `Ψ^ζ_κ(c)`（`A_n ≤ c < A_{n+1}`、`c` の前線は種未満）について、`s_n` はその底の列の
    0 番目以下 -/
def FSeedFloor : Prop :=
  ∀ π X ξ κ ζπ γ (m : Nat) (pre rest : List Tm), WNF (.Psi .zero π X) → dom (.Psi .zero π X) = .omega →
    isSucc X = true → validR π (pred X) = true → SeedIdx π ξ → Lt (mi π) π →
    FSeedCase π X ξ κ ζπ γ m pre rest →
    ∀ n, (∀ f, f ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) → Le f (.Psi ξ π (pred X))) →
      (.Psi ξ π (pred X)) ∈ fr κ (fsA m pre (.Psi ξ π (pred X)) n) →
      WNF (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) →
      ∀ ζ c, WNF (.Psi ζ κ c) → ζ ≠ .zero → Le (fsA m pre (.Psi ξ π (pred X)) n) c →
      Lt c (fsA m pre (.Psi ξ π (pred X)) (n + 1)) → (∀ f, f ∈ fr κ c → Lt f (.Psi ξ π (pred X))) →
      Lt (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (.Psi ζ κ c) →
      Le (.Psi .zero κ (fsA m pre (.Psi ξ π (pred X)) n)) (fund (base (.Psi ζ κ c)) .zero)

/-- `SuccDeadRest5` から別の目標 `κ` の ψ0 の K の正準な塔の列を除いたもの -/
def SuccDeadRest6 : Prop :=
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
    LadL (info (.Psi .zero π X)).seq

theorem succDeadRest5_of (hF : FSeedFloor) (h : SuccDeadRest6) : SuccDeadRest5 := by
  intro π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX
  by_cases hC : ∃ (κ ζπ γ : Tm) (m : Nat) (pre' rest : List Tm), FSeedCase π X ξ κ ζπ γ m pre' rest
  · obtain ⟨κ, ζπ, γ, m, pre', rest, hcase⟩ := hC
    obtain ⟨hπe, hsumγ, hpreK, hlt, hcan, hk0, he', hgtN, hκC⟩ := hcase
    refine ladL_of_nat fun hd n => ?_
    have hd' : dom (.Psi .zero π X) = .omega := hd
    exact lbi_fseed_K ht hd' hs hval hξ hμπ hπe hsumγ hpreK hlt hcan hk0 he' hgtN hκC
      (hF π X ξ κ ζπ γ m pre' rest ht hd' hs hval hξ hμπ
        ⟨hπe, hsumγ, hpreK, hlt, hcan, hk0, he', hgtN, hκC⟩) n
  · exact h π X ξ pre R r ht hs hval hξ hμπ hsp hm he hIH hc hK hX hC

theorem ladderLB_of_leaves75 (hI : InnerLadRest) (hD : DiagRestGen14) (hS : SeedLimRest7)
    (hSA : SuccAppRest24) (hSD : SuccDeadRest6) (hFSF : FSeedFloor) (hSI : SuccIdxRest14)
    (hFS : FloorXiSuccApp5) (hFL : FloorXiLimRest6) (hFM : FloorMahloRest2) : LadderLB :=
  ladderLB_of_leaves74 hI hD hS hSA (succDeadRest5_of hFSF hSD) hSI hFS hFL hFM

end RTKA.Fund
