/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0

Root module for DualDichotomy (35 new public theorems atop 169 imported from WedgeRank, doi:10.5281/zenodo.25728690):
Complete All-n (n ≥ 2), All-Characteristic Rank & Border-Rank Dual Dichotomy of:
  1. Canonical Exterior Product `wedge_n : F^n × F^n → Λ²(F^n)` (`n = 3`: `det_3`), and
  2. Hollow (Zero-Diagonal) Symmetric Product `T_{sym0, n} : F^n × F^n → Sym_n^0(F)` (`n = 3`: `perm_3`).
-/
import WedgeRank
import DualDichotomy.NoRank1LB
import DualDichotomy.Sym0AndChar2

namespace DualDichotomy

open WedgeRank

/-! ## Exact Arithmetic Gap Identities -/

/-- Exact characteristic-2 border-rank drop for `wedge_n`:
`⌈n² / 2⌉ - (C(n, 2) + 1) = ⌈n / 2⌉ - 1` for ALL `n ≥ 2` (strict `> 0` for ALL `n ≥ 3`). -/
theorem wedge_char_border_gap_nat (n : Nat) (hn : 2 ≤ n) :
    (n * n + 1) / 2 - (choose2 n + 1) = (n + 1) / 2 - 1 ∧
    (3 ≤ n → choose2 n + 1 < (n * n + 1) / 2) := by
  have h2c : 2 * choose2 n = n * (n - 1) := two_mul_choose2 n
  have hsq : n * n = n * (n - 1) + n := by
    have h1 : (n - 1) + 1 = n := by omega
    have h2 : n * ((n - 1) + 1) = n * (n - 1) + n := by rw [Nat.mul_add, Nat.mul_one]
    rw [h1] at h2; exact h2
  have hnum : (n * n + 1) / 2 = choose2 n + (n + 1) / 2 := by
    have hsum : n * n + 1 = 2 * choose2 n + (n + 1) := by omega
    rw [hsum, Nat.mul_add_div (by omega : 0 < 2)]
  constructor
  · omega
  · intro hn3; omega

/-- Exact rank-minus-border-rank gap in `char F = 2` for BOTH `wedge_n` and `T_{sym0, n}`
(and exact characteristic-2 ordinary-rank jump for `T_{sym0, n}`):
`(C(n, 2) + n - 1) - (C(n, 2) + 1) = n - 2` for ALL `n ≥ 2` (strict `> 0` for ALL `n ≥ 3`). -/
theorem char2_rank_gap_nat (n : Nat) (hn : 2 ≤ n) :
    (choose2 n + n - 1) - (choose2 n + 1) = n - 2 ∧
    (3 ≤ n → choose2 n + 1 < choose2 n + n - 1) := by
  constructor <;> omega

/-! ## Master All-n, All-Characteristic Dichotomy Theorems -/

/-- **Complete All-Characteristic Rank & Border-Rank Classification of `wedge_n` (`n ≥ 2`):**
- Ordinary rank is **characteristic-invariant**: `R_F(wedge_n) = C(n, 2) + n - 1` over EVERY field `F`.
- Algebraic border rank **drops by `⌈n / 2⌉ - 1`** in characteristic 2:
  `R_bar_F(wedge_n) = ⌈n² / 2⌉` when `char F ≠ 2`, vs `R_bar_F(wedge_n) = C(n, 2) + 1` when `char F = 2`! -/
theorem wedge_all_char_complete {F : Type} [Field F] (n : Nat) (hn : 2 ≤ n) :
    (HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + n - 1) ∧
     ∀ r, HasTensorRank n (wedgeTensor (F := F) n) r → choose2 n + n - 1 ≤ r) ∧
    (Field.CharNeTwo F →
      HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) ∧
      ∀ r, HasBorderRank n (wedgeTensor (F := F) n) r → (n * n + 1) / 2 ≤ r) ∧
    (Field.CharEqTwo F →
      HasBorderRank n (wedgeTensor (F := F) n) (choose2 n + 1) ∧
      ∀ r, HasBorderRank n (wedgeTensor (F := F) n) r → choose2 n + 1 ≤ r) :=
  ⟨wedge_exact_rank_all_fields n hn,
   fun hne => ExactBorderUB.wedge_exact_border_rank_all_n hne n hn,
   fun heq => wedge_char2_exact_border_rank_all_n heq n hn⟩

/-- **Complete All-Characteristic Rank & Border-Rank Classification of `T_{sym0, n}` (`n ≥ 2`):**
- Algebraic border rank is **characteristic-invariant**: `R_bar_F(T_{sym0, n}) = C(n, 2) + 1` over EVERY field `F`.
- Ordinary rank **jumps up by `n - 2`** in characteristic 2:
  `R_F(T_{sym0, n}) = C(n, 2) + 1` when `char F ≠ 2`, vs `R_F(T_{sym0, n}) = C(n, 2) + n - 1` when `char F = 2`! -/
theorem sym0_all_char_complete {F : Type} [Field F] (n : Nat) (hn : 2 ≤ n) :
    (HasBorderRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
     ∀ r, HasBorderRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r) ∧
    (Field.CharNeTwo F →
      HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
      ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r) ∧
    (Field.CharEqTwo F →
      HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + n - 1) ∧
      ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + n - 1 ≤ r) :=
  ⟨sym0_exact_border_rank_all_fields n hn,
   fun hne => sym0_exact_rank_char_ne_two hne n hn,
   fun heq => sym0_exact_rank_char_eq_two heq n hn⟩

/-- **MASTER DUAL DICHOTOMY THEOREM (`dual_characteristic_dichotomy_all_n`):**
Given any two fields `F_odd` (`char ≠ 2`) and `F_two` (`char = 2`) and any `n ≥ 2`:
1. `wedge_n`: identical ordinary rank `C(n, 2) + n - 1` over both fields, while border rank drops
   from `⌈n² / 2⌉` (`F_odd`) to `C(n, 2) + 1` (`F_two`) with exact gap `⌈n / 2⌉ - 1` (`> 0` for `n ≥ 3`).
2. `T_{sym0, n}`: identical border rank `C(n, 2) + 1` over both fields, while ordinary rank jumps
   from `C(n, 2) + 1` (`F_odd`) to `C(n, 2) + n - 1` (`F_two`) with exact gap `n - 2` (`> 0` for `n ≥ 3`). -/
theorem dual_characteristic_dichotomy_all_n
    {F_odd F_two : Type} [Field F_odd] [Field F_two]
    (hodd : Field.CharNeTwo F_odd) (htwo : Field.CharEqTwo F_two)
    (n : Nat) (hn : 2 ≤ n) :
    -- 1. wedge_n exact ranks & border ranks across F_odd vs F_two
    (HasTensorRank n (wedgeTensor (F := F_odd) n) (choose2 n + n - 1) ∧
     HasTensorRank n (wedgeTensor (F := F_two) n) (choose2 n + n - 1) ∧
     HasBorderRank n (wedgeTensor (F := F_odd) n) ((n * n + 1) / 2) ∧
     (∀ r, HasBorderRank n (wedgeTensor (F := F_odd) n) r → (n * n + 1) / 2 ≤ r) ∧
     HasBorderRank n (wedgeTensor (F := F_two) n) (choose2 n + 1) ∧
     (∀ r, HasBorderRank n (wedgeTensor (F := F_two) n) r → choose2 n + 1 ≤ r) ∧
     (n * n + 1) / 2 - (choose2 n + 1) = (n + 1) / 2 - 1) ∧
    -- 2. T_{sym0, n} exact ranks & border ranks across F_odd vs F_two
    (HasBorderRank n (sym0Tensor (F := F_odd) n) (choose2 n + 1) ∧
     HasBorderRank n (sym0Tensor (F := F_two) n) (choose2 n + 1) ∧
     HasTensorRank n (sym0Tensor (F := F_odd) n) (choose2 n + 1) ∧
     (∀ r, HasTensorRank n (sym0Tensor (F := F_odd) n) r → choose2 n + 1 ≤ r) ∧
     HasTensorRank n (sym0Tensor (F := F_two) n) (choose2 n + n - 1) ∧
     (∀ r, HasTensorRank n (sym0Tensor (F := F_two) n) r → choose2 n + n - 1 ≤ r) ∧
     (choose2 n + n - 1) - (choose2 n + 1) = n - 2) := by
  have hwo := wedge_all_char_complete (F := F_odd) n hn
  have hwt := wedge_all_char_complete (F := F_two) n hn
  have hso := sym0_all_char_complete (F := F_odd) n hn
  have hst := sym0_all_char_complete (F := F_two) n hn
  exact ⟨⟨hwo.1.1, hwt.1.1, (hwo.2.1 hodd).1, (hwo.2.1 hodd).2,
          (hwt.2.2 htwo).1, (hwt.2.2 htwo).2, (wedge_char_border_gap_nat n hn).1⟩,
         ⟨hso.1.1, hst.1.1, (hso.2.1 hodd).1, (hso.2.1 hodd).2,
          (hst.2.2 htwo).1, (hst.2.2 htwo).2, (char2_rank_gap_nat n hn).1⟩⟩

/-! ## Concrete Non-Vacuity Witnesses over `QRat` (`char 0`), `GF3` (`char 3`), and `GF2` (`char 2`) -/

/-- Exact `n = 3` (`det_3` vs `perm_3`) and `n = 4, 6` concrete dichotomy over `QRat` vs `GF2` and `GF3` vs `GF2`. -/
theorem concrete_dichotomy_QRat_GF3_GF2 :
    -- n = 3: R_bar_GF2(wedge_3) = 4 < 5 = R_bar_QRat(wedge_3), R_QRat(sym0_3) = 4 < 5 = R_GF2(sym0_3)
    (HasBorderRank 3 (wedgeTensor (F := GF2) 3) 4 ∧
     (∀ r, HasBorderRank 3 (wedgeTensor (F := GF2) 3) r → 4 ≤ r) ∧
     HasBorderRank 3 (wedgeTensor (F := QRat) 3) 5 ∧
     (∀ r, HasBorderRank 3 (wedgeTensor (F := QRat) 3) r → 5 ≤ r) ∧
     HasTensorRank 3 (sym0Tensor (F := QRat) 3) 4 ∧
     HasTensorRank 3 (sym0Tensor (F := GF2) 3) 5 ∧
     (∀ r, HasTensorRank 3 (sym0Tensor (F := GF2) 3) r → 5 ≤ r)) ∧
    -- n = 4: R_bar_GF2(wedge_4) = 7 < 8 = R_bar_GF3(wedge_4), R_GF3(sym0_4) = 7 < 9 = R_GF2(sym0_4)
    (HasBorderRank 4 (wedgeTensor (F := GF2) 4) 7 ∧
     (∀ r, HasBorderRank 4 (wedgeTensor (F := GF2) 4) r → 7 ≤ r) ∧
     HasBorderRank 4 (wedgeTensor (F := GF3) 4) 8 ∧
     (∀ r, HasBorderRank 4 (wedgeTensor (F := GF3) 4) r → 8 ≤ r) ∧
     HasTensorRank 4 (sym0Tensor (F := GF3) 4) 7 ∧
     HasTensorRank 4 (sym0Tensor (F := GF2) 4) 9 ∧
     (∀ r, HasTensorRank 4 (sym0Tensor (F := GF2) 4) r → 9 ≤ r)) ∧
    -- n = 6: R_bar_GF2(wedge_6) = 16 < 18 = R_bar_QRat(wedge_6), R_QRat(sym0_6) = 16 < 20 = R_GF2(sym0_6)
    (HasBorderRank 6 (wedgeTensor (F := GF2) 6) 16 ∧
     (∀ r, HasBorderRank 6 (wedgeTensor (F := GF2) 6) r → 16 ≤ r) ∧
     HasBorderRank 6 (wedgeTensor (F := QRat) 6) 18 ∧
     (∀ r, HasBorderRank 6 (wedgeTensor (F := QRat) 6) r → 18 ≤ r) ∧
     HasTensorRank 6 (sym0Tensor (F := QRat) 6) 16 ∧
     HasTensorRank 6 (sym0Tensor (F := GF2) 6) 20 ∧
     (∀ r, HasTensorRank 6 (sym0Tensor (F := GF2) 6) r → 20 ≤ r)) := by
  have h3 := dual_characteristic_dichotomy_all_n QRat.charNeTwo gf2_charEqTwo 3 (by omega)
  have h4 := dual_characteristic_dichotomy_all_n GF3.charNeTwo gf2_charEqTwo 4 (by omega)
  have h6 := dual_characteristic_dichotomy_all_n QRat.charNeTwo gf2_charEqTwo 6 (by omega)
  exact ⟨⟨h3.1.2.2.2.2.1, h3.1.2.2.2.2.2.1, h3.1.2.2.1, h3.1.2.2.2.1,
          h3.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1⟩,
         ⟨h4.1.2.2.2.2.1, h4.1.2.2.2.2.2.1, h4.1.2.2.1, h4.1.2.2.2.1,
          h4.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1⟩,
         ⟨h6.1.2.2.2.2.1, h6.1.2.2.2.2.2.1, h6.1.2.2.1, h6.1.2.2.2.1,
          h6.2.2.2.1, h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1⟩⟩

end DualDichotomy
