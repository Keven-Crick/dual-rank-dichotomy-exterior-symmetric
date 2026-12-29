# Exact characteristic-2 border rank of wedge_n and the all-characteristic rank dichotomy of alternating and hollow symmetric tensors: reproduction package

Copyright 2026 Keven Crick (kevencrick@icloud.com, ORCID 0009-0005-1705-5205). Licensed under the Apache License,
Version 2.0 (see LICENSE).

This folder belongs to the standalone companion paper *Exact Characteristic-2 Border Rank of the Exterior Product Tensor
wedge_n and the All-Characteristic Rank Dichotomy of Alternating and Hollow Symmetric Tensors* (Keven Crick, version
1.0.0, doi:10.5281/zenodo.25733616, Concept DOI: 10.5281/zenodo.25733615), extending published companion Crick (2026,
doi:10.5281/zenodo.25728690, Concept DOI: 10.5281/zenodo.25728689) and resolving its Open Problem 1 for every n >= 2. It contains a pure-Init Lean 4.37.0 package (zero external dependencies),
exact zero-float checks in Python, and two offline verification runners. Nothing requires network access, and no
floating-point arithmetic is used anywhere.

## The results (2 x 4 all-n, all-characteristic master dichotomy)

For every n >= 2 and every field F (finite or infinite, arbitrary characteristic), consider the two canonical
binomial(n, 2)-slice n x n x binomial(n, 2) bilinear tensors:

* **Alternating / canonical exterior product tensor `wedge_n`** (n = 3: `det_3`), with basis slices
  `E_{i, j} - E_{j, i}` for `0 <= i < j < n`.
* **Hollow (zero-diagonal) symmetric product tensor `T_{sym0, n}`** (n = 3: `perm_3`, equivalently the k = 2
  square-free multiplication tensor `M_{n, 2}` of Liu 2026), with basis slices `H_{i, j} = E_{i, j} + E_{j, i}` for
  `0 <= i < j < n`.

In characteristic 2, `-1 = 1` so `wedge_n = T_{sym0, n}` identically. Across all characteristics, the two tensors form
an exact mirror pair:

| Tensor (n >= 2) | Ordinary rank R_F (char F != 2) | Ordinary rank R_F (char F = 2) | Border rank R_bar_F (char F != 2) | Border rank R_bar_F (char F = 2) | Characteristic-2 effect |
| --- | ---: | ---: | ---: | ---: | --- |
| `wedge_n` (`n = 3`: `det_3`) | binomial(n, 2) + n - 1 | binomial(n, 2) + n - 1 | ceil(n^2/2) = floor((n^2 + 1)/2) | binomial(n, 2) + 1 (D = 2) | Rank invariant; border rank drops by ceil(n/2) - 1 (> 0 for n >= 3) |
| `T_{sym0, n}` (`n = 3`: `perm_3`) | binomial(n, 2) + 1 (Z[1/4]) | binomial(n, 2) + n - 1 | binomial(n, 2) + 1 (D = 2) | binomial(n, 2) + 1 (D = 2) | Border rank invariant; rank jumps by n - 2 (> 0 for n >= 3) |

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| slices binomial(n, 2) | 1 | 3 | 6 | 10 | 15 | 21 | 28 | 36 | 45 | 55 | 66 |
| `R_F(wedge_n)` (all char) = `R_F(T_{sym0, n})` (char 2) | 2 | 5 | 9 | 14 | 20 | 27 | 35 | 44 | 54 | 65 | 77 |
| `R_bar_F(wedge_n)` (char != 2) = ceil(n^2/2) = floor((n^2 + 1)/2) | 2 | 5 | 8 | 13 | 18 | 25 | 32 | 41 | 50 | 61 | 72 |
| `R_bar_F(wedge_n)` (char 2) = `R_bar_F(T_{sym0, n})` (all char) = `R_F(T_{sym0, n})` (char != 2) | 2 | 4 | 7 | 11 | 16 | 22 | 29 | 37 | 46 | 56 | 67 |
| char-2 border-rank drop of `wedge_n`: ceil(n/2) - 1 = floor((n + 1)/2) - 1 | 0 | 1 | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 |
| char-2 rank jump of `T_{sym0, n}` = char-2 gap `R - R_bar`: n - 2 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |

### Main theorems and locked contribution badges

| Result | Exact mathematical statement | Lean theorem(s) in namespace `DualDichotomy` | Contribution badge |
| --- | --- | --- | --- |
| **Theorem A** | Over every field F (finite or infinite, arbitrary characteristic), any concise `a x b x m` tensor with `m >= 1` whose slice span contains no nonzero rank-1 matrix `u x v` satisfies `R_bar_F(T) >= m + 1`. Specializes to `R_bar_F(wedge_n) >= binomial(n, 2) + 1`, `R_bar_F(T_{sym0, n}) >= binomial(n, 2) + 1`, and `R_F(T_{sym0, n}) >= binomial(n, 2) + 1` for all `n >= 2`. | `matrix_space_concise_border_lb`, `matrix_space_no_rank1_border_lb`, `wedge_border_lb_choose2_plus_one`, `sym0_border_lb_choose2_plus_one`, `sym0_rank_lb_choose2_plus_one` | **Rediscovery + Extension** (extends Burgisser-Clausen-Shokrollahi 1997 Ex. 15.14 from C to every field via pure-`F[[t]]` DVR valuation normalization and augmented right kernel `[C' | e_0]`) |
| **Theorem B** | For every `n >= 2` and every field F: `R_bar_F(T_{sym0, n}) = binomial(n, 2) + 1` via the universal denominator-free `Z[t]` constant-degree `D = 2` symmetric-difference degeneration (`v_0 = e_0`, `v_i = e_0 + t e_i`, `v_{ij} = e_0 + t e_i + t e_j`). In particular, whenever `char F = 2`, `R_bar_F(wedge_n) = binomial(n, 2) + 1` for all `n >= 2`, resolving Open Problem 1 of `doi:10.5281/zenodo.25728690`. | `sym0_border_ub_all_n`, `sym0_exact_border_rank_all_fields`, `wedge_char2_exact_border_rank_all_n` | **Original Discovery** for `char F = 2` and `n >= 4` (and universal `D = 2` `Z[t]` witness at `n >= 4`); **Rediscovery + Extension / Formalization** at `n = 3` and for `T_{sym0, n}` in `char F != 2` |
| **Theorem C1** | For every `n >= 2` and every field F with `char F != 2`: `R_F(T_{sym0, n}) = binomial(n, 2) + 1`, witnessed by the closed-form Hamming-weight <= 2 sign-vector basis `{w_0, w_i, w_{ij}}` in `{+1, -1}^n` with closed-form inverse coefficients in `Z[1/4]` (`C_n S_n = 4 I` over `Z`, denominators dividing `4` independent of `n`). | `sym0_rank_ub_char_ne_two`, `sym0_exact_rank_char_ne_two` | **Rediscovery + Extension / Formalization** (credits Yilin Liu, `hexagon:2611.01113v1`, Theorem 1.2 at `k = 2`, plus Atkinson-Lloyd 1980, Glynn 2010, Ilten-Teitler 2016, Derksen-Makam 2019 for `n = 3`, and Deza-Laurent 1997; adds closed-form weight <= 2 `Z[1/4]` inverse and pure-Init Lean 4 proof) |
| **Theorem C2** | For every `n >= 2` and every field F with `char F = 2`: `R_F(T_{sym0, n}) = binomial(n, 2) + n - 1` (since `T_{sym0, n} = wedge_n`). | `wedgeTensor_eq_sym0Tensor_of_charEqTwo`, `sym0_exact_rank_char_eq_two` | **Formalization** (follows from `T_{sym0, n} = wedge_n` in char 2 plus Liu Thm. 6.1, Arab `doi:10.5281/zenodo.24876544` Thm. 2, Krishna-Makam 2021 Thm. 1.3, and `doi:10.5281/zenodo.25728690`) |
| **Theorem D** | Simultaneous all-n (`n >= 2`), all-characteristic dual dichotomy across any pair `(F_odd, F_two)`: `wedge_n` keeps ordinary rank invariant while border rank drops by `ceil(n/2) - 1 = floor((n + 1)/2) - 1` in char 2; `T_{sym0, n}` keeps border rank invariant at `binomial(n, 2) + 1` while ordinary rank jumps by `n - 2` in char 2; in char 2 both have `R - R_bar = n - 2` (> 0 for `n >= 3`). Non-vacuity witnessed over `QRat`, `GF3`, and `GF2`. | `wedge_char_border_gap_nat`, `char2_rank_gap_nat`, `wedge_all_char_complete`, `sym0_all_char_complete`, `dual_characteristic_dichotomy_all_n`, `concrete_dichotomy_QRat_GF3_GF2` | **Composite**: **Original Discovery** for the char-2 (`n >= 4`) border-rank drop `ceil(n/2) - 1` of `wedge_n`, exact char-2 separation `n - 2`, and unified `2 x 4` dichotomy synthesis; **Rediscovery + Extension / Formalization** for the constituent ordinary-rank and char != 2 legs |

### Anti-inflation Lean theorem inventory (`9` proof modules + `Audit.lean` = `10` `.lean` files)

To keep `lean/` standalone with zero external dependencies (`packages: []` in `lake-manifest.json`), the package bundles
the `6` published `WedgeRank` modules verbatim from companion `doi:10.5281/zenodo.25728690` alongside `3` new
`DualDichotomy` modules (`9` proof modules plus `Audit.lean` = `10` `.lean` files, `13` files total in `lean/`):

* **Imported verbatim from `WedgeRank` (`doi:10.5281/zenodo.25728690`, v1.0.0):** **`169` public theorems** and
  **`32` private lemmas** across `6` modules (`WedgeRank/Field.lean` 100, `WedgeRank/LinAlg.lean` 11,
  `WedgeRank/ExactRank.lean` 9, `WedgeRank/KoszulBorderLB.lean` 33, `WedgeRank/ExactBorderUB.lean` 12,
  `WedgeRank.lean` 4).
* **Genuinely new in `DualDichotomy`:** **`35` public theorems** and **`36` private lemmas** across `3` modules
  (`DualDichotomy/NoRank1LB.lean` 18 public / 0 private, `DualDichotomy/Sym0AndChar2.lean` 11 public / 36 private,
  `DualDichotomy.lean` 6 public / 0 private).
* **Grand total audited in `Audit.lean`:** **`204/204` public theorems (`169` imported + `35` new)** and **`68` private
  lemmas (`32` + `36`)**. Every public theorem uses only standard Lean 4 kernel axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

## Proof mechanisms

* **Pure-`F[[t]]` DVR lower bound (Theorem A):** For a concise `a x b x m` tensor (`m >= 1`) with rank-1-free slice
  span, conciseness gives `r >= m` via `fps_exists_nonzero_kernel` on the `r x m` mode-C curve matrix. At `r = m`,
  dropping any curve with `A_k = 0` or `B_k = 0` would contradict conciseness, so minimal `t`-valuations factor out as
  `A_k = t^{v_a(k)} A'_k`, `B_k = t^{v_b(k)} B'_k` with `R_0(0) = A'_0(0) x B'_0(0)` nonzero rank-1. Applying
  `fps_exists_nonzero_kernel` to the `m x (m + 1)` augmented matrix `[C' | e_0]` yields `(u, w)` with
  `(u(0), w(0)) != 0` and `w(t) R_0(t) + sum_p u_p(t) S_p(t) = 0`. Since `S_p` vanishes below degree `D` and
  `R_0(0) != 0`, strong induction forces `w(d) = 0` for `d < D`; extracting degree `D` yields
  `w(D) R_0(0) + sum_p u_p(0) E_p = 0`, contradicting either linear independence (`w(D) = 0`, using `w(0) = 0` for both
  `D = 0` and `D >= 1`) or the absence of nonzero rank-1 matrices in the span (`w(D) != 0`).
* **Universal constant-degree `D = 2` `Z[t]` degeneration (Theorem B):** Truncating the exponential `{0, t}^{n-1}`
  hypercube (`2^{n-1}` points) to Hamming weight <= 2 leaves `1 + (n - 1) + binomial(n - 1, 2) = binomial(n, 2) + 1`
  Mode-(A, B) symmetric curves `v_0 = e_0`, `v_i = e_0 + t e_i`, `v_{ij} = e_0 + t e_i + t e_j`. Over `Z[t]`,
  `t (v_j^{x 2} - v_0^{x 2}) = t^2 H_{0, j} + t^3 e_j^{x 2}` and
  `v_{ij}^{x 2} - v_i^{x 2} - v_j^{x 2} + v_0^{x 2} = t^2 H_{i, j}` (exact with zero `O(t^3)` tail!).
* **Closed-form `Z[1/4]` weight <= 2 sign-vector cut inverse (Theorem C1):** Taking `w_0 = 1`, `w_i = 1 - 2 e_i`,
  `w_{ij} = 1 - 2 e_i - 2 e_j` in `{+1, -1}^n`, the 4-term identity `(w_0^{x 2} - w_i^{x 2} - w_j^{x 2} + w_{ij}^{x 2})/4 = H_{i, j}`
  plus substitution into `(w_0^{x 2} - w_i^{x 2})/2 = H_{0, i} + sum_{j != i} H_{i, j}` yields an explicit integer
  inverse matrix `C_n` with `C_n S_n = 4 I` over `Z` for every `n >= 2` (at `n = 3`, `S_3 = C_3 = H_4`, the 4 x 4
  Walsh-Hadamard matrix).

## Exact Lean statements quoted from `lean/`

In Lean, `/` on `Nat` rounds downward, so `(n * n + 1) / 2 = floor((n^2 + 1)/2) = ceil(n^2/2)` and
`(n + 1) / 2 = floor((n + 1)/2) = ceil(n/2)`.

```lean
def HasBorderRankM {a b m : Nat} (T : Fin a → Fin b → Fin m → F) (r : Nat) : Prop :=
  ∃ (D : Nat) (A : Fin r → Fin a → FPS F) (B : Fin r → Fin b → FPS F) (C : Fin r → Fin m → FPS F),
    (∀ x y p d, d < D → fpsTensorEvalM a b m r A B C x y p d = 0) ∧
    (∀ x y p, fpsTensorEvalM a b m r A B C x y p D = T x y p)

theorem matrix_space_no_rank1_border_lb {a b m r : Nat} (hm : 1 ≤ m)
    {T : Fin a → Fin b → Fin m → F}
    (hlin : ∀ α : Fin m → F, (∀ x y, finSum m (fun p => α p * T x y p) = 0) → ∀ p, α p = 0)
    (hno1 : ∀ (u : Fin a → F) (v : Fin b → F) (α : Fin m → F),
      (∃ x, u x ≠ 0) → (∃ y, v y ≠ 0) →
      ¬ (∀ x y, u x * v y = finSum m (fun p => α p * T x y p)))
    (hBR : HasBorderRankM T r) : m + 1 ≤ r

def sym0Basis (n : Nat) (p : Pair n) (coord : Fin n × Fin n) : F :=
  if coord.1 = p.i ∧ coord.2 = p.j then 1
  else if coord.1 = p.j ∧ coord.2 = p.i then 1
  else 0

theorem sym0_exact_border_rank_all_fields (n : Nat) (hn : 2 ≤ n) :
    HasBorderRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
    ∀ r, HasBorderRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r

theorem wedge_char2_exact_border_rank_all_n (h2 : Field.CharEqTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasBorderRank n (wedgeTensor (F := F) n) (choose2 n + 1) ∧
    ∀ r, HasBorderRank n (wedgeTensor (F := F) n) r → choose2 n + 1 ≤ r

theorem sym0_exact_rank_char_ne_two (h2 : Field.CharNeTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
    ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r

theorem sym0_exact_rank_char_eq_two (h2 : Field.CharEqTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + n - 1) ∧
    ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + n - 1 ≤ r

theorem wedge_all_char_complete {F : Type} [Field F] (n : Nat) (hn : 2 ≤ n) :
    (HasTensorRank n (wedgeTensor (F := F) n) (choose2 n + n - 1) ∧
     ∀ r, HasTensorRank n (wedgeTensor (F := F) n) r → choose2 n + n - 1 ≤ r) ∧
    (Field.CharNeTwo F →
      HasBorderRank n (wedgeTensor (F := F) n) ((n * n + 1) / 2) ∧
      ∀ r, HasBorderRank n (wedgeTensor (F := F) n) r → (n * n + 1) / 2 ≤ r) ∧
    (Field.CharEqTwo F →
      HasBorderRank n (wedgeTensor (F := F) n) (choose2 n + 1) ∧
      ∀ r, HasBorderRank n (wedgeTensor (F := F) n) r → choose2 n + 1 ≤ r)

theorem sym0_all_char_complete {F : Type} [Field F] (n : Nat) (hn : 2 ≤ n) :
    (HasBorderRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
     ∀ r, HasBorderRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r) ∧
    (Field.CharNeTwo F →
      HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
      ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r) ∧
    (Field.CharEqTwo F →
      HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + n - 1) ∧
      ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + n - 1 ≤ r)
```

### Transparent mechanization boundary

* **Witness properties vs. existential predicates:** `HasBorderRank` and `HasTensorRank` existentially quantify the
  degree and factor curves `(D, A, B, C)` and `(A, B, C)`. Constant degree `D = 2`, Mode-(A, B) symmetry `A = B`,
  `Z[t]` integrality, and `Z[1/4]` denominators are verified properties of the explicit witness definitions
  (`sym0CurveA`/`sym0CurveC` and `sym0SignVec`/`sym0SignC` in `DualDichotomy/Sym0AndChar2.lean`) together with exact
  finite-case checks in `checks.py` (`n = 2..12`), rather than extra quantifier fields on `HasBorderRank`/`HasTensorRank`.
* **Complete 8-cell UB + LB coverage:** `wedge_all_char_complete` and `sym0_all_char_complete` state both upper and
  lower bounds for all eight cells of the `2 x 4` dichotomy. `dual_characteristic_dichotomy_all_n` packages UB + LB for
  the characteristic-varying legs and UB-only for the characteristic-invariant legs (whose matching LBs come from
  `wedge_all_char_complete` and `sym0_all_char_complete`), and `concrete_dichotomy_QRat_GF3_GF2` packages concrete
  witnesses at `n = 3, 4, 6` (with `sym0Tensor` LBs over `QRat` and `GF3` immediate from `sym0_exact_rank_char_ne_two`).
* **Algebraic border rank:** `HasBorderRank` and `HasBorderRankM` formalize algebraic border rank over formal power
  series `F[[t]]` (agreeing with Zariski-closure border rank over C). Cactus and smoothable rank are outside scope.
* **n <= 1:** For `n <= 1`, `binomial(n, 2) = 0` and both tensors vanish identically; all main theorems state `2 <= n`
  (and Theorem A explicitly requires `1 <= m`).

## What is checked, and how

1. **Pure-Init Lean 4.37.0 (`lean/`):** `204/204` public theorems (`169` imported + `35` new) across `9` proof modules
   plus `Audit.lean` (`68` private lemmas: `32` + `36`), zero external dependencies, zero forbidden tokens, checked by
   `lake --wfail build WedgeRank DualDichotomy Audit`, `Audit.lean`, and `lake env leanchecker -v --fresh Audit`.
2. **Exact Python (`checks.py`):** `10/10` positive checks (`P01` to `P10`: `D = 2` degeneration over `Z, F_2, F_3, F_5`
   with exact degree-3 pair tails for `n = 2..12`, gap identities, closed-form `Z[1/4]` sign-vector decomposition and
   exact integer matrix identity `C_n S_n = 4 I` over `Z, Q, F_3, F_5` for `n = 2..12`, and exhaustive enumeration of all
   `(2^n - 1)^2` nonzero rank-1 matrices over `F_2^n` for `n = 2..6`).
3. **22/22 genuine fail-closed negative controls + 10/10 paired accepted Lean twins + 24 damaged-copy controls:**
   * In Python (`checks.py`): `10/10` mutated inputs refused (`N01` to `N10`).
   * In Lean (`lean_mutants.json`): `10/10` paired accepted twins (`T01` to `T10`, compiling with exit code 0) + `10/10`
     false semantic mutants (`M01` to `M10`) + `2/2` deep source-level proof mutants (`M11` to `M12`) = `12/12` false
     Lean changes refused, plus `leanchecker` refusing both a planted `False` (`debug.skipKernelTC`) and a corrupted
     `.olean` file.
   * In `verify_all.py`: `24/24` single-fault damaged copies of `repro/` refused for the intended reason.

## Running the checks

Python 3.11 or later (standard library only) is sufficient for the first two commands:

```bash
# Fast offline check (no Lean required; checks SHA256SUMS, checks.py, Lean AST, source_edits, receipt, and 24 controls)
python3 -I -B verify_all.py

# Run only the exact zero-float Python arithmetic checks (prints JSON)
python3 -I -B checks.py

# Full check including Lean 4.37.0 build, 204/204 axioms, leanchecker --fresh Audit, planted/damaged tests, and 10 twins + 12 mutants
python3 -I -B verify.py --with-lean

# Full check pointing to an unpacked Lean 4.37.0 release directory (or elan shim directory)
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0-linux
```

Both runners write nothing inside this folder and work on a read-only (`0555`/`0444`) tree from any working directory.
`verify.py --with-lean` strips `ELAN_TOOLCHAIN`, `LEAN_PATH`, and `LEAN_SYSROOT`, resolves `lean --print-prefix` inside
`lean/`, and needs Lean 4.37.0, up to 2.5 GB of memory, and 2 to 4 minutes on an idle machine.

## Lean verification runs

| Run | Files | Processor | build | leanchecker --fresh Audit | twins / changes refused |
| --- | --- | --- | ---: | ---: | --- |
| reference, x86_64 | reference archive before comment & manifest edits | AMD EPYC 7B12 | 21.7 s | 104.3 s | 10/10 accepted, 12/12 refused |
| reference, aarch64 | reference archive before comment & manifest edits | Arm Cortex-A720/X4 | 34.4 s | 70.2 s | 10/10 accepted, 12/12 refused |
| local, x86_64 | exact files of `lean/` | Intel Xeon E5-1650 v4 | 83.0 s (`nice -n 19`) | 365.8 s (`nice -n 19`) | 10/10 accepted, 12/12 refused |
| replay, x86_64 | exact release `repro/` archive | AMD EPYC 7B12 | 35.2 s | 233.9 s | 10/10 accepted, 12/12 refused |
| replay, aarch64 | exact release `repro/` archive | Arm Cortex-A78/A55 | 40.9 s | 106.0 s | 10/10 accepted, 12/12 refused |

The two reference runs produced the same cross-architecture digest `b3ff2277cc646938...` on the pre-edit archive
(`52bc5ecb792c0455...`). Relative to that archive, `44` comment lines across `7` `.lean` files (`37` lines
syncing `WedgeRank/*` verbatim to published `doi:10.5281/zenodo.25728690` plus `7` comment hygiene lines in
`DualDichotomy/*` and `Audit.lean`) and `1` package-name field in `lake-manifest.json` (`"wedgerank"` -> `"dualdichotomy"`,
keeping `"packages": []`) were updated, with zero changes to any Lean definition, theorem statement, proof, or option.
`source_edits.json` records every edit and `verify_all.py` verifies comment-only code invariance on every edited Lean
file (reconstructing unredacted files byte for byte against the reference archive).
On `x86_64` only, `lean4export 3.1.0` confirmed byte-identical compiled declarations (including `Init`) before and after
the edits (`fb2c18f95514e038...`, `391,438,190` bytes, `7,314,731` lines), and on `x86_64` only, the independent Rust
type checker `nanoda` verified all `63,634` declarations with `0` type errors.

**Replay status (`complete`):** independent exact-folder replays (`verify.py --with-lean` on read-only `0555`/`0444`
copies of the exact release `v1.0.0` `repro/` archive) have settled on both `x86_64` (AMD EPYC 7B12: build `35.2 s`,
`--fresh` `233.9 s`, `359.0 s` inner / `359.2 s` outer wall) and `aarch64` (Arm Cortex-A78/A55: build `40.9 s`,
`--fresh` `106.0 s`, `196.8 s` inner / `197.0 s` outer wall), both producing the bit-identical cross-architecture
digest `6642d1613e2a46e7...` matching the local `x86_64` run (`missing: []` in `lean_verification_receipt.json`; only
this paragraph, `lean_verification_receipt.json`, and `SHA256SUMS` were refreshed afterward to record both runs).

## Prior-art disclaimer & compounding leverage

* **Dated prior-art search disclaimer (2026-12-28):** No counterpart to Theorem B for `n >= 4` (the exact
  characteristic-2 algebraic border rank `R_bar_F(wedge_n) = R_bar_F(T_{sym0, n}) = binomial(n, 2) + 1` via a universal
  constant-degree-2 `Z[t]` symmetric degeneration), the exact linear characteristic-2 border-rank drop `ceil(n/2) - 1`
  of `wedge_n`, or the exact characteristic-2 rank-border-rank separation `n - 2` was found in our dated prior-art
  search across arXiv, Hexagon, Zenodo, Crossref, OpenAlex, and GitHub as of December 28, 2026. MathSciNet, zbMATH,
  paywalled journal full-text archives, and unindexed private repositories were not exhaustively searched. No claim of
  priority is made.
* **Compounding leverage:** (1) `DualDichotomy.matrix_space_no_rank1_border_lb` is a reusable characteristic-free
  pure-`F[[t]]` DVR engine proving `R_bar_F(M) >= dim(M) + 1` for any concise rank-1-free matrix space with `dim(M) = m >= 1` over any finite
  or infinite field without algebraic closure; (2) the Hamming-weight <= 2 truncation of `{0, t}^{n-1}` gives a constant
  degree-2 `Z[t]` template directly generalizing toward higher-degree square-free tensors `M_{n, k}` (`k >= 3`) in
  characteristic 2.

## Files

| Path | Content |
| --- | --- |
| `verify_all.py`, `verify.py` | fast offline and full Lean 4.37.0 verification runners |
| `checks.py`, `expected_output.json` | exact zero-float Python arithmetic checks (10 positive + 10 mutated-input controls) and expected JSON output |
| `lean/WedgeRank/*.lean`, `lean/WedgeRank.lean` | imported verbatim from `doi:10.5281/zenodo.25728690` (`6` modules, `169` public theorems, `32` private lemmas) |
| `lean/DualDichotomy/NoRank1LB.lean` | new: pure-`F[[t]]` DVR rank-1-free lower bound (Theorem A; `18` public theorems, `0` private) |
| `lean/DualDichotomy/Sym0AndChar2.lean` | new: universal `D = 2` `Z[t]` border rank & closed-form `Z[1/4]` rank (Theorems B, C1, C2; `11` public, `36` private) |
| `lean/DualDichotomy.lean` | new: exact gap identities, all-characteristic classification, master dual dichotomy, `QRat`/`GF3`/`GF2` witnesses (Theorem D; `6` public, `0` private) |
| `lean/Audit.lean` | `#print axioms` for all `204/204` public theorems (`169` imported + `35` new) |
| `lean_verification_receipt.json` | reference dual-ISA runs, local `x86_64` run, `x86_64`-only `lean4export` + `nanoda` check, exact-folder replay status (`partial`: `aarch64` settled, `x86_64` pending), and all `204` axiom lists |
| `lean_mutants.json` | `10` paired accepted Lean twins (`T01`..`T10`) + `12` false Lean changes (`M01`..`M12`) |
| `source_edits.json` | exact record of the `44` comment edits and `1` `lake-manifest.json` name fix against the reference archive |
| `SHA256SUMS` | SHA-256 of every other file in `repro/` |
| `LICENSE` | Apache License 2.0 |

## References

* K. Crick, Exact Border Rank of the Exterior Product Tensor wedge_n Over Every Field of Characteristic Not 2:
  ceil(n^2/2), Characteristic-2 Koszul Kernel, and Linear Rank Separation, Zenodo, 2026, version 1.0.0,
  doi:10.5281/zenodo.25728690 (Concept DOI: 10.5281/zenodo.25728689).
* Y. Liu, The tensor rank of the permanent, 2026, hexagon:2611.01113v1 (Theorem 1.2 for `M_{n, k}` in char != 2 and
  Theorem 6.1 for `wedge_n`).
* Y. Liu, The border rank of the five-row permanent, 2026, hexagon:2611.01116v1 (Section 1: 16-point {0, t}^4 grid for the five-row permanent).
* P. Burgisser, M. Clausen, M. A. Shokrollahi, Algebraic Complexity Theory, Springer Grundlehren 315, 1997,
  Exercise 15.14, doi:10.1007/978-3-662-03338-8.
* D. Wu, Border rank bounds for GL(V)-invariant tensors arising from matrices of constant rank, 2024, arXiv:2405.05895v1.
* S. V. Gondi, Border rank lower bounds for families of GL(V)-invariant tensors, 2025, arXiv:2508.17845v2.
* M. Arab, Bilinear Rank of Vector Clifford Products over Rings and Fields, Zenodo, 2026, doi:10.5281/zenodo.24876544
  (Concept DOI: 10.5281/zenodo.24876543).
* A. R. Pullagurla, Over every field of characteristic two, the weighted symmetric rank of an order-three symmetric
  tensor can exceed its rank by any amount, Zenodo, 2026, doi:10.5281/zenodo.25594955 (Concept DOI: 10.5281/zenodo.25594954).
* S. Krishna, V. Makam, On the tensor rank of the 3 x 3 permanent and determinant, Electron. J. Linear Algebra 37 (2021),
  425-433, doi:10.13001/ela.2021.5107 (Section 3.1, Proposition 3.5, Problem 3.7).
* H. Derksen, V. Makam, Explicit tensors of border rank at least 2d - 2 in K^d x K^d x K^d in arbitrary characteristic,
  Linear and Multilinear Algebra 67 (2019), 2104-2116, doi:10.1080/03081087.2018.1484419 (arXiv:1709.06131v1).
* J. M. Landsberg, Z. Teitler, On the ranks and border ranks of symmetric tensors, Found. Comput. Math. 10 (2010),
  339-366, doi:10.1007/s10208-009-9055-3 (Section 11).
* M. D. Atkinson, S. Lloyd, Bounds on the ranks of some 3-tensors, Linear Algebra Appl. 31 (1980), 19-31,
  doi:10.1016/0024-3795(80)90202-5 (page 20).
* D. G. Glynn, The permanent of a square matrix, European J. Combin. 31 (2010), 1887-1891,
  doi:10.1016/j.ejc.2010.01.010.
* N. Ilten, Z. Teitler, Product ranks of the 3 x 3 determinant and permanent, Canad. Math. Bull. 59 (2016), 311-319,
  doi:10.4153/CMB-2015-076-1.
* M. M. Deza, M. Laurent, Geometry of Cuts and Metrics, Springer, 1997, doi:10.1007/978-3-642-04295-9.
* K. Ye, L.-H. Lim, Fast Structured Matrix Computations: Tensor Rank and Cohn-Umans Method, Found. Comput. Math. 18
  (2018), 45-95, doi:10.1007/s10208-016-9332-x (Section 14 Theorem 10; Section 15 Theorem 11, Proposition 12, Theorem 12).
* A. Conner, H. Huang, J. M. Landsberg, Bad and good news for Strassen's laser method: border rank of perm_3 and strict
  submultiplicativity, Found. Comput. Math. 23 (2023), 2049-2087, doi:10.1007/s10208-022-09579-3 (arXiv:2009.11391v1).
* A. Conner, F. Gesmundo, J. M. Landsberg, E. Ventura, Rank and border rank of Kronecker powers of tensors and Strassen's
  laser method, Comput. Complexity 31 (2022), 1, doi:10.1007/s00037-021-00217-y (arXiv:1909.04785).
* L. de Moura, S. Ullrich, The Lean 4 Theorem Prover and Programming Language, CADE-28, 2021, 625-635,
  doi:10.1007/978-3-030-79876-5_37.
* nanoda_lib, a type checker for Lean 4, https://github.com/ammkrn/nanoda_lib.
