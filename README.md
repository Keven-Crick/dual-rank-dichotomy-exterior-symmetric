# Exact Characteristic-2 Border Rank of the Exterior Product Tensor wedge_n and the All-Characteristic Rank Dichotomy of Alternating and Hollow Symmetric Tensors

- **Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205), Independent Researcher)
- **Version:** `1.0.1` · **Date:** December 29, 2026 · **License:** Apache-2.0
- **DOI:** [10.5281/zenodo.25737918](https://doi.org/10.5281/zenodo.25737918) · **Concept DOI:** [10.5281/zenodo.25733615](https://doi.org/10.5281/zenodo.25733615) *(v1.0.1 citation & docs update superseding v1.0.0 `10.5281/zenodo.25733616`; adds Stapleton `doi:10.5281/zenodo.25219672` char-2 `n = 4` lower-bound credit & fixes stale `repro/README.md` inventory row `partial` -> `complete`; zero Lean files, theorems, or verification receipts changed)*
- **Standalone Companion To:** Crick (2026), [10.5281/zenodo.25737912](https://doi.org/10.5281/zenodo.25737912) (Concept DOI: [10.5281/zenodo.25728689](https://doi.org/10.5281/zenodo.25728689)) — **answers Open Problem 1 for every `n >= 2`**
- **Repository:** [https://github.com/Keven-Crick/dual-rank-dichotomy-exterior-symmetric](https://github.com/Keven-Crick/dual-rank-dichotomy-exterior-symmetric)

## Locked Per-Theorem Contribution Classification

- **Theorem A (`DualDichotomy.matrix_space_no_rank1_border_lb`) — Rediscovery + Extension:** Over every field `F` (finite or infinite, arbitrary characteristic), any concise `a x b x m` tensor with `m >= 1` whose slice span contains no nonzero rank-1 matrix `u x v` satisfies `R_bar_F(T) >= m + 1`, specializing to `R_bar_F(wedge_n) >= C(n, 2) + 1`, `R_bar_F(T_{sym0, n}) >= C(n, 2) + 1`, and `R_F(T_{sym0, n}) >= C(n, 2) + 1` for all `n >= 2`. Extends Burgisser-Clausen-Shokrollahi (1997, Exercise 15.14) from `C` to arbitrary fields without algebraic closure via an elementary pure-`F[[t]]` discrete-valuation-ring valuation-normalization and augmented right-kernel `[C' | e_0]` proof in Lean 4.
- **Theorem B (`DualDichotomy.wedge_char2_exact_border_rank_all_n`, `sym0_exact_border_rank_all_fields`, `sym0_border_ub_all_n`) — Original Discovery (for all `n >= 4` in `char F = 2`, and as a universal constant-degree-2 `Z[t]` symmetric degeneration at `n >= 4`) + Rediscovery + Extension / Formalization (at `n = 3` and for `T_{sym0, n}` in `char F != 2`):** Truncating the exponential `{0, t}^{n-1}` hypercube to Hamming weight `<= 2` gives `C(n, 2) + 1` Mode-(A,B) symmetric linear curves over `Z[t]` of constant degree `D = 2` witnessing `R_bar_F(T_{sym0, n}) = C(n, 2) + 1` over every field `F`, and hence `R_bar_F(wedge_n) = C(n, 2) + 1` in `char F = 2` for every `n >= 2`, resolving Open Problem 1 of `doi:10.5281/zenodo.25728690`. At `n = 3`, credits Landsberg-Teitler (2010, Section 11), Derksen-Makam (2019, Lemma 1.13), Krishna-Makam (2021, Section 3.1, Prop. 3.5 and Prob. 3.7), Liu (`hexagon:2611.01116v1`, Section 1, which constructs the 16-point `{0, t}^4` grid specifically for the five-row permanent, extending naturally to `2^{n-1}` points for general `n` and `4` at `n = 3`), Pullagurla (`doi:10.5281/zenodo.25594955`, Concept `25594954`, Prop. 1.4), and Stapleton (`doi:10.5281/zenodo.25222151`); at `n = 4` in `char F = 2`, the lower-bound half `R_bar_{F_2}(wedge_4) >= 7` already follows from M. Drake Stapleton (`doi:10.5281/zenodo.25219672`, Concept `25219671`, December 15, 2026, Theorem 1, Table 1: `ceil(20 / 3) = 7`), while Theorem B supplies the matching `D = 2` `Z[t]` upper bound for all `n >= 4` and Theorem A supplies the sharp lower bound for all `n >= 5`. In `char F != 2`, `R_bar_F(T_{sym0, n}) <= R_F(T_{sym0, n}) = C(n, 2) + 1` already follows from Liu (`hexagon:2611.01113v1`, Theorem 1.2 at `k = 2`).
- **Theorem C1 (`DualDichotomy.sym0_exact_rank_char_ne_two`, `sym0_rank_ub_char_ne_two`) — Rediscovery + Extension / Formalization:** Prominently credits **Yilin Liu (`hexagon:2611.01113v1`, Theorem 1.2 at `k = 2`)** for proving `R_F(M_{n, 2}) = R_F(T_{sym0, n}) = C(n, 2) + 1` for every `n >= 2` and every field with `char F != 2` via sign-vector character interpolation (plus Atkinson-Lloyd 1980 p. 20, Glynn 2010, Ilten-Teitler 2016, Derksen-Makam 2019 Cor. 1.14 for `n = 3`, and Deza-Laurent 1997 for cut-matrix geometry). Adds an explicit closed-form Hamming-weight `<= 2` sign-vector basis `{w_0, w_i, w_{ij}}` in `{+1, -1}^n`, an explicit integer cut-matrix inverse `C_n S_n = 4 I` over `Z` (universal `Z[1/4]` denominators dividing `4`, independent of `n`), and a complete pure-`Init` Lean 4.37.0 proof.
- **Theorem C2 (`DualDichotomy.sym0_exact_rank_char_eq_two`, `wedgeTensor_eq_sym0Tensor_of_charEqTwo`) — Formalization:** For every `n >= 2` and every field `F` with `char F = 2`, `R_F(T_{sym0, n}) = C(n, 2) + n - 1`, an immediate corollary of `T_{sym0, n} = wedge_n` in `char F = 2` together with `R_F(wedge_n) = C(n, 2) + n - 1` (Liu `hexagon:2611.01113v1` Thm. 6.1, Arab `doi:10.5281/zenodo.24876544` Concept `24876543` Thm. 2, Krishna-Makam 2021 Thm. 1.3, and `doi:10.5281/zenodo.25728690`).
- **Theorem D (`DualDichotomy.dual_characteristic_dichotomy_all_n`, jointly with `wedge_all_char_complete`, `sym0_all_char_complete`, `wedge_char_border_gap_nat`, `char2_rank_gap_nat`, and `concrete_dichotomy_QRat_GF3_GF2`) — Composite:** For every `n >= 2` (at `n <= 1`, `Pair(n)` is empty and both tensors vanish identically with rank and border rank `0`): **Original Discovery** for the characteristic-2 (`n >= 4`) linear border-rank drop `ceil(n / 2) - 1 = floor((n + 1) / 2) - 1` of `wedge_n`, the exact characteristic-2 rank-border-rank separation `R - R_bar = n - 2`, and the unified `2 x 4` all-`n` (`n >= 2`), all-characteristic dichotomy synthesis; **Rediscovery + Extension / Formalization** for the constituent ordinary-rank and `char F != 2` legs.
- **Compounding Leverage:** (1) `DualDichotomy.matrix_space_no_rank1_border_lb` is a reusable characteristic-free pure-`F[[t]]` DVR engine establishing `R_bar_F(T) >= m + 1` for any concise rank-1-free matrix space (`m >= 1`) over any finite or infinite field without algebraic closure; (2) truncating `{0, t}^{n-1}` to Hamming weight `<= 2` provides a denominator-free constant-degree-2 `Z[t]` template generalizing toward higher-degree square-free tensors `M_{n, k}` (`k >= 3`) in characteristic `2`.
- **Dated Prior-Art Search Disclaimer (updated 2026-12-29):** No counterpart to Theorem B for `n >= 4` (exact characteristic-2 algebraic border rank `R_bar_F(wedge_n) = R_bar_F(T_{sym0, n}) = C(n, 2) + 1` via a universal constant-degree-2 `Z[t]` degeneration), the exact linear characteristic-2 border-rank drop `ceil(n / 2) - 1` of `wedge_n`, or the exact characteristic-2 separation `n - 2` was found in our dated prior-art search as of December 29, 2026 across arXiv, Crossref, OpenAlex, Zenodo (including targeted Koszul, Smith normal form, and border-rank re-sweeps), Hexagon, and GitHub. MathSciNet, zbMATH, paywalled journal full-text archives, and unindexed private repositories were not exhaustively searched, and no claim of priority is made.

## Main Results: The `2 x 4` All-Characteristic Mirror Dichotomy

For every integer `n >= 2` and every field `F`, consider the canonical alternating exterior product tensor `wedge_n` (slices `E_{i, j} = e_i x e_j - e_j x e_i`; `n = 3`: `det_3`) and the hollow (zero-diagonal) symmetric product tensor `T_{sym0, n}` (slices `H_{i, j} = e_i x e_j + e_j x e_i`; `n = 3`: `perm_3`, equivalently `M_{n, 2}` of Liu 2026). In characteristic `2`, `-1 = 1` so `wedge_n = T_{sym0, n}` identically.

| Tensor (`n >= 2`) | Rank `R_F` (`char F != 2`) | Rank `R_F` (`char F = 2`) | Border rank `R_bar_F` (`char F != 2`) | Border rank `R_bar_F` (`char F = 2`) | Characteristic-2 shift (`> 0` iff `n >= 3`) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `wedge_n` (`det_3`) | `C(n, 2) + n - 1` | `C(n, 2) + n - 1` | `ceil(n^2 / 2) = floor((n^2 + 1) / 2)` | `C(n, 2) + 1` (`D = 2`, `Z[t]`) | `R` invariant; `R_bar` drops by `ceil(n / 2) - 1 = floor((n + 1) / 2) - 1` |
| `T_{sym0, n}` (`perm_3`) | `C(n, 2) + 1` (`Z[1/4]`) | `C(n, 2) + n - 1` | `C(n, 2) + 1` (`D = 2`, `Z[t]`) | `C(n, 2) + 1` (`D = 2`, `Z[t]`) | `R_bar` invariant; `R` jumps by `n - 2` (`= char-2 gap R - R_bar`) |

### Exact Numerical Values (`n = 2..12`)

| `n` | `C(n, 2)` | `R_F(wedge_n)` (all char) = `R_F(T_{sym0,n})` (char 2) | `R_bar_F(wedge_n)` (`char != 2`) | `C(n, 2) + 1` | `wedge_n` char-2 drop | Char-2 gap `n - 2` | Hypercube `2^{n-1}` vs wt `<= 2` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 2 | 1 | 2 | 2 | 2 | 0 | 0 | `2 -> 2` |
| 3 | 3 | 5 | 5 | 4 | 1 | 1 | `4 -> 4` |
| 4 | 6 | 9 | 8 | 7 | 1 | 2 | `8 -> 7` (closes `{7, 8}`) |
| 5 | 10 | 14 | 13 | 11 | 2 | 3 | `16 -> 11` (closes `[10, 13]`) |
| 6 | 15 | 20 | 18 | 16 | 2 | 4 | `32 -> 16` (closes `[14, 19]`) |
| 7 | 21 | 27 | 25 | 22 | 3 | 5 | `64 -> 22` (closes `[19, 26]`) |
| 8 | 28 | 35 | 32 | 29 | 3 | 6 | `128 -> 29` (closes `[24, 34]`) |
| 9 | 36 | 44 | 41 | 37 | 4 | 7 | `256 -> 37` (closes `[30, 43]`) |
| 10 | 45 | 54 | 50 | 46 | 4 | 8 | `512 -> 46` (closes `[37, 53]`) |
| 11 | 55 | 65 | 61 | 56 | 5 | 9 | `1,024 -> 56` (closes `[44, 64]`) |
| 12 | 66 | 77 | 72 | 67 | 5 | 10 | `2,048 -> 67` (closes `[52, 76]`) |

## Anti-Inflation Pure-`Init` Lean 4.37.0 Inventory & Verification Status

To remain completely standalone with zero external dependencies (`packages: []` in `repro/lean/lake-manifest.json`), `repro/lean/` bundles the `6` published `WedgeRank` modules verbatim from companion `doi:10.5281/zenodo.25728690` alongside `3` genuinely new `DualDichotomy` modules plus `Audit.lean` (`10` `.lean` files, `7,486` Lean LOC; `13` files, `7,504` lines, `407,737` bytes total):

- **Imported verbatim from `WedgeRank` (`doi:10.5281/zenodo.25728690`, v1.0.0):** **`169` public theorems** and **`32` private lemmas** across `6` modules (`Field.lean` 100, `LinAlg.lean` 11, `ExactRank.lean` 9, `KoszulBorderLB.lean` 33, `ExactBorderUB.lean` 12, `WedgeRank.lean` 4).
- **Genuinely new in `DualDichotomy`:** **`35` new public theorems** and **`36` new private lemmas** across `3` modules (`DualDichotomy/NoRank1LB.lean` 18/0, `DualDichotomy/Sym0AndChar2.lean` 11/36, `DualDichotomy.lean` 6/0).
- **Grand total audited in `Audit.lean`:** **`204/204` public theorems (`169` imported + `35` new)** and **`68` private lemmas (`32` + `36`)**, zero `sorry`, zero custom axioms, zero `native_decide`, zero `decide` in proofs, zero `unsafe`, standard Lean 4 kernel axioms `{propext, Classical.choice, Quot.sound}` only (`63` zero-axiom theorems).
- **Transparent Mechanization Boundary:** `D = 2`, Mode-(A,B) symmetry `A = B`, `Z[t]` integrality, and `Z[1/4]` denominators are verified properties of the explicit witness definitions (`sym0CurveA`/`sym0CurveC` at `Sym0AndChar2.lean:87, 103, 270`; `sym0SignVec`/`sym0SignC` at `Sym0AndChar2.lean:428, 474, 601`) and `repro/checks.py` (`n = 2..12`) rather than extra quantifiers on `HasBorderRank`/`HasTensorRank`. Full 8-cell UB + LB coverage is proved jointly by `wedge_all_char_complete`, `sym0_all_char_complete`, `dual_characteristic_dichotomy_all_n`, and `concrete_dichotomy_QRat_GF3_GF2`.
- **Verification Runs & Controls:**
  - **Settled Pre-Edit Dual-ISA `--fresh Audit` Reference Runs (`52bc5ecb...`):** `x86_64` (AMD EPYC 7B12: build `21.7 s`, `--fresh` `104.3 s`, total `142.5 s`) and `aarch64` (Arm Cortex-A720/X4: build `34.4 s`, `--fresh` `70.2 s`, total `131.0 s`), byte-identical cross-architecture digest `b3ff2277cc646938...`.
  - **Comment-Only Edits, `x86_64`-Only `lean4export 3.1.0`, and `x86_64`-Only Rust `nanoda`:** `44` comment lines across `7` `.lean` files (`37` syncing `WedgeRank/*` to `10.5281/zenodo.25728690` + `7` hygiene lines in `DualDichotomy/*` and `Audit.lean`) + `1` `lake-manifest.json` package-name fix (`"wedgerank"` -> `"dualdichotomy"`). On `x86_64` only, `lean4export 3.1.0` produced a byte-identical `391,438,190`-byte (`7,314,731`-line) export (`fb2c18f95514e038...`) before and after the edits, and the independent `x86_64`-only Rust type checker `nanoda` verified all `63,634` declarations with `0` type errors.
  - **Settled Dual-ISA Exact-Public-Folder Replays (`x86_64` and `aarch64`, zero pending runs):** Local `x86_64` `verify.py --with-lean` passed on the exact public `repro/lean/` folder (`8220dd15...`, digest `6642d1613e2a46e7...`, build `83.0 s`, `--fresh` `365.8 s` at `nice -n 19` on Intel Xeon E5-1650 v4), and independent read-only (`0555`/`0444`) replays of the exact release `v1.0.0` `repro/` archive settled on both `x86_64` (AMD EPYC 7B12: build `35.2 s`, `--fresh` `233.9 s`, `359.0 s` inner / `359.2 s` outer wall) and `aarch64` (Arm Cortex-A78/A55: build `40.9 s`, `--fresh` `106.0 s`, `196.8 s` inner / `197.0 s` outer wall) with the bit-identical cross-architecture digest `6642d1613e2a46e7...` recorded in `repro/lean_verification_receipt.json` (`replay_of_these_files`: `status: "complete"`, `missing: []`).
  - **Fail-Closed Controls:** `10/10` exact zero-float Python positive checks (`P01`--`P10`), `10/10` mutated Python rejections (`N01`--`N10`, output SHA-256 `b5862965c34a76b2...`), `10/10` accepted Lean twins (`T01`--`T10`), `12/12` mathematically false Lean mutants refused (`M01`--`M10` paired + `M11`--`M12` source proof mutants) = `22/22` genuine fail-closed negative controls, plus `2/2` `leanchecker` tamper probes and `24/24` single-fault damaged-copy refusals in `repro/verify_all.py`.

## Offline Reproduction

The `repro/` directory contains `23` files (`22` listed in `repro/SHA256SUMS` plus `SHA256SUMS`, `572,799` bytes total; `repro/SHA256SUMS` SHA-256 `5c73c41dc43e2e5d...`). All checks run strictly offline on read-only (`0555`/`0444`) copies using Python 3.11+ standard library only (plus Lean 4.37.0 for full kernel replay):

```bash
# Fast offline verification (~1 s; no Lean required; checks manifest, checks.py, Lean AST, source_edits, receipt, 24 controls)
python3 -I -B repro/verify_all.py

# Exact zero-float Python arithmetic checks (prints deterministic JSON)
python3 -I -B repro/checks.py

# Full Lean 4.37.0 build, 204/204 axioms, leanchecker --fresh Audit, 2 tamper probes, 10 twins + 12 false mutants
python3 -I -B repro/verify.py --with-lean

# Full Lean 4.37.0 check pointing to an explicit unpacked release or elan shim directory
python3 -I -B repro/verify.py --with-lean --toolchain /path/to/lean-4.37.0-linux
```

## Repository Contents

- `latex/main.tex`, `latex/references.bib`, `latex/main.pdf` — full self-contained manuscript with inline TikZ figures and `78` live-verified references (`1:1` BibTeX parity).
- `repro/` — offline verification package (`lean/` pure-`Init` Lean 4.37.0 package, `checks.py`, `expected_output.json`, `verify_all.py`, `verify.py`, `lean_mutants.json`, `lean_verification_receipt.json`, `source_edits.json`, `README.md`, `LICENSE`, `SHA256SUMS`).
- `CITATION.cff`, `.zenodo.json`, `README.md`, `LICENSE`, `SHA256SUMS`.
