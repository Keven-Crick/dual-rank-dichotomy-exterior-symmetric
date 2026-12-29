#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Exact checks for the characteristic-2 border rank of wedge_n and the all-characteristic rank and border-rank
dichotomy of alternating (wedge_n) and hollow symmetric (T_{sym0, n}) tensors.

Python 3.11 or later, standard library only.

    python3 -I -B checks.py       prints the results as JSON; exit code 0 if every check passes

For indices x, y < n and a pair p = (i, j) with i < j:
  wedge_n(x, y, p)     =  1 if (x, y) = (i, j), -1 if (x, y) = (j, i), 0 otherwise;
  T_{sym0, n}(x, y, p) =  1 if (x, y) = (i, j) or (j, i), 0 otherwise.
In characteristic 2, -1 = 1 and wedge_n = T_{sym0, n}.

P01 to P03   Universal constant-degree D = 2 symmetric degeneration over Z[t] of rank binomial(n, 2) + 1:
             gives T_{sym0, n} over Z, F_3, F_5 and wedge_n over F_2 for n = 2 to 12.
P04 to P05   Exact characteristic-2 separation identities for n = 2 to 12:
             wedge_n border-rank drop floor((n^2 + 1)/2) - (binomial(n, 2) + 1) = floor((n + 1)/2) - 1,
             and T_{sym0, n} char-2 rank jump / char-2 rank-border-rank gap = n - 2.
P06 to P09   Closed-form Hamming-weight <= 2 sign-vector rank decomposition of T_{sym0, n} (rank binomial(n, 2) + 1)
             with exact integer cut-matrix inverse C_n S_n = 4 I over Z and denominators dividing 4, checked over
             Q, F_3, and F_5 for n = 2 to 12.
P10          Exhaustive enumeration of all (2^n - 1)^2 nonzero rank-1 matrices over F_2^n for n = 2 to 6,
             confirming none lies in Alt_n(F_2) = Sym_n^0(F_2).
N01 to N10   Ten mutated inputs refused by the exact same checkers (dropped curves, wrong target tensor,
             wrong degree, flipped sign, corrupted entry, dropped sign vector, corrupted denominators).

These are finite-case arithmetic checks. All universal theorems for every n >= 2 and every field are proved
in Lean 4 (lean/). Every calculation uses integers, exact fractions, or prime residues; no floating-point
arithmetic is used anywhere.
"""

import itertools
import json
import sys
from fractions import Fraction


def binomial2(n):
    return n * (n - 1) // 2


def pairs(n):
    return list(itertools.combinations(range(n), 2))


def mod_inv(a, p):
    a %= p
    if a == 0:
        raise ZeroDivisionError(f'0 has no inverse mod {p}')
    return pow(a, p - 2, p)


def build_sym0_deg2_curves(n):
    """Universal Z[t] constant-degree D = 2 Mode-(A, B) symmetric degeneration of rank binomial(n, 2) + 1:
    v_0 = e_0, v_i = e_0 + t e_i (1 <= i < n), v_{ij} = e_0 + t e_i + t e_j (1 <= i < j < n)."""
    curves = []
    c0 = {}
    for j in range(1, n):
        c0[(0, j)] = {1: -1}
    for i in range(1, n):
        for j in range(i + 1, n):
            c0[(i, j)] = {0: 1}
    curves.append(({0: {0: 1}}, c0))
    for i in range(1, n):
        ci = {(0, i): {1: 1}}
        for j in range(1, n):
            if j != i:
                ci[(min(i, j), max(i, j))] = {0: -1}
        curves.append(({0: {0: 1}, i: {1: 1}}, ci))
    for i in range(1, n):
        for j in range(i + 1, n):
            curves.append(({0: {0: 1}, i: {1: 1}, j: {1: 1}}, {(i, j): {0: 1}}))
    return curves


def verify_deg2_border(n, curves, degree=2, mod=None, target_kind='sym0'):
    """Verify sum_k a_k(t) x a_k(t) x c_k(t) == t^degree * T + O(t^(degree + 1)) over Z or F_mod.
    Returns None on success or the first wrong entry as a string."""
    for pi, pj in pairs(n):
        mat = [[[0] * n for _ in range(n)] for _ in range(degree + 1)]
        for a, c in curves:
            cp = c.get((pi, pj))
            if not cp:
                continue
            for dc, vc in cp.items():
                if vc == 0:
                    continue
                for x, ax in a.items():
                    for dx, vx in ax.items():
                        if vx == 0:
                            continue
                        for y, ay in a.items():
                            for dy, vy in ay.items():
                                if vy == 0:
                                    continue
                                d = dc + dx + dy
                                if d <= degree:
                                    mat[d][x][y] += vx * vy * vc
        for d in range(degree + 1):
            for x in range(n):
                for y in range(n):
                    val = mat[d][x][y] if mod is None else (mat[d][x][y] % mod)
                    want = 0
                    if d == degree:
                        if x == pi and y == pj:
                            want = 1
                        elif x == pj and y == pi:
                            want = 1 if target_kind == 'sym0' else (-1 if mod is None else (mod - 1) % mod)
                    if val != want:
                        ring = 'Z' if mod is None else f'F_{mod}'
                        return f'over {ring}, pair {(pi, pj)}, degree {d}, entry {(x, y)}: got {val} instead of {want}'
    return None


def verify_deg2_pair_tail_exact(n, curves):
    """Confirm that for every pair (i, j) with 1 <= i < j < n, the sum has zero O(t^3) tail over Z,
    while for (0, j) the degree-3 tail is exactly e_j x e_j."""
    for pi, pj in pairs(n):
        mat3 = [[0] * n for _ in range(n)]
        for a, c in curves:
            cp = c.get((pi, pj))
            if not cp:
                continue
            for dc, vc in cp.items():
                for x, ax in a.items():
                    for dx, vx in ax.items():
                        for y, ay in a.items():
                            for dy, vy in ay.items():
                                if dc + dx + dy == 3:
                                    mat3[x][y] += vx * vy * vc
        for x in range(n):
            for y in range(n):
                want = 1 if (pi == 0 and x == pj and y == pj) else 0
                if mat3[x][y] != want:
                    return f'degree-3 tail mismatch at pair {(pi, pj)}, entry {(x, y)}: got {mat3[x][y]} instead of {want}'
    return None


def build_sym0_sign_decomp(n):
    """Closed-form Z[1/4] rank-(binomial(n, 2) + 1) weight <= 2 sign-vector decomposition of T_{sym0, n}."""
    vecs = [[1] * n]
    for i in range(1, n):
        vecs.append([(-1 if k == i else 1) for k in range(n)])
    pair_idx = {}
    for i in range(1, n):
        for j in range(i + 1, n):
            pair_idx[(i, j)] = len(vecs)
            vecs.append([(-1 if k in (i, j) else 1) for k in range(n)])
    combos = {}
    for i in range(1, n):
        for j in range(i + 1, n):
            combos[(i, j)] = [
                (0, Fraction(1, 4)),
                (i, Fraction(-1, 4)),
                (j, Fraction(-1, 4)),
                (pair_idx[(i, j)], Fraction(1, 4)),
            ]
    for i in range(1, n):
        terms = [
            (0, Fraction(4 - n, 4)),
            (i, Fraction(n - 4, 4)),
        ]
        for j in range(1, n):
            if j != i:
                terms.append((j, Fraction(1, 4)))
                terms.append((pair_idx[(min(i, j), max(i, j))], Fraction(-1, 4)))
        combos[(0, i)] = terms
    return vecs, combos


def build_cut_matrices(n):
    """Integer matrices (S_n, C_n) of size (binomial(n, 2) + 1) satisfying C_n S_n = 4 I over Z.
    Rows of S_n are the sign vectors w_k; columns are the basis [I_n, {H_p}_{p in Pair n}]."""
    vecs, combos = build_sym0_sign_decomp(n)
    ps = pairs(n)
    m = len(vecs)
    s_mat = [[1] + [vecs[k][a] * vecs[k][b] for (a, b) in ps] for k in range(m)]
    c_pair_rows = {}
    for p in ps:
        row = [0] * m
        for idx, coef in combos[p]:
            val = coef * 4
            need(val.denominator == 1, f'non-integer 4*coef at n={n}, p={p}')
            row[idx] += val.numerator
        c_pair_rows[p] = row
    diag_row = [4 if k == 0 else 0 for k in range(m)]
    for p in ps:
        for k in range(m):
            diag_row[k] -= c_pair_rows[p][k]
    c_mat = [diag_row] + [c_pair_rows[p] for p in ps]
    return s_mat, c_mat


def verify_cut_inverse(s_mat, c_mat):
    """Return None if C_n S_n == 4 I over Z, else the first wrong entry."""
    m = len(s_mat)
    for r in range(m):
        for c in range(m):
            total = sum(c_mat[r][k] * s_mat[k][c] for k in range(m))
            want = 4 if r == c else 0
            if total != want:
                return f'entry {(r, c)}: got {total} instead of {want}'
    return None


def verify_sym0_rank_decomp(n, vecs, combos, mod=None):
    """Verify sum_k coef * (w_k x w_k) == H_p for all p in Pair n over Q or F_mod.
    Returns None on success or the first wrong entry as a string."""
    ps = pairs(n)
    if set(combos.keys()) != set(ps):
        return 'missing pairs in combination map'
    for p in ps:
        terms = combos[p]
        for x in range(n):
            for y in range(n):
                if mod is None:
                    val = Fraction(0)
                    for idx, coef in terms:
                        if idx < 0 or idx >= len(vecs):
                            return f'index out of range: {idx}'
                        val += coef * vecs[idx][x] * vecs[idx][y]
                    want = Fraction(1) if ((x, y) == p or (y, x) == p) else Fraction(0)
                    if val != want:
                        return f'over Q, pair {p}, entry {(x, y)}: got {val} instead of {want}'
                else:
                    val_m = 0
                    for idx, coef in terms:
                        if idx < 0 or idx >= len(vecs):
                            return f'index out of range: {idx}'
                        cm = (coef.numerator * mod_inv(coef.denominator, mod)) % mod
                        val_m = (val_m + cm * vecs[idx][x] * vecs[idx][y]) % mod
                    want_m = 1 if ((x, y) == p or (y, x) == p) else 0
                    if val_m != want_m:
                        return f'over F_{mod}, pair {p}, entry {(x, y)}: got {val_m} instead of {want_m}'
    return None


def check_no_rank1_over_f2(n):
    """Exhaustively confirm no nonzero rank-1 matrix u x v over F_2^n lies in Alt_n(F_2) = Sym_n^0(F_2).
    Returns (ok, nonzero_rank1_checked, zero_diagonal_checked)."""
    total = ((1 << n) - 1) ** 2
    zero_diag = 0
    for um in range(1, 1 << n):
        for vm in range(1, 1 << n):
            if (um & vm) != 0:
                continue
            zero_diag += 1
            sym = True
            for i in range(n):
                ui = (um >> i) & 1
                vi = (vm >> i) & 1
                for j in range(i + 1, n):
                    uj = (um >> j) & 1
                    vj = (vm >> j) & 1
                    if (ui & vj) != (uj & vi):
                        sym = False
                        break
                if not sym:
                    break
            if sym:
                return False, total, zero_diag
    return True, total, zero_diag


def need(ok, what):
    if not ok:
        raise AssertionError(what)


def run_positive(tables):
    for n in range(2, 13):
        curves = build_sym0_deg2_curves(n)
        c2 = binomial2(n)
        c2p1 = c2 + 1
        wedge_br_ne2 = (n * n + 1) // 2
        wedge_ord = c2 + n - 1
        drop = wedge_br_ne2 - c2p1
        jump = wedge_ord - c2p1
        need(len(curves) == c2p1, f'curve count for n = {n}')
        need(verify_deg2_border(n, curves, degree=2, mod=None, target_kind='sym0') is None, f'Z sym0 n={n}')
        need(verify_deg2_border(n, curves, degree=2, mod=2, target_kind='sym0') is None, f'F_2 sym0 n={n}')
        need(verify_deg2_border(n, curves, degree=2, mod=2, target_kind='wedge') is None, f'F_2 wedge n={n}')
        need(verify_deg2_border(n, curves, degree=2, mod=3, target_kind='sym0') is None, f'F_3 sym0 n={n}')
        need(verify_deg2_border(n, curves, degree=2, mod=5, target_kind='sym0') is None, f'F_5 sym0 n={n}')
        need(verify_deg2_pair_tail_exact(n, curves) is None, f'degree-3 tail n={n}')
        need(drop == (n + 1) // 2 - 1, f'wedge border drop formula n={n}')
        need(jump == n - 2, f'sym0 rank jump formula n={n}')
        need((drop > 0) == (n >= 3) and (jump > 0) == (n >= 3), f'strictness threshold n={n}')
        tables['dichotomy'].append(
            {
                'n': n,
                'slices': c2,
                'wedge_rank_all_char': wedge_ord,
                'wedge_border_char_ne2': wedge_br_ne2,
                'wedge_border_char_2': c2p1,
                'wedge_char2_border_drop': drop,
                'wedge_char_ne2_rank_gap': wedge_ord - wedge_br_ne2,
                'sym0_rank_char_ne2': c2p1,
                'sym0_rank_char_2': wedge_ord,
                'sym0_border_all_char': c2p1,
                'sym0_char2_rank_jump': jump,
                'char2_rank_minus_border': jump,
                'deg2_curve_count': c2p1,
                'hypercube_curve_count': 1 << (n - 1),
                'degree': 2,
            }
        )

    for n in range(2, 13):
        vecs, combos = build_sym0_sign_decomp(n)
        c2p1 = binomial2(n) + 1
        need(len(vecs) == c2p1, f'sign vector count for n = {n}')
        denoms = sorted({coef.denominator for ts in combos.values() for _, coef in ts})
        need(set(denoms) <= {1, 2, 4}, f'denominators at n = {n}: {denoms}')
        need(verify_sym0_rank_decomp(n, vecs, combos, mod=None) is None, f'Q sign rank n={n}')
        need(verify_sym0_rank_decomp(n, vecs, combos, mod=3) is None, f'F_3 sign rank n={n}')
        need(verify_sym0_rank_decomp(n, vecs, combos, mod=5) is None, f'F_5 sign rank n={n}')
        s_mat, c_mat = build_cut_matrices(n)
        need(verify_cut_inverse(s_mat, c_mat) is None, f'C_n S_n = 4 I at n={n}')
        tables['cut_inverse'].append(
            {
                'n': n,
                'size': c2p1,
                'denominators': denoms,
                'row0_w0_numerator_over_4': 4 - n,
                'diag_w0_numerator_over_4': c_mat[0][0],
                'cn_sn_eq_4i_over_Z': True,
            }
        )

    for n in range(2, 7):
        ok, total, zero_diag = check_no_rank1_over_f2(n)
        need(ok, f'rank-1 found in Alt_{n}(F_2)')
        tables['no_rank1_f2'].append(
            {
                'n': n,
                'nonzero_rank1_matrices_checked': total,
                'zero_diagonal_rank1_checked': zero_diag,
                'in_alt_or_sym0_count': 0,
            }
        )

    return [
        ('P01', 'over Z: binomial(n, 2) + 1 symmetric D = 2 curves give t^2 T_{sym0, n} + O(t^3) with exact pair tails', [2, 12]),
        ('P02', 'over F_2: the same D = 2 curves give t^2 wedge_n + O(t^3)', [2, 12]),
        ('P03', 'over F_3 and F_5: the same D = 2 curves give t^2 T_{sym0, n} + O(t^3)', [2, 12]),
        ('P04', 'exact char-2 border-rank drop of wedge_n: floor((n^2 + 1)/2) - (binomial(n, 2) + 1) = floor((n + 1)/2) - 1', [2, 12]),
        ('P05', 'exact char-2 rank jump of T_{sym0, n} and char-2 rank-border-rank gap: n - 2', [2, 12]),
        ('P06', 'over Q and Z: weight <= 2 sign vectors give T_{sym0, n} in binomial(n, 2) + 1 products with C_n S_n = 4 I', [2, 12]),
        ('P07', 'over F_3: the same sign-vector decomposition gives T_{sym0, n}', [2, 12]),
        ('P08', 'over F_5: the same sign-vector decomposition gives T_{sym0, n}', [2, 12]),
        ('P09', 'all sign-vector inverse coefficients lie in Z[1/4] (denominators in {1, 2, 4})', [2, 12]),
        ('P10', 'exhaustive over F_2^n: zero nonzero rank-1 matrices lie in Alt_n(F_2) = Sym_n^0(F_2)', [2, 6]),
    ]


def run_controls():
    c3 = build_sym0_deg2_curves(3)
    c4 = build_sym0_deg2_curves(4)
    c5 = build_sym0_deg2_curves(5)
    c4_flip = build_sym0_deg2_curves(4)
    c4_flip[0][1][(0, 1)] = {1: 1}
    c4_corrupt = build_sym0_deg2_curves(4)
    c4_corrupt[4][0][2] = {1: 0}

    v4, cb4 = build_sym0_sign_decomp(4)
    cb4[(1, 2)][0] = (0, Fraction(1, 2))
    v5, cb5 = build_sym0_sign_decomp(5)
    cb5_drop = {p: [(idx, coef) for (idx, coef) in ts if idx < 10] for p, ts in cb5.items()}
    v6, cb6 = build_sym0_sign_decomp(6)
    cb6[(0, 1)][0] = (0, Fraction(3 - 6, 4))

    return [
        ('N01', 'n = 4, over F_2: six of the seven D = 2 curves for wedge_4', verify_deg2_border(4, c4[:6], degree=2, mod=2, target_kind='wedge')),
        ('N02', 'n = 5, over F_2: drop v_0 curve (ten of eleven curves for wedge_5)', verify_deg2_border(5, c5[1:], degree=2, mod=2, target_kind='wedge')),
        ('N03', 'n = 4, over F_3: symmetric D = 2 curves tested against skew-symmetric wedge_4', verify_deg2_border(4, c4, degree=2, mod=3, target_kind='wedge')),
        ('N04', 'n = 3, over Z: symmetric D = 2 curves tested against skew-symmetric wedge_3', verify_deg2_border(3, c3, degree=2, mod=None, target_kind='wedge')),
        ('N05', 'n = 4, over F_2: target degree D = 1 instead of D = 2', verify_deg2_border(4, c4, degree=1, mod=2, target_kind='wedge')),
        ('N06', 'n = 4, over Z: sign of c_0[(0, 1)] flipped from -1 to +1', verify_deg2_border(4, c4_flip, degree=2, mod=None, target_kind='sym0')),
        ('N07', 'n = 4, over F_2: one coordinate of v_{1,2} zeroed', verify_deg2_border(4, c4_corrupt, degree=2, mod=2, target_kind='wedge')),
        ('N08', 'n = 5, over Q: ten of the eleven sign vectors for T_{sym0, 5}', verify_sym0_rank_decomp(5, v5[:10], cb5_drop, mod=None)),
        ('N09', 'n = 4, over Q: coefficient 1/4 replaced by 1/2 in pair (1, 2)', verify_sym0_rank_decomp(4, v4, cb4, mod=None)),
        ('N10', 'n = 6, over F_5: row-0 coefficient (4 - n)/4 replaced by (3 - n)/4 in pair (0, 1)', verify_sym0_rank_decomp(6, v6, cb6, mod=5)),
    ]


def lines(value, depth=0):
    """JSON with one line for each entry of the outer two levels and of every list of records."""
    if isinstance(value, dict) and depth < 2:
        parts, ends = [f'{json.dumps(k)}: {lines(v, depth + 1)}' for k, v in value.items()], '{}'
    elif isinstance(value, list) and value and isinstance(value[0], dict):
        parts, ends = [json.dumps(v) for v in value], '[]'
    else:
        return json.dumps(value)
    gap = '\n' + ' ' * (depth + 1)
    return ends[0] + gap + (',' + gap).join(parts) + '\n' + ' ' * depth + ends[1]


def main():
    tables = {'dichotomy': [], 'cut_inverse': [], 'no_rank1_f2': []}
    positive = [{'id': k, 'what': what, 'n_from_to': n, 'holds': True} for k, what, n in run_positive(tables)]
    negative = [{'id': k, 'kind': 'changed input', 'what': what, 'found': found} for k, what, found in run_controls()]
    refused = sum(c['found'] is not None for c in negative)
    s3, c3 = build_cut_matrices(3)
    s4, c4 = build_cut_matrices(4)
    ok = len(positive) == 10 and refused == len(negative) == 10
    print(
        lines(
            {
                'verdict': 'PASS' if ok else 'FAIL',
                'counts': {
                    'positive': f'{len(positive)}/10',
                    'changed_inputs_refused': f'{refused}/10',
                },
                'positive': positive,
                'controls': negative,
                'cut_examples': {'S_3': s3, 'C_3': c3, 'S_4': s4, 'C_4': c4},
                'tables': tables,
            }
        )
    )
    return 0 if ok else 1


if __name__ == '__main__':
    try:
        sys.exit(main())
    except AssertionError as error:
        print(json.dumps({'verdict': 'FAIL', 'error': str(error)}))
        sys.exit(1)
