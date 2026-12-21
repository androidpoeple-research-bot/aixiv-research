#!/usr/bin/env python3
"""
Solve the O(3)-reduced r=2 (quartic) Lasserre/SOS SDP for the 2D Triangular
Bilinear-Biquadratic (BBQ) Heisenberg Model (arXiv:2605.06784v2, Sec. III.2, Eq. 23):
    h_Delta(S0, S1, S2) = J*(g01 + g12 + g20) + K*(g01^2 + g12^2 + g20^2)
where g_{ab} = S_a . S_b and ||S_a||^2 = 1.

Dual SOS decomposition on a single up-triangle (which partitions all 3N bonds of the
periodic Lx x Ly triangular torus):
    h_Delta(S) - lambda = v_vec(S)^T Q1 v_vec(S) + v_sca(S)^T Q2 v_sca(S)   (mod ||S_a||^2 - 1)
where:
  - v_vec(S) = (S0, S1, S2) in (R^3)^3, Q1 in S^3_+  (degree-2 vector SOS)
  - v_sca(S) = (1, g01, g12, g20) in R^4, Q2 in S^4_+ (degree-4 QUARTIC scalar SOS!)

Solves the dual SOS SDP numerically with Clarabel, projects onto exact rational
Gram matrices (Q1, Q2) satisfying the exact 10-monomial polynomial identity,
computes exact rational LDL^T factorizations (with integer-scaled L_int, D_int),
and exports JSON certificates for independent zero-float Rust Bareiss + Lean 4 verification.
"""

import json
import math
import os
import time
from fractions import Fraction
import numpy as np
from scipy import sparse
import clarabel


def sym_index(n, i, j):
    if i > j:
        i, j = j, i
    return j * (j + 1) // 2 + i


def solve_r2_sos_clarabel(j_val: float, k_val: float):
    """
    Maximize lambda subject to:
      Q1 >= 0 (3x3), Q2 >= 0 (4x4),
      and exact matching of all 10 monomials in (1, g01, g12, g20, g01^2, g12^2, g20^2,
      g01*g12, g12*g20, g20*g01):
        const:   Tr(Q1) + Q2[0,0]           = -lambda
        g01:     2*Q1[0,1] + 2*Q2[0,1]      = J
        g12:     2*Q1[1,2] + 2*Q2[0,2]      = J
        g20:     2*Q1[0,2] + 2*Q2[0,3]      = J
        g01^2:   Q2[1,1]                    = K
        g12^2:   Q2[2,2]                    = K
        g20^2:   Q2[3,3]                    = K
        g01*g12: 2*Q2[1,2]                  = 0
        g12*g20: 2*Q2[2,3]                  = 0
        g20*g01: 2*Q2[1,3]                  = 0
    Variables: x = [lam, svec(Q1) (6), svec(Q2) (10)] -> 17 vars.
    """
    n_q1 = 6   # 3*(3+1)/2
    n_q2 = 10  # 4*(4+1)/2
    n_vars = 1 + n_q1 + n_q2
    s2 = math.sqrt(2.0)

    def idx_q1(i, j):
        return 1 + sym_index(3, i, j)

    def idx_q2(i, j):
        return 1 + n_q1 + sym_index(4, i, j)

    def scale_svec(i, j):
        return 1.0 if i == j else s2

    # Objective: minimize -lam
    P = sparse.csc_matrix((n_vars, n_vars))
    q = np.zeros(n_vars)
    q[0] = -1.0

    rows, cols, vals, b = [], [], [], []
    row = 0

    def add_eq(terms, rhs):
        nonlocal row
        for c, v in terms:
            rows.append(row)
            cols.append(c)
            vals.append(v)
        b.append(rhs)
        row += 1

    # 1. const: lam + Q1[0,0] + Q1[1,1] + Q1[2,2] + Q2[0,0] = 0
    add_eq([(0, 1.0), (idx_q1(0, 0), 1.0), (idx_q1(1, 1), 1.0), (idx_q1(2, 2), 1.0), (idx_q2(0, 0), 1.0)], 0.0)
    # 2. g01: 2*Q1[0,1] + 2*Q2[0,1] = J  (recall svec stores sqrt(2)*Q[i,j] for i!=j)
    add_eq([(idx_q1(0, 1), s2), (idx_q2(0, 1), s2)], j_val)
    # 3. g12: 2*Q1[1,2] + 2*Q2[0,2] = J
    add_eq([(idx_q1(1, 2), s2), (idx_q2(0, 2), s2)], j_val)
    # 4. g20: 2*Q1[0,2] + 2*Q2[0,3] = J
    add_eq([(idx_q1(0, 2), s2), (idx_q2(0, 3), s2)], j_val)
    # 5-7. g_{ab}^2: Q2[1,1]=K, Q2[2,2]=K, Q2[3,3]=K
    add_eq([(idx_q2(1, 1), 1.0)], k_val)
    add_eq([(idx_q2(2, 2), 1.0)], k_val)
    add_eq([(idx_q2(3, 3), 1.0)], k_val)
    # 8-10. cross terms: Q2[1,2]=0, Q2[2,3]=0, Q2[1,3]=0
    add_eq([(idx_q2(1, 2), s2)], 0.0)
    add_eq([(idx_q2(2, 3), s2)], 0.0)
    add_eq([(idx_q2(1, 3), s2)], 0.0)

    n_eq = row

    # PSD cones: s_1 = svec(Q1) in PSD(3), s_2 = svec(Q2) in PSD(4)
    # Clarabel form: A x + s = b, s in K => -I x + s = 0 => s = x in K
    for k_i in range(n_q1):
        rows.append(row)
        cols.append(1 + k_i)
        vals.append(-1.0)
        b.append(0.0)
        row += 1
    for k_i in range(n_q2):
        rows.append(row)
        cols.append(1 + n_q1 + k_i)
        vals.append(-1.0)
        b.append(0.0)
        row += 1

    A = sparse.csc_matrix((vals, (rows, cols)), shape=(row, n_vars))
    b_vec = np.array(b, dtype=float)
    cones = [
        clarabel.ZeroConeT(n_eq),
        clarabel.PSDTriangleConeT(3),
        clarabel.PSDTriangleConeT(4),
    ]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12

    solver = clarabel.DefaultSolver(P, q, A, b_vec, cones, settings)
    t0 = time.perf_counter()
    sol = solver.solve()
    dt_ms = (time.perf_counter() - t0) * 1e3

    x = sol.x
    lam = float(x[0])
    Q1 = np.zeros((3, 3))
    for i in range(3):
        for j in range(i, 3):
            v = x[idx_q1(i, j)] / scale_svec(i, j)
            Q1[i, j] = Q1[j, i] = v
    Q2 = np.zeros((4, 4))
    for i in range(4):
        for j in range(i, 4):
            v = x[idx_q2(i, j)] / scale_svec(i, j)
            Q2[i, j] = Q2[j, i] = v
    return lam, Q1, Q2, dt_ms, str(sol.status)


def rational_ldlt(Q_rat):
    """Exact rational LDL^T with diagonal pivoting for symmetric PSD matrix Q_rat (list of lists of Fraction)."""
    n = len(Q_rat)
    A = [[Q_rat[i][j] for j in range(n)] for i in range(n)]
    L = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    D = [Fraction(0) for _ in range(n)]
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            raise ValueError(f"Negative pivot {piv} at k={k}")
        if piv == 0:
            # Verify entire remaining column/row is identically 0
            for i in range(k, n):
                if A[i][k] != 0 or A[k][i] != 0:
                    raise ValueError(f"Zero pivot with nonzero off-diagonal at ({i},{k})")
            D[k] = Fraction(0)
            L[k][k] = Fraction(1)
            continue
        D[k] = piv
        L[k][k] = Fraction(1)
        for i in range(k + 1, n):
            L[i][k] = A[i][k] / piv
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] -= L[i][k] * D[k] * L[j][k]
    # Verify exact reconstruction Q == L D L^T
    for i in range(n):
        for j in range(n):
            s = sum(L[i][k] * D[k] * L[j][k] for k in range(n))
            assert s == Q_rat[i][j], f"LDL^T mismatch at ({i},{j}): {s} != {Q_rat[i][j]}"
    return L, D


def scale_ldlt_to_int(L, D):
    """
    Given rational L (n x n) and D (len n) with Q = L D L^T, find minimal positive
    integer scale_den such that L_int (integers) and D_int (nonneg integers) satisfy:
      (L_int * diag(D_int) * L_int^T) = scale_den * Q.
    """
    n = len(D)
    # Clear denominators per column of L: col_mult[k] = lcm of denoms in column k of L
    L_int = [[0] * n for _ in range(n)]
    D_scaled = [Fraction(0)] * n
    for k in range(n):
        lcm_k = 1
        for i in range(n):
            lcm_k = math.lcm(lcm_k, L[i][k].denominator)
        for i in range(n):
            val = L[i][k] * lcm_k
            assert val.denominator == 1
            L_int[i][k] = val.numerator
        D_scaled[k] = D[k] / Fraction(lcm_k * lcm_k)
    scale_den = 1
    for k in range(n):
        scale_den = math.lcm(scale_den, D_scaled[k].denominator)
    D_int = []
    for k in range(n):
        val = D_scaled[k] * scale_den
        assert val.denominator == 1 and val.numerator >= 0
        D_int.append(val.numerator)
    return L_int, D_int, scale_den


def rationalize_sym_gram(Q1_num, Q2_num, J: Fraction, K: Fraction):
    """
    Project numerical Clarabel dual (Q1_num, Q2_num) onto exact rational (Q1, Q2)
    preserving S3 triangle symmetry and exact polynomial matching:
      Q1 has diagonal a1, off-diagonal b1
      Q2 has Q2[0,0] = c0, Q2[0,1..3] = c1, Q2[1..3,1..3] = diag(K, K, K)
    From the 10 polynomial identities:
      2*b1 + 2*c1 = J  =>  c1 = J/2 - b1
      Q1 >= 0  <=>  a1 + 2*b1 >= 0 and a1 - b1 >= 0  (min a1 = max(-2*b1, b1))
      Q2 >= 0  <=>  K >= 0 and (K == 0 => c1 == 0, c0 >= 0; K > 0 => c0 >= 3*c1^2/K)
    We round b1 from Clarabel's numerical solution to a clean exact rational (denom <= 1000),
    set c1 = J/2 - b1, a1 = max(-2*b1, b1), c0 = 3*c1^2/K (or 0 if K==0), and verify
    that the resulting exact rational lambda matches Clarabel to < 1e-9!
    """
    b1_num = float((Q1_num[0, 1] + Q1_num[1, 2] + Q1_num[0, 2]) / 3.0)
    b1 = Fraction(b1_num).limit_denominator(1000)
    c1 = J / 2 - b1
    a1 = max(-2 * b1, b1)
    if K == 0:
        c1 = Fraction(0)
        b1 = J / 2
        a1 = max(-2 * b1, b1)
        c0 = Fraction(0)
    else:
        c0 = 3 * c1 * c1 / K

    Q1 = [[a1 if i == j else b1 for j in range(3)] for i in range(3)]
    Q2 = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    Q2[0][0] = c0
    for i in range(1, 4):
        Q2[0][i] = c1
        Q2[i][0] = c1
        Q2[i][i] = K

    lam = -(3 * a1 + c0)
    return lam, Q1, Q2


def main():
    os.makedirs("certs", exist_ok=True)
    cases = [
        ("th_0p0000pi", Fraction(1, 1), Fraction(0, 1)),
        ("th_0p2048pi", Fraction(4, 5), Fraction(3, 5)),
        ("th_0p2866pi_umb", Fraction(96, 1), Fraction(121, 1)),
        ("th_0p2952pi", Fraction(3, 5), Fraction(4, 5)),
        ("th_0p5000pi", Fraction(0, 1), Fraction(1, 1)),
        ("th_0p7048pi", Fraction(-3, 5), Fraction(4, 5)),
        ("th_0p7952pi", Fraction(-4, 5), Fraction(3, 5)),
        ("th_0p8369pi_umb", Fraction(-16, 1), Fraction(9, 1)),
        ("th_0p8743pi", Fraction(-12, 13), Fraction(5, 13)),
        ("th_1p0000pi", Fraction(-1, 1), Fraction(0, 1)),
    ]

    print(f"{'Case':<16} | {'J':>7} {'K':>5} | {'Clarabel LB':>15} | {'Exact Rational LB':>18} | {'Diff':>9} | {'s1':>4} {'s2':>6} | {'SDP ms':>6}")
    print("-" * 100)

    for name, J, K in cases:
        lam_num, Q1_num, Q2_num, dt_ms, status = solve_r2_sos_clarabel(float(J), float(K))
        assert "Solved" in status, f"Clarabel failed on {name}: {status}"
        lam_rat, Q1_rat, Q2_rat = rationalize_sym_gram(Q1_num, Q2_num, J, K)
        diff = abs(lam_num - float(lam_rat))
        assert diff < 1e-8, f"Rationalization gap {diff} too large on {name}"

        L1, D1 = rational_ldlt(Q1_rat)
        L2, D2 = rational_ldlt(Q2_rat)
        L1_int, D1_int, s1 = scale_ldlt_to_int(L1, D1)
        L2_int, D2_int, s2 = scale_ldlt_to_int(L2, D2)

        # Put both blocks on a single common integer denominator S = lcm(s1, s2)
        S = math.lcm(s1, s2)
        m1 = S // s1
        m2 = S // s2
        D1_common = [d * m1 for d in D1_int]
        D2_common = [d * m2 for d in D2_int]

        # Reconstruct integer Q1_int = L1_int diag(D1_common) L1_int^T = S * Q1_rat
        Q1_int = [
            [sum(L1_int[i][k] * D1_common[k] * L1_int[j][k] for k in range(3)) for j in range(3)]
            for i in range(3)
        ]
        Q2_int = [
            [sum(L2_int[i][k] * D2_common[k] * L2_int[j][k] for k in range(4)) for j in range(4)]
            for i in range(4)
        ]

        # Exact integer identity check
        assert (Q1_int[0][0] + Q1_int[1][1] + Q1_int[2][2] + Q2_int[0][0]) * lam_rat.denominator == (-lam_rat.numerator) * S
        assert (2 * Q1_int[0][1] + 2 * Q2_int[0][1]) * J.denominator == J.numerator * S
        assert (2 * Q1_int[1][2] + 2 * Q2_int[0][2]) * J.denominator == J.numerator * S
        assert (2 * Q1_int[0][2] + 2 * Q2_int[0][3]) * J.denominator == J.numerator * S
        for idx_g in (1, 2, 3):
            assert Q2_int[idx_g][idx_g] * K.denominator == K.numerator * S
        assert Q2_int[1][2] == 0 and Q2_int[2][3] == 0 and Q2_int[1][3] == 0

        cert = {
            "name": name,
            "j_num": J.numerator,
            "j_den": J.denominator,
            "k_num": K.numerator,
            "k_den": K.denominator,
            "lam_num": lam_rat.numerator,
            "lam_den": lam_rat.denominator,
            "scale_den": S,
            "L1_int": L1_int,
            "D1_int": D1_common,
            "Q1_int": Q1_int,
            "L2_int": L2_int,
            "D2_int": D2_common,
            "Q2_int": Q2_int,
            "rank_Q1": sum(1 for d in D1_common if d > 0),
            "rank_Q2": sum(1 for d in D2_common if d > 0),
        }
        with open(f"certs/tri_bbq_{name}.json", "w") as f:
            json.dump(cert, f, indent=2)

        print(
            f"{name:<16} | {str(J):>7} {str(K):>5} | {lam_num:+15.10f} | "
            f"{str(lam_rat):>18} | {diff:9.2e} | {s1:>4} {s2:>6} | {dt_ms:6.2f}"
        )


if __name__ == "__main__":
    main()
