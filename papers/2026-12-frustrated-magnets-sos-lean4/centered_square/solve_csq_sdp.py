"""Solve translation-invariant Lasserre/SOS r=1 SDP for the 2D Centered-Square
Antiferromagnetic Heisenberg Model (Paul & Refael 2026, arXiv:2605.06784v2, Sec. III.1),
extract exact rational Gram matrices Q and exact rational LDL^T factorizations,
and export JSON certificates for both Rust Bareiss verification and Lean 4 formalization.
"""

from __future__ import annotations

import json
import math
import os
from fractions import Fraction
from typing import Dict, List, Tuple

import clarabel
import numpy as np
import scipy.sparse as sp


SITES_1X1: List[Tuple[int, int, int]] = [
    (0, 0, 0),  # 0: A_{0,0}
    (1, 0, 0),  # 1: A_{1,0}
    (0, 1, 0),  # 2: A_{0,1}
    (1, 1, 0),  # 3: A_{1,1}
    (0, 0, 1),  # 4: B_{0,0}
]


def canon_bond(s1: Tuple[int, int, int], s2: Tuple[int, int, int]) -> Tuple[int, int, int, int]:
    dx, dy = s2[0] - s1[0], s2[1] - s1[1]
    t1 = (s1[2], s2[2], dx, dy)
    t2 = (s2[2], s1[2], -dx, -dy)
    return t1 if t1 <= t2 else t2


def solve_csq_sdp(j1: float, j2: float) -> Tuple[float, np.ndarray, str]:
    """Solve 5-spin plaquette SOS SDP for per-site energy density lower bound."""
    sites = SITES_1X1
    m = len(sites)
    classes: Dict[Tuple[int, int, int, int], int] = {}
    for i in range(m):
        for j in range(m):
            b = canon_bond(sites[i], sites[j])
            if b not in classes:
                classes[b] = len(classes)

    h_target = {
        canon_bond((0, 0, 0), (1, 0, 0)): j1 / 2.0,
        canon_bond((0, 0, 0), (0, 1, 0)): j1 / 2.0,
        canon_bond((0, 0, 1), (0, 0, 0)): j2 / 2.0,
        canon_bond((0, 0, 1), (1, 0, 0)): j2 / 2.0,
        canon_bond((0, 0, 1), (0, 1, 0)): j2 / 2.0,
        canon_bond((0, 0, 1), (1, 1, 0)): j2 / 2.0,
    }
    self_a = canon_bond((0, 0, 0), (0, 0, 0))
    self_b = canon_bond((0, 0, 1), (0, 0, 1))
    eq_bonds = [b for b in classes if b != self_a and b != self_b]

    svec_len = m * (m + 1) // 2
    sqrt2 = math.sqrt(2.0)

    def svec_idx(r: int, c: int) -> int:
        if r > c:
            r, c = c, r
        return c * (c + 1) // 2 + r

    q = np.zeros(svec_len)
    for i in range(m):
        q[svec_idx(i, i)] = 1.0

    rows: List[int] = []
    cols: List[int] = []
    vals: List[float] = []
    b_eq: List[float] = []
    for row_i, b in enumerate(eq_bonds):
        coeff: Dict[int, float] = {}
        for i in range(m):
            for j in range(m):
                if canon_bond(sites[i], sites[j]) == b:
                    si = svec_idx(i, j)
                    coeff[si] = coeff.get(si, 0.0) + (1.0 if i == j else 1.0 / sqrt2)
        for si, v in coeff.items():
            rows.append(row_i)
            cols.append(si)
            vals.append(v)
        b_eq.append(h_target.get(b, 0.0))

    n_eq = len(eq_bonds)
    for si in range(svec_len):
        rows.append(n_eq + si)
        cols.append(si)
        vals.append(-1.0)

    a_mat = sp.csc_matrix((vals, (rows, cols)), shape=(n_eq + svec_len, svec_len))
    b_vec = np.concatenate([np.array(b_eq), np.zeros(svec_len)])
    p_mat = sp.csc_matrix((svec_len, svec_len))
    cones = [clarabel.ZeroConeT(n_eq), clarabel.PSDTriangleConeT(m)]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(p_mat, q, a_mat, b_vec, cones, settings).solve()

    q_mat = np.zeros((m, m))
    for c in range(m):
        for r in range(c + 1):
            v = float(sol.x[svec_idx(r, c)]) / (1.0 if r == c else sqrt2)
            q_mat[r, c] = q_mat[c, r] = v
    return -float(sol.obj_val), q_mat, str(sol.status)


def exact_rational_ldlt(q_frac: List[List[Fraction]]) -> Tuple[List[List[Fraction]], List[Fraction]]:
    """Compute exact rational pivoted LDL^T: Q = L * diag(D) * L^T with D_k >= 0."""
    n = len(q_frac)
    a = [[q_frac[i][j] for j in range(n)] for i in range(n)]
    l_mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    d_vec = [Fraction(0) for _ in range(n)]
    used = [False] * n

    for k in range(n):
        # Pick largest positive unused diagonal pivot
        piv = -1
        for i in range(n):
            if not used[i] and a[i][i] > 0:
                if piv == -1 or a[i][i] > a[piv][piv]:
                    piv = i
        if piv == -1:
            # Remaining matrix must be identically zero
            for i in range(n):
                for j in range(n):
                    assert a[i][j] == 0, f"Non-PSD remainder at ({i},{j}) = {a[i][j]}"
            break
        used[piv] = True
        d_k = a[piv][piv]
        d_vec[k] = d_k
        for i in range(n):
            l_mat[i][k] = a[i][piv] / d_k
        for i in range(n):
            for j in range(n):
                a[i][j] = a[i][j] - l_mat[i][k] * d_k * l_mat[j][k]

    # Verify exact reconstruction Q == L D L^T
    for i in range(n):
        for j in range(n):
            recon = sum(d_vec[k] * l_mat[i][k] * l_mat[j][k] for k in range(n))
            assert recon == q_frac[i][j], f"LDL^T mismatch at ({i},{j}): {recon} != {q_frac[i][j]}"
    return l_mat, d_vec


def lcm_int(a: int, b: int) -> int:
    return abs(a * b) // math.gcd(a, b)


def main() -> None:
    os.makedirs("artifacts/centered_square/certs", exist_ok=True)
    points = [
        ("0p00", Fraction(0, 1)),
        ("0p50", Fraction(1, 2)),
        ("0p75", Fraction(3, 4)),
        ("1p00", Fraction(1, 1)),
        ("1p20", Fraction(6, 5)),
        ("1p50", Fraction(3, 2)),
        ("1p60", Fraction(8, 5)),
        ("2p00", Fraction(2, 1)),
        ("2p50", Fraction(5, 2)),
    ]

    for tag, j2 in points:
        j1 = Fraction(1, 1)
        sdp_lam, q_float, status = solve_csq_sdp(float(j1), float(j2))
        # Exact rationalization from Clarabel output
        q_frac = [[Fraction(q_float[i, j]).limit_denominator(10_000) for j in range(5)] for i in range(5)]
        # Enforce exact symmetry
        for i in range(5):
            for j in range(i + 1, 5):
                q_frac[j][i] = q_frac[i][j]

        l_frac, d_frac = exact_rational_ldlt(q_frac)

        # Clear denominators so L_int in Z^{5x5}, D_int in Z_{\ge 0}^5, and
        # Q_int = L_int * diag(D_int) * L_int^T = scale_den * Q_frac!
        l_den = 1
        for i in range(5):
            for k in range(5):
                l_den = lcm_int(l_den, l_frac[i][k].denominator)
        l_int = [[int(l_frac[i][k] * l_den) for k in range(5)] for i in range(5)]

        # Now Q_frac = (1 / l_den^2) * sum_k d_frac[k] * L_int[:,k] * L_int[:,k]^T
        d_den = 1
        for k in range(5):
            d_den = lcm_int(d_den, d_frac[k].denominator)
        d_int = [int(d_frac[k] * d_den) for k in range(5)]
        scale_den = (l_den * l_den) * d_den

        # Simplify by common gcd of d_int and scale_den
        g_all = scale_den
        for dk in d_int:
            g_all = math.gcd(g_all, dk)
        if g_all > 1:
            scale_den //= g_all
            d_int = [dk // g_all for dk in d_int]

        # Reconstruct Q_int and verify exact rational trace / lambda
        q_int = [
            [sum(d_int[k] * l_int[i][k] * l_int[j][k] for k in range(5)) for j in range(5)]
            for i in range(5)
        ]
        lam_frac = Fraction(-sum(q_int[i][i] for i in range(5)), scale_den)
        rank = sum(1 for dk in d_int if dk > 0)

        cert = {
            "model": "2D_Centered_Square_Classical_Heisenberg",
            "j1_num": j1.numerator,
            "j1_den": j1.denominator,
            "j2_num": j2.numerator,
            "j2_den": j2.denominator,
            "lambda_num": lam_frac.numerator,
            "lambda_den": lam_frac.denominator,
            "scale_den": scale_den,
            "L_int": l_int,
            "D_int": d_int,
            "Q_int": q_int,
        }
        out_path = f"artifacts/centered_square/certs/csq_J2_{tag}.json"
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(cert, f, indent=2)
        print(
            f"[CSQ] J2={str(j2):4s} | SDP={sdp_lam:+.10f} ({status}) | "
            f"Exact lam={lam_frac} ({float(lam_frac):+.10f}) | rank={rank}/5 | scale_den={scale_den}"
        )


if __name__ == "__main__":
    main()
