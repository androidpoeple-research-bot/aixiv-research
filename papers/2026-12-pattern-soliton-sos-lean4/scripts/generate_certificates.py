"""Master certificate generator for:
  - Model 1A: 1D Discrete Swift-Hohenberg (Brazovskii), c=3, gamma=1 (5 r points)
  - Model 1B: 2D Discrete Swift-Hohenberg (Square Lattice), c=4, gamma=1 (5 r points)
  - Model 2:  Discrete phi^4 Kink (Polynomial Frenkel-Kontorova), 3-site Bogomol'nyi SOS (5 kappa points)

Floating-point Clarabel SDP is used ONLY as a candidate generator.
Every output certificate is an EXACT rational polynomial identity and EXACT rational PSD Gram matrix
verified by exact rational LDL^T (and exported for independent zero-float Rust Bareiss and pure-kernel Lean 4 verification).
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize
import sympy as sp_sym
import clarabel


def lcm(a: int, b: int) -> int:
    return abs(a * b) // math.gcd(a, b) if a and b else max(abs(a), abs(b))


def frac_to_pair(f: Fraction) -> list[int]:
    return [int(f.numerator), int(f.denominator)]


def poly_mul(
    p1: dict[tuple[int, ...], Fraction],
    p2: dict[tuple[int, ...], Fraction],
) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = {}
    for m1, v1 in p1.items():
        if v1 == 0:
            continue
        for m2, v2 in p2.items():
            if v2 == 0:
                continue
            m = tuple(a + b for a, b in zip(m1, m2))
            out[m] = out.get(m, Fraction(0)) + v1 * v2
    return {m: v for m, v in out.items() if v != 0}


def exact_ldlt(Q: list[list[Fraction]]) -> tuple[list[Fraction], list[list[Fraction]]] | None:
    """Exact rational LDL^T factorization. Returns (d, L_cols) with all d_k > 0, or None if not PSD."""
    n = len(Q)
    A = [[Q[i][j] for j in range(n)] for i in range(n)]
    d: list[Fraction] = []
    L_cols: list[list[Fraction]] = []
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return None
        if piv == 0:
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    return None
            continue
        col = [Fraction(0)] * k + [A[i][k] / piv for i in range(k, n)]
        d.append(piv)
        L_cols.append(col)
        for i in range(k + 1, n):
            lik = col[i]
            if lik == 0:
                continue
            for j in range(k + 1, n):
                A[i][j] -= lik * A[k][j]
    return d, L_cols


def svec_to_mat(svec: np.ndarray, nb: int) -> np.ndarray:
    Q = np.zeros((nb, nb), dtype=float)
    idx = 0
    for j in range(nb):
        for i in range(j + 1):
            val = svec[idx] if i == j else svec[idx] / np.sqrt(2.0)
            Q[i, j] = val
            Q[j, i] = val
            idx += 1
    return Q


def solve_poly_basis_sos(
    poly_basis: list[dict[tuple[int, ...], Fraction]],
    monos: list[tuple[int, ...]],
    H_exact: dict[tuple[int, ...], Fraction],
    free_effects: list[dict[tuple[int, ...], Fraction]],
    lb_weights: list[float] | None,
    fixed_lb: float | None = None,
) -> tuple[float, list[float], np.ndarray, str]:
    nb = len(poly_basis)
    nf = len(free_effects)
    n_svec = nb * (nb + 1) // 2
    svec_idx = {}
    idx = 0
    for j in range(nb):
        for i in range(j + 1):
            svec_idx[(i, j)] = idx
            idx += 1

    prod_map: dict[tuple[int, ...], list[tuple[int, float]]] = {m: [] for m in monos}
    for a in range(nb):
        for b in range(a, nb):
            p = poly_mul(poly_basis[a], poly_basis[b])
            k = svec_idx[(a, b)]
            mult = 1.0 if a == b else np.sqrt(2.0)
            for m, v in p.items():
                prod_map[m].append((k, float(v) * mult))

    n_vars = 1 + nf + n_svec
    rows, cols, vals, b_eq = [], [], [], []
    zero_mono = tuple(0 for _ in monos[0])

    for r_idx, m in enumerate(monos):
        if lb_weights is None and fixed_lb is None and m == zero_mono:
            rows.append(r_idx); cols.append(0); vals.append(1.0)
        for fk, eff in enumerate(free_effects):
            if m in eff and eff[m] != 0:
                rows.append(r_idx); cols.append(1 + fk); vals.append(float(eff[m]))
        acc: dict[int, float] = {}
        for k, v in prod_map[m]:
            acc[k] = acc.get(k, 0.0) + v
        for k, v in acc.items():
            if abs(v) > 0:
                rows.append(r_idx); cols.append(1 + nf + k); vals.append(v)
        rhs = float(H_exact.get(m, Fraction(0)))
        if lb_weights is None and fixed_lb is not None and m == zero_mono:
            rhs -= fixed_lb
        b_eq.append(rhs)

    n_eq = len(monos)
    if lb_weights is not None and fixed_lb is not None:
        for fk, w in enumerate(lb_weights):
            if w != 0.0:
                rows.append(n_eq); cols.append(1 + fk); vals.append(w)
        b_eq.append(fixed_lb)
        n_eq += 1

    for k in range(n_svec):
        rows.append(n_eq + k); cols.append(1 + nf + k); vals.append(-1.0)
    if fixed_lb is not None:
        for i in range(nb):
            k = svec_idx[(i, i)]
            rows.append(n_eq + k); cols.append(0); vals.append(1.0)
    b_eq.extend([0.0] * n_svec)

    A = sp.csc_matrix((vals, (rows, cols)), shape=(n_eq + n_svec, n_vars))
    b_vec = np.array(b_eq, dtype=float)
    P = sp.csc_matrix((n_vars, n_vars))
    q = np.zeros(n_vars)
    if fixed_lb is not None or lb_weights is None:
        q[0] = -1.0
    else:
        for fk, w in enumerate(lb_weights):
            q[1 + fk] = -w

    cones = [clarabel.ZeroConeT(n_eq), clarabel.PSDTriangleConeT(nb)]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(P, q, A, b_vec, cones, settings).solve()
    free_f = list(sol.x[1:1 + nf])
    Q_f = svec_to_mat(np.array(sol.x[1 + nf:]), nb)
    val = (
        float(sol.x[0])
        if (fixed_lb is not None or lb_weights is None)
        else float(sum(w * f for w, f in zip(lb_weights, free_f)))
    )
    return val, free_f, Q_f, str(sol.status)


def rationalize_orth_proj(
    poly_basis: list[dict[tuple[int, ...], Fraction]],
    monos: list[tuple[int, ...]],
    H_exact: dict[tuple[int, ...], Fraction],
    free_effects: list[dict[tuple[int, ...], Fraction]],
    lb_weights_exact: list[Fraction] | None,
    Q_f: np.ndarray,
    free_f: list[float],
    target_lb: Fraction | None,
    denoms: list[int],
    fix_lb_exact: Fraction | None = None,
):
    nb = len(poly_basis)
    nf = len(free_effects)
    pairs = [(a, b) for a in range(nb) for b in range(a, nb)]
    n_p = len(pairs)
    n_tot = nf + n_p
    zero_mono = tuple(0 for _ in monos[0])
    m_to_r = {m: r for r, m in enumerate(monos)}

    A_rows = [[sp_sym.Rational(0)] * n_tot for _ in range(len(monos))]
    for fk, eff in enumerate(free_effects):
        for m, v in eff.items():
            if m in m_to_r:
                A_rows[m_to_r[m]][fk] += sp_sym.Rational(v.numerator, v.denominator)
    for idx, (a, b) in enumerate(pairs):
        p = poly_mul(poly_basis[a], poly_basis[b])
        mult = Fraction(1) if a == b else Fraction(2)
        for m, v in p.items():
            if m in m_to_r:
                A_rows[m_to_r[m]][nf + idx] += sp_sym.Rational((v * mult).numerator, (v * mult).denominator)

    rhs_vec = []
    for m in monos:
        val = H_exact.get(m, Fraction(0))
        if lb_weights_exact is None and target_lb is not None and m == zero_mono:
            val -= target_lb
        rhs_vec.append(sp_sym.Rational(val.numerator, val.denominator))

    if lb_weights_exact is not None and fix_lb_exact is not None:
        row_lb = [sp_sym.Rational(w.numerator, w.denominator) for w in lb_weights_exact] + [sp_sym.Rational(0)] * n_p
        A_rows.append(row_lb)
        rhs_vec.append(sp_sym.Rational(fix_lb_exact.numerator, fix_lb_exact.denominator))

    A_sym = sp_sym.Matrix(A_rows)
    rhs_sym = sp_sym.Matrix(rhs_vec)
    _, ind_rows = A_sym.T.rref()
    ind_rows = list(ind_rows)
    A_sub = A_sym[ind_rows, :]
    rhs_sub = rhs_sym[ind_rows, :]
    pinv = A_sub.T * (A_sub * A_sub.T).inv()

    z_float = list(free_f) + [float(Q_f[a, b]) for (a, b) in pairs]

    for D in denoms:
        z0 = sp_sym.Matrix([sp_sym.Rational(round(v * D), D) for v in z_float])
        z_exact = z0 + pinv * (rhs_sub - A_sub * z0)
        if A_sym * z_exact != rhs_sym:
            continue

        free_rat = [Fraction(int(z_exact[k].p), int(z_exact[k].q)) for k in range(nf)]
        Q_rat = [[Fraction(0) for _ in range(nb)] for _ in range(nb)]
        for idx, (a, b) in enumerate(pairs):
            v = Fraction(int(z_exact[nf + idx].p), int(z_exact[nf + idx].q))
            Q_rat[a][b] = v
            Q_rat[b][a] = v

        res = exact_ldlt(Q_rat)
        if res is not None:
            d, L_cols = res
            actual_lb = (
                sum(w * f for w, f in zip(lb_weights_exact, free_rat))
                if lb_weights_exact is not None
                else target_lb
            )
            return D, actual_lb, free_rat, Q_rat, d, L_cols
    return None


def ldlt_to_compact_sos(
    poly_basis: list[dict[tuple[int, ...], Fraction]],
    d: list[Fraction],
    L_cols: list[list[Fraction]],
) -> list[dict]:
    """Convert exact LDL^T of Q in `poly_basis` into explicit rational weighted squares:
      sum_k w_k * (P_k(vars))^2, where w_k > 0 is rational and P_k has integer coefficients!
    Wait: we keep Q_rat as primary certificate AND also export exact LDL^T (d_k, L_col_k)
    so BOTH Rust (Bareiss on Q_rat) and Lean 4 (exact rational/integer SOS) can verify!
    """
    terms = []
    for dk, col in zip(d, L_cols):
        # Clear denominator of col to make integer vector v_k, absorbing denom^2 into dk!
        col_den = 1
        for x in col:
            col_den = lcm(col_den, x.denominator)
        v_int = [int(x * col_den) for x in col]
        w_eff = dk / (col_den * col_den)
        # Reduce by gcd of v_int
        g = 0
        for x in v_int:
            g = math.gcd(g, abs(x))
        if g > 1:
            v_int = [x // g for x in v_int]
            w_eff = w_eff * (g * g)
        terms.append({
            "weight": frac_to_pair(w_eff),
            "basis_vec": v_int,
        })
    return terms


def compute_sh1d_upper_bound(r_f: Fraction) -> dict:
    """Compute exact rational upper bound for 1D SH (c=3, gamma=1) via uniform or period-3 pattern."""
    if r_f == Fraction(-1, 5):
        return {"pattern": "uniform", "period": 1, "u": [[0, 1]], "E_UB": [0, 1]}
    if r_f == Fraction(2):
        return {"pattern": "period-3", "period": 3, "u": [[2, 1], [-1, 1], [-1, 1]], "E_UB": [-7, 6]}

    # Optimize period-3 (a, b, b)
    r_val = float(r_f)
    def obj(p):
        a, b = p
        lap = a + 2.0 * b
        ea = 0.5 * lap**2 - 0.5 * r_val * a**2 - (1.0 / 3.0) * a**3 + 0.25 * a**4
        eb = 0.5 * lap**2 - 0.5 * r_val * b**2 - (1.0 / 3.0) * b**3 + 0.25 * b**4
        return (ea + 2.0 * eb) / 3.0

    res = minimize(obj, [1.5, -0.7], method="BFGS", tol=1e-13)
    a_r = Fraction(round(res.x[0] * 10000), 10000)
    b_r = Fraction(round(res.x[1] * 10000), 10000)
    lap = a_r + 2 * b_r
    ea = Fraction(1, 2) * lap**2 - Fraction(1, 2) * r_f * a_r**2 - Fraction(1, 3) * a_r**3 + Fraction(1, 4) * a_r**4
    eb = Fraction(1, 2) * lap**2 - Fraction(1, 2) * r_f * b_r**2 - Fraction(1, 3) * b_r**3 + Fraction(1, 4) * b_r**4
    e_ub = (ea + 2 * eb) / 3
    return {
        "pattern": "period-3",
        "period": 3,
        "u": [frac_to_pair(a_r), frac_to_pair(b_r), frac_to_pair(b_r)],
        "E_UB": frac_to_pair(e_ub),
    }


def compute_sh2d_upper_bound(r_f: Fraction) -> dict:
    """Compute exact rational upper bound for 2D SH (c=4, gamma=1): uniform, 4x4 dimer-spot, or 2x1 stripe."""
    if r_f == Fraction(-1, 4):
        return {"pattern": "uniform", "a": [0, 1], "b": [0, 1], "E_UB": [0, 1]}

    r_val = float(r_f)
    # Dimer-spot: 1/4 a, 3/4 b, lap = a + 3b
    def obj_d(p):
        a, b = p
        lap = a + 3.0 * b
        ea = 0.5 * lap**2 - 0.5 * r_val * a**2 - (1.0 / 3.0) * a**3 + 0.25 * a**4
        eb = 0.5 * lap**2 - 0.5 * r_val * b**2 - (1.0 / 3.0) * b**3 + 0.25 * b**4
        return 0.25 * ea + 0.75 * eb

    # Stripe: 1/2 a, 1/2 b, lap = 2a + 2b
    def obj_s(p):
        a, b = p
        lap = 2.0 * a + 2.0 * b
        ea = 0.5 * lap**2 - 0.5 * r_val * a**2 - (1.0 / 3.0) * a**3 + 0.25 * a**4
        eb = 0.5 * lap**2 - 0.5 * r_val * b**2 - (1.0 / 3.0) * b**3 + 0.25 * b**4
        return 0.5 * ea + 0.5 * eb

    rd = minimize(obj_d, [1.5, -0.5], method="BFGS", tol=1e-13)
    rs = minimize(obj_s, [1.5, -1.5], method="BFGS", tol=1e-13)
    if rd.fun <= rs.fun:
        pat = "dimer-spot-4x4"
        a_r = Fraction(round(rd.x[0] * 10000), 10000)
        b_r = Fraction(round(rd.x[1] * 10000), 10000)
        lap = a_r + 3 * b_r
        ea = Fraction(1, 2) * lap**2 - Fraction(1, 2) * r_f * a_r**2 - Fraction(1, 3) * a_r**3 + Fraction(1, 4) * a_r**4
        eb = Fraction(1, 2) * lap**2 - Fraction(1, 2) * r_f * b_r**2 - Fraction(1, 3) * b_r**3 + Fraction(1, 4) * b_r**4
        e_ub = Fraction(1, 4) * ea + Fraction(3, 4) * eb
    else:
        pat = "stripe-2x1"
        a_r = Fraction(round(rs.x[0] * 10000), 10000)
        b_r = Fraction(round(rs.x[1] * 10000), 10000)
        lap = 2 * a_r + 2 * b_r
        ea = Fraction(1, 2) * lap**2 - Fraction(1, 2) * r_f * a_r**2 - Fraction(1, 3) * a_r**3 + Fraction(1, 4) * a_r**4
        eb = Fraction(1, 2) * lap**2 - Fraction(1, 2) * r_f * b_r**2 - Fraction(1, 3) * b_r**3 + Fraction(1, 4) * b_r**4
        e_ub = Fraction(1, 2) * ea + Fraction(1, 2) * eb
    return {"pattern": pat, "a": frac_to_pair(a_r), "b": frac_to_pair(b_r), "E_UB": frac_to_pair(e_ub)}


def compute_kink_upper_bounds(kappa_f: Fraction, L_half: int = 16) -> dict:
    """Compute exact rational upper bounds for site-centered and bond-centered discrete phi^4 kinks."""
    kv = float(kappa_f)

    def eval_exact_chain(u_rat: list[Fraction]) -> Fraction:
        total = Fraction(0)
        for j in range(len(u_rat) - 1):
            total += (kappa_f / 2) * (u_rat[j + 1] - u_rat[j]) ** 2
        for j in range(1, len(u_rat) - 1):
            total += Fraction(1, 4) * (u_rat[j] ** 2 - 1) ** 2
        return total

    def opt_kink(n_int: int) -> tuple[list[Fraction], Fraction]:
        def e_and_g(u_int):
            u = np.concatenate(([-1.0], u_int, [1.0]))
            diff = u[1:] - u[:-1]
            e = 0.5 * kv * np.sum(diff**2) + 0.25 * np.sum((u_int**2 - 1.0) ** 2)
            g = kv * (2.0 * u_int - u[:-2] - u[2:]) + u_int * (u_int**2 - 1.0)
            return float(e), g

        x0 = np.tanh((np.arange(1, n_int + 1) - (n_int + 1) / 2.0) / np.sqrt(2.0 * kv))
        res = minimize(e_and_g, x0, jac=True, method="BFGS", tol=1e-13)
        # Round antisymmetrically to denominator 10000
        u_int_r = [Fraction(round(float(x) * 10000), 10000) for x in res.x]
        u_full = [Fraction(-1)] + u_int_r + [Fraction(1)]
        return u_full, eval_exact_chain(u_full)

    # Site-centered: odd number of interior sites (middle site = 0)
    u_site, e_site = opt_kink(2 * L_half + 1)
    # Bond-centered: even number of interior sites
    u_bond, e_bond = opt_kink(2 * L_half)
    return {
        "E_site_UB": frac_to_pair(e_site),
        "E_bond_UB": frac_to_pair(e_bond),
        "E_site_float": float(e_site),
        "E_bond_float": float(e_bond),
        "E_continuum_float": (4.0 / 3.0) * math.sqrt(kv / 2.0),
        "u_site_profile": [frac_to_pair(x) for x in u_site],
        "u_bond_profile": [frac_to_pair(x) for x in u_bond],
    }


def generate_sh2d_decoupled_cert(r_f: Fraction, lam_f: Fraction, e_lb_f: Fraction) -> dict:
    """Certify 2D Discrete Swift-Hohenberg (c=4, gamma=1) via exact Legendre-shift + univariate quartic SOS:
      P(u) = (1/4) u^4 - (1/3) u^3 - (r/2) u^2 - 4*lam*u - (lam^2/2 + E_LB) = m(u)^T Q m(u), Q >= 0,
    where m(u) = [1, u, u^2].
    """
    # P(u) = c0 + c1*u + c2*u^2 + c3*u^3 + c4*u^4
    c4 = Fraction(1, 4)
    c3 = Fraction(-1, 3)
    c2 = -r_f / 2
    c1 = -4 * lam_f
    c0 = -(lam_f**2) / 2 - e_lb_f
    # For a 3x3 Gram matrix Q for [1, u, u^2]:
    # Q00 = c0, 2*Q01 = c1, Q11 + 2*Q02 = c2, 2*Q12 = c3, Q22 = c4.
    # Free parameter: q02 = Q02 (so Q11 = c2 - 2*q02).
    # We choose q02 to maximize min eigenvalue of Q (or exact midpoint of feasible interval)!
    # Simply solve a tiny 3x3 SDP or scan q02!
    # For Q to be PSD: Q22 = 1/4 > 0; Schur complement wrt Q22:
    #   S = [[c0 - 4*q02^2, c1/2 - 4*q02*(c3/2)], [..., c2 - 2*q02 - 4*(c3/2)^2]]
    #   S11 = c2 - 2*q02 - c3^2 = c2 - 1/9 - 2*q02
    #   det(S) >= 0 is a cubic/quadratic in q02! Let's scan q02 on a fine grid and pick clean rational!
    best_q02 = None
    best_me = -1e9
    for num in range(-10000, 10001):
        q02 = Fraction(num, 2000)
        Q = np.array([
            [float(c0), float(c1 / 2), float(q02)],
            [float(c1 / 2), float(c2 - 2 * q02), float(c3 / 2)],
            [float(q02), float(c3 / 2), float(c4)],
        ])
        me = float(np.min(np.linalg.eigvalsh(Q)))
        if me > best_me:
            best_me = me
            best_q02 = q02
    assert best_q02 is not None and best_me >= -1e-12, f"Failed 2D cert for r={r_f}: best_me={best_me}"
    # If r = -1/4 and e_lb = 0, lam = 0: c0=0, c1=0 -> q02 = 0 gives Q = diag(0, 1/8, 1/4) with Q12=-1/6 -> exact PSD!
    if r_f == Fraction(-1, 4) and lam_f == 0 and e_lb_f == 0:
        best_q02 = Fraction(0)
    Q_rat = [
        [c0, c1 / 2, best_q02],
        [c1 / 2, c2 - 2 * best_q02, c3 / 2],
        [best_q02, c3 / 2, c4],
    ]
    res = exact_ldlt(Q_rat)
    assert res is not None, f"Exact LDL^T failed for 2D SH r={r_f}"
    d, L_cols = res
    basis_1d = [{(0,): Fraction(1)}, {(1,): Fraction(1)}, {(2,): Fraction(1)}]
    sos_terms = ldlt_to_compact_sos(basis_1d, d, L_cols)
    ub = compute_sh2d_upper_bound(r_f)
    return {
        "name": f"sh2d_r_{str(r_f).replace('/', '_')}",
        "r": frac_to_pair(r_f),
        "c": [4, 1],
        "gamma": [1, 1],
        "lambda": frac_to_pair(lam_f),
        "E_LB": frac_to_pair(e_lb_f),
        "E_LB_float": float(e_lb_f),
        "Q_3x3": [[frac_to_pair(x) for x in row] for row in Q_rat],
        "sos_terms": sos_terms,
        "upper_bound": ub,
    }


def main():
    out_dir = Path("/working_dir/c_3cb36ade0bd370f3/batch_sweep/nlin_ps_pattern_soliton/certificates")
    out_dir.mkdir(parents=True, exist_ok=True)

    monos3 = [(i, j, k) for d in range(5) for i in range(d + 1) for j in range(d + 1 - i) for k in [d - i - j]]
    basis3_std = [{m: Fraction(1)} for m in [(i, j, k) for d in range(3) for i in range(d + 1) for j in range(d + 1 - i) for k in [d - i - j]]]
    t_monos = [(i, j) for d in range(1, 5) for i in range(d + 1) for j in [d - i]]
    free_eff_sh1d = [{(a, b, 0): Fraction(1), (0, a, b): Fraction(-1)} for (a, b) in t_monos]

    # ==========================================================
    # MODEL 1A: 1D Discrete Swift-Hohenberg (c=3, gamma=1)
    # ==========================================================
    print("=== GENERATING MODEL 1A: 1D DISCRETE SWIFT-HOHENBERG (c=3, gamma=1) ===")
    sh1d_certs = []
    sh_r2_basis = [
        {(1, 0, 0): Fraction(1), (0, 1, 0): Fraction(1), (0, 0, 1): Fraction(1)},
        {(2, 0, 0): Fraction(1), (1, 0, 0): Fraction(-1), (0, 0, 0): Fraction(-2)},
        {(0, 2, 0): Fraction(1), (0, 1, 0): Fraction(-1), (0, 0, 0): Fraction(-2)},
        {(0, 0, 2): Fraction(1), (0, 0, 1): Fraction(-1), (0, 0, 0): Fraction(-2)},
        {(1, 1, 0): Fraction(1), (1, 0, 0): Fraction(1), (0, 1, 0): Fraction(1), (0, 0, 0): Fraction(1)},
        {(0, 1, 1): Fraction(1), (0, 1, 0): Fraction(1), (0, 0, 1): Fraction(1), (0, 0, 0): Fraction(1)},
        {(1, 0, 1): Fraction(1), (1, 0, 0): Fraction(1), (0, 0, 1): Fraction(1), (0, 0, 0): Fraction(1)},
    ]

    sh1d_specs = [
        (Fraction(-1, 5), "facial_zero", Fraction(0)),
        (Fraction(0), "full", Fraction(-1, 125)),       # -0.008 vs opt -0.007380
        (Fraction(1, 2), "full", Fraction(-27, 200)),   # -0.134 vs opt -0.133617
        (Fraction(1), "full", Fraction(-3, 8)),     # -0.374 vs opt -0.373248
        (Fraction(2), "facial_r2", Fraction(-7, 6)),    # EXACT -7/6!
    ]

    for r_f, mode, target_lb in sh1d_specs:
        H = {m: Fraction(0) for m in monos3}
        lin = {(1, 0, 0): Fraction(1), (0, 1, 0): Fraction(1), (0, 0, 1): Fraction(1)}
        for m1, v1 in lin.items():
            for m2, v2 in lin.items():
                m = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2])
                H[m] += Fraction(1, 2) * v1 * v2
        H[(0, 2, 0)] += -Fraction(1, 2) * r_f
        H[(0, 3, 0)] += -Fraction(1, 3)
        H[(0, 4, 0)] += Fraction(1, 4)

        if mode == "facial_zero":
            b_use = basis3_std[1:]
            m_use = [m for m in monos3 if sum(m) >= 2]
            t_use = [tm for tm in t_monos if sum(tm) >= 2]
            fe_use = [eff for tm, eff in zip(t_monos, free_eff_sh1d) if sum(tm) >= 2]
        elif mode == "facial_r2":
            b_use = sh_r2_basis
            m_use = monos3
            t_use = t_monos
            fe_use = free_eff_sh1d
        else:
            b_use = basis3_std
            m_use = monos3
            t_use = t_monos
            fe_use = free_eff_sh1d

        t_val, free_f, Q_f, _ = solve_poly_basis_sos(b_use, m_use, H, fe_use, None, fixed_lb=float(target_lb))
        res = rationalize_orth_proj(
            b_use, m_use, H, fe_use, None, Q_f, free_f, target_lb,
            [6, 12, 24, 60, 120, 240, 500, 1000, 2000, 5000]
        )
        assert res is not None, f"Failed 1D SH r={r_f} (min_eig={t_val})"
        D, actual_lb, free_rat, Q_rat, d, L_cols = res
        sos_terms = ldlt_to_compact_sos(b_use, d, L_cols)
        ub = compute_sh1d_upper_bound(r_f)
        print(f"  r={str(r_f):5s} | E_LB={str(actual_lb):9s} ({float(actual_lb):10.6f}) | E_UB={ub['E_UB'][0]/ub['E_UB'][1]:10.6f} | rank={len(d)} | D={D}")
        sh1d_certs.append({
            "name": f"sh1d_r_{str(r_f).replace('/', '_')}",
            "r": frac_to_pair(r_f),
            "c": [3, 1],
            "gamma": [1, 1],
            "mode": mode,
            "E_LB": frac_to_pair(actual_lb),
            "E_LB_float": float(actual_lb),
            "basis_polys": [
                [[list(m), frac_to_pair(v)] for m, v in sorted(p.items())]
                for p in b_use
            ],
            "t_monos": [list(tm) for tm in t_use],
            "t_coeffs": [frac_to_pair(x) for x in free_rat],
            "Q": [[frac_to_pair(x) for x in row] for row in Q_rat],
            "sos_terms": sos_terms,
            "upper_bound": ub,
        })

    # ==========================================================
    # MODEL 1B: 2D Discrete Swift-Hohenberg (c=4, gamma=1)
    # ==========================================================
    print("\n=== GENERATING MODEL 1B: 2D DISCRETE SWIFT-HOHENBERG (c=4, gamma=1) ===")
    sh2d_specs = [
        (Fraction(-1, 4), Fraction(0), Fraction(0)),            # EXACT uniform 0!
        (Fraction(0), Fraction(-1, 50), Fraction(-3, 200)),     # -0.014 vs dimer -0.011992
        (Fraction(1, 2), Fraction(-3, 50), Fraction(-134, 1000)),  # -0.134 vs dimer -0.119012
        (Fraction(2), Fraction(-37, 200), Fraction(-251, 200)),  # -1.254 vs stripe -1.107956
        (Fraction(4), Fraction(-7, 20), Fraction(-227, 50)),    # -4.525 vs stripe -4.350766
    ]
    sh2d_certs = []
    for r_f, lam_f, lb_f in sh2d_specs:
        cert = generate_sh2d_decoupled_cert(r_f, lam_f, lb_f)
        ub_val = cert["upper_bound"]["E_UB"][0] / cert["upper_bound"]["E_UB"][1]
        print(f"  r={str(r_f):5s} | lam={str(lam_f):7s} | E_LB={str(lb_f):10s} ({float(lb_f):10.6f}) | E_UB={ub_val:10.6f} ({cert['upper_bound']['pattern']})")
        sh2d_certs.append(cert)

    # ==========================================================
    # MODEL 2: Discrete phi^4 Kink (3-site Bogomol'nyi SOS)
    # ==========================================================
    print("\n=== GENERATING MODEL 2: DISCRETE PHI^4 KINK (3-SITE BOGOMOL'NYI SOS) ===")
    kink_basis = [
        {(0, 1, 0): Fraction(1), (1, 0, 0): Fraction(-1)},
        {(0, 0, 1): Fraction(1), (0, 1, 0): Fraction(-1)},
        {(2, 0, 0): Fraction(1), (0, 0, 0): Fraction(-1)},
        {(0, 2, 0): Fraction(1), (0, 0, 0): Fraction(-1)},
        {(0, 0, 2): Fraction(1), (0, 0, 0): Fraction(-1)},
        {(1, 1, 0): Fraction(1), (0, 0, 0): Fraction(-1)},
        {(0, 1, 1): Fraction(1), (0, 0, 0): Fraction(-1)},
        {(1, 0, 1): Fraction(1), (0, 0, 0): Fraction(-1)},
    ]
    w_monos = [(i, j) for d in [1, 3] for i in range(d + 1) for j in [d - i]]
    free_eff_kink = [{(0, a, b): Fraction(1), (a, b, 0): Fraction(-1)} for (a, b) in w_monos]
    lb_w_f = [2.0] * len(w_monos)
    lb_w_e = [Fraction(2)] * len(w_monos)

    kink_specs = [
        (Fraction(1, 4), Fraction(73, 200)),     # 0.365
        (Fraction(1, 2), Fraction(589, 1000)),   # 0.589
        (Fraction(1), Fraction(891, 1000)),      # 0.891
        (Fraction(2), Fraction(13, 10)),         # 1.300
        (Fraction(4), Fraction(1863, 1000)),     # 1.863
    ]
    kink_certs = []
    for kappa_f, target_lb in kink_specs:
        H = {m: Fraction(0) for m in monos3}
        H[(2, 0, 0)] += kappa_f / 4
        H[(1, 1, 0)] += -kappa_f / 2
        H[(0, 2, 0)] += kappa_f / 2
        H[(0, 1, 1)] += -kappa_f / 2
        H[(0, 0, 2)] += kappa_f / 4
        for pos in [(4, 0, 0), (0, 4, 0), (0, 0, 4)]:
            H[pos] += Fraction(1, 12)
        for pos in [(2, 0, 0), (0, 2, 0), (0, 0, 2)]:
            H[pos] += Fraction(-2, 12)
        H[(0, 0, 0)] += Fraction(3, 12)

        t_val, free_f, Q_f, _ = solve_poly_basis_sos(kink_basis, monos3, H, free_eff_kink, lb_w_f, fixed_lb=float(target_lb))
        res = rationalize_orth_proj(
            kink_basis, monos3, H, free_eff_kink, lb_w_e, Q_f, free_f, None,
            [24, 60, 120, 240, 500, 1000, 2000, 5000],
            fix_lb_exact=target_lb,
        )
        assert res is not None, f"Failed kink kappa={kappa_f} (min_eig={t_val})"
        D, actual_lb, free_rat, Q_rat, d, L_cols = res
        assert actual_lb == target_lb
        sos_terms = ldlt_to_compact_sos(kink_basis, d, L_cols)
        ub = compute_kink_upper_bounds(kappa_f)
        pct = 100.0 * float(actual_lb) / ub["E_site_float"]
        print(
            f"  kappa={str(kappa_f):4s} | E_LB={str(actual_lb):10s} ({float(actual_lb):.6f}) "
            f"| E_site={ub['E_site_float']:.6f} ({pct:.2f}%) | E_bond={ub['E_bond_float']:.6f} "
            f"| E_cont={ub['E_continuum_float']:.6f} | D={D}"
        )
        kink_certs.append({
            "name": f"kink_kappa_{str(kappa_f).replace('/', '_')}",
            "kappa": frac_to_pair(kappa_f),
            "E_LB": frac_to_pair(actual_lb),
            "E_LB_float": float(actual_lb),
            "basis_polys": [
                [[list(m), frac_to_pair(v)] for m, v in sorted(p.items())]
                for p in kink_basis
            ],
            "w_monos": [list(wm) for wm in w_monos],
            "w_coeffs": [frac_to_pair(x) for x in free_rat],
            "Q": [[frac_to_pair(x) for x in row] for row in Q_rat],
            "sos_terms": sos_terms,
            "upper_bound": ub,
        })

    payload = {
        "sh1d": sh1d_certs,
        "sh2d": sh2d_certs,
        "phi4_kink": kink_certs,
    }
    out_path = out_dir / "certificates.json"
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"\nSaved all 15 exact rational SOS certificates to {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
