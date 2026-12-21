"""Independent exhaustive verifier for qutrit EAQECCs over F_9 = F_3[w]/(w^2 + w + 2)."""

from __future__ import annotations

import itertools
import json
from pathlib import Path
from typing import Dict, List, Tuple

Elem = Tuple[int, int]  # (a, b) representing a + b*w in F_9 with a, b in {0, 1, 2}
ZERO: Elem = (0, 0)
ONE: Elem = (1, 0)


def decode_u8(val: int) -> Elem:
    if not (0 <= val < 9):
        raise ValueError(f"Invalid F_9 encoding: {val}")
    return (val % 3, val // 3)


def f9_add(x: Elem, y: Elem) -> Elem:
    return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)


def f9_sub(x: Elem, y: Elem) -> Elem:
    return ((x[0] - y[0]) % 3, (x[1] - y[1]) % 3)


def f9_mul(x: Elem, y: Elem) -> Elem:
    # w^2 = 1 + 2*w mod 3 (since w^2 + w + 2 = 0)
    a, b = x
    c, d = y
    return ((a * c + b * d) % 3, (a * d + b * c + 2 * b * d) % 3)


def f9_conj(x: Elem) -> Elem:
    # Frobenius x^3 = x * x * x
    return f9_mul(f9_mul(x, x), x)


def f9_inv(x: Elem) -> Elem:
    if x == ZERO:
        raise ZeroDivisionError("Cannot invert 0 in F_9")
    # x^8 = 1 => x^{-1} = x^7
    cur = ONE
    for _ in range(7):
        cur = f9_mul(cur, x)
    if f9_mul(x, cur) != ONE:
        raise RuntimeError("Inverse check failed")
    return cur


def hermitian_dot(u: List[Elem], v: List[Elem]) -> Elem:
    acc = ZERO
    for a, b in zip(u, v):
        acc = f9_add(acc, f9_mul(a, f9_conj(b)))
    return acc


def rank_f9(mat: List[List[Elem]]) -> int:
    if not mat:
        return 0
    m = len(mat)
    n = len(mat[0])
    a = [row[:] for row in mat]
    r = 0
    for col in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if a[i][col] != ZERO:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv_p = f9_inv(a[r][col])
        for c in range(col, n):
            a[r][c] = f9_mul(a[r][c], inv_p)
        for i in range(m):
            if i != r and a[i][col] != ZERO:
                fac = a[i][col]
                for c in range(col, n):
                    a[i][c] = f9_sub(a[i][c], f9_mul(fac, a[r][c]))
        r += 1
    return r


def hermitian_gram(mat: List[List[Elem]]) -> List[List[Elem]]:
    r = len(mat)
    return [[hermitian_dot(mat[i], mat[j]) for j in range(r)] for i in range(r)]


def elem_to_str(x: Elem) -> str:
    a, b = x
    if b == 0:
        return str(a)
    if a == 0:
        return "w" if b == 1 else "2w"
    w_part = "w" if b == 1 else "2w"
    return f"{a}+{w_part}"


def verify_entry(entry: Dict[str, object]) -> None:
    label = str(entry["label"])
    n = int(entry["n"])  # type: ignore[arg-type]
    rust_kappa = int(entry["kappa"])  # type: ignore[arg-type]
    rust_delta = int(entry["delta"])  # type: ignore[arg-type]
    rust_c = int(entry["c"])  # type: ignore[arg-type]
    prev_lo = int(entry["prev_lo"])  # type: ignore[arg-type]
    prev_hi = int(entry["prev_hi"])  # type: ignore[arg-type]

    g_d_raw: List[List[int]] = entry["g_d"]  # type: ignore[assignment]
    h_c_raw: List[List[int]] = entry["h_c"]  # type: ignore[assignment]

    g_d = [[decode_u8(x) for x in row] for row in g_d_raw]
    h_c = [[decode_u8(x) for x in row] for row in h_c_raw]

    r = len(g_d)
    m = len(h_c)
    assert all(len(row) == n for row in g_d), "G_D column length mismatch"
    assert all(len(row) == n for row in h_c), "H_C column length mismatch"
    assert r + m == n, f"Dimension mismatch: r={r}, m={m}, n={n}"

    # 1. Verify full ranks
    rank_gd = rank_f9(g_d)
    rank_hc = rank_f9(h_c)
    assert rank_gd == r, f"rank(G_D)={rank_gd} != {r}"
    assert rank_hc == m, f"rank(H_C)={rank_hc} != {m}"

    # 2. Verify H_C * G_D^\dagger = 0 (exact Hermitian duality C = D^{\perp_H})
    for i, h_row in enumerate(h_c):
        for j, d_row in enumerate(g_d):
            dot = hermitian_dot(h_row, d_row)
            assert dot == ZERO, f"H_C[{i}] . G_D[{j}]^\dagger = {dot} != 0"

    # 3. Compute c = rank(H_C H_C^\dagger), hull_dim, kappa
    c_val = rank_f9(hermitian_gram(h_c))
    hull_dim = m - c_val
    kappa = n - 2 * m + c_val

    # Cross-check from G_D
    gram_d = hermitian_gram(g_d)
    rank_gram_d = rank_f9(gram_d)
    assert kappa == rank_gram_d, f"kappa={kappa} != rank(G_D G_D^\dagger)={rank_gram_d}"
    assert r - rank_gram_d == hull_dim, "hull_dim cross-check failed"

    # 4. Exhaustive enumeration of ALL 9^r codewords in D = C^{\perp_H}
    all_elems: List[Elem] = [(a, b) for b in range(3) for a in range(3)]
    total_cw = 0
    hull_cw = 0
    d_pure = n + 1
    d_pure_count = 0
    d_impure = n + 1

    for coeffs in itertools.product(all_elems, repeat=r):
        cw = [ZERO] * n
        for row_idx, coeff in enumerate(coeffs):
            if coeff != ZERO:
                row = g_d[row_idx]
                for col in range(n):
                    if row[col] != ZERO:
                        cw[col] = f9_add(cw[col], f9_mul(coeff, row[col]))
        total_cw += 1
        in_hull = all(hermitian_dot(d_row, cw) == ZERO for d_row in g_d)
        if in_hull:
            hull_cw += 1

        wt = sum(1 for x in cw if x != ZERO)
        if wt == 0:
            continue
        if wt < d_pure:
            d_pure = wt
            d_pure_count = 1
        elif wt == d_pure:
            d_pure_count += 1
        if not in_hull and wt < d_impure:
            d_impure = wt

    assert total_cw == 9**r, f"Expected {9**r} codewords, enumerated {total_cw}"
    assert hull_cw == 9**hull_dim, f"Expected {9**hull_dim} hull codewords, got {hull_cw}"

    if kappa == 0:
        assert hull_cw == 9**r, "kappa=0 requires D subset C"
        delta = d_pure
    else:
        delta = d_impure

    assert (kappa, delta, c_val) == (rust_kappa, rust_delta, rust_c), (
        f"Mismatch with Rust: py=({kappa},{delta},{c_val}) vs rust=({rust_kappa},{rust_delta},{rust_c})"
    )
    assert delta > prev_lo, f"Code does not beat prev_lo={prev_lo}: delta={delta}"

    print(
        f"PASS {label:16s} | [[{n:2d}, {kappa}, {delta:2d}; {c_val:2d}]]_3 "
        f"(beats {prev_lo}-{prev_hi}) | rank(H)={rank_hc}, rank(H H^dag)={c_val}, "
        f"hull={hull_dim}, |D|={total_cw}, A_d={d_pure_count}"
    )


def main() -> None:
    path = Path("/working_dir/c_49a6ae31781e0c1f/found_codes.json")
    data: List[Dict[str, object]] = json.loads(path.read_text(encoding="utf-8"))
    print(f"Independently verifying {len(data)} EAQECC candidates from {path.name}...\n")
    for entry in data:
        verify_entry(entry)
    print(f"\nALL {len(data)} CODES PASSED 100% EXHAUSTIVE INDEPENDENT VERIFICATION!")


if __name__ == "__main__":
    main()
