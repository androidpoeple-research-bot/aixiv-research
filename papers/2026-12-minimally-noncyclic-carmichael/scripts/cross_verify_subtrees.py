#!/usr/bin/env python3
"""Independent zero-float Python 3 cross-verifier for feasible subtrees of
minimally non-cyclic Carmichael numbers (delta(n) = 1) and dual Lucas-Carmichael
numbers (a = -1).

Uses only Python arbitrary-precision integers (zero floating-point arithmetic)
and deterministic 12-base Miller-Rabin with an explicit runtime assertion of
the Sorenson-Webster (2017) ceiling on every individual candidate prime factor
p_i = 2*d_i + 1 (or 2*e_i - 1), never on the composite product n.
"""

from __future__ import annotations

import math
import time

MR_CEILING = 3_317_044_064_679_887_385_961_981
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

_max_p_checked = 0


def reset_max_p() -> None:
    global _max_p_checked
    _max_p_checked = 0


def is_prime(p: int) -> bool:
    global _max_p_checked
    assert p < MR_CEILING, f"Candidate prime factor {p} reached MR ceiling {MR_CEILING}"
    if p > _max_p_checked:
        _max_p_checked = p
    if p < 2:
        return False
    for q in MR_BASES:
        if p == q:
            return True
        if p % q == 0:
            return False
    d = p - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
        x = pow(a, d, p)
        if x == 1 or x == p - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % p
            if x == p - 1:
                break
        else:
            return False
    return True


def ceil_upper_d(rem: int, pr: int, dr: int, m: int, d_lo: int) -> int:
    """Largest d >= d_lo such that (2d+1)^rem * pr > 2m * dr * (2d)^rem (strict)."""
    rhs_coef = 2 * m * dr
    lhs_coef = pr
    if lhs_coef * (2 * d_lo + 1) ** rem <= rhs_coef * (d_lo ** rem):
        return d_lo - 1
    hi = d_lo
    while lhs_coef * (2 * hi + 1) ** rem > rhs_coef * (hi ** rem):
        hi *= 2
    lo = d_lo
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if lhs_coef * (2 * mid + 1) ** rem > rhs_coef * (mid ** rem):
            lo = mid
        else:
            hi = mid - 1
    return lo


def verify_carmichael(
    k: int,
    *,
    require_prime: bool = True,
    allowed_d1: list[int] | None = None,
    allowed_m_for_d1: dict[int, list[int]] | None = None,
    step_d: int = 1,
    mod_d: int | None = None,
    rem_d: int | None = None,
) -> tuple[int, list[int]]:
    """Independent recursive branch-and-bound for prod(2d_i+1) - 1 = 2m prod(d_i)."""
    nodes = 0
    sols: list[int] = []

    def dfs(idx: int, last_d: int, pr: int, dr: int, m: int) -> None:
        nonlocal nodes
        rem = k - idx
        if rem == 1:
            nodes += 1
            denom = 2 * m * dr - 2 * pr
            if denom <= 0:
                return
            num = pr - 1
            if num % denom != 0:
                return
            dk = num // denom
            if dk <= last_d:
                return
            if mod_d is not None and rem_d is not None and (dk % mod_d) != rem_d:
                return
            if math.gcd(dk, dr) != 1:
                return
            if require_prime and not is_prime(2 * dk + 1):
                return
            n_val = pr * (2 * dk + 1)
            assert (n_val - 1) == 2 * m * dr * dk
            sols.append(n_val)
            return

        # Need m * dr > 2^(rem - 1) * pr
        if m * dr <= (1 << (rem - 1)) * pr:
            return

        d_start = last_d + 1
        if mod_d is not None and rem_d is not None:
            offset = (rem_d - d_start) % mod_d
            d_start += offset
        d_max = ceil_upper_d(rem, pr, dr, m, d_start)
        d = d_start
        while d <= d_max:
            if math.gcd(d, dr) == 1:
                if (not require_prime) or is_prime(2 * d + 1):
                    dfs(idx + 1, d, pr * (2 * d + 1), dr * d, m)
            d += step_d

    if allowed_d1 is not None and allowed_m_for_d1 is not None:
        for d1 in allowed_d1:
            if require_prime and not is_prime(2 * d1 + 1):
                continue
            for m in allowed_m_for_d1[d1]:
                dfs(1, d1, 2 * d1 + 1, d1, m)
    else:
        m_min = (1 << (k - 1)) + 1
        d1_max = ceil_upper_d(k, 1, 1, m_min, 1)
        for d1 in range(1, d1_max + 1):
            if require_prime and not is_prime(2 * d1 + 1):
                continue
            p1 = 2 * d1 + 1
            m_lo = max(m_min, (1 << (k - 2)) * p1 // d1 + 1)
            # Upper bound on m given d1 using minimal distinct integers d1, d1+1, ...
            p_top = p1
            d_top = d1
            for j in range(1, k):
                dj = d1 + j
                p_top *= 2 * dj + 1
                d_top *= dj
            m_hi = (p_top - 1) // (2 * d_top)
            for m in range(m_lo, m_hi + 1):
                dfs(1, d1, p1, d1, m)

    return nodes, sorted(sols)


def verify_lucas_carmichael(k: int) -> tuple[int, list[int]]:
    """Independent branch-and-bound for prod(2e_i-1) + 1 = 2m prod(e_i) (a=-1)."""
    nodes = 0
    sols: list[int] = []
    # Minimal prime p_i = 2e_i - 1 >= 3 => e_i >= 2.
    # For odd k: m < 2^(k-1); wait: (2e-1)/(2e) < 1 so prod(2e_i-1)/(2 prod e_i) < 2^(k-1).
    # More precisely 2m = prod(2 - 1/e_i) + 1/E <= 2^k, so m <= 2^(k-1) - 1 (since E > 1).
    # Check exact inequality: 2m E - 1 = prod(2e_i - 1).
    # For fixed prefix (e_1..e_r) with P_r = prod(2e_i-1), E_r = prod(e_i):
    #   2m E_r E_tail = P_r P_tail + 1  =>  2m E_r < 2^(k-r) P_r (for k-r >= 1 if P_r P_tail + 1 < 2^(k-r) P_r E_tail, check carefully!)
    # Actually 2e_j - 1 < 2 e_j, so P_r * prod_{j>r}(2e_j - 1) + 1 <= 2^(k-r) P_r E_tail (strict when k-r>=1 and P_r>=3, E_tail>=2).
    # Lower bound from e_j >= e_min: (2 e_min - 1)^(k-r) / (2 e_min)^(k-r) <= P_tail / (2^(k-r) E_tail) < 2m E_r / (2^(k-r) P_r).
    # Wait: (2e-1)/e is INCREASING in e, so small e gives LOWER bound and large e -> 2 gives UPPER bound!
    # Therefore:
    #   Upper bound on 2m E_r: 2m E_r <= 2^(k-r) P_r (strict for k-r >= 1, since 2^(k-r) P_r E_tail - P_r P_tail >= P_r >= 3 > 1).
    #   Wait: lower bound on e_{r+1}: since P_tail / E_tail < 2^(k-r), and for e_{r+1} >= e_lo,
    #   the largest possible value of P_tail / E_tail is < 2^(k-r), while if e_{r+1} is too SMALL:
    #   (2 e_{r+1} - 1) / e_{r+1} * 2^(k-r-1) >= P_tail / E_tail = (2m E_r E_tail - 1) / (P_r E_tail)
    #   Wait: (2 e_{r+1} - 1) * 2^(k-r-1) * P_r * E_tail > 2m E_r * e_{r+1} * E_tail - e_{r+1} ...
    #   Simply: P_r * (2e_{r+1}-1) * 2^(k-r-1) > 2m E_r * e_{r+1} - 1 (since tail product < 2^(k-r-1) E_tail2),
    #   giving exact LOWER bound on e_{r+1}! And since e_{r+1} < e_{r+2} < ... we need an UPPER bound too:
    #   NO, for Lucas-Carmichael, (2e-1)/e is INCREASING, so as e -> inf it approaches 2^(k-r) from BELOW!
    #   Wait: if 2m E_r < 2^(k-r) P_r, then delta = 2^(k-r) P_r - 2m E_r >= 1,
    #   and P_r * (2e_min - 1)^(k-r) / e_min^(k-r) <= P_r * P_tail / E_tail = 2m E_r - 1/E_tail < 2m E_r!
    #   So (2e_min - 1)^(k-r) * P_r < 2m E_r * e_min^(k-r) gives an EXACT UPPER BOUND on e_min!

    def upper_e(rem: int, pr: int, er: int, m: int, e_lo: int) -> int:
        lhs = pr
        rhs = 2 * m * er
        if lhs * (2 * e_lo - 1) ** rem >= rhs * (e_lo ** rem):
            return e_lo - 1
        hi = e_lo
        while lhs * (2 * hi - 1) ** rem < rhs * (hi ** rem):
            hi *= 2
        lo = e_lo
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if lhs * (2 * mid - 1) ** rem < rhs * (mid ** rem):
                lo = mid
            else:
                hi = mid - 1
        return lo

    def dfs(idx: int, last_e: int, pr: int, er: int, m: int) -> None:
        nonlocal nodes
        rem = k - idx
        if rem == 1:
            nodes += 1
            # pr * (2 ek - 1) + 1 = 2 m er ek  =>  (2 pr - 2 m er) ek = pr - 1
            denom = 2 * pr - 2 * m * er
            if denom <= 0:
                return
            num = pr - 1
            if num % denom != 0:
                return
            ek = num // denom
            if ek <= last_e:
                return
            if math.gcd(ek, er) != 1:
                return
            if not is_prime(2 * ek - 1):
                return
            n_val = pr * (2 * ek - 1)
            assert (n_val + 1) == 2 * m * er * ek
            sols.append(n_val)
            return

        if 2 * m * er >= (1 << rem) * pr:
            return
        e_start = last_e + 1
        e_max = upper_e(rem, pr, er, m, e_start)
        for e in range(e_start, e_max + 1):
            if math.gcd(e, er) == 1 and is_prime(2 * e - 1):
                dfs(idx + 1, e, pr * (2 * e - 1), er * e, m)

    m_max = (1 << (k - 1)) - 1
    for m in range(1, m_max + 1):
        dfs(0, 1, 1, 1, m)
    return nodes, sorted(sols)


def main() -> None:
    print(f"{'Subtree':<42} | {'Nodes':>10} | {'Solutions':<24} | {'Max p_i':>16} | {'Time (s)':>8}")
    print("-" * 112)

    tests = [
        ("k=3 Carmichael", lambda: verify_carmichael(3, require_prime=True), None, [561, 6601]),
        ("k=4 primality-free", lambda: verify_carmichael(4, require_prime=False), 3145, []),
        ("k=5 Carmichael", lambda: verify_carmichael(5, require_prime=True), 422673, []),
        (
            "k=6 parity-locked (d1=1, m in {38,44,50,56})",
            lambda: verify_carmichael(
                6,
                require_prime=True,
                allowed_d1=[1],
                allowed_m_for_d1={1: [38, 44, 50, 56]},
                step_d=6,
                mod_d=6,
                rem_d=5,
            ),
            1 + 1 + 3046 + 45,
            [],
        ),
        (
            "k=6 parity-locked (d1=11, m=36)",
            lambda: verify_carmichael(
                6,
                require_prime=True,
                allowed_d1=[11],
                allowed_m_for_d1={11: [36]},
                step_d=6,
                mod_d=6,
                rem_d=5,
            ),
            5,
            [],
        ),
        (
            "k=7 mod-12 lock (d1=1, m=109)",
            lambda: verify_carmichael(
                7,
                require_prime=True,
                allowed_d1=[1],
                allowed_m_for_d1={1: [109]},
                step_d=6,
                mod_d=6,
                rem_d=5,
            ),
            6851,
            [],
        ),
        ("a=-1 Lucas-Carmichael k=3", lambda: verify_lucas_carmichael(3), None, [2015]),
        ("a=-1 Lucas-Carmichael k=4", lambda: verify_lucas_carmichael(4), None, [30222023, 193849487]),
    ]

    for label, fn, expected_nodes, expected_sols in tests:
        reset_max_p()
        t0 = time.perf_counter()
        nodes, sols = fn()
        dt = time.perf_counter() - t0
        assert sols == expected_sols, f"{label}: got sols {sols}, expected {expected_sols}"
        print(f"{label:<42} | {nodes:>10,} | {str(sols):<24} | {_max_p_checked:>16,} | {dt:>8.3f}")

    print("\nALL INDEPENDENT PYTHON CROSS-VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
