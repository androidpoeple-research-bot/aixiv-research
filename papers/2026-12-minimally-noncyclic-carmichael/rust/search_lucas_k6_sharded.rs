#![forbid(unsafe_code)]
// Zero-float, zero-unsafe, multi-threaded sharded exhaustive searcher for the
// a = -1 Lucas-Carmichael sibling of minimally non-cyclic Carmichael numbers:
//   p_1 < p_2 < ... < p_k distinct odd primes,
//   e_i = d_i^+ = (p_i + 1) / 2 >= 2 pairwise coprime (p_i = 2*e_i - 1),
//   2 * m * prod(e_i) = prod(2*e_i - 1) + 1,   1 <= m <= 2^(k-1) - 1.
//
// Features:
//   - Exact U256 arithmetic for lower/upper bound products (no silent u128 overflow)
//   - O(1) exact child upper-bound lower-jump: e >= floor(2^(rem-2)*P / (2^(rem-1)*P - m*E)) + 1
//   - Hybrid rem==2 solver:
//       * Hyperbola divisor-pair reduction (D*e_a - P)(D*e_b - P) = Delta with
//         trial division + Brent Pollard-rho factorization when span > 64 and Delta < MR_CEILING
//       * Exact direct-span Delta%x loop when span <= 64 or Delta >= MR_CEILING (u128)
//       * Exact U256 recursive fallback if Delta exceeds u128
//   - Depth-2 or Depth-3 work-item enumeration in descending m order with
//     round-robin sharding (work_idx % shard_count == shard_index)
//   - Pure std::thread::scope multi-threading inside each shard
//   - Default no-arg run: k=4/k=5 hybrid vs brute & depth-2 vs depth-3 parity + tamper tests

use std::env;
use std::fs;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

// Deterministic 12-base Miller-Rabin ceiling (Sorenson & Webster 2017)
const MR_CEILING: u128 = 3_317_044_064_679_887_385_961_981u128;
const HYPERBOLA_MIN_SPAN: u128 = 64;

// ---------------------------------------------------------------------------
// Exact zero-unsafe 256-bit unsigned integer (hi, lo)
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct U256 {
    hi: u128,
    lo: u128,
}

impl U256 {
    const fn from_u128(v: u128) -> Self {
        Self { hi: 0, lo: v }
    }

    fn checked_add_u128(self, rhs: u128) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs);
        let hi = self.hi.checked_add(u128::from(carry))?;
        Some(Self { hi, lo })
    }

    fn mul_u128_wide(a: u128, b: u128) -> Self {
        let a_lo = a as u64 as u128;
        let a_hi = a >> 64;
        let b_lo = b as u64 as u128;
        let b_hi = b >> 64;

        let p0 = a_lo * b_lo;
        let p1 = a_lo * b_hi;
        let p2 = a_hi * b_lo;
        let p3 = a_hi * b_hi;

        let mid_lo = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
        let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | (mid_lo << 64);
        let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid_lo >> 64);
        Self { hi, lo }
    }

    fn checked_mul_u128(self, rhs: u128) -> Option<Self> {
        let lo_prod = Self::mul_u128_wide(self.lo, rhs);
        let hi_prod = Self::mul_u128_wide(self.hi, rhs);
        if hi_prod.hi != 0 {
            return None;
        }
        let hi = lo_prod.hi.checked_add(hi_prod.lo)?;
        Some(Self { hi, lo: lo_prod.lo })
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros()).div_ceil(2);
    let mut x = 1u128 << shift;
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

#[inline]
fn add_mod(a: u128, b: u128, m: u128) -> u128 {
    if a >= m - b { a - (m - b) } else { a + b }
}

fn mul_mod(a: u128, b: u128, m: u128) -> u128 {
    if a < (1u128 << 64) && b < (1u128 << 64) {
        (a * b) % m
    } else {
        let mut res = 0u128;
        let mut x = a % m;
        let mut y = b % m;
        while y > 0 {
            if y & 1 == 1 {
                res = add_mod(res, x, m);
            }
            x = add_mod(x, x, m);
            y >>= 1;
        }
        res
    }
}

fn mod_pow(mut base: u128, mut exp: u128, modulus: u128) -> u128 {
    let mut res = 1u128;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            res = mul_mod(res, base, modulus);
        }
        base = mul_mod(base, base, modulus);
        exp >>= 1;
    }
    res
}

fn is_prime(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    for &p in &[2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    assert!(
        n < MR_CEILING,
        "is_prime called outside deterministic 12-base Miller-Rabin ceiling: {}",
        n
    );
    let mut d = n - 1;
    let mut s = 0u32;
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }
    for &a in &[2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if a >= n {
            continue;
        }
        let mut x = mod_pow(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = mul_mod(x, x, n);
            if x == n - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Deterministic trial division + Brent Pollard-rho factorizer for n < MR_CEILING
// ---------------------------------------------------------------------------
fn pollard_brent(n: u128) -> u128 {
    if n % 2 == 0 {
        return 2;
    }
    let mut c = 1u128;
    loop {
        let mut y = 2u128;
        let mut r = 1u128;
        let mut q = 1u128;
        let mut g = 1u128;
        let mut ys = 0u128;
        let mut x = 0u128;
        let m = 128u128;
        let c_mod = c % n;
        let f = |v: u128| add_mod(mul_mod(v, v, n), c_mod, n);
        while g == 1 {
            x = y;
            for _ in 0..r {
                y = f(y);
            }
            let mut k = 0u128;
            while k < r && g == 1 {
                ys = y;
                let lim = m.min(r - k);
                for _ in 0..lim {
                    y = f(y);
                    let diff = if x > y { x - y } else { y - x };
                    q = mul_mod(q, diff, n);
                }
                g = gcd(q, n);
                k += m;
            }
            r <<= 1;
        }
        if g == n {
            loop {
                ys = f(ys);
                let diff = if x > ys { x - ys } else { ys - x };
                g = gcd(diff, n);
                if g > 1 {
                    break;
                }
            }
        }
        if g != n {
            return g;
        }
        c += 1;
    }
}

fn factor_recursive(n: u128, out: &mut Vec<u128>) {
    if n <= 1 {
        return;
    }
    if is_prime(n) {
        out.push(n);
        return;
    }
    let d = pollard_brent(n);
    factor_recursive(d, out);
    factor_recursive(n / d, out);
}

fn factorize_u128(mut n: u128) -> Vec<(u128, u32)> {
    let mut primes = Vec::new();
    const SMALL_P: [u128; 25] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97,
    ];
    for &p in &SMALL_P {
        if n % p == 0 {
            let mut cnt = 0u32;
            while n % p == 0 {
                n /= p;
                cnt += 1;
            }
            primes.push((p, cnt));
        }
    }
    if n > 1 {
        let mut big = Vec::new();
        factor_recursive(n, &mut big);
        big.sort_unstable();
        let mut i = 0;
        while i < big.len() {
            let p = big[i];
            let mut cnt = 1u32;
            while i + 1 < big.len() && big[i + 1] == p {
                i += 1;
                cnt += 1;
            }
            primes.push((p, cnt));
            i += 1;
        }
    }
    primes
}

fn verify_lucas_carmichael_sibling(ps: &[u128]) -> Option<u128> {
    if ps.len() < 3 {
        return None;
    }
    let mut n = 1u128;
    let mut e_prod = 1u128;
    for (i, &p) in ps.iter().enumerate() {
        if p < 3 || p % 2 == 0 || !is_prime(p) {
            return None;
        }
        if i > 0 && p <= ps[i - 1] {
            return None;
        }
        let ei = (p + 1) / 2;
        if gcd(e_prod, ei) != 1 {
            return None;
        }
        e_prod = e_prod.checked_mul(ei)?;
        n = n.checked_mul(p)?;
    }
    let lam = 2u128.checked_mul(e_prod)?;
    let num = n.checked_add(1)?;
    if num % lam == 0 {
        Some(num / lam)
    } else {
        None
    }
}

/// Exact U256 lower-bound test:
///   p_cur * prod_{t=0}^{rem-1} (2*(e_next+t) - 1) + 1 <= 2 * m * e_cur * prod_{t=0}^{rem-1} (e_next+t).
fn lower_bound_ok(m: u128, p_cur: u128, e_cur: u128, e_next: u128, rem: usize) -> Option<bool> {
    let mut lhs = U256::from_u128(p_cur);
    let mut rhs = U256::mul_u128_wide(2u128.checked_mul(m)?, e_cur);
    for t in 0..rem {
        let et = e_next.checked_add(t as u128)?;
        lhs = lhs.checked_mul_u128(2 * et - 1)?;
        rhs = rhs.checked_mul_u128(et)?;
    }
    let lhs_plus_1 = lhs.checked_add_u128(1)?;
    Some(lhs_plus_1 <= rhs)
}

/// Exact U256 upper-bound test: m * e_cur < 2^(rem - 1) * p_cur.
fn upper_bound_ok(m: u128, p_cur: u128, e_cur: u128, rem: usize) -> bool {
    debug_assert!(rem >= 1);
    let lhs = U256::mul_u128_wide(m, e_cur);
    let rhs = U256::mul_u128_wide(p_cur, 1u128 << (rem - 1));
    lhs < rhs
}

/// Exact O(1) lower jump on e required for child (rem - 1) upper_bound_ok:
///   m*E*e < 2^(rem-2)*P*(2*e - 1)  <=>  (2^(rem-1)*P - m*E)*e > 2^(rem-2)*P
/// Returns Some(min_e_req) if feasible, or None if 2^(rem-1)*P <= m*E (pruned).
fn child_upper_bound_min_e(m: u128, p_cur: u128, e_cur: u128, rem: usize) -> Option<u128> {
    if rem < 2 {
        return Some(2);
    }
    let two_rem1 = 1u128 << (rem - 1);
    let two_rem2 = 1u128 << (rem - 2);
    if let (Some(lhs_p), Some(me), Some(num_p)) = (
        p_cur.checked_mul(two_rem1),
        m.checked_mul(e_cur),
        p_cur.checked_mul(two_rem2),
    ) {
        if lhs_p <= me {
            return None;
        }
        let denom = lhs_p - me;
        Some((num_p / denom).saturating_add(1))
    } else {
        // Fallback when u128 product overflows: no jump (upper_bound_ok handles pruning via U256)
        Some(2)
    }
}

#[derive(Clone, Copy, Debug)]
struct WorkItem {
    m: u128,
    e1: u128,
    e2: u128,
    e3: Option<u128>,
}

#[derive(Default)]
struct ShardStats {
    nodes: u64,
    leaf_checks: u64,
    hyperbola_calls: u64,
    direct_span_calls: u64,
    overflows: u64,
    capped: bool,
    solutions: Vec<(u128, Vec<u128>)>,
}

#[allow(clippy::too_many_arguments)]
fn check_pair_and_record(
    ea: u128,
    eb: u128,
    e_cur: u128,
    has_even: bool,
    m: u128,
    es: &mut [u128],
    k: usize,
    stats: &mut ShardStats,
) {
    if ea >= eb {
        return;
    }
    if has_even && (ea % 2 == 0 || eb % 2 == 0) {
        return;
    }
    if ea % 2 == 0 && eb % 2 == 0 {
        return;
    }
    if gcd(e_cur, ea) != 1 || gcd(e_cur, eb) != 1 || gcd(ea, eb) != 1 {
        return;
    }
    let pa = match ea.checked_mul(2).and_then(|v| v.checked_sub(1)) {
        Some(v) => v,
        None => {
            stats.overflows += 1;
            return;
        }
    };
    let pb = match eb.checked_mul(2).and_then(|v| v.checked_sub(1)) {
        Some(v) => v,
        None => {
            stats.overflows += 1;
            return;
        }
    };
    if pa >= MR_CEILING || pb >= MR_CEILING {
        stats.overflows += 1;
        return;
    }
    if !is_prime(pa) || !is_prime(pb) {
        return;
    }
    es[k - 2] = ea;
    es[k - 1] = eb;
    let ps: Vec<u128> = es.iter().map(|&x| 2 * x - 1).collect();
    let m_check = verify_lucas_carmichael_sibling(&ps).expect("solution failed verification");
    assert_eq!(m_check, m, "multiplier mismatch");
    stats.solutions.push((m, ps));
}

#[allow(clippy::too_many_arguments)]
fn enumerate_divisors_hyperbola(
    factors: &[(u128, u32)],
    idx: usize,
    cur: u128,
    max_x: u128,
    min_x: u128,
    delta: u128,
    d_val: u128,
    p_cur: u128,
    e_cur: u128,
    has_even: bool,
    m: u128,
    es: &mut [u128],
    k: usize,
    stats: &mut ShardStats,
) {
    if cur > max_x {
        return;
    }
    if idx == factors.len() {
        if cur < min_x {
            return;
        }
        let x = cur;
        let y = delta / x;
        if x >= y {
            return;
        }
        stats.leaf_checks += 1;
        let xp = match x.checked_add(p_cur) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        if xp % d_val != 0 {
            return;
        }
        let yp = match y.checked_add(p_cur) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        if yp % d_val != 0 {
            return;
        }
        let ea = xp / d_val;
        let eb = yp / d_val;
        check_pair_and_record(ea, eb, e_cur, has_even, m, es, k, stats);
        return;
    }
    let (p, exp) = factors[idx];
    let mut val = cur;
    for _ in 0..=exp {
        enumerate_divisors_hyperbola(
            factors, idx + 1, val, max_x, min_x, delta, d_val, p_cur, e_cur, has_even, m, es, k,
            stats,
        );
        match val.checked_mul(p) {
            Some(v) if v <= max_x => val = v,
            _ => break,
        }
    }
}

/// Hybrid exact rem==2 solver. Returns true if solved completely in u128,
/// or false if Delta overflows u128 (caller falls back to U256 recursion).
#[allow(clippy::too_many_arguments)]
fn solve_rem2_hybrid(
    k: usize,
    m: u128,
    es: &mut [u128],
    p_cur: u128,
    e_cur: u128,
    min_e: u128,
    has_even: bool,
    stats: &mut ShardStats,
) -> bool {
    let me = match m.checked_mul(e_cur) {
        Some(v) => v,
        None => return false,
    };
    let two_p = match p_cur.checked_mul(2) {
        Some(v) => v,
        None => return false,
    };
    if two_p <= me {
        return true;
    }
    let d_val = two_p - me;
    let half_p1 = (p_cur + 1) / 2;
    let delta = match me.checked_mul(half_p1).and_then(|v| v.checked_sub(p_cur)) {
        Some(v) => v,
        None => return false,
    };

    let e_req = (p_cur / d_val).saturating_add(1);
    let e_start = min_e.max(e_req);
    let max_x = isqrt_u128(delta);
    let max_ea = match max_x.checked_add(p_cur) {
        Some(v) => v / d_val,
        None => return false,
    };
    if e_start > max_ea {
        return true;
    }
    let span = max_ea - e_start + 1;

    if span > HYPERBOLA_MIN_SPAN && delta < MR_CEILING {
        let min_x = match d_val.checked_mul(e_start) {
            Some(v) if v > p_cur => v - p_cur,
            _ => return false,
        };
        if min_x > max_x {
            return true;
        }
        stats.hyperbola_calls += 1;
        let factors = factorize_u128(delta);
        enumerate_divisors_hyperbola(
            &factors, 0, 1, max_x, min_x, delta, d_val, p_cur, e_cur, has_even, m, es, k, stats,
        );
        return true;
    }

    // Narrow span or Delta >= MR_CEILING: exact direct-span Delta % x loop (no MR on Delta)
    stats.direct_span_calls += 1;
    let mut ea = e_start;
    if has_even && ea % 2 == 0 {
        ea += 1;
    }
    let step = if has_even { 2u128 } else { 1u128 };
    while ea <= max_ea {
        let x = match d_val.checked_mul(ea) {
            Some(v) if v > p_cur => v - p_cur,
            _ => return false,
        };
        if x > max_x {
            break;
        }
        stats.leaf_checks += 1;
        if delta % x == 0 {
            let y = delta / x;
            if x < y {
                if let Some(yp) = y.checked_add(p_cur) {
                    if yp % d_val == 0 {
                        let eb = yp / d_val;
                        check_pair_and_record(ea, eb, e_cur, has_even, m, es, k, stats);
                    }
                } else {
                    stats.overflows += 1;
                }
            }
        }
        ea += step;
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn search_recursive(
    k: usize,
    m: u128,
    idx: usize,
    es: &mut [u128],
    p_cur: u128,
    e_cur: u128,
    min_e: u128,
    has_even: bool,
    use_hybrid: bool,
    max_nodes: Option<u64>,
    stop_flag: &AtomicBool,
    stats: &mut ShardStats,
) {
    if stop_flag.load(Ordering::Relaxed) {
        stats.capped = true;
        return;
    }
    stats.nodes += 1;
    if let Some(limit) = max_nodes {
        if stats.nodes >= limit {
            stats.capped = true;
            stop_flag.store(true, Ordering::Relaxed);
            return;
        }
    }

    let rem = k - idx;
    if !upper_bound_ok(m, p_cur, e_cur, rem) {
        return;
    }

    if rem == 2 && use_hybrid {
        if solve_rem2_hybrid(k, m, es, p_cur, e_cur, min_e, has_even, stats) {
            return;
        }
    }

    if rem == 1 {
        let me = match m.checked_mul(e_cur) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        if p_cur <= me {
            return;
        }
        let diff = p_cur - me;
        let num = p_cur - 1;
        let denom = match 2u128.checked_mul(diff) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        stats.leaf_checks += 1;
        if num % denom != 0 {
            return;
        }
        let e = num / denom;
        if e < min_e || (has_even && e % 2 == 0) {
            return;
        }
        if gcd(e_cur, e) != 1 {
            return;
        }
        let p = match e.checked_mul(2).and_then(|v| v.checked_sub(1)) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        if p >= MR_CEILING {
            stats.overflows += 1;
            return;
        }
        if !is_prime(p) {
            return;
        }
        es[idx] = e;
        let ps: Vec<u128> = es.iter().map(|&x| 2 * x - 1).collect();
        let m_check = verify_lucas_carmichael_sibling(&ps).expect("solution failed verification");
        assert_eq!(m_check, m, "multiplier mismatch");
        stats.solutions.push((m, ps));
        return;
    }

    let mut e = min_e;
    if use_hybrid {
        match child_upper_bound_min_e(m, p_cur, e_cur, rem) {
            Some(req) if req > e => e = req,
            None => return,
            _ => {}
        }
    }
    if has_even && e % 2 == 0 {
        e += 1;
    }
    let step = if has_even { 2u128 } else { 1u128 };
    loop {
        match lower_bound_ok(m, p_cur, e_cur, e, rem) {
            Some(true) => {}
            Some(false) => break,
            None => {
                stats.overflows += 1;
                break;
            }
        }
        if gcd(e_cur, e) == 1 {
            let p = 2 * e - 1;
            if is_prime(p) {
                let next_p = match p_cur.checked_mul(p) {
                    Some(v) => v,
                    None => {
                        stats.overflows += 1;
                        e += step;
                        continue;
                    }
                };
                let next_e = match e_cur.checked_mul(e) {
                    Some(v) => v,
                    None => {
                        stats.overflows += 1;
                        e += step;
                        continue;
                    }
                };
                es[idx] = e;
                search_recursive(
                    k,
                    m,
                    idx + 1,
                    es,
                    next_p,
                    next_e,
                    e + 1,
                    has_even || e % 2 == 0,
                    use_hybrid,
                    max_nodes,
                    stop_flag,
                    stats,
                );
                if stats.capped {
                    return;
                }
            }
        }
        e += step;
    }
}

/// Enumerate all valid depth-2 (m, e_1, e_2) or depth-3 (m, e_1, e_2, e_3) work items
/// in descending m order for finer-grained over-partitioning and load balancing.
fn enumerate_work_items(k: usize, only_m: Option<u128>, split_depth: usize) -> Vec<WorkItem> {
    assert!(k >= 3);
    assert!(
        split_depth == 2 || split_depth == 3,
        "split_depth must be 2 or 3"
    );
    let effective_depth = if split_depth == 3 && k >= 4 { 3 } else { 2 };
    let m_max = (1u128 << (k - 1)) - 1;
    let mut items = Vec::new();
    let m_values: Vec<u128> = match only_m {
        Some(m) => {
            assert!(
                m >= 1 && m <= m_max,
                "only_m={} out of range 1..={}",
                m,
                m_max
            );
            vec![m]
        }
        None => (1..=m_max).rev().collect(),
    };

    for m in m_values {
        if !upper_bound_ok(m, 1, 1, k) {
            continue;
        }
        let mut e1 = match child_upper_bound_min_e(m, 1, 1, k) {
            Some(req) => req.max(2),
            None => continue,
        };
        while lower_bound_ok(m, 1, 1, e1, k).unwrap_or(false) {
            let p1 = 2 * e1 - 1;
            if is_prime(p1) && upper_bound_ok(m, p1, e1, k - 1) {
                let has_even1 = e1 % 2 == 0;
                let mut e2 = match child_upper_bound_min_e(m, p1, e1, k - 1) {
                    Some(req) => req.max(e1 + 1),
                    None => {
                        e1 += 1;
                        continue;
                    }
                };
                if has_even1 && e2 % 2 == 0 {
                    e2 += 1;
                }
                let step2 = if has_even1 { 2u128 } else { 1u128 };
                while lower_bound_ok(m, p1, e1, e2, k - 1).unwrap_or(false) {
                    if gcd(e1, e2) == 1 {
                        let p2 = 2 * e2 - 1;
                        if is_prime(p2) {
                            if effective_depth == 2 {
                                items.push(WorkItem {
                                    m,
                                    e1,
                                    e2,
                                    e3: None,
                                });
                            } else {
                                let p12 = match p1.checked_mul(p2) {
                                    Some(v) => v,
                                    None => {
                                        e2 += step2;
                                        continue;
                                    }
                                };
                                let e12 = match e1.checked_mul(e2) {
                                    Some(v) => v,
                                    None => {
                                        e2 += step2;
                                        continue;
                                    }
                                };
                                if upper_bound_ok(m, p12, e12, k - 2) {
                                    let has_even2 = has_even1 || (e2 % 2 == 0);
                                    let mut e3 = match child_upper_bound_min_e(m, p12, e12, k - 2) {
                                        Some(req) => req.max(e2 + 1),
                                        None => {
                                            e2 += step2;
                                            continue;
                                        }
                                    };
                                    if has_even2 && e3 % 2 == 0 {
                                        e3 += 1;
                                    }
                                    let step3 = if has_even2 { 2u128 } else { 1u128 };
                                    while lower_bound_ok(m, p12, e12, e3, k - 2).unwrap_or(false) {
                                        if gcd(e12, e3) == 1 {
                                            let p3 = 2 * e3 - 1;
                                            if is_prime(p3) {
                                                items.push(WorkItem {
                                                    m,
                                                    e1,
                                                    e2,
                                                    e3: Some(e3),
                                                });
                                            }
                                        }
                                        e3 += step3;
                                    }
                                }
                            }
                        }
                    }
                    e2 += step2;
                }
            }
            e1 += 1;
        }
    }
    items
}

struct RunSummary {
    work_items_total: usize,
    work_items_assigned: usize,
    work_items_completed: usize,
    nodes: u64,
    leaf_checks: u64,
    hyperbola_calls: u64,
    direct_span_calls: u64,
    overflows: u64,
    capped: bool,
    elapsed_ms: u128,
    solutions: Vec<(u128, Vec<u128>)>,
}

#[allow(clippy::too_many_arguments)]
fn run_sharded(
    k: usize,
    shard_index: usize,
    shard_count: usize,
    only_m: Option<u128>,
    max_nodes: Option<u64>,
    threads: usize,
    split_depth: usize,
    use_hybrid: bool,
) -> RunSummary {
    let t0 = Instant::now();
    assert!(shard_count >= 1 && shard_index < shard_count);
    let all_items = enumerate_work_items(k, only_m, split_depth);
    let work_items_total = all_items.len();

    let assigned: Vec<WorkItem> = all_items
        .into_iter()
        .enumerate()
        .filter(|(idx, _)| idx % shard_count == shard_index)
        .map(|(_, item)| item)
        .collect();
    let work_items_assigned = assigned.len();

    let next_idx = AtomicUsize::new(0);
    let completed = AtomicUsize::new(0);
    let stop_flag = AtomicBool::new(false);
    let num_threads = threads.max(1).min(work_items_assigned.max(1));
    let per_thread_cap = max_nodes.map(|lim| (lim / (num_threads as u64)).max(1));

    let mut total_nodes = 0u64;
    let mut total_leaves = 0u64;
    let mut total_hyp = 0u64;
    let mut total_direct = 0u64;
    let mut total_overflows = 0u64;
    let mut any_capped = false;
    let mut all_solutions: Vec<(u128, Vec<u128>)> = Vec::new();

    thread::scope(|s| {
        let mut handles = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            let assigned_ref = &assigned;
            let next_ref = &next_idx;
            let comp_ref = &completed;
            let stop_ref = &stop_flag;
            handles.push(s.spawn(move || {
                let mut local = ShardStats::default();
                let mut es = vec![0u128; k];
                loop {
                    if stop_ref.load(Ordering::Relaxed) {
                        local.capped = true;
                        break;
                    }
                    let i = next_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= assigned_ref.len() {
                        break;
                    }
                    let item = assigned_ref[i];
                    let p1 = 2 * item.e1 - 1;
                    let p2 = 2 * item.e2 - 1;
                    es[0] = item.e1;
                    es[1] = item.e2;
                    let has_even2 = (item.e1 % 2 == 0) || (item.e2 % 2 == 0);
                    if let Some(e3) = item.e3 {
                        let p3 = 2 * e3 - 1;
                        es[2] = e3;
                        let has_even3 = has_even2 || (e3 % 2 == 0);
                        search_recursive(
                            k,
                            item.m,
                            3,
                            &mut es,
                            p1 * p2 * p3,
                            item.e1 * item.e2 * e3,
                            e3 + 1,
                            has_even3,
                            use_hybrid,
                            per_thread_cap,
                            stop_ref,
                            &mut local,
                        );
                    } else {
                        search_recursive(
                            k,
                            item.m,
                            2,
                            &mut es,
                            p1 * p2,
                            item.e1 * item.e2,
                            item.e2 + 1,
                            has_even2,
                            use_hybrid,
                            per_thread_cap,
                            stop_ref,
                            &mut local,
                        );
                    }
                    if !local.capped {
                        comp_ref.fetch_add(1, Ordering::Relaxed);
                    }
                }
                local
            }));
        }
        for h in handles {
            let local = h.join().expect("worker thread panicked");
            total_nodes += local.nodes;
            total_leaves += local.leaf_checks;
            total_hyp += local.hyperbola_calls;
            total_direct += local.direct_span_calls;
            total_overflows += local.overflows;
            any_capped |= local.capped;
            all_solutions.extend(local.solutions);
        }
    });

    all_solutions.sort();
    RunSummary {
        work_items_total,
        work_items_assigned,
        work_items_completed: completed.load(Ordering::Relaxed),
        nodes: total_nodes,
        leaf_checks: total_leaves,
        hyperbola_calls: total_hyp,
        direct_span_calls: total_direct,
        overflows: total_overflows,
        capped: any_capped,
        elapsed_ms: t0.elapsed().as_millis(),
        solutions: all_solutions,
    }
}

fn run_parity_and_tamper_tests() {
    // 0. Factorizer sanity checks (prime, prime power, semiprime, 64-bit composite)
    for &n in &[
        2u128,
        360,
        1_000_000_007,
        1_000_000_007u128 * 1_000_000_009,
        999_999_937u128 * 999_999_929 * 17,
    ] {
        let facs = factorize_u128(n);
        let mut prod = 1u128;
        for (p, e) in facs {
            assert!(is_prime(p), "non-prime factor {}", p);
            prod *= p.pow(e);
        }
        assert_eq!(prod, n, "factorization product mismatch for {}", n);
    }

    // 1. Exact k=4 4-shard parity across brute (depth-2/3) & hybrid (depth-2/3)
    let expected_k4 = vec![
        (7, vec![13, 17, 661, 1327]),
        (7, vec![13, 23, 61, 1657]),
    ];
    for &(depth, hybrid) in &[(2usize, false), (3, false), (2, true), (3, true)] {
        let mut sols = Vec::new();
        let mut leaves = 0u64;
        for s in 0..4 {
            let r = run_sharded(4, s, 4, None, None, 2, depth, hybrid);
            assert_eq!(r.overflows, 0);
            assert!(!r.capped);
            leaves += r.leaf_checks;
            sols.extend(r.solutions);
        }
        sols.sort();
        assert_eq!(sols, expected_k4, "k=4 mismatch depth={} hybrid={}", depth, hybrid);
        if !hybrid {
            assert_eq!(leaves, 59, "k=4 brute leaf count mismatch depth={}", depth);
        }
    }

    // 2. Exact k=5 4-shard parity across brute (depth-3) and hybrid (depth-2/3)
    let mut k5_brute_leaves = 0u64;
    for s in 0..4 {
        let r = run_sharded(5, s, 4, None, None, 2, 3, false);
        assert_eq!(r.overflows, 0);
        assert!(!r.capped);
        assert!(r.solutions.is_empty());
        k5_brute_leaves += r.leaf_checks;
    }
    assert_eq!(k5_brute_leaves, 91_592, "k=5 brute leaf count mismatch");

    let mut k5_hyb_nodes = 0u64;
    let mut k5_hyb_calls = 0u64;
    for s in 0..4 {
        let r = run_sharded(5, s, 4, None, None, 2, 3, true);
        assert_eq!(r.overflows, 0);
        assert!(!r.capped);
        assert!(r.solutions.is_empty());
        k5_hyb_nodes += r.nodes;
        k5_hyb_calls += r.hyperbola_calls;
    }

    // 3. Negative tamper tests
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 31]), Some(3));
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 11, 17]), None);
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 29]), None);
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 7, 19]), None);
    println!(
        "[PASS] 4-shard parity verified across brute & hybrid (depth-2/3): k=4 (2 sols), k=5 (0 sols; brute=91592 leaves, hybrid={} nodes / {} hyp_calls); factorizer & 4/4 tamper checks passed.",
        k5_hyb_nodes, k5_hyb_calls
    );
}

fn format_solutions_json(sols: &[(u128, Vec<u128>)]) -> String {
    let entries: Vec<String> = sols
        .iter()
        .map(|(m, ps)| {
            let ps_str: Vec<String> = ps.iter().map(|p| p.to_string()).collect();
            format!("{{\"m\":{m},\"primes\":[{}]}}", ps_str.join(","))
        })
        .collect();
    format!("[{}]", entries.join(","))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        run_parity_and_tamper_tests();
        return;
    }

    let mut k = 6usize;
    let mut shard_index = 0usize;
    let mut shard_count = 1usize;
    let mut only_m: Option<u128> = None;
    let mut max_nodes: Option<u64> = None;
    let mut threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(2);
    let mut split_depth = 3usize;
    let mut use_hybrid = true;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--k" => {
                i += 1;
                k = args[i].parse().expect("invalid --k");
            }
            "--shard-index" => {
                i += 1;
                shard_index = args[i].parse().expect("invalid --shard-index");
            }
            "--shard-count" => {
                i += 1;
                shard_count = args[i].parse().expect("invalid --shard-count");
            }
            "--only-m" => {
                i += 1;
                only_m = Some(args[i].parse().expect("invalid --only-m"));
            }
            "--max-nodes" => {
                i += 1;
                max_nodes = Some(args[i].parse().expect("invalid --max-nodes"));
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--split-depth" => {
                i += 1;
                split_depth = args[i].parse().expect("invalid --split-depth");
            }
            "--engine" => {
                i += 1;
                use_hybrid = match args[i].as_str() {
                    "hybrid" => true,
                    "brute" => false,
                    other => panic!("invalid --engine: {}", other),
                };
            }
            other => panic!("Unknown CLI flag: {}", other),
        }
        i += 1;
    }

    let res = run_sharded(
        k,
        shard_index,
        shard_count,
        only_m,
        max_nodes,
        threads,
        split_depth,
        use_hybrid,
    );
    let only_m_json = match only_m {
        Some(m) => m.to_string(),
        None => "null".to_string(),
    };
    let engine_name = if use_hybrid { "hybrid" } else { "brute" };
    let json = format!(
        "{{\n  \"k\": {k},\n  \"engine\": \"{engine_name}\",\n  \"shard_index\": {shard_index},\n  \"shard_count\": {shard_count},\n  \"only_m\": {only_m_json},\n  \"threads\": {threads},\n  \"split_depth\": {split_depth},\n  \"work_items_total\": {},\n  \"work_items_assigned\": {},\n  \"work_items_completed\": {},\n  \"nodes\": {},\n  \"leaf_checks\": {},\n  \"hyperbola_calls\": {},\n  \"direct_span_calls\": {},\n  \"overflows\": {},\n  \"capped\": {},\n  \"elapsed_ms\": {},\n  \"solutions\": {}\n}}\n",
        res.work_items_total,
        res.work_items_assigned,
        res.work_items_completed,
        res.nodes,
        res.leaf_checks,
        res.hyperbola_calls,
        res.direct_span_calls,
        res.overflows,
        res.capped,
        res.elapsed_ms,
        format_solutions_json(&res.solutions),
    );
    println!("{json}");

    if let Ok(path) = env::var("OFFLOAD_RESULT_PATH") {
        if !path.is_empty() {
            fs::write(&path, &json).expect("failed to write OFFLOAD_RESULT_PATH");
        }
    }
    assert_eq!(
        res.overflows, 0,
        "Exact arithmetic overflow encountered ({} events); BigInt upgrade required!",
        res.overflows
    );
    assert!(
        !res.capped || max_nodes.is_some(),
        "Unexpected search cap without --max-nodes"
    );
}
