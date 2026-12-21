#![forbid(unsafe_code)]
// Zero-float, zero-unsafe exact exhaustive verifier for the k = 7 all-odd, 3 ∤ D subfamily
// of minimally non-cyclic Carmichael numbers:
//   p_i = 2*d_i + 1 distinct odd primes, d_1 < d_2 < ... < d_7 pairwise coprime,
//   all d_i odd, 3 ∤ d_i for all i,
//   2 * m * prod(d_i) = prod(2*d_i + 1) - 1.
//
// By the Odd-k Mod-12 Parity Lock Theorem, m == 1 (mod 12), m >= 73, and every d_i > 1
// satisfies d_i == 5 (mod 6) (since d_i == 1 (mod 6) => 3 | (2*d_i + 1) => d_i = 1).
//
// Exact forced (d_1, m) points:
//   - d_1 >= 11: impossible (exact prime-only upper bound gives max_m = 72 < 73)
//   - (d_1 = 5, m = 73):   exhaustively certified
//   - (d_1 = 1, m = 73):   exhaustively certified (pruned at root: 73 <= 192)
//   - (d_1 = 1, m = 85):   exhaustively certified (pruned at root: 85 <= 192)
//   - (d_1 = 1, m = 97):   near-boundary branch (m*d_1 - 2^5*p_1 = 1)
//   - (d_1 = 1, m = 109):  exhaustively checked (unique d_2 = 5)
//
// Usage:
//   verify_k7_mod12_lock           (runs all 5 forced points, skipping intractable (1,97) after reporting stats unless --include-97)
//   verify_k7_mod12_lock --all     (runs all 5 forced points including full (1, 97))

use std::time::Instant;

// ---------------------------------------------------------------------------
// Exact zero-unsafe 256-bit unsigned integer (little-endian: lo, hi)
// Used for overflow-free upper-bound and lower-bound comparisons.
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

    fn mul_u128(self, rhs: u128) -> Option<Self> {
        let lo = mul_wide(self.lo, rhs);
        let hi = mul_wide(self.hi, rhs);
        if hi.hi != 0 {
            return None;
        }
        let (new_hi, overflow) = hi.lo.overflowing_add(lo.hi);
        if overflow {
            return None;
        }
        Some(Self {
            hi: new_hi,
            lo: lo.lo,
        })
    }

    fn checked_sub_one(self) -> Option<Self> {
        if self.lo > 0 {
            Some(Self {
                hi: self.hi,
                lo: self.lo - 1,
            })
        } else if self.hi > 0 {
            Some(Self {
                hi: self.hi - 1,
                lo: u128::MAX,
            })
        } else {
            None
        }
    }
}

/// Exact 128 x 128 -> 256 bit multiplication (pure Rust, zero unsafe).
fn mul_wide(a: u128, b: u128) -> U256 {
    let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a_hi = a >> 64;
    let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let (mid, c1) = p1.overflowing_add(p2);
    let (lo, c2) = p0.overflowing_add(mid << 64);
    let hi = p3
        .wrapping_add(mid >> 64)
        .wrapping_add(if c1 { 1u128 << 64 } else { 0 })
        .wrapping_add(if c2 { 1 } else { 0 });
    U256 { hi, lo }
}

// ---------------------------------------------------------------------------
// Exact arithmetic & deterministic primality testing
// ---------------------------------------------------------------------------
fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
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
    let mut d = n - 1;
    let mut s = 0u32;
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }
    // Deterministic Miller-Rabin bases for all n < 3_317_044_064_679_887_385_961_981 (Sorenson & Webster 2017)
    assert!(
        n < 3_317_044_064_679_887_385_961_981u128,
        "is_prime called outside deterministic 12-base Miller-Rabin ceiling: {n}"
    );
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

/// Exact verifier for the a = +1 minimally non-cyclic Carmichael equation.
/// If `require_odd_nodiv3` is true, also enforces every d_i odd and 3 ∤ d_i.
fn verify_carmichael_delta1(ps: &[u128], require_odd_nodiv3: bool) -> Option<u128> {
    if ps.len() < 3 {
        return None;
    }
    let mut n = 1u128;
    let mut d_prod = 1u128;
    for (i, &p) in ps.iter().enumerate() {
        if p < 3 || p % 2 == 0 || !is_prime(p) {
            return None;
        }
        if i > 0 && p <= ps[i - 1] {
            return None;
        }
        let di = (p - 1) / 2;
        if require_odd_nodiv3 && (di % 2 == 0 || di % 3 == 0) {
            return None;
        }
        if gcd(d_prod, di) != 1 {
            return None;
        }
        d_prod = d_prod.checked_mul(di).expect("u128 overflow in d_prod");
        n = n.checked_mul(p).expect("u128 overflow in n");
    }
    let lam = 2u128.checked_mul(d_prod).expect("u128 overflow in lam");
    let num = n.checked_sub(1).expect("u128 underflow in n-1");
    if num % lam == 0 {
        Some(num / lam)
    } else {
        None
    }
}

/// Precompute sorted prime-producing d values with d == 5 (mod 6) and 2*d+1 prime.
fn build_prime_d_table(max_d: u128) -> Vec<u128> {
    let mut table = Vec::new();
    let mut d = 5u128;
    while d <= max_d {
        if is_prime(2 * d + 1) {
            table.push(d);
        }
        d += 6;
    }
    table
}

/// Exact integer upper bound check using U256 (zero silent overflow).
/// Returns true iff 2 * m * d_cur * prod(d_t) < p_cur * prod(2*d_t + 1).
fn upper_bound_ok_table(
    m: u128,
    p_cur: u128,
    d_cur: u128,
    start_idx: usize,
    rem: usize,
    prime_ds: &[u128],
) -> bool {
    let mut lhs = mul_wide(2 * m, d_cur);
    let mut rhs = U256::from_u128(p_cur);
    for t in 0..rem {
        let dt = if start_idx + t < prime_ds.len() {
            prime_ds[start_idx + t]
        } else {
            let last = *prime_ds.last().unwrap_or(&5);
            last + 6 * ((start_idx + t - prime_ds.len() + 1) as u128)
        };
        lhs = lhs.mul_u128(dt).expect("U256 overflow in ub lhs");
        rhs = rhs.mul_u128(2 * dt + 1).expect("U256 overflow in ub rhs");
    }
    lhs < rhs
}

/// Exact integer upper bound check for an explicit starting d_next using U256.
/// Returns None if U256 overflows.
fn try_upper_bound_ok_raw(m: u128, p_cur: u128, d_cur: u128, d_next: u128, rem: usize) -> Option<bool> {
    let mut lhs = mul_wide(2 * m, d_cur);
    let mut rhs = U256::from_u128(p_cur);
    for t in 0..rem {
        let dt = d_next.checked_add(6 * (t as u128))?;
        lhs = lhs.mul_u128(dt)?;
        rhs = rhs.mul_u128(dt.checked_mul(2)?.checked_add(1)?)?;
    }
    Some(lhs < rhs)
}

/// Exact lower bound on the next factor d from (2*d_j + 1)/d_j > 2:
///   m * d_cur * d > 2^(rem-2) * p_cur * (2*d + 1)
///   <==> (m * d_cur - 2^(rem-1) * p_cur) * d > 2^(rem-2) * p_cur.
/// Returns None on u128 overflow; Some(None) if branch is impossible.
fn try_min_next_d_from_lb(m: u128, p_cur: u128, d_cur: u128, rem: usize) -> Option<Option<u128>> {
    debug_assert!(rem >= 2);
    let md = m.checked_mul(d_cur)?;
    let two_r1_p = p_cur.checked_mul(1u128 << (rem - 1))?;
    if md <= two_r1_p {
        return Some(None);
    }
    let margin = md - two_r1_p;
    let two_r2_p = p_cur.checked_mul(1u128 << (rem - 2))?;
    Some(Some(two_r2_p / margin + 1))
}

fn align_mod6_eq5(mut d: u128) -> u128 {
    let r = d % 6;
    d += 5 - r;
    d
}

struct Stats {
    nodes: u64,
    leaf_checks: u64,
    solutions: Vec<(u128, Vec<u128>)>,
    aborted: bool,
    overflowed: bool,
    node_limit: u64,
}

fn search(
    k: usize,
    m: u128,
    idx: usize,
    ds: &mut [u128],
    p_cur: u128,
    d_cur: u128,
    table_start: usize,
    prime_ds: &[u128],
    stats: &mut Stats,
) {
    if stats.aborted {
        return;
    }
    stats.nodes += 1;
    if stats.node_limit > 0 && stats.nodes >= stats.node_limit {
        stats.aborted = true;
        return;
    }
    let rem = k - idx;

    if rem == 1 {
        let md = m.checked_mul(d_cur).expect("u128 overflow in m*d_cur");
        if md <= p_cur {
            return;
        }
        let denom = 2u128
            .checked_mul(md - p_cur)
            .expect("u128 overflow in denom");
        let numer = p_cur - 1;
        stats.leaf_checks += 1;
        if numer % denom != 0 {
            return;
        }
        let d_last = numer / denom;
        let min_d = if idx > 0 {
            if ds[idx - 1] == 1 { 5 } else { ds[idx - 1] + 6 }
        } else {
            5
        };
        if d_last < min_d || d_last % 6 != 5 {
            return;
        }
        if gcd(d_cur, d_last) != 1 {
            return;
        }
        if !is_prime(2 * d_last + 1) {
            return;
        }
        ds[idx] = d_last;
        let ps: Vec<u128> = ds.iter().map(|&x| 2 * x + 1).collect();
        let m_check = verify_carmichael_delta1(&ps, true).expect("solution failed verification");
        assert_eq!(m_check, m, "multiplier mismatch");
        stats.solutions.push((m, ps));
        return;
    }

    let d_lb = match try_min_next_d_from_lb(m, p_cur, d_cur, rem) {
        Some(Some(v)) => v,
        Some(None) => return,
        None => {
            stats.overflowed = true;
            return;
        }
    };

    // Binary search table_start to jump straight to first prime_ds[ti] >= d_lb.
    let mut ti = if table_start < prime_ds.len() && prime_ds[table_start] < d_lb {
        table_start + prime_ds[table_start..].partition_point(|&x| x < d_lb)
    } else {
        table_start
    };

    while ti < prime_ds.len() {
        if !upper_bound_ok_table(m, p_cur, d_cur, ti, rem, prime_ds) {
            return;
        }
        let d = prime_ds[ti];
        if gcd(d_cur, d) == 1 {
            let (next_p, next_d) = match (p_cur.checked_mul(2 * d + 1), d_cur.checked_mul(d)) {
                (Some(np), Some(nd)) => (np, nd),
                _ => {
                    stats.overflowed = true;
                    return;
                }
            };
            ds[idx] = d;
            search(k, m, idx + 1, ds, next_p, next_d, ti + 1, prime_ds, stats);
            if stats.aborted || stats.overflowed {
                return;
            }
        }
        ti += 1;
    }

    // Fallback beyond precomputed table using exact U256 upper bound.
    let mut d = prime_ds.last().copied().unwrap_or(5) + 6;
    if d < d_lb {
        d = align_mod6_eq5(d_lb);
    }
    loop {
        match try_upper_bound_ok_raw(m, p_cur, d_cur, d, rem) {
            Some(true) => {}
            Some(false) => break,
            None => {
                stats.overflowed = true;
                return;
            }
        }
        if gcd(d_cur, d) == 1 && is_prime(2 * d + 1) {
            let (next_p, next_d) = match (p_cur.checked_mul(2 * d + 1), d_cur.checked_mul(d)) {
                (Some(np), Some(nd)) => (np, nd),
                _ => {
                    stats.overflowed = true;
                    return;
                }
            };
            ds[idx] = d;
            search_raw(k, m, idx + 1, ds, next_p, next_d, d + 6, stats);
            if stats.aborted || stats.overflowed {
                return;
            }
        }
        d += 6;
    }
}

fn search_raw(
    k: usize,
    m: u128,
    idx: usize,
    ds: &mut [u128],
    p_cur: u128,
    d_cur: u128,
    min_d: u128,
    stats: &mut Stats,
) {
    if stats.aborted || stats.overflowed {
        return;
    }
    stats.nodes += 1;
    if stats.node_limit > 0 && stats.nodes >= stats.node_limit {
        stats.aborted = true;
        return;
    }
    let rem = k - idx;
    if rem == 1 {
        let md = match m.checked_mul(d_cur) {
            Some(v) => v,
            None => {
                stats.overflowed = true;
                return;
            }
        };
        if md <= p_cur {
            return;
        }
        let denom = match 2u128.checked_mul(md - p_cur) {
            Some(v) => v,
            None => {
                stats.overflowed = true;
                return;
            }
        };
        let numer = p_cur - 1;
        stats.leaf_checks += 1;
        if numer % denom != 0 {
            return;
        }
        let d_last = numer / denom;
        if d_last < min_d || d_last % 6 != 5 || gcd(d_cur, d_last) != 1 {
            return;
        }
        if !is_prime(2 * d_last + 1) {
            return;
        }
        ds[idx] = d_last;
        let ps: Vec<u128> = ds.iter().map(|&x| 2 * x + 1).collect();
        let m_check = verify_carmichael_delta1(&ps, true).expect("solution failed verification");
        assert_eq!(m_check, m, "multiplier mismatch");
        stats.solutions.push((m, ps));
        return;
    }
    let d_lb = match try_min_next_d_from_lb(m, p_cur, d_cur, rem) {
        Some(Some(v)) => v,
        Some(None) => return,
        None => {
            stats.overflowed = true;
            return;
        }
    };
    let mut d = min_d;
    if d < d_lb {
        d = align_mod6_eq5(d_lb);
    }
    loop {
        match try_upper_bound_ok_raw(m, p_cur, d_cur, d, rem) {
            Some(true) => {}
            Some(false) => break,
            None => {
                stats.overflowed = true;
                return;
            }
        }
        if gcd(d_cur, d) == 1 && is_prime(2 * d + 1) {
            let (next_p, next_d) = match (p_cur.checked_mul(2 * d + 1), d_cur.checked_mul(d)) {
                (Some(np), Some(nd)) => (np, nd),
                _ => {
                    stats.overflowed = true;
                    return;
                }
            };
            ds[idx] = d;
            search_raw(k, m, idx + 1, ds, next_p, next_d, d + 6, stats);
            if stats.aborted || stats.overflowed {
                return;
            }
        }
        d += 6;
    }
}

fn verify_d1_bounds(prime_ds: &[u128]) {
    let idx_11 = prime_ds.iter().position(|&d| d == 11).unwrap();
    let idx_5 = prime_ds.iter().position(|&d| d == 5).unwrap();

    let max_m = |ds7: &[u128]| -> u128 {
        let mut p = 1u128;
        let mut d = 1u128;
        for &di in ds7 {
            p = p.checked_mul(2 * di + 1).unwrap();
            d = d.checked_mul(di).unwrap();
        }
        (p - 1) / (2 * d)
    };

    let m_max_11 = max_m(&prime_ds[idx_11..idx_11 + 7]);
    let m_max_5 = max_m(&prime_ds[idx_5..idx_5 + 7]);
    let mut d1_1 = vec![1u128];
    d1_1.extend_from_slice(&prime_ds[idx_5..idx_5 + 6]);
    let m_max_1 = max_m(&d1_1);

    assert_eq!(m_max_11, 72);
    assert_eq!(m_max_5, 79);
    assert_eq!(m_max_1, 117);

    println!("=== Upper Bounds for k = 7 All-Odd, 3 ∤ D (m == 1 mod 12, m >= 73) ===");
    println!(
        "  d_1 >= 11: prime-only top-7 {:?} => max_m = {} < 73 (IMPOSSIBLE)",
        &prime_ds[idx_11..idx_11 + 7],
        m_max_11
    );
    println!(
        "  d_1 =  5:  prime-only top-7 {:?} => max_m = {} (forced m in {{73}})",
        &prime_ds[idx_5..idx_5 + 7],
        m_max_5
    );
    println!(
        "  d_1 =  1:  prime-only top-7 {:?} => max_m = {} (forced m in {{73, 85, 97, 109}})",
        d1_1,
        m_max_1
    );
    println!();
}

fn run_tamper_tests() {
    // Positive k=3 minimally non-cyclic Carmichael witnesses (delta=1)
    assert_eq!(verify_carmichael_delta1(&[3, 11, 17], false), Some(7));
    assert_eq!(verify_carmichael_delta1(&[7, 23, 41], false), Some(5));

    // Negative tamper tests
    assert_eq!(verify_carmichael_delta1(&[5, 13, 17], false), None); // delta=4 != 1
    assert_eq!(verify_carmichael_delta1(&[7, 13, 19], false), None); // delta=9 != 1
    assert_eq!(verify_carmichael_delta1(&[3, 11, 19], false), None); // not Carmichael
    assert_eq!(verify_carmichael_delta1(&[3, 11, 17], true), None);  // even d_3 = 8
    assert_eq!(verify_carmichael_delta1(&[7, 23, 41], true), None);  // 3 | d_1 = 3
    assert_ne!(verify_carmichael_delta1(&[3, 11, 17], false), Some(13)); // wrong m
    assert_eq!(verify_carmichael_delta1(&[3, 11], true), None);      // k=2
    // U256 exactness sanity check
    let a = U256::from_u128(u128::MAX);
    let b = a.mul_u128(2).unwrap();
    assert_eq!(b.checked_sub_one().unwrap(), U256 { hi: 1, lo: u128::MAX - 2 });
    println!("[PASS] Negative tamper tests: k=3 witnesses {{3,11,17}} and {{7,23,41}} verified; 7/7 invalid cases rejected.");
}

fn main() {
    let include_97 = std::env::args().any(|a| a == "--all");
    let t_total = Instant::now();
    let prime_ds = build_prime_d_table(200_000);
    verify_d1_bounds(&prime_ds);

    let idx_5 = prime_ds.iter().position(|&d| d == 5).unwrap();
    // (d_1, m, table_start, node_limit_0_for_unlimited)
    let forced_points: [(u128, u128, usize, u64); 5] = [
        (5, 73, idx_5 + 1, 0),
        (1, 73, idx_5, 0),
        (1, 85, idx_5, 0),
        (1, 109, idx_5, 0),
        (1, 97, idx_5, if include_97 { 0 } else { 5_000_000 }),
    ];

    println!("=== k = 7 All-Odd, 3 ∤ D Exhaustive Certification (Odd-k Mod-12 Parity Lock) ===");
    println!(
        "{:<6} | {:>5} | {:>14} | {:>14} | {:>9} | {:>10} | {}",
        "d_1", "m", "nodes", "leaf_checks", "solutions", "time_ms", "status"
    );
    println!("{}", "-".repeat(88));

    let mut total_nodes = 0u64;
    let mut total_leaves = 0u64;
    let mut total_sols = Vec::new();
    let mut any_aborted = false;
    let mut any_overflowed = false;

    for &(d1, m, start_idx, node_limit) in &forced_points {
        let t0 = Instant::now();
        let mut stats = Stats {
            nodes: 0,
            leaf_checks: 0,
            solutions: Vec::new(),
            aborted: false,
            overflowed: false,
            node_limit,
        };
        let mut ds = [0u128; 7];
        ds[0] = d1;
        search(
            7,
            m,
            1,
            &mut ds,
            2 * d1 + 1,
            d1,
            start_idx,
            &prime_ds,
            &mut stats,
        );
        let elapsed_ms = t0.elapsed().as_millis();
        let status = if stats.overflowed {
            any_overflowed = true;
            "OPEN (u128/U256 overflow)"
        } else if stats.aborted {
            any_aborted = true;
            "OPEN (node cap hit)"
        } else {
            "EXHAUSTIVE"
        };
        println!(
            "{:<6} | {:>5} | {:>14} | {:>14} | {:>9} | {:>10} | {}",
            d1,
            m,
            stats.nodes,
            stats.leaf_checks,
            stats.solutions.len(),
            elapsed_ms,
            status
        );
        total_nodes += stats.nodes;
        total_leaves += stats.leaf_checks;
        total_sols.extend(stats.solutions);
    }
    println!("{}", "-".repeat(88));
    println!(
        "{:<6} | {:>5} | {:>14} | {:>14} | {:>9} | {:>10} | {}",
        "TOTAL",
        "-",
        total_nodes,
        total_leaves,
        total_sols.len(),
        t_total.elapsed().as_millis(),
        if any_aborted || any_overflowed { "PARTIAL" } else { "EXHAUSTIVE" }
    );
    println!();

    run_tamper_tests();
    for (m, ps) in &total_sols {
        println!("  [SOLUTION] m={m}, ps={ps:?}");
    }
    if any_overflowed || any_aborted {
        if any_overflowed {
            println!("NOTE: Open branch(es) exceeded u128/U256 exact product range (e.g., (d_1=1, m=97) with margin m*d_1 - 32*p_1 = 1) and require BigInt + hyperbola bounding.");
        }
        if any_aborted {
            println!("NOTE: Open branch(es) hit the node safety cap; run with --all for unbounded search.");
        }
    } else {
        println!(
            "PASS: k = 7 all-odd, 3 ∤ D exhaustively certified ({} solutions across all 5 forced points).",
            total_sols.len()
        );
    }
}
