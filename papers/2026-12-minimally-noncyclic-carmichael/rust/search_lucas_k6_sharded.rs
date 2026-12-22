#![forbid(unsafe_code)]
// Zero-float, zero-unsafe, multi-threaded sharded exhaustive searcher for the
// a = -1 Lucas-Carmichael sibling of minimally non-cyclic Carmichael numbers:
//   p_1 < p_2 < ... < p_k distinct odd primes,
//   e_i = d_i^+ = (p_i + 1) / 2 >= 2 pairwise coprime (p_i = 2*e_i - 1),
//   2 * m * prod(e_i) = prod(2*e_i - 1) + 1,   1 <= m <= 2^(k-1) - 1.
//
// Features:
//   - Exact U256 arithmetic for lower/upper bound products (no silent u128 overflow)
//   - Depth-2 (m, e_1, e_2) work-item enumeration in descending m order with
//     round-robin sharding (work_idx % shard_count == shard_index) to eliminate
//     m = 2^(k-1) - 1 skew stragglers
//   - Pure std::thread::scope multi-threading inside each shard (4 cores/runner)
//   - Default no-arg run: k = 5 4-shard parity check against unsharded baseline + tamper tests
//   - Offload CLI: --k <K> --shard-index <I> --shard-count <N> [--only-m <M>] [--max-nodes <L>] [--threads <T>]

use std::env;
use std::fs;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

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
    // Deterministic 12-base Miller-Rabin ceiling (Sorenson & Webster 2017)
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
/// Returns Some(true/false), or None on U256 overflow.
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
    overflows: u64,
    capped: bool,
    solutions: Vec<(u128, Vec<u128>)>,
}

fn search_recursive(
    k: usize,
    m: u128,
    idx: usize,
    es: &mut [u128],
    p_cur: u128,
    e_cur: u128,
    min_e: u128,
    has_even: bool,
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
        if p >= 3_317_044_064_679_887_385_961_981u128 {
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
    assert!(split_depth == 2 || split_depth == 3, "split_depth must be 2 or 3");
    let effective_depth = if split_depth == 3 && k >= 4 { 3 } else { 2 };
    let m_max = (1u128 << (k - 1)) - 1;
    let mut items = Vec::new();
    let m_values: Vec<u128> = match only_m {
        Some(m) => {
            assert!(m >= 1 && m <= m_max, "only_m={m} out of range 1..={m_max}");
            vec![m]
        }
        None => (1..=m_max).rev().collect(),
    };

    for m in m_values {
        if !upper_bound_ok(m, 1, 1, k) {
            continue;
        }
        let mut e1 = 2u128;
        while lower_bound_ok(m, 1, 1, e1, k).unwrap_or(false) {
            let p1 = 2 * e1 - 1;
            if is_prime(p1) && upper_bound_ok(m, p1, e1, k - 1) {
                let has_even1 = e1 % 2 == 0;
                let mut e2 = e1 + 1;
                if has_even1 && e2 % 2 == 0 {
                    e2 += 1;
                }
                let step2 = if has_even1 { 2u128 } else { 1u128 };
                while lower_bound_ok(m, p1, e1, e2, k - 1).unwrap_or(false) {
                    if gcd(e1, e2) == 1 {
                        let p2 = 2 * e2 - 1;
                        if is_prime(p2) {
                            if effective_depth == 2 {
                                items.push(WorkItem { m, e1, e2, e3: None });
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
                                    let mut e3 = e2 + 1;
                                    if has_even2 && e3 % 2 == 0 {
                                        e3 += 1;
                                    }
                                    let step3 = if has_even2 { 2u128 } else { 1u128 };
                                    while lower_bound_ok(m, p12, e12, e3, k - 2).unwrap_or(false) {
                                        if gcd(e12, e3) == 1 {
                                            let p3 = 2 * e3 - 1;
                                            if is_prime(p3) {
                                                items.push(WorkItem { m, e1, e2, e3: Some(e3) });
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
    overflows: u64,
    capped: bool,
    elapsed_ms: u128,
    solutions: Vec<(u128, Vec<u128>)>,
}

fn run_sharded(
    k: usize,
    shard_index: usize,
    shard_count: usize,
    only_m: Option<u128>,
    max_nodes: Option<u64>,
    threads: usize,
    split_depth: usize,
) -> RunSummary {
    let t0 = Instant::now();
    assert!(shard_count >= 1 && shard_index < shard_count);
    let all_items = enumerate_work_items(k, only_m, split_depth);
    let work_items_total = all_items.len();

    // Round-robin assignment across descending-m depth-2 work items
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
        overflows: total_overflows,
        capped: any_capped,
        elapsed_ms: t0.elapsed().as_millis(),
        solutions: all_solutions,
    }
}

fn run_parity_and_tamper_tests() {
    // 1. Exact k=4 4-shard parity (must find both solutions: 30222023 and 193849487)
    let mut k4_sols = Vec::new();
    let mut k4_leaves = 0u64;
    for s in 0..4 {
        let r = run_sharded(4, s, 4, None, None, 2, 2);
        assert_eq!(r.overflows, 0);
        assert!(!r.capped);
        k4_leaves += r.leaf_checks;
        k4_sols.extend(r.solutions);
    }
    k4_sols.sort();
    assert_eq!(k4_leaves, 59, "k=4 sharded leaf count mismatch (depth-2)");
    assert_eq!(
        k4_sols,
        vec![
            (7, vec![13, 17, 661, 1327]),
            (7, vec![13, 23, 61, 1657]),
        ]
    );

    let mut k4_d3_leaves = 0u64;
    let mut k4_d3_sols = Vec::new();
    for s in 0..4 {
        let r = run_sharded(4, s, 4, None, None, 2, 3);
        assert_eq!(r.overflows, 0);
        assert!(!r.capped);
        k4_d3_leaves += r.leaf_checks;
        k4_d3_sols.extend(r.solutions);
    }
    k4_d3_sols.sort();
    assert_eq!(k4_d3_leaves, 59, "k=4 sharded leaf count mismatch (depth-3)");
    assert_eq!(k4_d3_sols, k4_sols, "k=4 depth-3 solution mismatch");

    // 2. Exact k=5 4-shard parity (must match unsharded baseline: 91,592 leaves, 0 solutions)
    let mut k5_leaves = 0u64;
    let mut k5_sols = Vec::new();
    for s in 0..4 {
        let r = run_sharded(5, s, 4, None, None, 2, 2);
        assert_eq!(r.overflows, 0);
        assert!(!r.capped);
        k5_leaves += r.leaf_checks;
        k5_sols.extend(r.solutions);
    }
    assert_eq!(k5_leaves, 91_592, "k=5 sharded leaf count mismatch (depth-2)");
    assert!(k5_sols.is_empty(), "k=5 must be empty (depth-2)");

    let mut k5_d3_leaves = 0u64;
    let mut k5_d3_sols = Vec::new();
    for s in 0..4 {
        let r = run_sharded(5, s, 4, None, None, 2, 3);
        assert_eq!(r.overflows, 0);
        assert!(!r.capped);
        k5_d3_leaves += r.leaf_checks;
        k5_d3_sols.extend(r.solutions);
    }
    assert_eq!(k5_d3_leaves, 91_592, "k=5 sharded leaf count mismatch (depth-3)");
    assert!(k5_d3_sols.is_empty(), "k=5 must be empty (depth-3)");

    // 3. Negative tamper tests
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 31]), Some(3));
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 11, 17]), None);
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 29]), None);
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 7, 19]), None);
    println!("[PASS] Sharded 4-way depth-2 & depth-3 parity verified: k=4 (2 sols, 59 leaves), k=5 (0 sols, 91592 leaves); 4/4 tamper checks passed.");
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
            other => panic!("Unknown CLI flag: {other}"),
        }
        i += 1;
    }

    let res = run_sharded(k, shard_index, shard_count, only_m, max_nodes, threads, split_depth);
    let only_m_json = match only_m {
        Some(m) => m.to_string(),
        None => "null".to_string(),
    };
    let json = format!(
        "{{\n  \"k\": {k},\n  \"shard_index\": {shard_index},\n  \"shard_count\": {shard_count},\n  \"only_m\": {only_m_json},\n  \"threads\": {threads},\n  \"split_depth\": {split_depth},\n  \"work_items_total\": {},\n  \"work_items_assigned\": {},\n  \"work_items_completed\": {},\n  \"nodes\": {},\n  \"leaf_checks\": {},\n  \"overflows\": {},\n  \"capped\": {},\n  \"elapsed_ms\": {},\n  \"solutions\": {}\n}}\n",
        res.work_items_total,
        res.work_items_assigned,
        res.work_items_completed,
        res.nodes,
        res.leaf_checks,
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
}
