#![forbid(unsafe_code)]
// Zero-float, zero-unsafe exact exhaustive verifier for the a = -1 Lucas-Carmichael sibling
// of minimally non-cyclic Carmichael numbers:
//   p_1 < p_2 < ... < p_k distinct odd primes,
//   d_i^+ = (p_i + 1) / 2 >= 2 pairwise coprime (so p_i = 2*d_i^+ - 1),
//   2 * m * prod(d_i^+) = prod(2*d_i^+ - 1) + 1.
//
// Certifies k = 3, 4, 5 exhaustively (zero floats, checked u128 arithmetic):
//   - k = 3: exactly 1 solution:  {5, 13, 31} (d^+ = [3, 7, 16], m = 3)
//   - k = 4: exactly 2 solutions: {13, 17, 661, 1327} (m = 7), {13, 23, 61, 1657} (m = 7)
//   - k = 5: exactly 0 solutions
//
// Usage:
//   verify_lucas_carmichael_sibling          (certifies k = 3, 4, 5 + negative tamper tests)

use std::time::Instant;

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

/// Exact verifier for the a = -1 Lucas-Carmichael sibling equation.
/// Checks: len >= 3, strictly increasing odd primes, pairwise coprime d_i^+ = (p_i + 1)/2,
/// and 2 * prod(d_i^+) | (prod(p_i) + 1).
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
        e_prod = e_prod.checked_mul(ei).expect("overflow in e_prod");
        n = n.checked_mul(p).expect("overflow in n");
    }
    let lam = 2u128.checked_mul(e_prod).expect("overflow in lam");
    let num = n.checked_add(1).expect("overflow in n + 1");
    if num % lam == 0 {
        Some(num / lam)
    } else {
        None
    }
}

/// Check if the smallest possible completion [e_next, e_next+1, ..., e_next+rem-1]
/// (without primality or coprimality) still satisfies:
///   p_cur * prod_{t=0}^{rem-1} (2*(e_next+t) - 1) + 1 <= 2 * m * e_cur * prod_{t=0}^{rem-1} (e_next+t).
/// Since f(e) = (2e - 1)/e is strictly increasing, if this fails, NO larger e_next can succeed.
fn lower_bound_ok(m: u128, p_cur: u128, e_cur: u128, e_next: u128, rem: usize) -> bool {
    let mut lhs = p_cur;
    let mut rhs = 2u128
        .checked_mul(m)
        .expect("u128 overflow in 2*m")
        .checked_mul(e_cur)
        .expect("u128 overflow in 2*m*e_cur");
    for t in 0..rem {
        let et = e_next + (t as u128);
        lhs = lhs.checked_mul(2 * et - 1).expect("u128 overflow in lhs");
        rhs = rhs.checked_mul(et).expect("u128 overflow in rhs");
    }
    lhs.checked_add(1).expect("u128 overflow in lhs+1") <= rhs
}

/// Check if the strict upper bound f(e) < 2 permits a solution:
///   2 * m * e_cur < 2^rem * p_cur  <==>  m * e_cur < 2^(rem - 1) * p_cur.
fn upper_bound_ok(m: u128, p_cur: u128, e_cur: u128, rem: usize) -> bool {
    debug_assert!(rem >= 1);
    let lhs = m.checked_mul(e_cur).expect("u128 overflow in m*e_cur");
    let rhs = p_cur
        .checked_mul(1u128 << (rem - 1))
        .expect("u128 overflow in 2^(rem-1)*p_cur");
    lhs < rhs
}

struct Stats {
    nodes: u64,
    leaf_checks: u64,
    solutions: Vec<(u128, Vec<u128>)>, // (m, primes)
}

fn search(
    k: usize,
    m: u128,
    idx: usize,
    es: &mut [u128],
    p_cur: u128,
    e_cur: u128,
    min_e: u128,
    has_even: bool,
    stats: &mut Stats,
) {
    stats.nodes += 1;
    let rem = k - idx;

    if !upper_bound_ok(m, p_cur, e_cur, rem) {
        return;
    }

    if rem == 1 {
        // Solve P_cur * (2*e - 1) + 1 = 2 * m * E_cur * e
        //   ==> 2 * (P_cur - m * E_cur) * e = P_cur - 1.
        let me = m.checked_mul(e_cur).expect("u128 overflow");
        if p_cur <= me {
            return;
        }
        let diff = p_cur - me;
        let num = p_cur - 1;
        let denom = 2u128.checked_mul(diff).expect("u128 overflow");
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
        let p = 2 * e - 1;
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
    while lower_bound_ok(m, p_cur, e_cur, e, rem) {
        if gcd(e_cur, e) == 1 {
            let p = 2 * e - 1;
            if is_prime(p) {
                es[idx] = e;
                search(
                    k,
                    m,
                    idx + 1,
                    es,
                    p_cur.checked_mul(p).expect("u128 overflow in p_cur"),
                    e_cur.checked_mul(e).expect("u128 overflow in e_cur"),
                    e + 1,
                    has_even || e % 2 == 0,
                    stats,
                );
            }
        }
        e += step;
    }
}

fn certify_k(k: usize) -> (u64, u64, Vec<(u128, Vec<u128>)>, u128) {
    let t0 = Instant::now();
    let m_max = (1u128 << (k - 1)) - 1;
    let mut stats = Stats {
        nodes: 0,
        leaf_checks: 0,
        solutions: Vec::new(),
    };
    let mut es = vec![0u128; k];
    for m in 1..=m_max {
        search(k, m, 0, &mut es, 1, 1, 2, false, &mut stats);
    }
    stats.solutions.sort_by_key(|(_, ps)| {
        let mut prod = 1u128;
        for &p in ps {
            prod = prod.checked_mul(p).expect("overflow in sort key");
        }
        prod
    });
    let elapsed_ms = t0.elapsed().as_millis();
    (stats.nodes, stats.leaf_checks, stats.solutions, elapsed_ms)
}

fn run_tamper_tests() {
    // Valid witnesses must pass with exact multipliers
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 31]), Some(3));
    assert_eq!(verify_lucas_carmichael_sibling(&[13, 17, 661, 1327]), Some(7));
    assert_eq!(verify_lucas_carmichael_sibling(&[13, 23, 61, 1657]), Some(7));

    // Negative tamper tests must all be rejected
    // 1. Carmichael a=+1 solution (561) is NOT a=-1 Lucas-Carmichael
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 11, 17]), None);
    // 2. Perturbed prime (31 -> 29)
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 29]), None);
    // 3. Composite factor (15 instead of 13)
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 15, 31]), None);
    // 4. Non-coprime d^+ (5 -> d^+=3, 11 -> d^+=6, gcd=3)
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 11, 31]), None);
    // 5. Wrong length (k = 2)
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13]), None);
    // 6. Unsorted primes
    assert_eq!(verify_lucas_carmichael_sibling(&[13, 5, 31]), None);
    // 7. Even prime 2 included
    assert_eq!(verify_lucas_carmichael_sibling(&[2, 5, 13]), None);
    // 8. Wrong k=4 perturbation (1327 -> 1321)
    assert_eq!(verify_lucas_carmichael_sibling(&[13, 17, 661, 1321]), None);
    // 9. Standard Lucas-Carmichael 399 = 3*7*19 has d^+ = [2, 4, 10] (not pairwise coprime)
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 7, 19]), None);
    println!("[PASS] Negative tamper tests: 9/9 invalid perturbations rejected; 3/3 witnesses verified.");
}

fn main() {
    println!("=== a = -1 Lucas-Carmichael Sibling Exhaustive Certification (zero-float, zero-unsafe) ===");
    println!("Constraint: p_i = 2*d_i^+ - 1 distinct odd primes, d_i^+ pairwise coprime, 1 <= m <= 2^(k-1) - 1\n");
    println!("{:<4} | {:>12} | {:>12} | {:>9} | {:>10} | {}", "k", "nodes", "leaf_checks", "solutions", "time_ms", "details");
    println!("{}", "-".repeat(100));

    let (n3, l3, s3, t3) = certify_k(3);
    assert_eq!(s3.len(), 1, "expected 1 solution for k=3");
    assert_eq!(s3[0], (3, vec![5, 13, 31]));
    println!(
        "{:<4} | {:>12} | {:>12} | {:>9} | {:>10} | m=3, ps={:?}, N={}",
        3, n3, l3, s3.len(), t3, s3[0].1, 5u128 * 13 * 31
    );

    let (n4, l4, s4, t4) = certify_k(4);
    assert_eq!(s4.len(), 2, "expected 2 solutions for k=4");
    assert_eq!(s4[0], (7, vec![13, 23, 61, 1657]));
    assert_eq!(s4[1], (7, vec![13, 17, 661, 1327]));
    let s4_str: Vec<String> = s4
        .iter()
        .map(|(m, ps)| {
            let n: u128 = ps.iter().product();
            format!("(m={m}, ps={ps:?}, N={n})")
        })
        .collect();
    println!(
        "{:<4} | {:>12} | {:>12} | {:>9} | {:>10} | {}",
        4, n4, l4, s4.len(), t4, s4_str.join("; ")
    );

    let (n5, l5, s5, t5) = certify_k(5);
    assert_eq!(s5.len(), 0, "expected 0 solutions for k=5");
    println!(
        "{:<4} | {:>12} | {:>12} | {:>9} | {:>10} | empty",
        5, n5, l5, s5.len(), t5
    );

    println!();
    run_tamper_tests();
    println!("PASS: a = -1 Lucas-Carmichael sibling certified for k = 3 (1), k = 4 (2), k = 5 (0).");
}
