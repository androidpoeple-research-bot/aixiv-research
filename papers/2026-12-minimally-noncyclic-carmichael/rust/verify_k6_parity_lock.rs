#![forbid(unsafe_code)]
// Zero-float, zero-unsafe exact exhaustive verifier for k = 6 minimally non-cyclic Carmichael numbers.
// Uses the Mod-4 + Mod-3 Parity Lock Theorem (proved in lean/ParityLock.lean for all even k):
//   - Every d_i > 1 with prime 2*d_i + 1 satisfies d_i == 5 (mod 6)
//   - If d_1 == 1: m == 2 (mod 6), m in {38, 44, 50, 56}
//   - If d_1 > 1:  6 | m, m == 36, d_1 in {5, 11}
//
// Usage:
//   verify_k6_parity_lock          (runs the all-prime k=6 certification: 3,942,982 nodes, < 1s)
//   verify_k6_parity_lock --full   (also runs the 1,970,668,299-node mod-6-only certification)

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn is_prime(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    if n % 2 == 0 {
        return n == 2;
    }
    if n % 3 == 0 {
        return n == 3;
    }
    let mut i = 5u128;
    while i.checked_mul(i).expect("u128 overflow in is_prime") <= n {
        if n % i == 0 || n % (i + 2) == 0 {
            return false;
        }
        i += 6;
    }
    true
}

fn upper_bound_ok(m: u128, p_cur: u128, d_cur: u128, d_next: u128, rem: usize) -> bool {
    let mut lhs = 2u128
        .checked_mul(m)
        .expect("u128 overflow")
        .checked_mul(d_cur)
        .expect("u128 overflow");
    let mut rhs = p_cur;
    for t in 0..rem {
        let dt = d_next + 6 * (t as u128);
        lhs = lhs.checked_mul(dt).expect("u128 overflow");
        rhs = rhs.checked_mul(2 * dt + 1).expect("u128 overflow");
    }
    lhs < rhs
}

fn lower_bound_ok(m: u128, p_cur: u128, d_cur: u128, rem: usize) -> bool {
    let lhs = 2u128
        .checked_mul(m)
        .expect("u128 overflow")
        .checked_mul(d_cur)
        .expect("u128 overflow");
    let rhs = p_cur.checked_mul(1u128 << rem).expect("u128 overflow");
    lhs > rhs
}

struct Stats {
    nodes: u64,
    solutions: Vec<(u128, [u128; 6])>,
}

fn search(
    m: u128,
    idx: usize,
    ds: &mut [u128; 6],
    p_cur: u128,
    d_cur: u128,
    min_d: u128,
    require_prime: bool,
    stats: &mut Stats,
) {
    stats.nodes += 1;
    let rem = 6 - idx;

    if !lower_bound_ok(m, p_cur, d_cur, rem) {
        return;
    }

    if idx == 5 {
        let lhs_coeff = 2u128
            .checked_mul(m)
            .expect("u128 overflow")
            .checked_mul(d_cur)
            .expect("u128 overflow");
        let rhs_coeff = 2u128.checked_mul(p_cur).expect("u128 overflow");
        if lhs_coeff <= rhs_coeff {
            return;
        }
        let denom = lhs_coeff - rhs_coeff;
        let numer = p_cur - 1;
        if numer % denom != 0 {
            return;
        }
        let d5 = numer / denom;
        if d5 < min_d || d5 % 6 != 5 {
            return;
        }
        for &prev in ds.iter().take(5) {
            if gcd(prev, d5) != 1 {
                return;
            }
        }
        if require_prime && !is_prime(2 * d5 + 1) {
            return;
        }
        ds[5] = d5;
        stats.solutions.push((m, *ds));
        return;
    }

    let mut d = min_d;
    while upper_bound_ok(m, p_cur, d_cur, d, rem) {
        let mut coprime = true;
        for &prev in ds.iter().take(idx) {
            if gcd(prev, d) != 1 {
                coprime = false;
                break;
            }
        }
        if coprime && (!require_prime || is_prime(2 * d + 1)) {
            ds[idx] = d;
            search(
                m,
                idx + 1,
                ds,
                p_cur.checked_mul(2 * d + 1).expect("u128 overflow"),
                d_cur.checked_mul(d).expect("u128 overflow"),
                d + 6,
                require_prime,
                stats,
            );
        }
        d += 6;
    }
}

fn run_case(label: &str, require_prime: bool) -> (u64, usize) {
    let mut stats = Stats {
        nodes: 0,
        solutions: Vec::new(),
    };
    for &m in &[38u128, 44, 50, 56] {
        let mut ds = [0u128; 6];
        ds[0] = 1;
        let before = stats.nodes;
        search(m, 1, &mut ds, 3, 1, 5, require_prime, &mut stats);
        println!("  [{label}] d1=1, m={m}: {} nodes", stats.nodes - before);
    }
    for &d1 in &[5u128, 11] {
        let mut ds = [0u128; 6];
        ds[0] = d1;
        let before = stats.nodes;
        search(
            36,
            1,
            &mut ds,
            2 * d1 + 1,
            d1,
            d1 + 6,
            require_prime,
            &mut stats,
        );
        println!("  [{label}] d1={d1}, m=36: {} nodes", stats.nodes - before);
    }
    println!(
        "Total [{label}] nodes: {}, solutions: {}",
        stats.nodes,
        stats.solutions.len()
    );
    (stats.nodes, stats.solutions.len())
}

fn main() {
    let full = std::env::args().any(|a| a == "--full");

    println!("=== k = 6 Exact Exhaustive Certification (all-prime, Mod-4+Mod-3 Parity Lock) ===");
    let (prime_nodes, prime_sols) = run_case("prime", true);
    assert_eq!(prime_nodes, 3_942_982);
    assert_eq!(prime_sols, 0);

    if full {
        println!("\n=== k = 6 Exact Exhaustive Certification (mod-6 lock only, no primality) ===");
        let (mod6_nodes, mod6_sols) = run_case("mod6", false);
        assert_eq!(mod6_nodes, 1_970_668_299);
        assert_eq!(mod6_sols, 0);
    }
    println!("PASS: k = 6 minimally non-cyclic Carmichael emptiness certified.");
}
