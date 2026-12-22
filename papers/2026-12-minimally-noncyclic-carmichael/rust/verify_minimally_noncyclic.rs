#![forbid(unsafe_code)]

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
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
                res = (res + x) % m;
            }
            x = (x << 1) % m;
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
    // Deterministic 12-base Miller-Rabin is exact for all candidate primes p_i < 3.317e24
    assert!(
        n < 3_317_044_064_679_887_385_961_981u128,
        "deterministic 12-base Miller-Rabin ceiling exceeded"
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

fn verify_carmichael_delta1(ps: &[u128]) -> bool {
    if ps.len() < 3 {
        return false;
    }
    let mut n = 1u128;
    let mut d_prod = 1u128;
    for (i, &p) in ps.iter().enumerate() {
        if p < 3 || p % 2 == 0 || !is_prime(p) {
            return false;
        }
        if i > 0 && p <= ps[i - 1] {
            return false;
        }
        let di = (p - 1) / 2;
        if gcd(d_prod, di) != 1 {
            return false;
        }
        d_prod = d_prod.checked_mul(di).expect("overflow in d_prod");
        n = n.checked_mul(p).expect("overflow in n");
    }
    let lam = 2u128.checked_mul(d_prod).expect("overflow in lam");
    (n - 1) % lam == 0
}

fn verify_lucas_carmichael_delta1(ps: &[u128]) -> bool {
    if ps.len() < 3 {
        return false;
    }
    let mut n = 1u128;
    let mut d_prod = 1u128;
    for (i, &p) in ps.iter().enumerate() {
        if p < 3 || p % 2 == 0 || !is_prime(p) {
            return false;
        }
        if i > 0 && p <= ps[i - 1] {
            return false;
        }
        let di = (p + 1) / 2;
        if gcd(d_prod, di) != 1 {
            return false;
        }
        d_prod = d_prod.checked_mul(di).expect("overflow in d_prod");
        n = n.checked_mul(p).expect("overflow in n");
    }
    let lam = 2u128.checked_mul(d_prod).expect("overflow in lam");
    (n + 1) % lam == 0
}

fn certify_k3_carmichael() -> Vec<u128> {
    let mut sols = Vec::new();
    let mut d1 = 1u128;
    loop {
        let lhs = (2 * d1 + 1)
            .checked_mul(2 * d1 + 3).unwrap()
            .checked_mul(2 * d1 + 5).unwrap() - 1;
        let rhs_min = 10u128
            .checked_mul(d1).unwrap()
            .checked_mul(d1 + 1).unwrap()
            .checked_mul(d1 + 2).unwrap();
        if lhs < rhs_min {
            break;
        }
        let p1 = 2 * d1 + 1;
        if is_prime(p1) {
            let m_max = lhs / (2 * d1 * (d1 + 1) * (d1 + 2));
            for m in 5..=m_max {
                if m * d1 <= 2 * p1 {
                    continue;
                }
                let mut d2 = d1 + 1;
                loop {
                    let num_ub = p1 * (2 * d2 + 1) * (2 * d2 + 3) - 1;
                    let den_ub = 2 * m * d1 * d2 * (d2 + 1);
                    if num_ub < den_ub {
                        break;
                    }
                    let p2 = 2 * d2 + 1;
                    if gcd(d1, d2) == 1 && is_prime(p2) {
                        let dh = m * d1 * d2;
                        let prod = p1 * p2;
                        if dh > prod {
                            let diff = dh - prod;
                            let num = prod - 1;
                            if num % (2 * diff) == 0 {
                                let d3 = num / (2 * diff);
                                if d3 > d2 && gcd(d1 * d2, d3) == 1 {
                                    let p3 = 2 * d3 + 1;
                                    if is_prime(p3) {
                                        assert!(verify_carmichael_delta1(&[p1, p2, p3]));
                                        sols.push(p1 * p2 * p3);
                                    }
                                }
                            }
                        }
                    }
                    d2 += 1;
                }
            }
        }
        d1 += 1;
    }
    sols.sort();
    sols
}

fn certify_k4_primality_free_empty() -> (u64, u64) {
    let mut sols = 0u64;
    let mut leaf_nodes = 0u64;
    let mut d1 = 1u128;
    loop {
        let lhs = (2 * d1 + 1)
            .checked_mul(2 * d1 + 3).unwrap()
            .checked_mul(2 * d1 + 5).unwrap()
            .checked_mul(2 * d1 + 7).unwrap() - 1;
        let rhs_min = 18u128
            .checked_mul(d1).unwrap()
            .checked_mul(d1 + 1).unwrap()
            .checked_mul(d1 + 2).unwrap()
            .checked_mul(d1 + 3).unwrap();
        if lhs < rhs_min {
            break;
        }
        let p1 = 2 * d1 + 1;
        let m_max = lhs / (2 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3));
        for m in 9..=m_max {
            if m * d1 <= 4 * p1 {
                continue;
            }
            let mut d2 = d1 + 1;
            loop {
                let num_ub = p1
                    .checked_mul(2 * d2 + 1).unwrap()
                    .checked_mul(2 * d2 + 3).unwrap()
                    .checked_mul(2 * d2 + 5).unwrap() - 1;
                let den_ub = (2 * m * d1)
                    .checked_mul(d2).unwrap()
                    .checked_mul(d2 + 1).unwrap()
                    .checked_mul(d2 + 2).unwrap();
                if num_ub < den_ub {
                    break;
                }
                if gcd(d1, d2) == 1 {
                    let p2 = 2 * d2 + 1;
                    let p12 = p1.checked_mul(p2).unwrap();
                    let d12 = d1.checked_mul(d2).unwrap();
                    if m * d12 > 2 * p12 {
                        let mut d3 = d2 + 1;
                        loop {
                            let num3 = p12
                                .checked_mul(2 * d3 + 1).unwrap()
                                .checked_mul(2 * d3 + 3).unwrap() - 1;
                            let den3 = (2 * m * d12)
                                .checked_mul(d3).unwrap()
                                .checked_mul(d3 + 1).unwrap();
                            if num3 < den3 {
                                break;
                            }
                            if gcd(d12, d3) == 1 {
                                leaf_nodes += 1;
                                let p3 = 2 * d3 + 1;
                                let prod = p12.checked_mul(p3).unwrap();
                                let dh = (m * d12).checked_mul(d3).unwrap();
                                if dh > prod {
                                    let diff = dh - prod;
                                    let num = prod - 1;
                                    if num % (2 * diff) == 0 {
                                        let d4 = num / (2 * diff);
                                        if d4 > d3 && gcd(d12 * d3, d4) == 1 {
                                            sols += 1;
                                        }
                                    }
                                }
                            }
                            d3 += 1;
                        }
                    }
                }
                d2 += 1;
            }
        }
        d1 += 1;
    }
    (sols, leaf_nodes)
}

fn certify_k5_carmichael_empty() -> (u64, u64) {
    let mut sols = 0u64;
    let mut d4_nodes = 0u64;
    let mut d1 = 1u128;
    loop {
        let lhs = (2 * d1 + 1)
            .checked_mul(2 * d1 + 3).unwrap()
            .checked_mul(2 * d1 + 5).unwrap()
            .checked_mul(2 * d1 + 7).unwrap()
            .checked_mul(2 * d1 + 9).unwrap() - 1;
        let rhs_min = 34u128
            .checked_mul(d1).unwrap()
            .checked_mul(d1 + 1).unwrap()
            .checked_mul(d1 + 2).unwrap()
            .checked_mul(d1 + 3).unwrap()
            .checked_mul(d1 + 4).unwrap();
        if lhs < rhs_min {
            break;
        }
        let p1 = 2 * d1 + 1;
        if is_prime(p1) {
            let m_max = lhs / (2 * d1 * (d1 + 1) * (d1 + 2) * (d1 + 3) * (d1 + 4));
            for m in 17..=m_max {
                if m * d1 <= 8 * p1 {
                    continue;
                }
                let mut d2 = d1 + 1;
                loop {
                    let num_ub = p1
                        .checked_mul(2 * d2 + 1).unwrap()
                        .checked_mul(2 * d2 + 3).unwrap()
                        .checked_mul(2 * d2 + 5).unwrap()
                        .checked_mul(2 * d2 + 7).unwrap() - 1;
                    let den_ub = (2 * m * d1)
                        .checked_mul(d2).unwrap()
                        .checked_mul(d2 + 1).unwrap()
                        .checked_mul(d2 + 2).unwrap()
                        .checked_mul(d2 + 3).unwrap();
                    if num_ub < den_ub {
                        break;
                    }
                    let p2 = 2 * d2 + 1;
                    if gcd(d1, d2) == 1 && is_prime(p2) {
                        let p12 = p1.checked_mul(p2).unwrap();
                        let d12 = d1.checked_mul(d2).unwrap();
                        if m * d12 > 4 * p12 {
                            let mut d3 = d2 + 1;
                            loop {
                                let num3 = p12
                                    .checked_mul(2 * d3 + 1).unwrap()
                                    .checked_mul(2 * d3 + 3).unwrap()
                                    .checked_mul(2 * d3 + 5).unwrap() - 1;
                                let den3 = (2 * m * d12)
                                    .checked_mul(d3).unwrap()
                                    .checked_mul(d3 + 1).unwrap()
                                    .checked_mul(d3 + 2).unwrap();
                                if num3 < den3 {
                                    break;
                                }
                                let p3 = 2 * d3 + 1;
                                if gcd(d12, d3) == 1 && is_prime(p3) {
                                    let p123 = p12.checked_mul(p3).unwrap();
                                    let d123 = d12.checked_mul(d3).unwrap();
                                    if m * d123 > 2 * p123 {
                                        let mut d4 = d3 + 1;
                                        loop {
                                            let num4 = p123
                                                .checked_mul(2 * d4 + 1).unwrap()
                                                .checked_mul(2 * d4 + 3).unwrap() - 1;
                                            let den4 = (2 * m * d123)
                                                .checked_mul(d4).unwrap()
                                                .checked_mul(d4 + 1).unwrap();
                                            if num4 < den4 {
                                                break;
                                            }
                                            let p4 = 2 * d4 + 1;
                                            if gcd(d123, d4) == 1 && is_prime(p4) {
                                                d4_nodes += 1;
                                                let prod = p123.checked_mul(p4).unwrap();
                                                let dh = (m * d123).checked_mul(d4).unwrap();
                                                if dh > prod {
                                                    let diff = dh - prod;
                                                    let num = prod - 1;
                                                    if num % (2 * diff) == 0 {
                                                        let d5 = num / (2 * diff);
                                                        if d5 > d4 && gcd(d123 * d4, d5) == 1 {
                                                            let p5 = 2 * d5 + 1;
                                                            if is_prime(p5) {
                                                                sols += 1;
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                            d4 += 1;
                                        }
                                    }
                                }
                                d3 += 1;
                            }
                        }
                    }
                    d2 += 1;
                }
            }
        }
        d1 += 1;
    }
    (sols, d4_nodes)
}

fn certify_k3_lucas_carmichael() -> (Vec<u128>, u64) {
    // Dual parameters: p_i = 2*e_i - 1, e_i >= 2, pairwise coprime,
    // 2*e1*e2*e3 | (p1*p2*p3 + 1), m = (p1*p2*p3 + 1) / (2*e1*e2*e3).
    // Since (2e1-1)(2e2-1)(2e3-1) + 1 < 8*e1*e2*e3 for all 2 <= e1 < e2 < e3,
    // we have m in {1, 2, 3}.
    let mut sols = Vec::new();
    let mut coprime_e2_nodes = 0u64;
    let mut e1 = 2u128;
    loop {
        let f_lb_num = (2 * e1 - 1)
            .checked_mul(2 * e1 + 1).unwrap()
            .checked_mul(2 * e1 + 3).unwrap();
        let f_lb_den = 6u128
            .checked_mul(e1).unwrap()
            .checked_mul(e1 + 1).unwrap()
            .checked_mul(e1 + 2).unwrap();
        if f_lb_num >= f_lb_den {
            break;
        }
        let p1 = 2 * e1 - 1;
        if is_prime(p1) {
            for m in 1u128..=3u128 {
                if m * e1 >= 2 * p1 {
                    continue;
                }
                let mut e2 = e1 + 1;
                loop {
                    let lhs = (2 * m * e1)
                        .checked_mul(e2).unwrap()
                        .checked_mul(e2 + 1).unwrap();
                    let rhs = p1
                        .checked_mul(2 * e2 - 1).unwrap()
                        .checked_mul(2 * e2 + 1).unwrap();
                    if lhs <= rhs {
                        break;
                    }
                    if gcd(e1, e2) == 1 {
                        let p2 = 2 * e2 - 1;
                        if is_prime(p2) {
                            coprime_e2_nodes += 1;
                            let p12 = p1.checked_mul(p2).unwrap();
                            let me12 = (m * e1).checked_mul(e2).unwrap();
                            if p12 > me12 {
                                let diff = p12 - me12;
                                let num = p12 - 1;
                                if num % (2 * diff) == 0 {
                                    let e3 = num / (2 * diff);
                                    if e3 > e2 && gcd(e1 * e2, e3) == 1 {
                                        let p3 = 2 * e3 - 1;
                                        if is_prime(p3) {
                                            assert!(verify_lucas_carmichael_delta1(&[p1, p2, p3]));
                                            sols.push(p1 * p2 * p3);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    e2 += 1;
                }
            }
        }
        e1 += 1;
    }
    sols.sort();
    (sols, coprime_e2_nodes)
}

fn main() {
    // 1. Complete k=3 classification
    let k3 = certify_k3_carmichael();
    assert_eq!(k3, vec![561, 6601], "k=3 classification mismatch");
    println!("[PASS] k=3 Carmichael (delta=1): exact solutions = {:?}", k3);

    // 2. Complete k=4 primality-free emptiness
    let (k4_sols, k4_leaves) = certify_k4_primality_free_empty();
    assert_eq!(k4_sols, 0, "k=4 primality-free should be empty");
    println!("[PASS] k=4 primality-free (delta=1): 0 solutions ({} coprime d3-nodes checked)", k4_leaves);

    // 3. Complete k=5 Carmichael emptiness
    let (k5_sols, k5_nodes) = certify_k5_carmichael_empty();
    assert_eq!(k5_sols, 0, "k=5 Carmichael should be empty");
    println!("[PASS] k=5 Carmichael (delta=1): 0 solutions ({} prime d4-nodes checked)", k5_nodes);

    // 4. Complete k=3 Lucas-Carmichael uniqueness + k=4 witnesses
    let (k3_lucas, k3_lucas_nodes) = certify_k3_lucas_carmichael();
    assert_eq!(k3_lucas, vec![2015], "k=3 Lucas-Carmichael uniqueness mismatch");
    println!("[PASS] k=3 Lucas-Carmichael (delta=1): exact solutions = {:?} ({} prime coprime e2-nodes checked)", k3_lucas, k3_lucas_nodes);
    assert!(verify_lucas_carmichael_delta1(&[5, 13, 31]));
    assert!(verify_lucas_carmichael_delta1(&[13, 23, 61, 1657]));
    assert!(verify_lucas_carmichael_delta1(&[13, 17, 661, 1327]));
    println!("[PASS] Dual Lucas-Carmichael (delta=1): verified k=3 (2015) and k=4 (30222023, 193849487)");

    // 5. Negative tamper tests
    assert!(!verify_carmichael_delta1(&[5, 13, 17]), "1105 has delta=4 != 1");
    assert!(!verify_carmichael_delta1(&[7, 13, 19]), "1729 has delta=9 != 1");
    assert!(!verify_carmichael_delta1(&[3, 11, 19]), "627 is not Carmichael");
    assert!(!verify_lucas_carmichael_delta1(&[3, 11, 17]), "561 is not Lucas-Carmichael");
    println!("[PASS] Negative tamper tests: 4/4 rejected as expected");
}
