#![forbid(unsafe_code)]

//! Zero-float exact verifier for:
//! "Exact Maximal Energy of Multi-Prime Even-Total-Exponent Integral Circulant Graphs
//!  via Sum-of-Squares Bipartite Cut Induction" (v5: p_k >= 7 general prime powers,
//!  p_k >= 5 squarefree, and mixed 5^1 * prod_{k>=2} p_k^{a_k} with p_k >= 11)
//!
//! Checks:
//! 1. Exact telescopic decomposition of B_a(p) into H_j(p) + (E_a or H_1(p-1)),
//!    exact 2-step identity g_a(p) - g_{a-2}(p) = p^{a-2}(p-1)^2, 1D 2/3 ratio for p >= 7,
//!    and outermost block dominance for p >= 11.
//! 2. Exact rational LDL^T PSD/PD certification of Delta_a(p) +/- B_a(p) across p in {5,7,11,13,17}.
//! 3. Exact exhaustive energy maximization across all 2^(tau(n)-1)-1 nonempty proper divisor sets
//!    for 14 multi-prime even-Omega(n) orders with r in {2, 3, 4} (12 theorem-regime orders
//!    spanning squarefree p >= 5, general prime powers p >= 7, and mixed 5^1 * p_k >= 11,
//!    plus 2 exploratory small-prime orders).
//! 4. Five negative tamper tests (r=1, odd Omega(n), p=2, non-PD Delta_1(3)+B_1(3),
//!    and non-PSD Delta(H_3(5))+H_3(5)).

fn phi_pp(p: i128, k: u32) -> i128 {
    if k == 0 { 1 } else { (p - 1) * p.pow(k - 1) }
}

fn ram_pp(p: i128, m: u32, y: u32) -> i128 {
    if m == 0 {
        1
    } else if y >= m {
        phi_pp(p, m)
    } else if y + 1 == m {
        -p.pow(m - 1)
    } else {
        0
    }
}

fn b_entry(p: i128, a: u32, y: u32, x: u32) -> i128 {
    let s1: i128 = if (a - y) % 2 == 0 { 1 } else { -1 };
    let s2: i128 = if x % 2 == 0 { 1 } else { -1 };
    s1 * phi_pp(p, a - y) * ram_pp(p, a - x, y) * s2
}

fn p_entry(j: u32, u: u32, v: u32) -> i128 {
    if j == 0 {
        if u == 0 && v == 0 { 1 } else { 0 }
    } else if u + v == j - 1 || u + v == j {
        1
    } else {
        0
    }
}

fn h_embedded(a: u32, j: u32, c: i128, y: u32, x: u32) -> i128 {
    let off = a - j;
    if y < off || x < off {
        return 0;
    }
    let u = y - off;
    let v = x - off;
    let pj = p_entry(j, u, v);
    let pj1 = if u >= 1 && v >= 1 {
        p_entry(j - 1, u - 1, v - 1)
    } else {
        0
    };
    c * pj - pj1
}

fn d_closed(p: i128, k: u32) -> i128 {
    let mut s = (2 * (k as i128) + 1) * p.pow(k);
    for j in 0..k {
        let sign: i128 = if (k - j) % 2 == 0 { 1 } else { -1 };
        s += 4 * sign * ((j as i128) + 1) * p.pow(j);
    }
    s
}

fn g_closed(p: i128, k: u32) -> i128 {
    let sign: i128 = if k % 2 == 0 { 1 } else { -1 };
    let num = p.pow(k) * (p - 1) + 2 * sign;
    assert_eq!(num % (p + 1), 0);
    num / (p + 1)
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

#[derive(Clone, Copy)]
struct Rat(i128, i128);
impl Rat {
    fn new(n: i128, d: i128) -> Self {
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd(n, d);
        Rat(n / g, d / g)
    }
    fn sub(self, o: Self) -> Self { Rat::new(self.0 * o.1 - o.0 * self.1, self.1 * o.1) }
    fn mul(self, o: Self) -> Self { Rat::new(self.0 * o.0, self.1 * o.1) }
    fn div(self, o: Self) -> Self { Rat::new(self.0 * o.1, self.1 * o.0) }
}

fn check_psd(mat: &[Vec<i128>]) -> (bool, bool) {
    let n = mat.len();
    let mut a: Vec<Vec<Rat>> = mat
        .iter()
        .map(|r| r.iter().map(|&v| Rat(v, 1)).collect())
        .collect();
    let mut psd = true;
    let mut pd = true;
    for k in 0..n {
        let piv = a[k][k];
        if piv.0 < 0 {
            return (false, false);
        } else if piv.0 == 0 {
            pd = false;
            for row in a.iter().take(n).skip(k + 1) {
                if row[k].0 != 0 {
                    psd = false;
                    break;
                }
            }
            if !psd {
                return (false, false);
            }
        } else {
            for i in (k + 1)..n {
                let factor = a[i][k].div(piv);
                for j in i..n {
                    let sub = factor.mul(a[j][k]);
                    a[i][j] = a[i][j].sub(sub);
                    a[j][i] = a[i][j];
                }
            }
        }
    }
    (psd, pd)
}

fn verify_telescopic_and_closed_forms() {
    let primes = [3i128, 5, 7, 11, 13, 17, 19, 23];
    let mut checked = 0usize;
    for &p in &primes {
        for a in 1..=7u32 {
            let mut total = 0i128;
            let mut last_row = 0i128;
            for y in 0..=a {
                let mut rs = 0i128;
                for x in 0..=a {
                    let b = b_entry(p, a, y, x);
                    total += b;
                    rs += b;
                    let mut recon = 0i128;
                    let mut j = a;
                    while j >= 2 {
                        recon += p.pow(j - 2) * (p - 1) * h_embedded(a, j, p, y, x);
                        j -= 2;
                    }
                    if j == 1 {
                        recon += h_embedded(a, 1, p - 1, y, x);
                    } else if y == a && x == a {
                        recon += 1;
                    }
                    assert_eq!(b, recon, "Telescopic mismatch at p={p}, a={a}, y={y}, x={x}");
                }
                assert!(rs > 0, "Row sum must be positive at p={p}, a={a}, y={y}");
                if y == a {
                    last_row = rs;
                }
            }
            let dc = d_closed(p, a);
            let gc = g_closed(p, a);
            assert_eq!(total, dc, "d_a(p) mismatch at p={p}, a={a}");
            assert_eq!(last_row, gc, "g_a(p) mismatch at p={p}, a={a}");
            assert!(dc >= 3 * gc, "d_a(p) >= 3 g_a(p) failed at p={p}, a={a}");
            if a >= 2 {
                let gprev = g_closed(p, a - 2);
                assert_eq!(
                    gc - gprev,
                    p.pow(a - 2) * (p - 1) * (p - 1),
                    "g_a - g_{{a-2}} identity failed at p={p}, a={a}"
                );
                if p >= 7 {
                    assert!(
                        3 * p.pow(a - 2) * (p - 1) * (p - 3) + 2 * gprev >= 2 * gc,
                        "1D 2/3 step inequality failed at p={p}, a={a}"
                    );
                }
                if p >= 11 {
                    let floor = (12 * p - 68).min(8 * p - 20);
                    assert!(
                        6 * gc < p.pow(a - 2) * (p - 1) * floor,
                        "Outermost block dominance failed at p={p}, a={a}"
                    );
                }
            }
            checked += 1;
        }
    }
    println!("[PASS] Gate 1: Telescopic decomposition, d_a(p), g_a(p), g_a-g_{{a-2}}, 2/3 ratio (p>=7), outer dominance (p>=11) ({checked} pairs).");
}

fn verify_psd_certificates() {
    let mut checked = 0usize;
    for &p in &[5i128, 7, 11, 13, 17] {
        for a in 1..=5u32 {
            let m = (a + 1) as usize;
            let mut dm = vec![vec![0i128; m]; m];
            let mut dp = vec![vec![0i128; m]; m];
            for y in 0..m {
                let mut rs = 0i128;
                for x in 0..m {
                    rs += b_entry(p, a, y as u32, x as u32);
                }
                for x in 0..m {
                    let b = b_entry(p, a, y as u32, x as u32);
                    dm[y][x] = if y == x { rs - b } else { -b };
                    dp[y][x] = if y == x { rs + b } else { b };
                }
            }
            let (psd_m, _) = check_psd(&dm);
            let (psd_p, pd_p) = check_psd(&dp);
            assert!(psd_m && psd_p && pd_p, "PSD/PD failed at p={p}, a={a}");
            checked += 1;
        }
    }
    println!("[PASS] Gate 2: Exact rational LDL^T PSD(Delta-B) & PD(Delta+B) ({checked} prime powers).");
}

fn exhaustive_check(factors: &[(i128, u32)]) -> (i128, i128, usize, bool) {
    let mut n: i128 = 1;
    let mut dims = Vec::new();
    let mut omega: u32 = 0;
    for &(p, a) in factors {
        n *= p.pow(a);
        dims.push(a + 1);
        omega += a;
    }
    let tau: usize = dims.iter().map(|&d| d as usize).product();
    assert!(tau <= 18, "tau={tau} too large");

    let decode = |mut idx: usize| -> Vec<u32> {
        let mut v = Vec::with_capacity(factors.len());
        for &d in &dims {
            v.push((idx % (d as usize)) as u32);
            idx /= d as usize;
        }
        v
    };

    let mut kmat = vec![vec![0i128; tau]; tau];
    for (yi, row) in kmat.iter_mut().enumerate().take(tau) {
        let yv = decode(yi);
        for (xi, cell) in row.iter_mut().enumerate().take(tau) {
            let xv = decode(xi);
            let mut val: i128 = 1;
            for j in 0..factors.len() {
                let (p, a) = factors[j];
                val *= phi_pp(p, a - yv[j]) * ram_pp(p, a - xv[j], yv[j]);
            }
            *cell = val;
        }
    }

    let prod_d: i128 = factors.iter().map(|&(p, a)| d_closed(p, a)).product();
    let prod_g: i128 = factors.iter().map(|&(p, a)| g_closed(p, a)).product();
    let formula_e = (n + prod_d - 2 * prod_g) / 2;

    let mut best_e: i128 = -1;
    let mut best_masks: Vec<u32> = Vec::new();
    let total_masks = 1u32 << (tau - 1);
    for mask in 1..total_masks {
        let mut e: i128 = 0;
        for row in kmat.iter().take(tau) {
            let mut s: i128 = 0;
            for (xi, &kval) in row.iter().enumerate().take(tau - 1) {
                if (mask >> xi) & 1 != 0 {
                    s += kval;
                }
            }
            e += s.abs();
        }
        if e > best_e {
            best_e = e;
            best_masks.clear();
            best_masks.push(mask);
        } else if e == best_e {
            best_masks.push(mask);
        }
    }

    let mut mask_even: u32 = 0;
    let mut mask_odd: u32 = 0;
    for xi in 0..(tau - 1) {
        let xv = decode(xi);
        let sum: u32 = xv.iter().sum();
        if sum % 2 == 0 {
            mask_even |= 1u32 << xi;
        } else {
            mask_odd |= 1u32 << xi;
        }
    }
    let exact_pair = omega % 2 == 0
        && best_masks.len() == 2
        && best_masks.contains(&mask_even)
        && best_masks.contains(&mask_odd);
    (best_e, formula_e, best_masks.len(), exact_pair)
}

fn verify_exhaustive_suite() {
    let cases: Vec<(&str, Vec<(i128, u32)>)> = vec![
        // Newly proved squarefree p_k >= 5 regime:
        ("5*7 (r=2 sqfree, p>=5)", vec![(5, 1), (7, 1)]),
        ("7*11 (r=2 sqfree, p>=5)", vec![(7, 1), (11, 1)]),
        ("5*7*11*13 (r=4 sqfree, p>=5)", vec![(5, 1), (7, 1), (11, 1), (13, 1)]),
        ("7*11*13*17 (r=4 sqfree, p>=5)", vec![(7, 1), (11, 1), (13, 1), (17, 1)]),
        // Newly proved general prime-power p_k >= 7 regime:
        ("7^2*11^2 (r=2, p>=7)", vec![(7, 2), (11, 2)]),
        ("7^3*11 (r=2, p>=7)", vec![(7, 3), (11, 1)]),
        ("7^2*11*13 (r=3, p>=7)", vec![(7, 2), (11, 1), (13, 1)]),
        ("13^2*17^2 (r=2, p>=7)", vec![(13, 2), (17, 2)]),
        ("13^3*17 (r=2, p>=7)", vec![(13, 3), (17, 1)]),
        ("13^2*17*19 (r=3, p>=7)", vec![(13, 2), (17, 1), (19, 1)]),
        ("13*17*19*23 (r=4 sqfree, p>=5)", vec![(13, 1), (17, 1), (19, 1), (23, 1)]),
        // Newly proved mixed 5^1 * prod_{k>=2} p_k^{a_k} (p_k >= 11) regime:
        ("5*11^2*13 (r=3 mixed 5^1)", vec![(5, 1), (11, 2), (13, 1)]),
        // Exploratory small-prime orders below Theorem 1.2 (p=3 or 5^2):
        ("3*5*7*11 (r=4 exploratory)", vec![(3, 1), (5, 1), (7, 1), (11, 1)]),
        ("5^2*7*11 (r=3 exploratory)", vec![(5, 2), (7, 1), (11, 1)]),
    ];
    for (label, fac) in &cases {
        let (best, form, cnt, ok) = exhaustive_check(fac);
        assert_eq!(best, form, "Energy mismatch on {label}");
        assert!(ok && cnt == 2, "Maximizer uniqueness failed on {label}");
        println!("  [OK] {label}: E_max = {best}, #opt = {cnt} (exact checkerboard pair)");
    }
    println!("[PASS] Gate 3: Exhaustive global energy maximization ({} multi-prime orders).", cases.len());
}

fn verify_negative_tamper_tests() {
    // 1. Single prime power r=1 (even exponent): checkerboard formula MUST FAIL
    let (best_r1, form_r1, _, ok_r1) = exhaustive_check(&[(13, 2)]);
    assert!(best_r1 > form_r1 && !ok_r1, "Tamper 1 failed: r=1 should beat checkerboard formula");

    // 2. Odd Omega(n): even-Omega formula MUST FAIL
    let (best_odd, form_odd, cnt_odd, ok_odd) = exhaustive_check(&[(7, 1), (11, 1), (13, 1)]);
    assert!(best_odd > form_odd && cnt_odd == 1 && !ok_odd, "Tamper 2 failed: odd Omega must not match even formula");

    // 3. Even integer (p=2): formula MUST FAIL
    let (best_p2, form_p2, _, ok_p2) = exhaustive_check(&[(2, 1), (7, 1), (11, 1), (13, 1)]);
    assert!(best_p2 != form_p2 || !ok_p2, "Tamper 3 failed: p=2 must fail odd-prime theorem");

    // 4. Tampered PSD check on p=3, a=1: Delta + B_1(3) is NOT PD
    let dm_3_1 = vec![vec![4i128 + 2, 2], vec![2, 1 - 1]];
    let (_, pd_3_1) = check_psd(&dm_3_1);
    assert!(!pd_3_1, "Tamper 4 failed: Delta + B_1(3) must fail PD");

    // 5. Block-level boundary check: H_3(5) is NOT bipartite PSD (Delta + H_3(5) fails PSD)
    let mut dp_h3_5 = vec![vec![0i128; 4]; 4];
    for y in 0..4usize {
        let mut rs = 0i128;
        for x in 0..4usize {
            rs += h_embedded(3, 3, 5, y as u32, x as u32);
        }
        for x in 0..4usize {
            let h = h_embedded(3, 3, 5, y as u32, x as u32);
            dp_h3_5[y][x] = if y == x { rs + h } else { h };
        }
    }
    let (psd_h3_5, _) = check_psd(&dp_h3_5);
    assert!(!psd_h3_5, "Tamper 5 failed: Delta(H_3(5)) + H_3(5) must fail PSD");

    println!("[PASS] Gate 4: All 5 negative tamper tests properly caught and rejected.");
}

fn main() {
    verify_telescopic_and_closed_forms();
    verify_psd_certificates();
    verify_exhaustive_suite();
    verify_negative_tamper_tests();
    println!("ALL VERIFICATION GATES PASSED (ZERO FLOATS, ZERO UNSAFE).");
}
