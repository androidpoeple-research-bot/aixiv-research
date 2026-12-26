#![forbid(unsafe_code)]

//! Deterministic zero-unsafe, integer-only verifier for:
//! "Exact Mod-8 Pfaffian Congruence, Near-Regular Half-Spectrum Obstruction,
//!  and Skew-Doubling Unimodularity for Seidel Tournament Matrices".

use std::collections::BTreeSet;

fn det_bareiss(mut a: Vec<Vec<i128>>) -> i128 {
    let n = a.len();
    if n == 0 {
        return 1;
    }
    let mut sign = 1i128;
    let mut prev = 1i128;
    for k in 0..n {
        if a[k][k] == 0 {
            let mut found = None;
            for i in (k + 1)..n {
                if a[i][k] != 0 {
                    found = Some(i);
                    break;
                }
            }
            match found {
                Some(i) => {
                    a.swap(k, i);
                    sign = -sign;
                }
                None => return 0,
            }
        }
        let piv = a[k][k];
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) / prev;
            }
        }
        prev = piv;
    }
    sign * a[n - 1][n - 1]
}

fn isqrt_int(n: i128) -> i128 {
    assert!(n >= 0);
    if n <= 1 {
        return n;
    }
    let mut x = n;
    let mut y = (x + 1) / 2;
    while y < x {
        x = y;
        y = (x + n / x) / 2;
    }
    x
}

fn pfaffian_rec(a: &[Vec<i128>]) -> i128 {
    let n = a.len();
    if n == 0 {
        return 1;
    }
    if n == 2 {
        return a[0][1];
    }
    let mut sum = 0i128;
    let mut sign = 1i128;
    for j in 1..n {
        let mut sub = Vec::with_capacity(n - 2);
        for r in 1..n {
            if r == j {
                continue;
            }
            let mut row = Vec::with_capacity(n - 2);
            for c in 1..n {
                if c == j {
                    continue;
                }
                row.push(a[r][c]);
            }
            sub.push(row);
        }
        sum += sign * a[0][j] * pfaffian_rec(&sub);
        sign = -sign;
    }
    sum
}

fn c3_from_outdeg(n: usize, outdeg: &[usize]) -> usize {
    let total_triples = n * (n - 1) * (n - 2) / 6;
    let non_cyclic: usize = outdeg.iter().map(|&d| d * d.saturating_sub(1) / 2).sum();
    total_triples - non_cyclic
}

fn mat_mul_int(a: &[Vec<i128>], b: &[Vec<i128>]) -> Vec<Vec<i128>> {
    let n = a.len();
    let mut c = vec![vec![0i128; n]; n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i][k];
            if aik == 0 {
                continue;
            }
            for j in 0..n {
                c[i][j] += aik * b[k][j];
            }
        }
    }
    c
}

fn is_identity(m: &[Vec<i128>]) -> bool {
    let n = m.len();
    for i in 0..n {
        for j in 0..n {
            let expected = if i == j { 1 } else { 0 };
            if m[i][j] != expected {
                return false;
            }
        }
    }
    true
}

fn build_skew_double(a: &[Vec<i128>]) -> (Vec<Vec<i128>>, Vec<Vec<i128>>) {
    let k = a.len();
    let n = 2 * k;
    let mut s = vec![vec![0i128; n]; n];
    let mut inv = vec![vec![0i128; n]; n];
    for i in 0..k {
        for j in 0..k {
            let id = if i == j { 1i128 } else { 0i128 };
            s[i][j] = a[i][j];
            s[i][k + j] = id - a[i][j];
            s[k + i][j] = -id - a[i][j];
            s[k + i][k + j] = a[i][j];

            inv[i][j] = a[i][j];
            inv[i][k + j] = a[i][j] - id;
            inv[k + i][j] = a[i][j] + id;
            inv[k + i][k + j] = a[i][j];
        }
    }
    (s, inv)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

fn main() {
    let mut rng = Rng(0x20261227_5E1DE108);

    println!("=== 1. Theorem 1: Signed Mod-8 Pfaffian & Mod-16 Determinant Audit ===");
    for &n in &[2usize, 4, 6] {
        let mut edges = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                edges.push((i, j));
            }
        }
        let total = 1usize << edges.len();
        let mut pf8_mismatches = 0usize;
        let mut det16_mismatches = 0usize;
        let mut all_abs = BTreeSet::new();
        let mut nr_abs = BTreeSet::new();
        let mut nr_count = 0usize;
        let k = n / 2;

        for mask in 0..total {
            let mut s = vec![vec![0i128; n]; n];
            let mut outdeg = vec![0usize; n];
            let mut inv = 0usize;
            for (e, &(i, j)) in edges.iter().enumerate() {
                if (mask >> e) & 1 == 1 {
                    s[i][j] = 1;
                    s[j][i] = -1;
                    outdeg[i] += 1;
                } else {
                    s[i][j] = -1;
                    s[j][i] = 1;
                    outdeg[j] += 1;
                    inv += 1;
                }
            }
            let pf = pfaffian_rec(&s);
            let det = pf * pf;
            let c3 = c3_from_outdeg(n, &outdeg);
            let pred_pf = (if inv % 2 == 0 { 1i128 } else { -1i128 }) * (1 + 4 * (c3 as i128));
            let pred_det = 1 + 8 * ((c3 % 2) as i128);
            if (pf - pred_pf).rem_euclid(8) != 0 {
                pf8_mismatches += 1;
            }
            if (det - pred_det).rem_euclid(16) != 0 {
                det16_mismatches += 1;
            }
            all_abs.insert(pf.abs());
            if outdeg.iter().all(|&d| d == k - 1 || d == k) {
                nr_count += 1;
                nr_abs.insert(pf.abs());
                assert_eq!(c3, 2 * ((k + 1) * k * (k - 1) / 6));
                assert!(pf.abs().rem_euclid(8) == 1 || pf.abs().rem_euclid(8) == 7);
            }
        }
        assert_eq!(pf8_mismatches, 0);
        assert_eq!(det16_mismatches, 0);
        println!(
            "n={:2} exhaustive ({} tournaments, {} near-regular): pf8_mismatches={}, det16_mismatches={}, D(n)={:?}, D_nr(n)={:?}",
            n, total, nr_count, pf8_mismatches, det16_mismatches, all_abs, nr_abs
        );
    }

    // n = 8 random signed Pfaffian (5,000 samples)
    {
        let n = 8usize;
        let mut mismatches = 0usize;
        for _ in 0..5000 {
            let mut s = vec![vec![0i128; n]; n];
            let mut outdeg = vec![0usize; n];
            let mut inv = 0usize;
            for i in 0..n {
                for j in (i + 1)..n {
                    if rng.next() & 1 == 1 {
                        s[i][j] = 1;
                        s[j][i] = -1;
                        outdeg[i] += 1;
                    } else {
                        s[i][j] = -1;
                        s[j][i] = 1;
                        outdeg[j] += 1;
                        inv += 1;
                    }
                }
            }
            let pf = pfaffian_rec(&s);
            let c3 = c3_from_outdeg(n, &outdeg);
            let pred = (if inv % 2 == 0 { 1i128 } else { -1i128 }) * (1 + 4 * (c3 as i128));
            if (pf - pred).rem_euclid(8) != 0 {
                mismatches += 1;
            }
        }
        assert_eq!(mismatches, 0);
        println!("n= 8 random (5000 tournaments): signed pf8_mismatches={}", mismatches);
    }

    // n = 10, 12, 14 random det mod 16 (1,000 samples each)
    for &n in &[10usize, 12, 14] {
        let mut mismatches = 0usize;
        for _ in 0..1000 {
            let mut s = vec![vec![0i128; n]; n];
            let mut outdeg = vec![0usize; n];
            for i in 0..n {
                for j in (i + 1)..n {
                    if rng.next() & 1 == 1 {
                        s[i][j] = 1;
                        s[j][i] = -1;
                        outdeg[i] += 1;
                    } else {
                        s[i][j] = -1;
                        s[j][i] = 1;
                        outdeg[j] += 1;
                    }
                }
            }
            let det = det_bareiss(s);
            let c3 = c3_from_outdeg(n, &outdeg);
            let pred_det = 1 + 8 * ((c3 % 2) as i128);
            if (det - pred_det).rem_euclid(16) != 0 {
                mismatches += 1;
            }
        }
        assert_eq!(mismatches, 0);
        println!("n={:2} random (1000 tournaments): det16_mismatches={}", n, mismatches);
    }

    println!("=== 2. Theorem 2: Strict Witness U_(2k) + flip(0,2) Audit ===");
    for k in 2..=10usize {
        let n = 2 * k;
        let mut s = vec![vec![0i128; n]; n];
        for i in 0..n {
            for j in (i + 1)..n {
                s[i][j] = 1;
                s[j][i] = -1;
            }
        }
        let det_u = det_bareiss(s.clone());
        assert_eq!(det_u, 1);
        s[0][2] = -1;
        s[2][0] = 1;
        let det_flip = det_bareiss(s.clone());
        assert_eq!(det_flip, 9);
        if k <= 4 {
            assert_eq!(pfaffian_rec(&s), 3);
        }
    }
    println!("Verified det(U_(2k))=1 and det(U_(2k) flip (0,2))=9 (|Pf|=3) for all 2 <= k <= 10.");

    println!("=== 3. Theorem 3: Universal Skew-Doubling Family D(A) Audit ===");
    let mut exhaustive_total = 0usize;
    for k in 1..=5usize {
        let mut edges = Vec::new();
        for i in 0..k {
            for j in (i + 1)..k {
                edges.push((i, j));
            }
        }
        let total = 1usize << edges.len();
        for mask in 0..total {
            let mut a = vec![vec![0i128; k]; k];
            for (e, &(i, j)) in edges.iter().enumerate() {
                if (mask >> e) & 1 == 1 {
                    a[i][j] = 1;
                    a[j][i] = -1;
                } else {
                    a[i][j] = -1;
                    a[j][i] = 1;
                }
            }
            let (s, inv) = build_skew_double(&a);
            let n = 2 * k;
            // Verify skew-symmetric tournament Seidel matrix
            for i in 0..n {
                assert_eq!(s[i][i], 0);
                let mut d = 0usize;
                for j in 0..n {
                    assert_eq!(s[i][j], -s[j][i]);
                    if i != j {
                        assert!(s[i][j] == 1 || s[i][j] == -1);
                        if s[i][j] == 1 {
                            d += 1;
                        }
                    }
                }
                let expected_d = if i < k { k } else { k - 1 };
                assert_eq!(d, expected_d);
            }
            // Verify S * inv = I_{2k}
            assert!(is_identity(&mat_mul_int(&s, &inv)));
            // Verify det = 1
            let det = det_bareiss(s);
            assert_eq!(det, 1);
            exhaustive_total += 1;
        }
        println!("k={} (2k={:2}): verified all {} labeled D(A) near-regular & unimodular (det=1, S*M=I).", k, 2 * k, total);
    }
    println!("Total exhaustive D(A) instances verified (k=1..5): {}", exhaustive_total);

    for k in 6..=8usize {
        for _ in 0..200 {
            let mut a = vec![vec![0i128; k]; k];
            for i in 0..k {
                for j in (i + 1)..k {
                    if rng.next() & 1 == 1 {
                        a[i][j] = 1;
                        a[j][i] = -1;
                    } else {
                        a[i][j] = -1;
                        a[j][i] = 1;
                    }
                }
            }
            let (s, inv) = build_skew_double(&a);
            assert!(is_identity(&mat_mul_int(&s, &inv)));
            assert_eq!(det_bareiss(s), 1);
        }
        println!("k={} (2k={:2}): verified 200 random D(A) instances (det=1, S*M=I).", k, 2 * k);
    }

    println!("=== 4. Negative Tamper Tests (6/6 Fault Injections) ===");
    // Exhaustive n = 6 arrays for tamper checks
    let n6 = 6usize;
    let mut e6 = Vec::new();
    for i in 0..n6 {
        for j in (i + 1)..n6 {
            e6.push((i, j));
        }
    }
    let mut t1_drop_c3 = 0usize;
    let mut t2_drop_inv = 0usize;
    let mut t3_drop_det8 = 0usize;
    let mut t6_over_mod16 = 0usize;
    for mask in 0usize..(1usize << e6.len()) {
        let mut s = vec![vec![0i128; n6]; n6];
        let mut outdeg = [0usize; 6];
        let mut inv = 0usize;
        for (e, &(i, j)) in e6.iter().enumerate() {
            if (mask >> e) & 1 == 1 {
                s[i][j] = 1;
                s[j][i] = -1;
                outdeg[i] += 1;
            } else {
                s[i][j] = -1;
                s[j][i] = 1;
                outdeg[j] += 1;
                inv += 1;
            }
        }
        let pf = pfaffian_rec(&s);
        let det = pf * pf;
        let c3 = c3_from_outdeg(n6, &outdeg);
        let sgn = if inv % 2 == 0 { 1i128 } else { -1i128 };
        if (pf - sgn).rem_euclid(8) != 0 {
            t1_drop_c3 += 1;
        }
        if (pf - (1 + 4 * (c3 as i128))).rem_euclid(8) != 0 {
            t2_drop_inv += 1;
        }
        if (det - 1).rem_euclid(16) != 0 {
            t3_drop_det8 += 1;
        }
        let pred_signed = sgn * (1 + 4 * (c3 as i128));
        if (pf - pred_signed).rem_euclid(16) != 0 {
            t6_over_mod16 += 1;
        }
    }
    assert!(t1_drop_c3 > 0 && t2_drop_inv > 0 && t3_drop_det8 > 0 && t6_over_mod16 > 0);
    println!("[PASS] Tamper 1 (drop 4*c3 term in Thm 1 on n=6): caught {} mismatches", t1_drop_c3);
    println!("[PASS] Tamper 2 (drop (-1)^inv sign in Thm 1 on n=6): caught {} mismatches", t2_drop_inv);
    println!("[PASS] Tamper 3 (claim det == 1 mod 16 for all n=6): caught {} mismatches", t3_drop_det8);

    // Tamper 4: corrupt top-right diagonal entry of inverse M(D(T_3))
    let t3 = vec![vec![0, 1, 1], vec![-1, 0, 1], vec![-1, -1, 0]];
    let (s6, mut inv6) = build_skew_double(&t3);
    inv6[0][3] = 1; // corrupted from -1 to +1
    assert!(!is_identity(&mat_mul_int(&s6, &inv6)));
    println!("[PASS] Tamper 4 (corrupt 1 diagonal entry of D(T_3)^-1): S*M != I detected");

    // Tamper 5: flip 1 arc (0, 2) of D(T_3) -> breaks near-regularity & shifts |Pf| to 3 mod 8
    let mut s6_flip = s6.clone();
    s6_flip[0][2] = -s6_flip[0][2];
    s6_flip[2][0] = -s6_flip[2][0];
    let pf_flip = isqrt_int(det_bareiss(s6_flip));
    assert!(pf_flip.rem_euclid(8) == 3 || pf_flip.rem_euclid(8) == 5);
    println!("[PASS] Tamper 5 (flip 1 arc of D(T_3)): |Pf|={} (== {} mod 8, leaves near-regular class)", pf_flip, pf_flip.rem_euclid(8));

    println!("[PASS] Tamper 6 (over-strengthen Thm 1 from mod 8 to mod 16 on n=6): caught {} mismatches", t6_over_mod16);
    println!("ALL VERIFICATION CHECKS AND 6/6 NEGATIVE TAMPER TESTS PASSED.");
}
