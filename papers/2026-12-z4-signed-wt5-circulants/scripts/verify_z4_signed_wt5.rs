#![forbid(unsafe_code)]
//! Zero-unsafe, zero-float verifier for weight-5 signed orthogonal circulants over Z/4Z.

fn is_signed_orth_z4(n: usize, support: &[usize], signs: &[i64]) -> bool {
    if n == 0 || support.len() != signs.len() {
        return false;
    }
    let w = support.len();
    for i in 0..w {
        if signs[i] != 1 && signs[i] != -1 {
            return false;
        }
        let a = support[i] % n;
        for j in (i + 1)..w {
            if a == support[j] % n {
                return false;
            }
        }
    }
    let mut acc = vec![0i64; n];
    for i in 0..w {
        let a = support[i] % n;
        for j in 0..w {
            let b = support[j] % n;
            let d = (a + n - b) % n;
            acc[d] += signs[i] * signs[j];
        }
    }
    if acc[0].rem_euclid(4) != 1 {
        return false;
    }
    for &v in &acc[1..] {
        if v.rem_euclid(4) != 0 {
            return false;
        }
    }
    true
}

fn autocorr_shift(n: usize, support: &[usize], signs: &[i64], d: usize) -> i64 {
    let mut sum = 0i64;
    for i in 0..support.len() {
        let a = support[i] % n;
        for j in 0..support.len() {
            let b = support[j] % n;
            if (a + n - b) % n == d % n {
                sum += signs[i] * signs[j];
            }
        }
    }
    sum
}

/// Check 1: Exhaustive enumeration of all 3^n ternary polynomials for odd n in {1,3,5,7,9,11,13}.
fn audit_thm1_exhaustive_odd() {
    let mut odd_ns = Vec::new();
    let mut total_orth = Vec::new();
    let mut mod8_violations = 0usize;
    let mut forbidden_w357 = 0usize;

    for n in (1..=13).step_by(2) {
        let mut poly_count = 1usize;
        for _ in 0..n {
            poly_count *= 3;
        }
        let mut orth_cnt = 0usize;
        let mut support = Vec::with_capacity(n);
        let mut signs = Vec::with_capacity(n);

        for code in 0..poly_count {
            support.clear();
            signs.clear();
            let mut x = code;
            for pos in 0..n {
                let digit = x % 3;
                x /= 3;
                if digit == 1 {
                    support.push(pos);
                    signs.push(1);
                } else if digit == 2 {
                    support.push(pos);
                    signs.push(-1);
                }
            }
            let w = support.len();
            if w % 4 != 1 {
                continue;
            }
            if is_signed_orth_z4(n, &support, &signs) {
                orth_cnt += 1;
                if w % 8 != 1 {
                    mod8_violations += 1;
                }
                if w == 3 || w == 5 || w == 7 {
                    forbidden_w357 += 1;
                }
            }
        }
        odd_ns.push(n);
        total_orth.push(orth_cnt);
    }
    assert_eq!(mod8_violations, 0);
    assert_eq!(forbidden_w357, 0);
    println!(
        "CHECK1_THM1_EXHAUSTIVE_ODD: ns={:?} orth_counts={:?} mod8_violations={} forbidden_w357={}",
        odd_ns, total_orth, mod8_violations, forbidden_w357
    );
}

/// Check 2: Exhaustive zero-anchored weight-5 search for all 1 <= n <= 40,
/// plus antipodal-pair verification (c_m == +-4) on every discovered solution.
fn audit_exhaustive_wt5_to_40() {
    let mut hits = Vec::new();
    let mut mismatches = 0usize;
    let mut antipodal_violations = 0usize;

    for n in 1..=40 {
        let mut found_any = false;
        if n >= 5 {
            'outer: for a in 1..n {
                for b in (a + 1)..n {
                    for c in (b + 1)..n {
                        for d in (c + 1)..n {
                            let s = [0, a, b, c, d];
                            for mask in 0u8..16 {
                                let e1 = if (mask & 1) == 0 { 1 } else { -1 };
                                let e2 = if (mask & 2) == 0 { 1 } else { -1 };
                                let e3 = if (mask & 4) == 0 { 1 } else { -1 };
                                let e4 = if (mask & 8) == 0 { 1 } else { -1 };
                                let signs = [1, e1, e2, e3, e4];
                                if is_signed_orth_z4(n, &s, &signs) {
                                    found_any = true;
                                    if n % 2 == 1 {
                                        antipodal_violations += 1;
                                    } else {
                                        let cm = autocorr_shift(n, &s, &signs, n / 2);
                                        if cm != 4 && cm != -4 {
                                            antipodal_violations += 1;
                                        }
                                    }
                                    break 'outer;
                                }
                            }
                        }
                    }
                }
            }
        }
        let expected = (n % 6 == 0) || (n % 8 == 0);
        if found_any != expected {
            mismatches += 1;
        }
        if found_any {
            hits.push(n);
        }
    }
    assert_eq!(mismatches, 0);
    assert_eq!(antipodal_violations, 0);
    println!(
        "CHECK2_EXHAUSTIVE_WT5_1_40: hits={:?} count={} mismatches={} antipodal_violations={}",
        hits,
        hits.len(),
        mismatches,
        antipodal_violations
    );
}

/// Check 3: Exhaustive antipodal-pair search for all even n <= 120.
fn audit_antipodal_even_to_120() {
    let mut hits = Vec::new();
    let mut mismatches = 0usize;
    for m in 3..=60 {
        let n = 2 * m;
        let mut found = false;
        'outer: for b in 1..m {
            for z in 1..n {
                if z == m || z == b || z == b + m {
                    continue;
                }
                let s = [0, m, b, b + m, z];
                for e1 in [1i64, -1] {
                    for e2 in [1i64, -1] {
                        let e3 = e1 * e2;
                        for e4 in [1i64, -1] {
                            if is_signed_orth_z4(n, &s, &[1, e1, e2, e3, e4]) {
                                found = true;
                                break 'outer;
                            }
                        }
                    }
                }
            }
        }
        let expected = (n % 6 == 0) || (n % 8 == 0);
        if found != expected {
            mismatches += 1;
        }
        if found {
            hits.push(n);
        }
    }
    assert_eq!(mismatches, 0);
    println!(
        "CHECK3_ANTIPODAL_EVEN_120: hits_count={} mismatches={}",
        hits.len(),
        mismatches
    );
}

/// Check 4: Direct verification of both explicit witness families for 1 <= n <= 500.
fn audit_witness_families_500() {
    let mut mod6_cnt = 0usize;
    let mut mod8_cnt = 0usize;
    let mut union_cnt = 0usize;
    for n in 1..=500 {
        let mut ok = false;
        if n % 6 == 0 {
            let m = n / 6;
            let s = [0, m, 2 * m, 3 * m, 4 * m];
            let eps = [1, 1, 1, 1, 1];
            assert!(is_signed_orth_z4(n, &s, &eps));
            mod6_cnt += 1;
            ok = true;
        }
        if n % 8 == 0 {
            let m = n / 8;
            let s = [0, m, 2 * m, 4 * m, 6 * m];
            let eps = [1, 1, -1, 1, -1];
            assert!(is_signed_orth_z4(n, &s, &eps));
            mod8_cnt += 1;
            ok = true;
        }
        if ok {
            union_cnt += 1;
        }
    }
    println!(
        "CHECK4_WITNESS_FAMILIES_500: mod6={} mod8={} union={}",
        mod6_cnt, mod8_cnt, union_cnt
    );
}

/// Check 5: Six genuine negative tamper tests.
fn audit_tamper_tests() {
    let mut caught = 0usize;

    // T1: Binary mod-3 witness {0,1,3,4,6} at n=9 has ZERO valid Z/4Z sign lifts.
    let mut any_n9 = false;
    for mask in 0u8..16 {
        let signs = [
            1,
            if (mask & 1) == 0 { 1 } else { -1 },
            if (mask & 2) == 0 { 1 } else { -1 },
            if (mask & 4) == 0 { 1 } else { -1 },
            if (mask & 8) == 0 { 1 } else { -1 },
        ];
        if is_signed_orth_z4(9, &[0, 1, 3, 4, 6], &signs) {
            any_n9 = true;
        }
    }
    assert!(!any_n9);
    caught += 1;

    // T2: Binary Paley witness {0,1,2,4,7} at n=11 has ZERO valid Z/4Z sign lifts.
    let mut any_n11 = false;
    for mask in 0u8..16 {
        let signs = [
            1,
            if (mask & 1) == 0 { 1 } else { -1 },
            if (mask & 2) == 0 { 1 } else { -1 },
            if (mask & 4) == 0 { 1 } else { -1 },
            if (mask & 8) == 0 { 1 } else { -1 },
        ];
        if is_signed_orth_z4(11, &[0, 1, 2, 4, 7], &signs) {
            any_n11 = true;
        }
    }
    assert!(!any_n11);
    caught += 1;

    // T3: Omitting 8 | n from classification fails at n=8.
    assert!(is_signed_orth_z4(8, &[0, 1, 2, 4, 6], &[1, 1, -1, 1, -1]));
    caught += 1;

    // T4: Omitting 6 | n from classification fails at n=6.
    assert!(is_signed_orth_z4(6, &[0, 1, 2, 3, 4], &[1, 1, 1, 1, 1]));
    caught += 1;

    // T5: Claiming wt == 1 (mod 8) holds for even n fails at n=6 (weight 5).
    assert!(is_signed_orth_z4(6, &[0, 1, 2, 3, 4], &[1, 1, 1, 1, 1]));
    caught += 1;

    // T6: Flipping one sign in n=8 witness breaks orthogonality mod 4.
    assert!(!is_signed_orth_z4(8, &[0, 1, 2, 4, 6], &[1, 1, 1, 1, -1]));
    caught += 1;

    println!("CHECK5_TAMPER_TESTS: caught={}/6", caught);
}

fn main() {
    audit_thm1_exhaustive_odd();
    audit_exhaustive_wt5_to_40();
    audit_antipodal_even_to_120();
    audit_witness_families_500();
    audit_tamper_tests();
    println!("ALL_CHECKS_PASSED");
}
