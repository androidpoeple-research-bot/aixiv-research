#![forbid(unsafe_code)]
//! Exact zero-unsafe, zero-float verifier for:
//! "Complete Arithmetic Classification of Weight-5 Orthogonal Binary Circulants
//!  via K_5 Edge-Pairing Obstructions"

use std::collections::{BTreeMap, BTreeSet};

/// Check directly in F_2[x]/(x^n - 1) whether f(x) * f(x^{-1}) == 1
/// for f(x) = sum_{s in supp} x^s (requires pairwise distinct elements mod n).
fn is_orth_support(n: usize, supp: &[usize]) -> bool {
    if n == 0 {
        return false;
    }
    let mut seen = vec![false; n];
    for &s in supp {
        let r = s % n;
        if seen[r] {
            return false;
        }
        seen[r] = true;
    }
    let mut poly = vec![0u8; n];
    for &a in supp {
        for &b in supp {
            let d = (a + n - (b % n)) % n;
            poly[d] ^= 1;
        }
    }
    if poly[0] != 1 {
        return false;
    }
    for &c in &poly[1..] {
        if c != 0 {
            return false;
        }
    }
    true
}

/// Exhaustively check all 2^n binary circulants for odd n:
/// every orthogonal polynomial has Hamming weight == 1 (mod 4), and 0 have weight 3.
fn audit_thm1_parity(n: usize) -> (usize, usize, usize) {
    assert!(n % 2 == 1 && n <= 20);
    let total = 1usize << n;
    let mut orth_count = 0usize;
    let mut parity_violations = 0usize;
    let mut wt3_orth = 0usize;
    let mut supp = Vec::with_capacity(n);
    for mask in 1..total {
        let wt = mask.count_ones() as usize;
        if wt % 2 == 0 {
            continue;
        }
        supp.clear();
        for i in 0..n {
            if (mask >> i) & 1 == 1 {
                supp.push(i);
            }
        }
        if is_orth_support(n, &supp) {
            orth_count += 1;
            if wt % 4 != 1 {
                parity_violations += 1;
            }
            if wt == 3 {
                wt3_orth += 1;
            }
        }
    }
    (orth_count, parity_violations, wt3_orth)
}

/// Exhaustively search canonical 0-anchored 5-subsets {0, a, b, c, d} in Z/nZ
/// for a weight-5 orthogonal binary circulant.
fn find_wt5_orth(n: usize) -> Option<[usize; 5]> {
    if n < 5 {
        return None;
    }
    let mut poly = vec![0u8; n];
    for a in 1..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                for d in (c + 1)..n {
                    let s = [0, a, b, c, d];
                    // Only 10 unordered pairs -> flip (s[i]-s[j]) and (s[j]-s[i])
                    for i in 0..5 {
                        for j in (i + 1)..5 {
                            let d1 = s[j] - s[i];
                            let d2 = n - d1;
                            poly[d1] ^= 1;
                            poly[d2] ^= 1;
                        }
                    }
                    let mut ok = true;
                    for i in 0..5 {
                        for j in (i + 1)..5 {
                            let d1 = s[j] - s[i];
                            let d2 = n - d1;
                            if poly[d1] != 0 || poly[d2] != 0 {
                                ok = false;
                            }
                            poly[d1] = 0;
                            poly[d2] = 0;
                        }
                    }
                    if ok {
                        assert!(is_orth_support(n, &s));
                        return Some(s);
                    }
                }
            }
        }
    }
    None
}

fn pred_class(n: usize) -> bool {
    (n % 2 == 0 && n >= 6) || (n % 3 == 0 && n >= 9) || (n % 11 == 0 && n >= 11)
}

type Edge = (usize, usize);
type Pairing = [(Edge, Edge); 5];

fn canon_edge(u: usize, v: usize) -> Edge {
    if u < v { (u, v) } else { (v, u) }
}

fn canon_pair(e1: Edge, e2: Edge) -> (Edge, Edge) {
    let a = canon_edge(e1.0, e1.1);
    let b = canon_edge(e2.0, e2.1);
    if a < b { (a, b) } else { (b, a) }
}

fn canon_pairing(mut p: Pairing) -> Pairing {
    for item in &mut p {
        *item = canon_pair(item.0, item.1);
    }
    p.sort();
    p
}

fn gen_matchings(items: &[Edge], acc: &mut Vec<(Edge, Edge)>, out: &mut Vec<Pairing>) {
    if items.is_empty() {
        let mut p = [((0, 0), (0, 0)); 5];
        for i in 0..5 {
            p[i] = acc[i];
        }
        out.push(canon_pairing(p));
        return;
    }
    let first = items[0];
    for i in 1..items.len() {
        acc.push((first, items[i]));
        let mut rest = Vec::with_capacity(items.len() - 2);
        for j in 1..items.len() {
            if j != i {
                rest.push(items[j]);
            }
        }
        gen_matchings(&rest, acc, out);
        acc.pop();
    }
}

fn gen_perms5() -> Vec<[usize; 5]> {
    let mut res = Vec::with_capacity(120);
    let mut p = [0, 1, 2, 3, 4];
    fn heap(k: usize, p: &mut [usize; 5], out: &mut Vec<[usize; 5]>) {
        if k == 1 {
            out.push(*p);
            return;
        }
        heap(k - 1, p, out);
        for i in 0..(k - 1) {
            if k % 2 == 0 {
                p.swap(i, k - 1);
            } else {
                p.swap(0, k - 1);
            }
            heap(k - 1, p, out);
        }
    }
    heap(5, &mut p, &mut res);
    res
}

fn apply_perm(perm: &[usize; 5], pairing: &Pairing) -> Pairing {
    let mut p = [((0, 0), (0, 0)); 5];
    for i in 0..5 {
        let ((a, b), (c, d)) = pairing[i];
        p[i] = canon_pair((perm[a], perm[b]), (perm[c], perm[d]));
    }
    canon_pairing(p)
}

fn is_adjacent(e1: Edge, e2: Edge) -> bool {
    e1.0 == e2.0 || e1.0 == e2.1 || e1.1 == e2.0 || e1.1 == e2.1
}

/// Find a minimal integer certificate c in {-4..4}^5 such that c^T M = D * (e_u - e_v)
/// with D in {1, 2, 3, 11}.
fn find_cert(m: &[[i64; 5]; 5]) -> Option<(i64, usize, usize, [i64; 5])> {
    let mut best: Option<(i64, i64, usize, usize, [i64; 5])> = None;
    for bound in [2i64, 4i64] {
        for c0 in -bound..=bound {
            for c1 in -bound..=bound {
                for c2 in -bound..=bound {
                    for c3 in -bound..=bound {
                        for c4 in -bound..=bound {
                            if c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0 {
                                continue;
                            }
                            let c = [c0, c1, c2, c3, c4];
                            let mut v = [0i64; 5];
                            for j in 0..5 {
                                v[j] = c0 * m[0][j]
                                    + c1 * m[1][j]
                                    + c2 * m[2][j]
                                    + c3 * m[3][j]
                                    + c4 * m[4][j];
                            }
                            let mut nz_count = 0usize;
                            let mut idx = [0usize; 2];
                            let mut val = [0i64; 2];
                            for j in 0..5 {
                                if v[j] != 0 {
                                    if nz_count < 2 {
                                        idx[nz_count] = j;
                                        val[nz_count] = v[j];
                                    }
                                    nz_count += 1;
                                }
                            }
                            if nz_count == 2 && val[0] == -val[1] {
                                let d = val[0].abs();
                                if d == 1 || d == 2 || d == 3 || d == 11 {
                                    let l1 = c0.abs() + c1.abs() + c2.abs() + c3.abs() + c4.abs();
                                    let (u, w, c_oriented) = if val[0] > 0 {
                                        (idx[0], idx[1], c)
                                    } else {
                                        (idx[1], idx[0], [-c0, -c1, -c2, -c3, -c4])
                                    };
                                    let cand = (d, l1, u, w, c_oriented);
                                    if best.is_none() || cand < best.unwrap() {
                                        best = Some(cand);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if let Some((d, _, u, w, c)) = best {
            return Some((d, u, w, c));
        }
    }
    None
}

fn main() {
    println!("=== 1. Theorem 1: Odd-n Weight-Mod-4 Parity Audit ===");
    for n in [1usize, 3, 5, 7, 9, 11, 13, 15, 17, 19] {
        let (orth, viol, wt3) = audit_thm1_parity(n);
        assert_eq!(viol, 0);
        assert_eq!(wt3, 0);
        println!(
            "n={:2} (all 2^n={} circulants): orth_count={}, wt_mod4_violations=0, wt3_orth=0",
            n,
            1usize << n,
            orth
        );
    }

    println!("=== 2. Theorems 2 & 3: Exhaustive Weight-5 Classification (1 <= n <= 60) ===");
    let mut odd_empty = Vec::new();
    let mut odd_nonempty = Vec::new();
    let mut even_empty = Vec::new();
    let mut even_nonempty = Vec::new();
    for n in 1..=60 {
        let found = find_wt5_orth(n);
        let expected = pred_class(n);
        assert_eq!(found.is_some(), expected, "Classification mismatch at n={}", n);
        if n % 2 == 1 {
            if found.is_some() {
                odd_nonempty.push(n);
            } else {
                odd_empty.push(n);
            }
        } else if found.is_some() {
            even_nonempty.push(n);
        } else {
            even_empty.push(n);
        }
    }
    println!(
        "Exhaustive 1 <= n <= 60: 0 classification mismatches (odd_nonempty={:?}, odd_empty_count={}, even_empty={:?}, even_nonempty_count={})",
        odd_nonempty,
        odd_empty.len(),
        even_empty,
        even_nonempty.len()
    );

    println!("=== 3. Theorem 2: Complete K_5 Edge-Pairing & 96-System Certificate Audit ===");
    let mut edges = Vec::new();
    for i in 0..5 {
        for j in (i + 1)..5 {
            edges.push((i, j));
        }
    }
    let mut all_matchings = Vec::new();
    let mut acc = Vec::new();
    gen_matchings(&edges, &mut acc, &mut all_matchings);
    assert_eq!(all_matchings.len(), 945);

    let perms = gen_perms5();
    let mut seen: BTreeSet<Pairing> = BTreeSet::new();
    let mut orbits: Vec<Pairing> = Vec::new();
    for &m in &all_matchings {
        if !seen.contains(&m) {
            orbits.push(m);
            for perm in &perms {
                seen.insert(apply_perm(perm, &m));
            }
        }
    }
    assert_eq!(orbits.len(), 15);
    assert_eq!(seen.len(), 945);

    let mut total_sys = 0usize;
    let mut d_counts: BTreeMap<i64, usize> = BTreeMap::new();
    let mut paley_cert: Option<([[i64; 5]; 5], i64, usize, usize, [i64; 5])> = None;

    for orb in &orbits {
        let mut sign_opts: Vec<Vec<i64>> = Vec::with_capacity(5);
        for &(e1, e2) in orb {
            if is_adjacent(e1, e2) {
                if e1.0 == e2.0 || e1.1 == e2.1 {
                    sign_opts.push(vec![-1]);
                } else {
                    sign_opts.push(vec![1]);
                }
            } else {
                sign_opts.push(vec![1, -1]);
            }
        }
        for &s0 in &sign_opts[0] {
            for &s1 in &sign_opts[1] {
                for &s2 in &sign_opts[2] {
                    for &s3 in &sign_opts[3] {
                        for &s4 in &sign_opts[4] {
                            total_sys += 1;
                            let signs = [s0, s1, s2, s3, s4];
                            let mut mat = [[0i64; 5]; 5];
                            for r in 0..5 {
                                let ((a, b), (c, d)) = orb[r];
                                let sg = signs[r];
                                mat[r][a] += 1;
                                mat[r][b] -= 1;
                                mat[r][c] -= sg;
                                mat[r][d] += sg;
                            }
                            let (d, u, w, coeffs) =
                                find_cert(&mat).expect("Every system must admit a certificate");
                            *d_counts.entry(d).or_insert(0) += 1;
                            if d == 11 {
                                paley_cert = Some((mat, d, u, w, coeffs));
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(total_sys, 96);
    assert_eq!(d_counts.get(&1), Some(&73));
    assert_eq!(d_counts.get(&2), Some(&20));
    assert_eq!(d_counts.get(&3), Some(&2));
    assert_eq!(d_counts.get(&11), Some(&1));
    println!(
        "K_5 matchings={}, S_5 orbits={}, sign-reduced systems={}, cert distribution={:?}",
        all_matchings.len(),
        orbits.len(),
        total_sys,
        d_counts
    );

    println!("=== 4. Explicit Witness Families Audit (1 <= n <= 500) ===");
    let mut even_w = 0usize;
    let mut mod3_w = 0usize;
    let mut mod11_w = 0usize;
    for n in 1..=500 {
        if n == 6 {
            assert!(is_orth_support(6, &[0, 1, 2, 3, 4]));
            even_w += 1;
        } else if n % 2 == 0 && n >= 8 {
            let m = n / 2;
            assert!(is_orth_support(n, &[0, 1, 2, m, m + 2]));
            even_w += 1;
        }
        if n % 3 == 0 && n >= 9 {
            let m = n / 3;
            assert!(is_orth_support(n, &[0, m, 2 * m, 1, 1 + m]));
            mod3_w += 1;
        }
        if n % 11 == 0 && n >= 11 {
            let m = n / 11;
            assert!(is_orth_support(n, &[0, m, 2 * m, 4 * m, 7 * m]));
            mod11_w += 1;
        }
    }
    println!(
        "Verified explicit families for n <= 500: even_family={}, mod3_family={}, mod11_paley_family={}",
        even_w, mod3_w, mod11_w
    );

    println!("=== 5. Negative Tamper Tests (6/6 Fault Injections) ===");
    // Tamper 1: Omit 11 | n from odd-n classification -> caught at n = 11
    assert!(is_orth_support(11, &[0, 1, 2, 4, 7]));
    println!("[PASS] Tamper 1 (omit 11 | n): caught by Paley witness {{0,1,2,4,7}} at n=11");

    // Tamper 2: Omit 3 | n from odd-n classification -> caught at n = 9
    assert!(is_orth_support(9, &[0, 1, 3, 4, 6]));
    println!("[PASS] Tamper 2 (omit 3 | n): caught by lifted coset {{0,1,3,4,6}} at n=9");

    // Tamper 3: Claim wt == 1 (mod 4) holds for even n -> caught by wt=3 at n = 4
    assert!(is_orth_support(4, &[0, 1, 2]));
    println!("[PASS] Tamper 3 (claim wt == 1 mod 4 for even n): caught by wt=3 witness {{0,1,2}} at n=4");

    // Tamper 4: Drop n >= 9 guard on 3 | n -> caught at n = 3 (no 5-element subset)
    assert!(find_wt5_orth(3).is_none());
    println!("[PASS] Tamper 4 (drop n >= 9 guard on 3 | n): caught at n=3 (|S|=5 > 3)");

    // Tamper 5: Perturb 1 coordinate of Paley witness mod 11: {0,1,2,4,7} -> {0,1,2,4,8}
    assert!(!is_orth_support(11, &[0, 1, 2, 4, 8]));
    println!("[PASS] Tamper 5 (perturb Paley witness {{0,1,2,4,7}} -> {{0,1,2,4,8}} mod 11): orthogonality failure caught");

    // Tamper 6: Corrupt 1 entry of the unique k=11 certificate vector c
    let (p_mat, p_d, p_u, p_w, mut p_c) = paley_cert.unwrap();
    p_c[0] += 1;
    let mut v = [0i64; 5];
    for j in 0..5 {
        for r in 0..5 {
            v[j] += p_c[r] * p_mat[r][j];
        }
    }
    let mut target = [0i64; 5];
    target[p_u] = p_d;
    target[p_w] = -p_d;
    assert_ne!(v, target);
    println!("[PASS] Tamper 6 (corrupt 1 coeff of unique k=11 certificate): c^T M != 11(e_u - e_v) caught");

    println!("ALL VERIFICATION CHECKS AND 6/6 NEGATIVE TAMPER TESTS PASSED.");
}
