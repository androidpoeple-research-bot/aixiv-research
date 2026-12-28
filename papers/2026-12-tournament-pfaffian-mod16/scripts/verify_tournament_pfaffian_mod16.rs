#![forbid(unsafe_code)]

use std::fmt::Write as _;

type Mat = Vec<Vec<i128>>;

fn is_tournament(s: &Mat) -> bool {
    let n = s.len();
    for i in 0..n {
        if s[i].len() != n || s[i][i] != 0 {
            return false;
        }
        for j in 0..n {
            if s[i][j] != -s[j][i] {
                return false;
            }
            if i != j && s[i][j] != 1 && s[i][j] != -1 {
                return false;
            }
        }
    }
    true
}

fn mat_from_mask(n: usize, mask: u64) -> Mat {
    let mut s = vec![vec![0i128; n]; n];
    let mut bit = 0u32;
    for i in 0..n {
        for j in (i + 1)..n {
            let val = if ((mask >> bit) & 1) == 1 { -1 } else { 1 };
            s[i][j] = val;
            s[j][i] = -val;
            bit += 1;
        }
    }
    s
}

fn xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

fn rand_tournament(n: usize, rng: &mut u64) -> Mat {
    let mut s = vec![vec![0i128; n]; n];
    for i in 0..n {
        for j in (i + 1)..n {
            let val = if (xorshift64(rng) & 1) == 1 { -1 } else { 1 };
            s[i][j] = val;
            s[j][i] = -val;
        }
    }
    s
}

fn del_two(s: &Mat, u: usize, v: usize) -> Mat {
    let n = s.len();
    let mut idx = Vec::with_capacity(n - 2);
    for i in 0..n {
        if i != u && i != v {
            idx.push(i);
        }
    }
    let m = idx.len();
    let mut out = vec![vec![0i128; m]; m];
    for (r, &ir) in idx.iter().enumerate() {
        for (c, &ic) in idx.iter().enumerate() {
            out[r][c] = s[ir][ic];
        }
    }
    out
}

fn pfaffian(s: &Mat) -> i128 {
    let n = s.len();
    assert!(n % 2 == 0);
    if n == 0 {
        return 1;
    }
    if n == 2 {
        return s[0][1];
    }
    let mut acc: i128 = 0;
    for j in 1..n {
        let a = s[0][j];
        if a != 0 {
            let sub = del_two(s, 0, j);
            let sign: i128 = if (j - 1) % 2 == 0 { 1 } else { -1 };
            acc += sign * a * pfaffian(&sub);
        }
    }
    acc
}

/// Exact integer determinant via Bareiss fraction-free Gaussian elimination.
fn det_bareiss(a: &Mat) -> i128 {
    let n = a.len();
    if n == 0 {
        return 1;
    }
    let mut m = a.clone();
    let mut sign: i128 = 1;
    let mut prev_pivot: i128 = 1;
    for k in 0..n {
        if m[k][k] == 0 {
            let mut swap_row = None;
            for r in (k + 1)..n {
                if m[r][k] != 0 {
                    swap_row = Some(r);
                    break;
                }
            }
            match swap_row {
                Some(r) => {
                    m.swap(k, r);
                    sign = -sign;
                }
                None => return 0,
            }
        }
        let pivot = m[k][k];
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = m[i][j] * pivot - m[i][k] * m[k][j];
                assert!(num % prev_pivot == 0);
                m[i][j] = num / prev_pivot;
            }
            m[i][k] = 0;
        }
        prev_pivot = pivot;
    }
    sign * m[n - 1][n - 1]
}

fn inv_count(s: &Mat) -> usize {
    let n = s.len();
    let mut cnt = 0usize;
    for i in 0..n {
        for j in (i + 1)..n {
            if s[i][j] == -1 {
                cnt += 1;
            }
        }
    }
    cnt
}

fn p_star(s: &Mat) -> i128 {
    let sign: i128 = if inv_count(s) % 2 == 0 { 1 } else { -1 };
    sign * pfaffian(s)
}

fn swap_adj(s: &Mat, idx: usize) -> Mat {
    let n = s.len();
    let mut perm: Vec<usize> = (0..n).collect();
    perm.swap(idx, idx + 1);
    let mut out = vec![vec![0i128; n]; n];
    for i in 0..n {
        for j in 0..n {
            out[i][j] = s[perm[i]][perm[j]];
        }
    }
    out
}

fn flip_arc(s: &Mat, u: usize, v: usize) -> Mat {
    let mut out = s.clone();
    out[u][v] = -out[u][v];
    out[v][u] = -out[v][u];
    out
}

fn c3_count(s: &Mat) -> i128 {
    let n = s.len();
    let mut cnt = 0i128;
    for i in 0..n {
        for j in (i + 1)..n {
            for l in (j + 1)..n {
                if (s[i][j] == 1 && s[j][l] == 1 && s[l][i] == 1)
                    || (s[i][j] == -1 && s[j][l] == -1 && s[l][i] == -1)
                {
                    cnt += 1;
                }
            }
        }
    }
    cnt
}

/// Directed 4-cycles in a tournament = unordered 4-subsets inducing a strong 4-tournament.
fn c4_count(s: &Mat) -> i128 {
    let n = s.len();
    let mut cnt = 0i128;
    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                for d in (c + 1)..n {
                    let verts = [a, b, c, d];
                    // A 4-tournament has a directed 4-cycle iff it is strong iff
                    // no vertex has out-degree 3 and no vertex has out-degree 0
                    // (equivalently score sequence is (1,1,2,2)).
                    let mut ok = true;
                    for &u in &verts {
                        let mut out_d = 0;
                        for &v in &verts {
                            if u != v && s[u][v] == 1 {
                                out_d += 1;
                            }
                        }
                        if out_d == 0 || out_d == 3 {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        cnt += 1;
                    }
                }
            }
        }
    }
    cnt
}

/// Directed 5-cycles in a tournament.
fn c5_count(s: &Mat) -> i128 {
    let n = s.len();
    let mut cnt = 0i128;
    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                for d in (c + 1)..n {
                    for e in (d + 1)..n {
                        // Fix a as canonical start; test all 4! = 24 cyclic orders of {b,c,d,e}.
                        let rest = [b, c, d, e];
                        let perms: [[usize; 4]; 24] = [
                            [0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
                            [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
                            [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
                            [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0],
                        ];
                        for p in &perms {
                            let v1 = rest[p[0]];
                            let v2 = rest[p[1]];
                            let v3 = rest[p[2]];
                            let v4 = rest[p[3]];
                            if s[a][v1] == 1 && s[v1][v2] == 1 && s[v2][v3] == 1 && s[v3][v4] == 1 && s[v4][a] == 1 {
                                cnt += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    cnt
}

fn is_near_regular(s: &Mat) -> bool {
    let n = s.len();
    assert!(n % 2 == 0);
    let k = n / 2;
    for i in 0..n {
        let mut out_d = 0usize;
        for j in 0..n {
            if s[i][j] == 1 {
                out_d += 1;
            }
        }
        if out_d != k - 1 && out_d != k {
            return false;
        }
    }
    true
}

fn skew_double(a: &Mat) -> Mat {
    let k = a.len();
    let mut out = vec![vec![0i128; 2 * k]; 2 * k];
    for i in 0..k {
        for j in 0..k {
            let id = if i == j { 1 } else { 0 };
            out[i][j] = a[i][j];
            out[i][k + j] = id - a[i][j];
            out[k + i][j] = -id - a[i][j];
            out[k + i][k + j] = a[i][j];
        }
    }
    out
}

fn skew_double_inv(a: &Mat) -> Mat {
    let k = a.len();
    let mut out = vec![vec![0i128; 2 * k]; 2 * k];
    for i in 0..k {
        for j in 0..k {
            let id = if i == j { 1 } else { 0 };
            out[i][j] = a[i][j];
            out[i][k + j] = a[i][j] - id;
            out[k + i][j] = a[i][j] + id;
            out[k + i][k + j] = a[i][j];
        }
    }
    out
}

fn mat_mul_is_id(a: &Mat, b: &Mat) -> bool {
    let n = a.len();
    for i in 0..n {
        for j in 0..n {
            let mut sum = 0i128;
            for r in 0..n {
                sum += a[i][r] * b[r][j];
            }
            let expected = if i == j { 1 } else { 0 };
            if sum != expected {
                return false;
            }
        }
    }
    true
}

fn mod_pos(x: i128, m: i128) -> i128 {
    ((x % m) + m) % m
}

fn binom3(n: usize) -> usize {
    if n < 3 { 0 } else { n * (n - 1) * (n - 2) / 6 }
}

fn main() {
    let mut report = String::new();
    writeln!(report, "=== Tournament Pfaffian Mod-16 Exact Zero-Float Verifier ===").unwrap();

    // 1. Exhaustive verification for n = 2, 4, 6
    let mut total_exhaustive = 0usize;
    let mut total_flips = 0usize;
    let mut total_near_reg = 0usize;
    for &n in &[2usize, 4, 6] {
        let edges = n * (n - 1) / 2;
        let count = 1u64 << edges;
        let mut nr_count = 0usize;
        for mask in 0..count {
            let s = mat_from_mask(n, mask);
            assert!(is_tournament(&s));
            let ps = p_star(&s);
            let d = det_bareiss(&s);
            assert_eq!(ps * ps, d, "det != P*^2 at n={n}, mask={mask}");

            // Theorem 1(1): Adjacent transposition invariance
            for idx in 0..(n - 1) {
                let sw = swap_adj(&s, idx);
                assert_eq!(p_star(&sw), ps, "P* not swap-invariant at n={n}, mask={mask}, idx={idx}");
            }

            // Theorem 1(2): Arc-flip recurrence on (0,1) when S[0][1] == +1
            if s[0][1] == 1 {
                let s_flip = flip_arc(&s, 0, 1);
                let mut d_in_0 = 0usize;
                let mut d_in_1 = 0usize;
                for x in 2..n {
                    if s[x][0] == 1 { d_in_0 += 1; }
                    if s[x][1] == 1 { d_in_1 += 1; }
                }
                let sign: i128 = if (d_in_0 + d_in_1) % 2 == 0 { 1 } else { -1 };
                let sub = del_two(&s, 0, 1);
                let lhs = p_star(&s_flip) + ps;
                let rhs = 2 * sign * p_star(&sub);
                assert_eq!(lhs, rhs, "Arc-flip recurrence failed at n={n}, mask={mask}");
                total_flips += 1;
            }

            // Theorem 2: Mod-16 Pfaffian & Mod-32 Det
            let c3 = c3_count(&s);
            let c4 = c4_count(&s);
            assert_eq!(
                mod_pos(ps, 16),
                mod_pos(1 - 4 * c3 + 8 * c4, 16),
                "Mod-16 law failed at n={n}, mask={mask}"
            );
            assert_eq!(
                mod_pos(d, 32),
                mod_pos(1 - 8 * c3 + 16 * (c3 + c4), 32),
                "Mod-32 det law failed at n={n}, mask={mask}"
            );

            // Near-regular corollary
            if is_near_regular(&s) {
                nr_count += 1;
                let k = n / 2;
                let b = binom3(k + 1) as i128;
                assert_eq!(c3, 2 * b);
                assert_eq!(mod_pos(ps, 16), mod_pos(1 + 8 * (b + c4), 16));
                assert_eq!(mod_pos(d, 32), mod_pos(1 + 16 * (b + c4), 32));
            }
            total_exhaustive += 1;
        }
        total_near_reg += nr_count;
        writeln!(
            report,
            "[PASS] Exhaustive n={n}: {count}/{count} tournaments (Thm 1 swap & flip, det=P*^2, Thm 2 mod-16/mod-32, near-regular={nr_count})"
        ).unwrap();
    }

    // 2. Pointwise 32-case mod-2 four-vertex identity on {0,1,x,y}
    let mut case32_ok = 0usize;
    for bits in 0u32..32 {
        let mut s = vec![vec![0i128; 4]; 4];
        s[0][1] = 1; s[1][0] = -1;
        let pairs = [(0,2),(0,3),(1,2),(1,3),(2,3)];
        for (idx, &(u, v)) in pairs.iter().enumerate() {
            let val = if ((bits >> idx) & 1) == 1 { -1 } else { 1 };
            s[u][v] = val;
            s[v][u] = -val;
        }
        let s_flip = flip_arc(&s, 0, 1);
        let lhs = (c4_count(&s) + c4_count(&s_flip)) % 2;
        let is_c3 = |a: usize, b: usize, c: usize| -> i128 {
            if (s[a][b] == 1 && s[b][c] == 1 && s[c][a] == 1)
                || (s[a][b] == -1 && s[b][c] == -1 && s[c][a] == -1)
            { 1 } else { 0 }
        };
        let in_cd = |v: usize| -> bool { s[0][v] != s[1][v] }; // C: 0->v->1, D: 1->v->0
        let ind_cd: i128 = if in_cd(2) && in_cd(3) { 1 } else { 0 };
        let rhs = (is_c3(0, 2, 3) + is_c3(1, 2, 3) + ind_cd) % 2;
        assert_eq!(lhs, rhs, "32-case identity failed at bits={bits}");
        case32_ok += 1;
    }
    writeln!(report, "[PASS] Pointwise 4-vertex mod-2 identity: {case32_ok}/32").unwrap();

    // 3. Deterministic random stress tests for n = 8 (5000) and n = 10 (1000)
    let mut rng: u64 = 0x2026_1227_cafe_babe;
    for &(n, trials) in &[(8usize, 5000usize), (10usize, 1000usize)] {
        for t in 0..trials {
            let s = rand_tournament(n, &mut rng);
            let ps = p_star(&s);
            let d = det_bareiss(&s);
            assert_eq!(ps * ps, d, "det != P*^2 at n={n}, trial={t}");
            let c3 = c3_count(&s);
            let c4 = c4_count(&s);
            assert_eq!(mod_pos(ps, 16), mod_pos(1 - 4 * c3 + 8 * c4, 16));
            assert_eq!(mod_pos(d, 32), mod_pos(1 - 8 * c3 + 16 * (c3 + c4), 32));
        }
        writeln!(report, "[PASS] Deterministic random n={n}: {trials}/{trials} (det=P*^2, mod-16, mod-32)").unwrap();
    }

    // 4. Explicit c5-independence witness pair at n = 6
    let mut found_witness = None;
    let mut by_c3_c4: std::collections::BTreeMap<(i128, i128), (u64, i128, i128, i128)> =
        std::collections::BTreeMap::new();
    for mask in 0u64..(1u64 << 15) {
        let s = mat_from_mask(6, mask);
        let c3 = c3_count(&s);
        let c4 = c4_count(&s);
        let c5 = c5_count(&s);
        let ps = p_star(&s);
        if let Some(&(m0, c5_0, ps_0, _)) = by_c3_c4.get(&(c3, c4)) {
            if (c5 - c5_0).abs() % 2 == 1 {
                assert_eq!(mod_pos(ps, 16), mod_pos(ps_0, 16));
                found_witness = Some((m0, mask, c3, c4, c5_0, c5, ps_0, ps));
                break;
            }
        } else {
            by_c3_c4.insert((c3, c4), (mask, c5, ps, pfaffian(&s)));
        }
    }
    let (m0, m1, wc3, wc4, wc5_0, wc5_1, wps_0, wps_1) = found_witness.expect("c5 witness must exist at n=6");
    writeln!(
        report,
        "[PASS] Explicit n=6 c5-independence witness: mask0={m0} (c3={wc3}, c4={wc4}, c5={wc5_0}, P*={wps_0}, P* mod 16={}) vs mask1={m1} (c3={wc3}, c4={wc4}, c5={wc5_1}, P*={wps_1}, P* mod 16={})",
        mod_pos(wps_0, 16), mod_pos(wps_1, 16)
    ).unwrap();

    // 5. Theorem 3: Skew-doubling exhaustive k = 1..5 + random k = 6
    let mut sd_total = 0usize;
    for k in 1usize..=5 {
        let edges = k * (k - 1) / 2;
        let count = 1u64 << edges;
        let expected_pf: i128 = if edges % 2 == 0 { 1 } else { -1 };
        let expected_c4_par = (binom3(k + 1) % 2) as i128;
        for mask in 0..count {
            let a = mat_from_mask(k, mask);
            let phi = skew_double(&a);
            let inv_m = skew_double_inv(&a);
            assert!(is_tournament(&phi));
            assert!(mat_mul_is_id(&phi, &inv_m));
            assert_eq!(inv_count(&phi), 2 * inv_count(&a) + edges);
            assert_eq!(pfaffian(&phi), expected_pf);
            assert_eq!(p_star(&phi), 1);
            assert_eq!(c4_count(&phi) % 2, expected_c4_par);
            sd_total += 1;
        }
        writeln!(
            report,
            "[PASS] Skew-doubling exhaustive k={k} (2k={}): {count}/{count} (inv=2*inv(A)+C(k,2), Pf={expected_pf}, P*=+1, c4 mod 2={expected_c4_par})",
            2 * k
        ).unwrap();
    }
    let k6_trials = 200usize;
    let k6_edges = 6 * 5 / 2; // 15 -> odd -> Pf = -1
    let k6_c4_par = (binom3(7) % 2) as i128; // C(7,3) = 35 -> 1
    for _ in 0..k6_trials {
        let a = rand_tournament(6, &mut rng);
        let phi = skew_double(&a);
        let inv_m = skew_double_inv(&a);
        assert!(is_tournament(&phi));
        assert!(mat_mul_is_id(&phi, &inv_m));
        assert_eq!(inv_count(&phi), 2 * inv_count(&a) + k6_edges);
        assert_eq!(pfaffian(&phi), -1);
        assert_eq!(p_star(&phi), 1);
        assert_eq!(c4_count(&phi) % 2, k6_c4_par);
    }
    writeln!(report, "[PASS] Skew-doubling random k=6 (2k=12): {k6_trials}/{k6_trials} (Pf=-1, P*=+1, c4 mod 2=1)").unwrap();

    // 6. Negative Tamper Tests (6/6 must be caught as FALSE)
    let mut tamper_caught = 0usize;
    // T1: Drop 8*c4 term from mod-16 law
    let t1_all_hold = (0u64..64).all(|m| {
        let s = mat_from_mask(4, m);
        mod_pos(p_star(&s), 16) == mod_pos(1 - 4 * c3_count(&s), 16)
    });
    assert!(!t1_all_hold); tamper_caught += 1;

    // T2: Add conjectured SEED-24 8*c5 term
    let s_w0 = mat_from_mask(6, m0);
    let s_w1 = mat_from_mask(6, m1);
    let t2_both_hold =
        mod_pos(p_star(&s_w0), 16) == mod_pos(1 - 4 * wc3 + 8 * wc4 + 8 * wc5_0, 16)
        && mod_pos(p_star(&s_w1), 16) == mod_pos(1 - 4 * wc3 + 8 * wc4 + 8 * wc5_1, 16);
    assert!(!t2_both_hold); tamper_caught += 1;

    // T3: Use full in-degrees instead of V\{0,1}-restricted in-degrees in Thm 1(2)
    let t3_all_hold = (0u64..64).all(|m| {
        let s = mat_from_mask(4, m);
        if s[0][1] != 1 { return true; }
        let s_flip = flip_arc(&s, 0, 1);
        let d0: usize = (0..4).filter(|&x| s[x][0] == 1).count();
        let d1: usize = (0..4).filter(|&x| s[x][1] == 1).count();
        let sign: i128 = if (d0 + d1) % 2 == 0 { 1 } else { -1 };
        p_star(&s_flip) + p_star(&s) == 2 * sign * p_star(&del_two(&s, 0, 1))
    });
    assert!(!t3_all_hold); tamper_caught += 1;

    // T4: Unsigned Pf(S) instead of P*(S) in mod-16 law
    let t4_all_hold = (0u64..64).all(|m| {
        let s = mat_from_mask(4, m);
        mod_pos(pfaffian(&s), 16) == mod_pos(1 - 4 * c3_count(&s) + 8 * c4_count(&s), 16)
    });
    assert!(!t4_all_hold); tamper_caught += 1;

    // T5: Wrong skew-doubling Pfaffian sign (+1 instead of (-1)^C(k,2) at k=2)
    let a2 = mat_from_mask(2, 0);
    assert!(pfaffian(&skew_double(&a2)) != 1); tamper_caught += 1;

    // T6: Wrong skew-doubling c4 parity (C(k,3) instead of C(k+1,3) at k=2)
    assert!(c4_count(&skew_double(&a2)) % 2 != (binom3(2) % 2) as i128); tamper_caught += 1;

    writeln!(report, "[PASS] Negative Tamper Tests: {tamper_caught}/6 caught").unwrap();
    writeln!(
        report,
        "SUMMARY: exhaustive={total_exhaustive}, flips={total_flips}, near_regular={total_near_reg}, sd_exhaustive={sd_total}, random=6200, tamper={tamper_caught}/6, ALL_PASS"
    ).unwrap();
    print!("{report}");
}
