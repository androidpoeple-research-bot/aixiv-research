#![forbid(unsafe_code)]
//! Zero-unsafe, zero-float exact verifier for:
//! "Exact Finite-Fiber 4-Cycle Decomposition, Sharp Mod-8/Mod-16 Rigidity,
//!  and the 2^(4m-1)-Adic Tower for Iterated Skew-Doubled Tournaments"
//!
//! Compile: rustc -O --edition 2024 -F unsafe-code -D warnings verify_skew_doubling_c4.rs -o /tmp/verify_skew_doubling_c4

/// Compact bitset-row tournament representation (n <= 64).
#[derive(Clone)]
struct Tour {
    n: usize,
    adj: Vec<u64>,
}

impl Tour {
    fn from_mask(k: usize, mask: u64) -> Self {
        let mut adj = vec![0u64; k];
        let mut bit = 0usize;
        for i in 0..k {
            for j in (i + 1)..k {
                if ((mask >> bit) & 1) == 0 {
                    adj[i] |= 1u64 << j;
                } else {
                    adj[j] |= 1u64 << i;
                }
                bit += 1;
            }
        }
        Self { n: k, adj }
    }

    fn transitive(k: usize) -> Self {
        Self::from_mask(k, 0)
    }

    fn single_c3(k: usize) -> Self {
        let mut t = Self::transitive(k);
        if k >= 3 {
            t.adj[0] &= !(1u64 << 2);
            t.adj[2] |= 1u64 << 0;
        }
        t
    }

    fn strong4() -> Self {
        let mut t = Self::transitive(4);
        t.adj[0] &= !(1u64 << 3);
        t.adj[3] |= 1u64 << 0;
        t
    }

    fn regular5() -> Self {
        let mut adj = vec![0u64; 5];
        for i in 0..5 {
            for j in 0..5 {
                let d = (j + 5 - i) % 5;
                if d == 1 || d == 2 {
                    adj[i] |= 1u64 << j;
                }
            }
        }
        Self { n: 5, adj }
    }

    #[inline]
    fn has_arc(&self, u: usize, v: usize) -> bool {
        ((self.adj[u] >> v) & 1) != 0
    }

    fn skew_double(&self) -> Self {
        let k = self.n;
        let mut adj = vec![0u64; 2 * k];
        for i in 0..k {
            let u0 = 2 * i;
            let u1 = 2 * i + 1;
            adj[u0] |= 1u64 << u1;
            for j in 0..k {
                if i == j {
                    continue;
                }
                let v0 = 2 * j;
                let v1 = 2 * j + 1;
                if self.has_arc(i, j) {
                    adj[u0] |= 1u64 << v0;
                    adj[u1] |= 1u64 << v1;
                } else {
                    adj[u0] |= 1u64 << v1;
                    adj[u1] |= 1u64 << v0;
                }
            }
        }
        Self { n: 2 * k, adj }
    }

    /// Exact directed 3-cycle count via canonical minimum vertex `u0`.
    fn c3(&self) -> i128 {
        let n = self.n;
        let mut total: i128 = 0;
        for u0 in 0..n {
            for u1 in (u0 + 1)..n {
                for u2 in (u1 + 1)..n {
                    if (self.has_arc(u0, u1) && self.has_arc(u1, u2) && self.has_arc(u2, u0))
                        || (self.has_arc(u0, u2) && self.has_arc(u2, u1) && self.has_arc(u1, u0))
                    {
                        total += 1;
                    }
                }
            }
        }
        total
    }

    /// Exact directed 4-cycle count via bitset out-neighbor intersection (O(n^3) exact).
    fn c4(&self) -> i128 {
        let n = self.n;
        let mut total: i128 = 0;
        for u0 in 0..n {
            let gt_mask: u64 = if u0 + 1 < 64 { !((1u64 << (u0 + 1)) - 1) } else { 0 };
            let out0 = self.adj[u0] & gt_mask;
            let mut m1 = out0;
            while m1 != 0 {
                let u1 = m1.trailing_zeros() as usize;
                m1 &= m1 - 1;
                let out1 = self.adj[u1] & gt_mask & !(1u64 << u1);
                let mut m2 = out1;
                while m2 != 0 {
                    let u2 = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    // u3 > u0, u3 != u1, u3 != u2, u2 -> u3 and u3 -> u0
                    // Since T is a tournament and u3 > u0, u3 -> u0 iff !(u0 -> u3).
                    let in0 = (!self.adj[u0]) & gt_mask & !(1u64 << u1) & !(1u64 << u2);
                    let valid3 = self.adj[u2] & in0;
                    total += valid3.count_ones() as i128;
                }
            }
        }
        total
    }

    /// Check whether every induced 4-subtournament is transitive (c3=0) or strong (c3=2).
    fn all_sub4_extremal(&self) -> bool {
        let n = self.n;
        for i in 0..n {
            for j in (i + 1)..n {
                for l in (j + 1)..n {
                    for m in (l + 1)..n {
                        let vs = [i, j, l, m];
                        let mut c3_sub = 0;
                        let triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)];
                        for (a, b, c) in triples {
                            let (va, vb, vc) = (vs[a], vs[b], vs[c]);
                            if (self.has_arc(va, vb) && self.has_arc(vb, vc) && self.has_arc(vc, va))
                                || (self.has_arc(va, vc) && self.has_arc(vc, vb) && self.has_arc(vb, va))
                            {
                                c3_sub += 1;
                            }
                        }
                        if c3_sub != 0 && c3_sub != 2 {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }
}

fn binom(n: i128, r: i128) -> i128 {
    if r < 0 || r > n {
        return 0;
    }
    let r = r.min(n - r);
    let mut res: i128 = 1;
    for i in 1..=r {
        res = res * (n - r + i) / i;
    }
    res
}

fn formula_c4_sd(k: i128, c3_a: i128, c4_a: i128) -> i128 {
    binom(k, 2) + 9 * binom(k, 3) + 8 * binom(k, 4) - 8 * (k - 3) * c3_a + 16 * c4_a
}

fn xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

fn random_tour(k: usize, state: &mut u64) -> Tour {
    let mut adj = vec![0u64; k];
    for i in 0..k {
        for j in (i + 1)..k {
            if (xorshift64(state) & 1) == 0 {
                adj[i] |= 1u64 << j;
            } else {
                adj[j] |= 1u64 << i;
            }
        }
    }
    Tour { n: k, adj }
}

fn main() {
    println!("=== Skew-Doubling c4 Rigidity & 2^(4m-1)-Adic Tower: Exact Rust Verifier ===");

    // 1. Exhaustive k = 1..6 for D(A)
    let mut total_exhaustive_d1: usize = 0;
    for k in 1..=6usize {
        let edges = k * (k - 1) / 2;
        let total = 1usize << edges;
        let base = formula_c4_sd(k as i128, 0, 0);
        let expected_c3 = 2 * binom(k as i128 + 1, 3);
        let mut maximizers: usize = 0;

        for mask in 0..total {
            let a = Tour::from_mask(k, mask as u64);
            let d1 = a.skew_double();
            let c3_a = a.c3();
            let c4_a = a.c4();
            let c3_d1 = d1.c3();
            let c4_d1 = d1.c4();

            assert_eq!(c3_d1, expected_c3, "c3(D(A)) mismatch at k={k}, mask={mask}");
            let pred = formula_c4_sd(k as i128, c3_a, c4_a);
            assert_eq!(c4_d1, pred, "Theorem 1 mismatch at k={k}, mask={mask}");
            assert_eq!(
                c4_d1.rem_euclid(8),
                binom(k as i128 + 1, 3).rem_euclid(8),
                "Theorem 2 mod-8 mismatch at k={k}, mask={mask}"
            );
            if k % 2 == 1 {
                assert_eq!(
                    c4_d1.rem_euclid(16),
                    base.rem_euclid(16),
                    "Theorem 2 odd-k mod-16 mismatch at k={k}, mask={mask}"
                );
            } else {
                assert_eq!(
                    c4_d1.rem_euclid(16),
                    (base + 8 * (c3_a & 1)).rem_euclid(16),
                    "Theorem 2 even-k mod-16 mismatch at k={k}, mask={mask}"
                );
            }
            assert!(c4_d1 <= base, "Theorem 4 upper bound violated at k={k}, mask={mask}");
            let eq_actual = c4_d1 == base;
            let eq_global = (k as i128 - 3) * c3_a == 2 * c4_a;
            let eq_local = a.all_sub4_extremal();
            assert_eq!(eq_actual, eq_global, "Theorem 4 global iff mismatch at k={k}, mask={mask}");
            assert_eq!(eq_actual, eq_local, "Theorem 4 local iff mismatch at k={k}, mask={mask}");
            if eq_actual {
                maximizers += 1;
            }
        }
        total_exhaustive_d1 += total;
        println!(
            "[PASS] Exhaustive D(A) k={k} (n={}): {total}/{total} verified | base c4(D(U_{k}))={base} | c3(D(A))={expected_c3} | maximizers={maximizers}",
            2 * k
        );
    }
    println!("[PASS] Total exhaustive D(A) tournaments (k=1..6): {total_exhaustive_d1}/{total_exhaustive_d1}");

    // 2. Exhaustive D^2(A) (m = 2) for k = 1..4
    let mut total_exhaustive_d2: usize = 0;
    for k in 1..=4usize {
        let edges = k * (k - 1) / 2;
        let total = 1usize << edges;
        let d2_u = Tour::transitive(k).skew_double().skew_double();
        let base_d2 = d2_u.c4();
        let expected_c3_d2 = 2 * binom(2 * k as i128 + 1, 3);
        for mask in 0..total {
            let a = Tour::from_mask(k, mask as u64);
            let d2 = a.skew_double().skew_double();
            let c3_a = a.c3();
            let c4_a = a.c4();
            assert_eq!(d2.c3(), expected_c3_d2, "c3(D^2(A)) mismatch at k={k}, mask={mask}");
            let expected_diff = 128 * (-(k as i128 - 3) * c3_a + 2 * c4_a);
            assert_eq!(d2.c4() - base_d2, expected_diff, "Theorem 3 m=2 mismatch at k={k}, mask={mask}");
            assert_eq!(d2.c4().rem_euclid(128), base_d2.rem_euclid(128));
            if k % 2 == 1 {
                assert_eq!(d2.c4().rem_euclid(256), base_d2.rem_euclid(256));
            }
        }
        total_exhaustive_d2 += total;
        println!(
            "[PASS] Exhaustive D^2(A) k={k} (n={}): {total}/{total} verified | base c4(D^2(U_{k}))={base_d2} | c3(D^2(A))={expected_c3_d2}",
            4 * k
        );
    }
    println!("[PASS] Total exhaustive D^2(A) tournaments (k=1..4): {total_exhaustive_d2}/{total_exhaustive_d2}");

    // 3. Deterministic PRNG certification for k = 7..10 (200 each) + D^2(A) sharpness at k=5 (n=20)
    let mut rng: u64 = 0x2026_1228_c4f0_0030;
    for k in 7..=10usize {
        let base = formula_c4_sd(k as i128, 0, 0);
        let expected_c3 = 2 * binom(k as i128 + 1, 3);
        for trial in 0..200usize {
            let a = random_tour(k, &mut rng);
            let d1 = a.skew_double();
            let c3_a = a.c3();
            let c4_a = a.c4();
            assert_eq!(d1.c3(), expected_c3, "PRNG c3 mismatch k={k}, trial={trial}");
            assert_eq!(d1.c4(), formula_c4_sd(k as i128, c3_a, c4_a), "PRNG Thm 1 mismatch k={k}, trial={trial}");
            assert!(d1.c4() <= base);
        }
        println!("[PASS] Deterministic PRNG D(A) k={k} (n={}): 200/200 verified (seed=0x2026_1228_c4f0_0030)", 2 * k);
    }

    // D^2(A) at k=5 (n=20): sharpness check U_5 vs single_c3(5) + 5 random trials
    let d2_u5 = Tour::transitive(5).skew_double().skew_double().c4();
    let d2_c3_5 = Tour::single_c3(5).skew_double().skew_double().c4();
    assert_eq!(d2_u5 - d2_c3_5, 256, "m=2 odd-k sharpness failed at k=5");
    for _ in 0..5 {
        let a = random_tour(5, &mut rng);
        let d2 = a.skew_double().skew_double();
        assert_eq!(d2.c4() - d2_u5, 128 * (-2 * a.c3() + 2 * a.c4()));
    }
    println!("[PASS] D^2(A) k=5 (n=20): U_5={d2_u5}, singleC3(5)={d2_c3_5} (diff=256=2^8) + 5/5 random verified");

    // 4. Explicit sharpness & extremal witnesses
    let u4_d1 = Tour::transitive(4).skew_double().c4();
    let c3_4_d1 = Tour::single_c3(4).skew_double().c4();
    let s4_d1 = Tour::strong4().skew_double().c4();
    let u5_d1 = Tour::transitive(5).skew_double().c4();
    let c3_5_d1 = Tour::single_c3(5).skew_double().c4();
    let r5_d1 = Tour::regular5().skew_double().c4();
    assert_eq!((u4_d1, c3_4_d1, s4_d1), (50, 42, 50));
    assert_eq!((u5_d1, c3_5_d1, r5_d1), (140, 124, 140));
    let u4_d2 = Tour::transitive(4).skew_double().skew_double().c4();
    let c3_4_d2 = Tour::single_c3(4).skew_double().skew_double().c4();
    assert_eq!((u4_d2, c3_4_d2, u4_d2 - c3_4_d2), (1092, 964, 128));
    println!(
        "[PASS] Witnesses: k=4 (U_4={u4_d1}, C3_4={c3_4_d1}, S_4={s4_d1}); k=5 (U_5={u5_d1}, C3_5={c3_5_d1}, R_5={r5_d1}); m=2 k=4 ({u4_d2} vs {c3_4_d2}, diff=128)"
    );

    // 5. Six Live Fault-Injection Negative Tamper Tests (6/6 must be caught)
    let mut caught = 0usize;

    // T1: Wrong s=3 fiber coefficient (8 instead of 9) at k=3 (U_3)
    {
        let u3 = Tour::transitive(3);
        let actual = u3.skew_double().c4();
        let tampered = binom(3, 2) + 8 * binom(3, 3) + 8 * binom(3, 4);
        assert_ne!(actual, tampered, "T1 failed to trigger");
        caught += 1;
        println!("[CAUGHT T1] Wrong s=3 coeff (8 vs 9) at U_3: actual={actual} != tampered={tampered}");
    }

    // T2: Wrong c3 coefficient (-8*(k-2) instead of -8*(k-3)) at k=3 (C_3)
    {
        let c3_tour = Tour::single_c3(3);
        let actual = c3_tour.skew_double().c4();
        let tampered = binom(3, 2) + 9 * binom(3, 3) - 8 * (3 - 2) * c3_tour.c3();
        assert_ne!(actual, tampered, "T2 failed to trigger");
        caught += 1;
        println!("[CAUGHT T2] Wrong c3 coeff (-8(k-2) vs -8(k-3)) at C_3: actual={actual} != tampered={tampered}");
    }

    // T3: Wrong c4 coefficient (+8 instead of +16) at k=4 (S_4)
    {
        let s4 = Tour::strong4();
        let actual = s4.skew_double().c4();
        let tampered = binom(4, 2) + 9 * binom(4, 3) + 8 * binom(4, 4) - 8 * s4.c3() + 8 * s4.c4();
        assert_ne!(actual, tampered, "T3 failed to trigger");
        caught += 1;
        println!("[CAUGHT T3] Wrong c4 coeff (+8 vs +16) at S_4: actual={actual} != tampered={tampered}");
    }

    // T4: Corrupted single block arc (0,0)->(1,0) flipped in D(U_3) (breaking block symmetry)
    {
        let u3 = Tour::transitive(3);
        let pred = formula_c4_sd(3, 0, 0);
        let mut d_corrupt = u3.skew_double();
        // Vertex (0,0) is 0; vertex (1,0) is 2.
        d_corrupt.adj[0] &= !(1u64 << 2);
        d_corrupt.adj[2] |= 1u64 << 0;
        let corrupt_c4 = d_corrupt.c4();
        assert_ne!(corrupt_c4, pred, "T4 failed to trigger");
        caught += 1;
        println!("[CAUGHT T4] Single flipped block arc (0,0)<->(1,0) in D(U_3): corrupt={corrupt_c4} != formula={pred}");
    }

    // T5: Falsely claiming mod-16 invariance for even k without 8*c3(A) term at k=4
    {
        assert_ne!(u4_d1.rem_euclid(16), c3_4_d1.rem_euclid(16), "T5 failed to trigger");
        caught += 1;
        println!(
            "[CAUGHT T5] Unconditional mod-16 at even k=4: U_4={} (mod 16={}) != singleC3(4)={} (mod 16={})",
            u4_d1,
            u4_d1.rem_euclid(16),
            c3_4_d1,
            c3_4_d1.rem_euclid(16)
        );
    }

    // T6: Perturbing one arc in extremal maximizer R_5 breaks Theorem 4 equality
    {
        let mut r5_pert = Tour::regular5();
        // Flip 0 -> 1 to 1 -> 0
        r5_pert.adj[0] &= !(1u64 << 1);
        r5_pert.adj[1] |= 1u64 << 0;
        let pert_c4 = r5_pert.skew_double().c4();
        assert_ne!(pert_c4, u5_d1, "T6 failed to trigger");
        assert!(!r5_pert.all_sub4_extremal(), "T6 local extremal check failed to trigger");
        caught += 1;
        println!("[CAUGHT T6] Perturbed R_5 (flip 0->1): c4(D(R_5'))={pert_c4} < 140, local extremal=false");
    }

    assert_eq!(caught, 6, "Expected 6/6 tamper tests caught");
    println!("[PASS] Negative tamper tests: {caught}/6 caught.");
    println!("=== ALL CHECKS PASSED ===");
}
