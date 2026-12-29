#![forbid(unsafe_code)]

use std::collections::BTreeMap;

/// Exact zero-float Tournament verifier for:
/// "Second Quantitative Stability Gap, Equality Rigidity, and k=6 Fiber Collapse
///  for Tournament Seidel Switching"
#[derive(Clone, Debug)]
struct Tournament {
    k: usize,
    /// adj[u] bitmask of out-neighbors of u (bits 0..k)
    adj: Vec<u32>,
}

impl Tournament {
    fn from_source_last_mask(k: usize, edge_mask: usize) -> Self {
        let m = k - 1;
        let mut adj = vec![0u32; k];
        // Vertex m is a source: beats all u < m
        for u in 0..m {
            adj[m] |= 1u32 << u;
        }
        let mut bit = 0usize;
        for u in 0..m {
            for v in (u + 1)..m {
                if (edge_mask >> bit) & 1 == 1 {
                    adj[v] |= 1u32 << u;
                } else {
                    adj[u] |= 1u32 << v;
                }
                bit += 1;
            }
        }
        Self { k, adj }
    }

    fn transitive(k: usize) -> Self {
        let mut adj = vec![0u32; k];
        for u in 0..k {
            for v in (u + 1)..k {
                adj[u] |= 1u32 << v;
            }
        }
        Self { k, adj }
    }

    fn single_arc_rev(k: usize, i: usize, j: usize) -> Self {
        assert!(i < j && j < k);
        let mut t = Self::transitive(k);
        t.adj[i] &= !(1u32 << j);
        t.adj[j] |= 1u32 << i;
        t
    }

    fn switch(&self, mask: u32) -> Self {
        let mut adj = vec![0u32; self.k];
        let full = (1u32 << self.k) - 1;
        for u in 0..self.k {
            let xu = (mask >> u) & 1;
            let diff_mask = if xu == 1 { (!mask) & full } else { mask & full };
            let self_bit = 1u32 << u;
            adj[u] = (self.adj[u] ^ diff_mask) & !self_bit;
        }
        Self { k: self.k, adj }
    }

    #[inline]
    fn beats(&self, u: usize, v: usize) -> bool {
        ((self.adj[u] >> v) & 1) == 1
    }

    fn c3(&self) -> u64 {
        let mut count = 0u64;
        for a in 0..self.k {
            for b in (a + 1)..self.k {
                for c in (b + 1)..self.k {
                    let ab = self.beats(a, b);
                    let bc = self.beats(b, c);
                    let ca = self.beats(c, a);
                    if (ab && bc && ca) || (!ab && !bc && !ca) {
                        count += 1;
                    }
                }
            }
        }
        count
    }

    fn c4(&self) -> u64 {
        let mut count = 0u64;
        for a in 0..self.k {
            for b in (a + 1)..self.k {
                for c in (b + 1)..self.k {
                    for d in (c + 1)..self.k {
                        let vs = [a, b, c, d];
                        let mut t3 = 0u32;
                        for p in 0..4 {
                            for q in (p + 1)..4 {
                                for r in (q + 1)..4 {
                                    let (x, y, z) = (vs[p], vs[q], vs[r]);
                                    let xy = self.beats(x, y);
                                    let yz = self.beats(y, z);
                                    let zx = self.beats(z, x);
                                    if (xy && yz && zx) || (!xy && !yz && !zx) {
                                        t3 += 1;
                                    }
                                }
                            }
                        }
                        if t3 == 2 {
                            count += 1;
                        }
                    }
                }
            }
        }
        count
    }

    fn delta(&self) -> u64 {
        if self.k < 4 {
            return 0;
        }
        let c3 = self.c3();
        let c4 = self.c4();
        let lhs = (self.k as u64 - 3) * c3;
        assert!(lhs >= 2 * c4, "Double-counting identity violated");
        lhs - 2 * c4
    }

    /// Skew-doubled tournament D(T) on 2k vertices:
    /// Block 0 (0..k): T; Block 1 (k..2k): T;
    /// Cross: u0 -> u1, and for u != v: u0 -> v1 iff v -> u in T.
    fn skew_double(&self) -> Self {
        let n = 2 * self.k;
        let mut adj = vec![0u32; n];
        for u in 0..self.k {
            for v in 0..self.k {
                if u == v {
                    adj[u] |= 1u32 << (self.k + u);
                } else if self.beats(u, v) {
                    adj[u] |= 1u32 << v;
                    adj[self.k + u] |= 1u32 << (self.k + v);
                    adj[v] |= 1u32 << (self.k + u);
                    adj[self.k + v] |= 1u32 << u;
                }
            }
        }
        Self { k: n, adj }
    }

    fn min_c3_c4_in_switching_class(&self) -> (u64, u64) {
        let mut best = (u64::MAX, u64::MAX);
        for half_mask in 0u32..(1u32 << (self.k - 1)) {
            let mask = half_mask << 1;
            let s = self.switch(mask);
            let c3 = s.c3();
            if c3 < best.0 {
                let c4 = s.c4();
                best = (c3, c4);
            } else if c3 == best.0 {
                let c4 = s.c4();
                if c4 < best.1 {
                    best = (c3, c4);
                }
            }
        }
        best
    }
}

fn factorial(n: u64) -> u64 {
    (1..=n).product()
}

fn binom(n: u64, r: u64) -> u64 {
    if r > n {
        return 0;
    }
    let mut num = 1u64;
    let mut den = 1u64;
    for i in 0..r {
        num *= n - i;
        den *= i + 1;
    }
    num / den
}

fn c4_du(k: u64) -> u64 {
    binom(k, 2) + 9 * binom(k, 3) + 8 * binom(k, 4)
}

fn verify_exhaustive_tournaments() -> (u64, u64) {
    println!("=== 1. Exhaustive Tournament Second-Gap & Rigidity Verification (k = 4..=7) ===");
    let mut total_src = 0u64;
    let mut total_lab = 0u64;
    for k in 4..=7usize {
        let m = k - 1;
        let num_edges = m * (m - 1) / 2;
        let num_src = 1usize << num_edges;
        let coset_size = 1u64 << (k - 1);
        let mut spectrum: BTreeMap<u64, u64> = BTreeMap::new();
        let mut second_gap_rigidity_checked = 0u64;
        let mut skew_barrier_checked = 0u64;
        let gap1 = (k - 3) as u64;
        let gap2 = 2 * (k - 4) as u64;

        for edge_mask in 0..num_src {
            let t = Tournament::from_source_last_mask(k, edge_mask);
            let d = t.delta();
            *spectrum.entry(d).or_insert(0) += 1;

            if k >= 6 {
                // Theorem 1: Second stability gap
                assert!(
                    d == 0 || d == gap1 || d >= gap2,
                    "Theorem 1 violated at k={k}, d={d}"
                );
                // Theorem 2: Second-level equality rigidity
                if d == gap2 {
                    let (min_c3, min_c4) = t.min_c3_c4_in_switching_class();
                    assert_eq!(
                        (min_c3, min_c4),
                        (2, 1),
                        "Theorem 2 violated at k={k}: got ({min_c3}, {min_c4})"
                    );
                    second_gap_rigidity_checked += 1;
                }
                // Third-maximum barrier for D(T) at k = 6
                if k == 6 {
                    let dt = t.skew_double();
                    let c4_dt = dt.c4();
                    assert_eq!(c4_dt + 8 * d, c4_du(k as u64));
                    if d > gap1 {
                        assert!(c4_dt <= c4_du(k as u64) - 16 * (k as u64 - 4));
                    }
                    skew_barrier_checked += 1;
                }
            } else {
                assert!(
                    d == 0 || d == gap1,
                    "Base dichotomy violated at k={k}, d={d}"
                );
            }
        }

        let lab_count = (num_src as u64) * coset_size;
        total_src += num_src as u64;
        total_lab += lab_count;

        let count_d0 = *spectrum.get(&0).unwrap_or(&0);
        let count_d1 = *spectrum.get(&gap1).unwrap_or(&0);
        let count_d2 = if k >= 6 { *spectrum.get(&gap2).unwrap_or(&0) } else { 0 };

        if k == 6 {
            assert_eq!(count_d2, factorial(6) / 2);
            assert_eq!(count_d2 * coset_size, 11_520);
        } else if k == 7 {
            assert_eq!(count_d2, factorial(7));
            assert_eq!(count_d2 * coset_size, 322_560);
        }

        let low_vals: Vec<(u64, u64)> = spectrum.iter().take(6).map(|(&a, &b)| (a, b)).collect();
        println!(
            "k={k}: src={num_src}, lab={lab_count}, #(Delta=0)={count_d0} ({}), #(Delta=k-3)={count_d1} ({}), #(Delta=2(k-4))={count_d2} ({}), rigidity_ok={second_gap_rigidity_checked}, skew_ok={skew_barrier_checked}, low={low_vals:?}",
            count_d0 * coset_size,
            count_d1 * coset_size,
            count_d2 * coset_size
        );
    }
    println!("Total exhaustive: src={total_src}, lab={total_lab}");
    (total_src, total_lab)
}

fn verify_structural_gaps_and_fibers() {
    println!("\n=== 2. Theorem 3(a): Transitive Switching-Class Second Gap (m = 5..=14) ===");
    for m in 5..=14usize {
        let u = Tournament::transitive(m);
        let mut eq_count = 0u64;
        let gap1 = (m - 2) as u64;
        let gap2 = 2 * (m - 3) as u64;
        for half_mask in 0u32..(1u32 << (m - 1)) {
            let s = u.switch(half_mask << 1);
            let c3 = s.c3();
            assert!(
                c3 == 0 || c3 == gap1 || c3 >= gap2,
                "Theorem 3(a) violated at m={m}, c3={c3}"
            );
            if c3 == gap2 {
                eq_count += 1;
            }
        }
        let expected = if m == 5 { 5 } else { 2 * m as u64 };
        assert_eq!(eq_count, expected, "Equality mask count mismatch at m={m}");
        println!("m={m:2}: gap1={gap1:2}, gap2={gap2:2}, eq_masks(mod compl)={eq_count:2} (expected {expected:2}) OK");
    }

    println!("\n=== 3. Theorem 3(b): Unique-C3 Switching-Class Gap (m = 5..=14) ===");
    for m in 5..=14usize {
        let b = Tournament::single_arc_rev(m, 0, 2);
        assert_eq!(b.c3(), 1);
        let mut eq_count = 0u64;
        let mut c3_1_count = 0u64;
        let gap = (m - 3) as u64;
        for half_mask in 0u32..(1u32 << (m - 1)) {
            let s = b.switch(half_mask << 1);
            let c3 = s.c3();
            assert!(
                c3 == 1 || c3 >= gap,
                "Theorem 3(b) violated at m={m}, c3={c3}"
            );
            if c3 == 1 {
                c3_1_count += 1;
            } else if c3 == gap {
                eq_count += 1;
            }
        }
        assert_eq!(c3_1_count, (m - 2) as u64);
        assert_eq!(eq_count, 6);
        println!("m={m:2}: c3=1 count={c3_1_count:2}, gap=m-3={gap:2}, eq_masks(mod compl)={eq_count} OK");
    }

    println!("\n=== 4. Theorem 4: Exact (c3=2, c4=1) Fiber Collapse in [U_k^(0,3)]_sw (k = 6..=14) ===");
    for k in 6..=14usize {
        let base = Tournament::single_arc_rev(k, 0, 3);
        assert_eq!(base.c3(), 2);
        assert_eq!(base.c4(), 1);
        assert_eq!(base.delta(), 2 * (k as u64 - 4));
        let mut fiber = 0u64;
        for half_mask in 0u32..(1u32 << (k - 1)) {
            let s = base.switch(half_mask << 1);
            if s.c3() == 2 {
                assert_eq!(s.c4(), 1);
                fiber += 1;
            }
        }
        let expected = if k == 6 { 6 } else { (k - 3) as u64 };
        assert_eq!(fiber, expected, "Fiber size mismatch at k={k}");
        println!("k={k:2}: fiber(c3=2,c4=1)={fiber:2} (expected {expected:2}) OK");
    }
}

fn main() {
    let (src, lab) = verify_exhaustive_tournaments();
    assert_eq!(src, 33_864);
    assert_eq!(lab, 2_131_008);
    verify_structural_gaps_and_fibers();
    println!("\nALL CHECKS PASSED");
}

#[cfg(test)]
mod tamper_tests {
    use super::*;

    #[test]
    fn tamper_1_false_sharpened_second_gap_rejected() {
        // Claiming Delta > k-3 => Delta >= 2(k-4) + 1 is falsified by U_k^(0,3)
        for k in 6..=10usize {
            let t = Tournament::single_arc_rev(k, 0, 3);
            let d = t.delta();
            assert!(d > (k - 3) as u64);
            assert!(d < 2 * (k as u64 - 4) + 1);
        }
    }

    #[test]
    fn tamper_2_naive_k6_enumeration_formula_rejected() {
        // Naive k>=7 formula k! * 2^{k-1} gives 720 * 32 = 23,040 at k=6,
        // whereas exact count is 360 * 32 = 11,520 (2x fiber collapse).
        let mut count_d4 = 0u64;
        for edge_mask in 0..(1usize << 10) {
            let t = Tournament::from_source_last_mask(6, edge_mask);
            if t.delta() == 4 {
                count_d4 += 1;
            }
        }
        let actual_labeled = count_d4 * 32;
        let naive_labeled = factorial(6) * 32;
        assert_eq!(actual_labeled, 11_520);
        assert_ne!(actual_labeled, naive_labeled);
    }

    #[test]
    fn tamper_3_naive_2m_transitive_mask_count_at_m5_rejected() {
        // Naive m>=6 formula 2m gives 10 at m=5, whereas exact count is 5.
        let u = Tournament::transitive(5);
        let mut eq_count = 0u64;
        for half_mask in 0u32..16 {
            if u.switch(half_mask << 1).c3() == 4 {
                eq_count += 1;
            }
        }
        assert_eq!(eq_count, 5);
        assert_ne!(eq_count, 10);
    }

    #[test]
    fn tamper_4_false_third_max_c4_barrier_rejected() {
        // Claiming c4(D(T)) <= c4(D(U_6)) - 40 for Delta > 3 is falsified by U_6^(0,3)
        // which achieves c4(D(U_6^(0,3))) = 315 - 32 = 283 > 275.
        let t = Tournament::single_arc_rev(6, 0, 3);
        let c4_dt = t.skew_double().c4();
        assert_eq!(c4_dt, 283);
        assert!(c4_dt > c4_du(6) - 40);
    }

    #[test]
    fn tamper_5_false_unique_c3_gap_m_minus_2_rejected() {
        // Claiming c3(B^X) > 1 => c3(B^X) >= m - 2 is falsified at m=5..=10
        // by switching only vertex 0 in U_m^(0,2), which gives c3 = m - 3.
        for m in 5..=10usize {
            let b = Tournament::single_arc_rev(m, 0, 2);
            let s = b.switch(1u32);
            assert_eq!(s.c3(), (m - 3) as u64);
            assert!(s.c3() < (m - 2) as u64);
        }
    }

    #[test]
    fn tamper_6_false_k6_fiber_size_k_minus_3_rejected() {
        // Claiming fiber size = k - 3 = 3 at k = 6 is falsified (exact fiber is 6).
        let base = Tournament::single_arc_rev(6, 0, 3);
        let mut fiber = 0u64;
        for half_mask in 0u32..32 {
            if base.switch(half_mask << 1).c3() == 2 {
                fiber += 1;
            }
        }
        assert_eq!(fiber, 6);
        assert_ne!(fiber, 3);
    }
}
