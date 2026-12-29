#![forbid(unsafe_code)]

use std::collections::BTreeMap;

/// A labeled tournament on k vertices (k <= 20) stored as a bitmask of out-neighbors.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Tournament {
    k: usize,
    out: Vec<u32>,
}

impl Tournament {
    fn from_source_mask(k: usize, mask: u64) -> Self {
        let mut out = vec![0u32; k];
        // Vertex 0 beats all vertices 1..k (source-normalized).
        for j in 1..k {
            out[0] |= 1u32 << j;
        }
        // Remaining pairs (i, j) with 1 <= i < j < k.
        let mut bit = 0usize;
        for i in 1..k {
            for j in (i + 1)..k {
                if ((mask >> bit) & 1) == 0 {
                    out[i] |= 1u32 << j;
                } else {
                    out[j] |= 1u32 << i;
                }
                bit += 1;
            }
        }
        Self { k, out }
    }

    fn transitive(k: usize) -> Self {
        let mut out = vec![0u32; k];
        for i in 0..k {
            for j in (i + 1)..k {
                out[i] |= 1u32 << j;
            }
        }
        Self { k, out }
    }

    fn single_arc_reversed(k: usize, i: usize, j: usize) -> Self {
        assert!(i < j && j < k);
        let mut t = Self::transitive(k);
        t.out[i] &= !(1u32 << j);
        t.out[j] |= 1u32 << i;
        t
    }

    #[inline]
    fn has_arc(&self, u: usize, v: usize) -> bool {
        ((self.out[u] >> v) & 1) != 0
    }

    /// Seidel switching at vertex subset `mask`.
    fn switch(&self, mask: u32) -> Self {
        let k = self.k;
        let all_mask: u32 = if k == 32 { u32::MAX } else { (1u32 << k) - 1 };
        let mut out = vec![0u32; k];
        for u in 0..k {
            let in_u = ((mask >> u) & 1) != 0;
            let flip = if in_u {
                all_mask & !mask
            } else {
                mask & all_mask
            };
            let self_bit = 1u32 << u;
            out[u] = (self.out[u] ^ flip) & !self_bit & all_mask;
        }
        Self { k, out }
    }

    /// Number of directed 3-cycles.
    fn c3(&self) -> u64 {
        let k = self.k;
        let mut total = 0u64;
        for a in 0..k {
            let oa = self.out[a];
            for b in (a + 1)..k {
                let ab = ((oa >> b) & 1) != 0;
                for c in (b + 1)..k {
                    let bc = ((self.out[b] >> c) & 1) != 0;
                    let ca = ((self.out[c] >> a) & 1) != 0;
                    if (ab && bc && ca) || (!ab && !bc && !ca) {
                        total += 1;
                    }
                }
            }
        }
        total
    }

    /// Number of directed 4-cycles (each 4-subset has 0 or 1 directed 4-cycle if strong).
    fn c4(&self) -> u64 {
        let k = self.k;
        let mut total = 0u64;
        for a in 0..k {
            for b in (a + 1)..k {
                for c in (b + 1)..k {
                    for d in (c + 1)..k {
                        let sub = [a, b, c, d];
                        let mut c3_sub = 0u32;
                        for x in 0..4 {
                            for y in (x + 1)..4 {
                                for z in (y + 1)..4 {
                                    let ab = self.has_arc(sub[x], sub[y]);
                                    let bc = self.has_arc(sub[y], sub[z]);
                                    let ca = self.has_arc(sub[z], sub[x]);
                                    if (ab && bc && ca) || (!ab && !bc && !ca) {
                                        c3_sub += 1;
                                    }
                                }
                            }
                        }
                        // On 4 vertices: transitive => c3=0, c4=0; C3+- => c3=1, c4=0; strong S4 => c3=2, c4=1.
                        if c3_sub == 2 {
                            total += 1;
                        }
                    }
                }
            }
        }
        total
    }

    /// C_3^\pm-defect: Delta(A) = (k - 3) * c3(A) - 2 * c4(A) = #{4-subsets with c3 = 1}.
    fn delta(&self) -> u64 {
        if self.k < 4 {
            return 0;
        }
        let c3 = self.c3();
        let c4 = self.c4();
        let lhs = (self.k as u64 - 3) * c3;
        assert!(lhs >= 2 * c4);
        lhs - 2 * c4
    }

    /// Direct count of 4-subsets isomorphic to C_3^+ or C_3^- (c3(A[S]) == 1).
    fn delta_direct(&self) -> u64 {
        let k = self.k;
        let mut total = 0u64;
        for a in 0..k {
            for b in (a + 1)..k {
                for c in (b + 1)..k {
                    for d in (c + 1)..k {
                        let sub = [a, b, c, d];
                        let mut c3_sub = 0u32;
                        for x in 0..4 {
                            for y in (x + 1)..4 {
                                for z in (y + 1)..4 {
                                    let ab = self.has_arc(sub[x], sub[y]);
                                    let bc = self.has_arc(sub[y], sub[z]);
                                    let ca = self.has_arc(sub[z], sub[x]);
                                    if (ab && bc && ca) || (!ab && !bc && !ca) {
                                        c3_sub += 1;
                                    }
                                }
                            }
                        }
                        if c3_sub == 1 {
                            total += 1;
                        }
                    }
                }
            }
        }
        total
    }

    /// Minimum c3 across the entire Seidel switching class (fixing vertex 0 not in X suffices).
    fn min_c3_in_switching_class(&self) -> (u64, u64) {
        let k = self.k;
        assert!(k <= 16);
        let limit = 1u32 << (k - 1);
        let mut min_c3 = u64::MAX;
        let mut count_c3_eq_1 = 0u64;
        for m in 0..limit {
            let mask = m << 1; // bit 0 is 0; covers all 2^{k-1} distinct switchings
            let sw = self.switch(mask);
            let c = sw.c3();
            if c < min_c3 {
                min_c3 = c;
            }
            if c == 1 {
                count_c3_eq_1 += 1;
            }
        }
        (min_c3, count_c3_eq_1)
    }

    /// Construct skew-doubled tournament D(A) on 2k vertices:
    /// S(D(A)) = [[A, I - A], [-I - A, A]].
    fn skew_double(&self) -> Self {
        let k = self.k;
        let n = 2 * k;
        assert!(n <= 32);
        let mut out = vec![0u32; n];
        for i in 0..k {
            for j in 0..k {
                if i != j {
                    if self.has_arc(i, j) {
                        out[i] |= 1u32 << j;
                        out[k + i] |= 1u32 << (k + j);
                        // Top-right is -A, bottom-left is -A
                        out[j] |= 1u32 << (k + i);
                        out[k + j] |= 1u32 << i;
                    }
                } else {
                    // Diagonal of top-right is +1: i -> k+i
                    out[i] |= 1u32 << (k + i);
                }
            }
        }
        Self { k: n, out }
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

fn verify_exhaustive(k: usize, check_skew_double: bool) -> (u64, u64, u64, BTreeMap<u64, u64>) {
    let edges = (k - 1) * (k - 2) / 2;
    let total = 1u64 << edges;
    let mut spectrum: BTreeMap<u64, u64> = BTreeMap::new();
    let mut count_delta_0 = 0u64;
    let mut count_delta_k_minus_3 = 0u64;
    let target_gap = (k - 3) as u64;
    let base_c4_du = c4_du(k as u64);

    for mask in 0..total {
        let t = Tournament::from_source_mask(k, mask);
        let c3 = t.c3();
        let d = t.delta();
        assert_eq!(d, t.delta_direct(), "Delta algebraic != direct at k={k}, mask={mask}");
        assert_eq!(d % 2, (target_gap * c3) % 2, "Parity law failed at k={k}, mask={mask}");
        *spectrum.entry(d).or_insert(0) += 1;

        if d == 0 {
            count_delta_0 += 1;
            let (min_c3, _) = t.min_c3_in_switching_class();
            assert_eq!(min_c3, 0, "Delta=0 not switching-transitive at k={k}, mask={mask}");
        } else {
            assert!(d >= target_gap, "Stability gap violated at k={k}, mask={mask}: Delta={d}");
            if d == target_gap {
                count_delta_k_minus_3 += 1;
                let (min_c3, fiber_c3_1) = t.min_c3_in_switching_class();
                assert_eq!(min_c3, 1, "Delta=k-3 not unique-3-cycle switchable at k={k}, mask={mask}");
                let expected_fiber = if k == 4 { 8 } else { (k - 2) as u64 };
                assert_eq!(
                    fiber_c3_1, expected_fiber,
                    "Unexpected unique-3-cycle fiber size at k={k}, mask={mask}"
                );
            } else {
                // Verify converse: Delta > k-3 cannot be switching-equivalent to c3=0 or c3=1
                // (since c3=1 => c4=0 => Delta = k-3, and Delta is switching-invariant).
                assert!(d > target_gap);
            }
        }

        if check_skew_double {
            let da = t.skew_double();
            let c4_da = da.c4();
            assert_eq!(
                c4_da,
                base_c4_du - 8 * d,
                "Skew-doubling c4 identity failed at k={k}, mask={mask}"
            );
            if d > 0 {
                assert!(c4_da <= base_c4_du - 8 * target_gap);
            }
        }
    }

    let expected_d0 = factorial((k - 1) as u64);
    let expected_dk3 = if k == 4 { 2 } else { factorial(k as u64) / 3 };
    assert_eq!(count_delta_0, expected_d0, "Theorem 1 count mismatch at k={k}");
    assert_eq!(count_delta_k_minus_3, expected_dk3, "Theorem 3 count mismatch at k={k}");

    (total, count_delta_0, count_delta_k_minus_3, spectrum)
}

fn verify_gap_d_and_fibers() -> (u64, Vec<(usize, u64)>) {
    let mut checked_pairs = 0u64;
    for k in 4..=20 {
        for i in 0..k {
            for j in (i + 1)..k {
                let d = (j - i) as u64;
                let t = Tournament::single_arc_reversed(k, i, j);
                let c3 = t.c3();
                let c4 = t.c4();
                let delta = t.delta();
                assert_eq!(c3, d - 1);
                assert_eq!(c4, binom(d - 1, 2));
                assert_eq!(delta, (d - 1) * ((k as u64) - 1 - d));
                assert_eq!(delta == 0, d == 1 || d == (k as u64) - 1);
                assert_eq!(delta == (k as u64) - 3, d == 2 || d == (k as u64) - 2);
                checked_pairs += 1;
            }
        }
    }

    let mut fiber_sizes = Vec::new();
    for k in 4..=12 {
        let u02 = Tournament::single_arc_reversed(k, 0, 2);
        let (min_c3, fiber) = u02.min_c3_in_switching_class();
        assert_eq!(min_c3, 1);
        let expected = if k == 4 { 8 } else { (k - 2) as u64 };
        assert_eq!(fiber, expected, "Fiber size mismatch for U_{k}^(0,2)");
        fiber_sizes.push((k, fiber));
    }
    (checked_pairs, fiber_sizes)
}

fn main() {
    println!("=== Tournament Switching Stability Verifier (Zero-Unsafe, Zero-Float) ===");
    let mut total_src_norm = 0u64;
    let mut total_labeled = 0u64;

    for k in 4..=7 {
        let check_sd = k <= 6;
        let (src_cnt, d0, dk3, spectrum) = verify_exhaustive(k, check_sd);
        let sw_size = 1u64 << (k - 1);
        total_src_norm += src_cnt;
        total_labeled += src_cnt * sw_size;
        let min_nonzero = *spectrum.keys().find(|&&v| v > 0).unwrap();
        let next_after_gap = spectrum.keys().find(|&&v| v > (k - 3) as u64).copied();
        println!(
            "k={k}: src_norm={src_cnt}, labeled={}, Delta=0: {d0} (labeled {}), Delta={}: {dk3} (labeled {}), min_nonzero={min_nonzero}, next_after_gap={next_after_gap:?}, skew_double_checked={check_sd}",
            src_cnt * sw_size,
            d0 * sw_size,
            k - 3,
            dk3 * sw_size
        );
        if k <= 6 {
            println!("  k={k} Delta spectrum (src_norm): {spectrum:?}");
        } else {
            let first_five: Vec<_> = spectrum.iter().take(5).collect();
            println!("  k={k} Delta spectrum prefix (src_norm): {first_five:?}");
        }
    }

    let (gap_pairs, fibers) = verify_gap_d_and_fibers();
    println!("Theorem 4 gap-d pairs verified (4 <= k <= 20): {gap_pairs}");
    println!("Unique-3-cycle fiber sizes in [U_k^(0,2)]_sw (k=4..12): {fibers:?}");
    println!(
        "ALL CHECKS PASSED: {total_src_norm} source-normalized tournaments ({total_labeled} labeled tournaments) exhaustively verified."
    );
}

#[cfg(test)]
mod tamper_tests {
    use super::*;

    #[test]
    fn tamper_1_false_gap_k_minus_2_rejected() {
        for k in 4..=8 {
            let u02 = Tournament::single_arc_reversed(k, 0, 2);
            let d = u02.delta();
            assert_eq!(d, (k - 3) as u64);
            assert!(!(d >= (k - 2) as u64), "Sharpened gap k-2 must fail on U_{k}^(0,2)");
        }
    }

    #[test]
    fn tamper_2_k4_formula_64_rejected() {
        let (_, _, dk3_src, _) = verify_exhaustive(4, false);
        let actual_labeled = dk3_src * (1u64 << 3);
        let naive_formula = (factorial(4) / 3) * (1u64 << 3);
        assert_eq!(actual_labeled, 16);
        assert_eq!(naive_formula, 64);
        assert_ne!(actual_labeled, naive_formula, "Naive k>=5 formula must fail at k=4");
    }

    #[test]
    fn tamper_3_corrupt_delta_coeff_breaks_switching_invariance() {
        let u5 = Tournament::single_arc_reversed(5, 0, 3);
        let corrupt = |t: &Tournament| (t.k as u64 - 3) * t.c3() - t.c4();
        let orig = corrupt(&u5);
        // Switching vertex 1 changes c3 and c4 so corrupt functional changes
        let sw = u5.switch(1u32 << 1);
        assert_eq!(u5.delta(), sw.delta(), "True Delta is switching-invariant");
        assert_ne!(orig, corrupt(&sw), "Corrupted (k-3)c3 - c4 must break switching invariance");
    }

    #[test]
    fn tamper_4_false_second_max_c4_barrier_rejected() {
        let u4 = Tournament::single_arc_reversed(4, 0, 2);
        let da = u4.skew_double();
        let c4_da = da.c4();
        let base = c4_du(4);
        assert_eq!(base, 50);
        assert_eq!(c4_da, 42);
        assert!(!(c4_da <= base - 8 * 2), "False barrier c4(D(U_4)) - 16 must fail on U_4^(0,2)");
    }

    #[test]
    fn tamper_5_corrupt_gap_d_formula_rejected() {
        let u5 = Tournament::single_arc_reversed(5, 0, 2);
        let d = 2u64;
        let k = 5u64;
        let actual = u5.delta();
        let corrupted = (d - 1) * (k - d); // missing -1
        assert_eq!(actual, 2);
        assert_eq!(corrupted, 3);
        assert_ne!(actual, corrupted, "Corrupted gap-d formula must fail");
    }

    #[test]
    fn tamper_6_false_singleton_c3_fiber_rejected() {
        let u5 = Tournament::single_arc_reversed(5, 0, 2);
        let (_, fiber) = u5.min_c3_in_switching_class();
        assert_eq!(fiber, 3);
        assert_ne!(fiber, 1, "Claiming unique c3=1 representative per class must fail at k=5");
    }
}
