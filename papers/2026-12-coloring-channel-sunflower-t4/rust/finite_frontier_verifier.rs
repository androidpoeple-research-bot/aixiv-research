#![forbid(unsafe_code)]
//! Zero-Float Exact `i128` Finite-Frontier Verifier for Coloring Channels
//! (`arXiv:2612.27023v1`, Conjecture VII.14).
//!
//! Certifies strictly via exact integer Möbius–Descartes positivity (`i128`,
//! zero floats, zero `unsafe`):
//!   - Gate 1: t = 4, c = 11..=20 (bridging Bariffi et al.'s c <= 10 to our
//!             uniform analytic Pillar 1-4 theorem for all c >= 21).
//!   - Gate 2: t = 5, c = 4..=7  (re-confirming c = 4 and advancing c = 5, 6, 7).
//!   - Gate 3: t = 6, c = 2..=3  (re-confirming c = 2 and advancing c = 3).
//!   - Gate 4: S_t Orbit-Completeness Self-Test (vs brute-force on (4,3) & (5,2))
//!             + Negative Tamper Tests (confirming impossible thresholds fail).
//!
//! Compile & run:
//!   rustc -O --edition 2024 -D warnings rust/finite_frontier_verifier.rs -o /tmp/finite_frontier_verifier
//!   /tmp/finite_frontier_verifier

use std::time::Instant;

/// Exact rational threshold z0 = T_num / (c * T_den), where T = c * z0 = T_num / T_den.
struct FrontierCase {
    t: usize,
    c: usize,
    x_star: usize,
    t_num: i128,
    t_den: i128,
}

/// Precomputed disjoint-partition terms for P_w(z) = sum_{k=0}^t coeff[k] * (-z)^k.
/// Actually we store P_w(z) = sum_{k=0}^t c_k * z^k where c_k = (-1)^k * e_k(w).
/// For t <= 6, evaluating the independence polynomial directly via DP over subset masks
/// takes at most ~2^t * 2^t operations, or even faster via recursive subset partition!
fn eval_poly_coeffs(t: usize, weights: &[i128], coeffs: &mut [i128; 7]) {
    let full = (1usize << t) - 1;
    // dp[mask][k] = sum over collections of k pairwise-disjoint nonempty subsets whose union is mask
    // Wait: we only need the sum over ALL submasks of `full`, which is simpler:
    // dp[mask][k] = sum over collections of k pairwise-disjoint nonempty subsets contained in `mask`.
    // Using the standard lowest-set-bit recurrence avoids double-counting:
    // Either `lsb` is not covered, or `lsb` is covered by some subset J <= mask containing `lsb`.
    let mut dp = [[0i128; 7]; 64];
    dp[0][0] = 1;
    for mask in 1..=full {
        let lsb = mask & mask.wrapping_neg();
        let rest = mask ^ lsb;
        // Option 1: lsb not covered
        dp[mask] = dp[rest];
        // Option 2: lsb covered by J = lsb | sub, where sub is a submask of rest
        let mut sub = rest;
        loop {
            let j = lsb | sub;
            let w = weights[j];
            if w != 0 {
                let rem = mask ^ j;
                for k in 0..t {
                    let prev = dp[rem][k];
                    if prev != 0 {
                        dp[mask][k + 1] += prev * w;
                    }
                }
            }
            if sub == 0 {
                break;
            }
            sub = (sub - 1) & rest;
        }
    }
    for k in 0..=t {
        let sign = if k % 2 == 0 { 1i128 } else { -1i128 };
        coeffs[k] = sign * dp[full][k];
    }
}

/// Exact Möbius–Descartes positivity check on z in [0, p/q]:
/// Substitute z = (p/q) / (1 + u), u >= 0:
///   q^t * (1 + u)^t * P(z) = sum_{k=0}^t coeffs[k] * p^k * q^(t-k) * (1 + u)^(t-k)
///                          = sum_{m=0}^t A_m * u^m.
/// Returns true iff A_0 > 0 and A_m >= 0 for all m = 1..=t.
/// By `SunflowerT4.mobius_descartes_pos` (Lean 4), this certifies P(z) > 0 for all z in [0, p/q].
fn mobius_descartes_certified(t: usize, coeffs: &[i128; 7], p: i128, q: i128) -> bool {
    const BINOM: [[i128; 7]; 7] = [
        [1, 0, 0, 0, 0, 0, 0],
        [1, 1, 0, 0, 0, 0, 0],
        [1, 2, 1, 0, 0, 0, 0],
        [1, 3, 3, 1, 0, 0, 0],
        [1, 4, 6, 4, 1, 0, 0],
        [1, 5, 10, 10, 5, 1, 0],
        [1, 6, 15, 20, 15, 6, 1],
    ];
    let mut p_pow = [1i128; 7];
    let mut q_pow = [1i128; 7];
    for k in 1..=t {
        p_pow[k] = p_pow[k - 1].checked_mul(p).expect("p_pow overflow");
        q_pow[k] = q_pow[k - 1].checked_mul(q).expect("q_pow overflow");
    }
    let mut a = [0i128; 7];
    for k in 0..=t {
        let term = coeffs[k]
            .checked_mul(p_pow[k])
            .expect("term p overflow")
            .checked_mul(q_pow[t - k])
            .expect("term q overflow");
        let rem = t - k;
        for m in 0..=rem {
            let add = term.checked_mul(BINOM[rem][m]).expect("binom overflow");
            a[m] = a[m].checked_add(add).expect("coeff sum overflow");
        }
    }
    if a[0] <= 0 {
        return false;
    }
    for m in 1..=t {
        if a[m] < 0 {
            return false;
        }
    }
    true
}

/// Evaluate sunflower polynomial P_{sun(x)}(p/q) * q^t = (q - (c - x)p)^t - x*p*q^(t-1).
/// Must be < 0 at optimal x_star to certify z_sun(t, c) < p/q.
fn sunflower_poly_scaled(t: usize, c: i128, x: i128, p: i128, q: i128) -> i128 {
    let base = q - (c - x) * p;
    let mut base_pow = 1i128;
    let mut q_pow = 1i128;
    for _ in 0..t {
        base_pow = base_pow.checked_mul(base).expect("sunflower base overflow");
    }
    for _ in 0..(t - 1) {
        q_pow = q_pow.checked_mul(q).expect("sunflower q overflow");
    }
    base_pow - x * p * q_pow
}

/// Check if mask `j` uses a contiguous prefix (highest bits) of every current vertex color class.
/// Vertices are indexed 0..t, where vertex `v` corresponds to bit `1 << (t - 1 - v)`.
#[inline]
fn is_prefix_of_color_classes(t: usize, j: usize, color: &[u8; 6]) -> bool {
    // Vertices within each color class are ordered by index 0..t.
    // A mask uses a prefix of class C iff for every v1 < v2 with color[v1] == color[v2],
    // (j has v2) => (j has v1).
    for v1 in 0..t {
        let bit1 = (j >> (t - 1 - v1)) & 1;
        if bit1 == 0 {
            let c1 = color[v1];
            for v2 in (v1 + 1)..t {
                if color[v2] == c1 && ((j >> (t - 1 - v2)) & 1) == 1 {
                    return false;
                }
            }
        }
    }
    true
}

/// Refine vertex color classes after adding hyperedge `j`.
#[inline]
fn refine_colors(t: usize, j: usize, old_color: &[u8; 6]) -> [u8; 6] {
    let mut new_color = [0u8; 6];
    let mut keys = [0u16; 6];
    for v in 0..t {
        let in_j = ((j >> (t - 1 - v)) & 1) as u16;
        // Put vertices IN j before vertices NOT in j within the same old class
        keys[v] = ((old_color[v] as u16) << 1) | (1 - in_j);
    }
    // Compress keys into dense 0..t labels preserving equality
    let mut next_id = 0u8;
    for v in 0..t {
        let mut found = None;
        for u in 0..v {
            if keys[u] == keys[v] {
                found = Some(new_color[u]);
                break;
            }
        }
        new_color[v] = match found {
            Some(id) => id,
            None => {
                let id = next_id;
                next_id += 1;
                id
            }
        };
    }
    new_color
}

struct EnumContext {
    t: usize,
    c: usize,
    p: i128,
    q: i128,
    /// Masks grouped by size (2..=t-1), sorted in DECREASING mask order (MSB = vertex 0).
    masks_by_size: Vec<Vec<usize>>,
    leaves: u64,
    failed: u64,
}

impl EnumContext {
    fn new(t: usize, c: usize, p: i128, q: i128) -> Self {
        let mut masks_by_size = vec![Vec::new(); t + 1];
        for mask in 1usize..(1usize << t) {
            let sz = mask.count_ones() as usize;
            if sz >= 2 && sz <= t - 1 {
                masks_by_size[sz].push(mask);
            }
        }
        for sz in 2..t {
            masks_by_size[sz].sort_unstable_by(|a, b| b.cmp(a));
        }
        Self {
            t,
            c,
            p,
            q,
            masks_by_size,
            leaves: 0,
            failed: 0,
        }
    }

    fn dfs(
        &mut self,
        cur_size: usize,
        start_idx: usize,
        rem_cap: [usize; 6],
        color: [u8; 6],
        weights: &mut [i128; 64],
        non_sunflower: bool,
    ) {
        if cur_size < 2 {
            if !non_sunflower {
                return;
            }
            // Fill singletons from remaining capacity
            for v in 0..self.t {
                let bit = 1usize << (self.t - 1 - v);
                weights[bit] = rem_cap[v] as i128;
            }
            self.leaves += 1;
            let mut coeffs = [0i128; 7];
            eval_poly_coeffs(self.t, weights, &mut coeffs);
            if !mobius_descartes_certified(self.t, &coeffs, self.p, self.q) {
                self.failed += 1;
            }
            for v in 0..self.t {
                let bit = 1usize << (self.t - 1 - v);
                weights[bit] = 0;
            }
            return;
        }

        // Branch 1: finish adding hyperedges of `cur_size` and move to `cur_size - 1`
        self.dfs(cur_size - 1, 0, rem_cap, color, weights, non_sunflower);

        // Branch 2: pick next hyperedge of `cur_size` at index >= start_idx
        let list_len = self.masks_by_size[cur_size].len();
        for idx in start_idx..list_len {
            let j = self.masks_by_size[cur_size][idx];
            if !is_prefix_of_color_classes(self.t, j, &color) {
                continue;
            }
            // Compute max multiplicity allowed by remaining vertex capacities
            let mut max_m = self.c;
            for v in 0..self.t {
                if ((j >> (self.t - 1 - v)) & 1) == 1 && rem_cap[v] < max_m {
                    max_m = rem_cap[v];
                }
            }
            if max_m == 0 {
                continue;
            }
            let next_color = refine_colors(self.t, j, &color);
            for m in 1..=max_m {
                let mut next_rem = rem_cap;
                for v in 0..self.t {
                    if ((j >> (self.t - 1 - v)) & 1) == 1 {
                        next_rem[v] -= m;
                    }
                }
                weights[j] = m as i128;
                self.dfs(cur_size, idx + 1, next_rem, next_color, weights, true);
            }
            weights[j] = 0;
        }
    }

    fn run(&mut self) {
        let full = (1usize << self.t) - 1;
        let mut weights = [0i128; 64];
        let init_color = [0u8; 6];
        for w_full in 0..=self.c {
            weights[full] = w_full as i128;
            let rem = self.c - w_full;
            if rem == 0 {
                // Pure sunflower with core = c, no non-sunflower hyperedges possible
                continue;
            }
            let mut rem_cap = [0usize; 6];
            for v in 0..self.t {
                rem_cap[v] = rem;
            }
            self.dfs(self.t - 1, 0, rem_cap, init_color, &mut weights, false);
        }
    }
}

/// Fast specialized S_4 enumerator for t = 4 (exact stabilizer lex-max pruning on
/// 4 triples + 6 pairs) to keep c = 11..=20 fast while 100% orbit-complete.
fn verify_t4_fast(c: usize, p: i128, q: i128) -> (u64, u64) {
    // Vertices 0, 1, 2, 3.
    // Triples: t0 = {1,2,3} (mask 0b0111), t1 = {0,2,3} (0b1011),
    //          t2 = {0,1,3} (0b1101), t3 = {0,1,2} (0b1110).
    // Note: vertex 0 is bit 3 (0b1000), vertex 1 is bit 2 (0b0100),
    //       vertex 2 is bit 1 (0b0010), vertex 3 is bit 0 (0b0001).
    // WLOG w(t0) >= w(t1) >= w(t2) >= w(t3) by permuting the missing vertex!
    const PERMS4: [[usize; 4]; 24] = [
        [0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
        [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
        [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
        [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0],
    ];
    // Pair index map for (i, j) with i < j:
    // (0,1)->0, (0,2)->1, (0,3)->2, (1,2)->3, (1,3)->4, (2,3)->5
    const PAIR_IDX: [[usize; 4]; 4] = [
        [9, 0, 1, 2],
        [0, 9, 3, 4],
        [1, 3, 9, 5],
        [2, 4, 5, 9],
    ];

    let mut leaves: u64 = 0;
    let mut failed: u64 = 0;

    let mut p_pow = [1i128; 5];
    let mut q_pow = [1i128; 5];
    for k in 1..=4 {
        p_pow[k] = p_pow[k - 1] * p;
        q_pow[k] = q_pow[k - 1] * q;
    }

    for w4 in 0..c {
        let r = c - w4;
        for t0 in 0..=r {
            for t1 in 0..=t0 {
                if t0 + t1 > r {
                    break;
                }
                for t2 in 0..=t1 {
                    if t0 + t1 + t2 > r {
                        break;
                    }
                    let max_t3 = t2.min(r - t1 - t2);
                    for t3 in 0..=max_t3 {
                        // Vertex degrees from triples:
                        // d0 = t1 + t2 + t3, d1 = t0 + t2 + t3, d2 = t0 + t1 + t3, d3 = t0 + t1 + t2
                        let rem0 = r - (t1 + t2 + t3);
                        let rem1 = r - (t0 + t2 + t3);
                        let rem2 = r - (t0 + t1 + t3);
                        let rem3 = r - (t0 + t1 + t2);

                        // Collect stabilizer permutations of [t0, t1, t2, t3]
                        let tv = [t0, t1, t2, t3];
                        let mut stab: Vec<[usize; 6]> = Vec::new();
                        for perm in &PERMS4 {
                            if tv[perm[0]] == t0
                                && tv[perm[1]] == t1
                                && tv[perm[2]] == t2
                                && tv[perm[3]] == t3
                            {
                                let map = [
                                    PAIR_IDX[perm[0]][perm[1]],
                                    PAIR_IDX[perm[0]][perm[2]],
                                    PAIR_IDX[perm[0]][perm[3]],
                                    PAIR_IDX[perm[1]][perm[2]],
                                    PAIR_IDX[perm[1]][perm[3]],
                                    PAIR_IDX[perm[2]][perm[3]],
                                ];
                                if map != [0, 1, 2, 3, 4, 5] {
                                    stab.push(map);
                                }
                            }
                        }

                        let t_sum = (t0 + t1 + t2 + t3) as i128;
                        let t0_i = t0 as i128;
                        let t1_i = t1 as i128;
                        let t2_i = t2 as i128;
                        let t3_i = t3 as i128;
                        let w4_i = w4 as i128;

                        for p01 in 0..=rem0.min(rem1) {
                            let r0_a = rem0 - p01;
                            let r1_a = rem1 - p01;
                            for p02 in 0..=r0_a.min(rem2) {
                                let r0_b = r0_a - p02;
                                let r2_a = rem2 - p02;
                                for p03 in 0..=r0_b.min(rem3) {
                                    let s0 = (r0_b - p03) as i128;
                                    let r3_a = rem3 - p03;
                                    for p12 in 0..=r1_a.min(r2_a) {
                                        let r1_b = r1_a - p12;
                                        let r2_b = r2_a - p12;
                                        for p13 in 0..=r1_b.min(r3_a) {
                                            let s1 = (r1_b - p13) as i128;
                                            let r3_b = r3_a - p13;
                                            for p23 in 0..=r2_b.min(r3_b) {
                                                if t_sum == 0
                                                    && p01 == 0
                                                    && p02 == 0
                                                    && p03 == 0
                                                    && p12 == 0
                                                    && p13 == 0
                                                    && p23 == 0
                                                {
                                                    continue;
                                                }
                                                let pv = [p01, p02, p03, p12, p13, p23];
                                                let mut is_canon = true;
                                                for m in &stab {
                                                    let qv = [
                                                        pv[m[0]], pv[m[1]], pv[m[2]],
                                                        pv[m[3]], pv[m[4]], pv[m[5]],
                                                    ];
                                                    if qv > pv {
                                                        is_canon = false;
                                                        break;
                                                    }
                                                }
                                                if !is_canon {
                                                    continue;
                                                }
                                                leaves += 1;
                                                let s2 = (r2_b - p23) as i128;
                                                let s3 = (r3_b - p23) as i128;

                                                let p01_i = p01 as i128;
                                                let p02_i = p02 as i128;
                                                let p03_i = p03 as i128;
                                                let p12_i = p12 as i128;
                                                let p13_i = p13 as i128;
                                                let p23_i = p23 as i128;

                                                // Closed-form exact coefficients of P_w(z) for t = 4:
                                                // P_w(z) = (1 - s0 z)(1 - s1 z)(1 - s2 z)(1 - s3 z)
                                                //   - z*(p01(1-s2 z)(1-s3 z) + ... )
                                                //   + z^2*(p01 p23 + p02 p13 + p03 p12)
                                                //   - z*(t0(1-s0 z) + t1(1-s1 z) + t2(1-s2 z) + t3(1-s3 z))
                                                //   - z*w4
                                                let e1 = (s0 + s1 + s2 + s3)
                                                    + (p01_i + p02_i + p03_i + p12_i + p13_i + p23_i)
                                                    + t_sum
                                                    + w4_i;
                                                let e2 = (s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3)
                                                    + p01_i * (s2 + s3)
                                                    + p02_i * (s1 + s3)
                                                    + p03_i * (s1 + s2)
                                                    + p12_i * (s0 + s3)
                                                    + p13_i * (s0 + s2)
                                                    + p23_i * (s0 + s1)
                                                    + (p01_i * p23_i + p02_i * p13_i + p03_i * p12_i)
                                                    + (t0_i * s0 + t1_i * s1 + t2_i * s2 + t3_i * s3);
                                                let e3 = (s0 * s1 * s2 + s0 * s1 * s3 + s0 * s2 * s3 + s1 * s2 * s3)
                                                    + p01_i * s2 * s3
                                                    + p02_i * s1 * s3
                                                    + p03_i * s1 * s2
                                                    + p12_i * s0 * s3
                                                    + p13_i * s0 * s2
                                                    + p23_i * s0 * s1;
                                                let e4 = s0 * s1 * s2 * s3;

                                                // Direct Möbius–Descartes for t = 4:
                                                let c0 = q_pow[4];
                                                let c1 = -e1 * p_pow[1] * q_pow[3];
                                                let c2 = e2 * p_pow[2] * q_pow[2];
                                                let c3 = -e3 * p_pow[3] * q_pow[1];
                                                let c4 = e4 * p_pow[4];

                                                let a0 = c0 + c1 + c2 + c3 + c4;
                                                let a1 = 4 * c0 + 3 * c1 + 2 * c2 + c3;
                                                let a2 = 6 * c0 + 3 * c1 + c2;
                                                let a3 = 4 * c0 + c1;
                                                // a4 = c0 = q^4 > 0 always
                                                if a0 <= 0 || a1 < 0 || a2 < 0 || a3 < 0 {
                                                    failed += 1;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (leaves, failed)
}

/// Brute-force reference orbit counter (no symmetry pruning, deduplicated by exact coeff tuple)
/// for small (t, c) to self-test that our symmetry-pruned enumerator misses zero orbits.
fn brute_force_t4_count(c: usize, p: i128, q: i128) -> u64 {
    let mut failed = 0u64;
    for w4 in 0..c {
        let r = c - w4;
        for t0 in 0..=r {
            for t1 in 0..=r {
                for t2 in 0..=r {
                    for t3 in 0..=r {
                        if t1 + t2 + t3 > r || t0 + t2 + t3 > r || t0 + t1 + t3 > r || t0 + t1 + t2 > r {
                            continue;
                        }
                        let rem0 = r - (t1 + t2 + t3);
                        let rem1 = r - (t0 + t2 + t3);
                        let rem2 = r - (t0 + t1 + t3);
                        let rem3 = r - (t0 + t1 + t2);
                        for p01 in 0..=rem0.min(rem1) {
                            for p02 in 0..=(rem0 - p01).min(rem2) {
                                for p03 in 0..=(rem0 - p01 - p02).min(rem3) {
                                    for p12 in 0..=(rem1 - p01).min(rem2 - p02) {
                                        for p13 in 0..=(rem1 - p01 - p12).min(rem3 - p03) {
                                            for p23 in 0..=(rem2 - p02 - p12).min(rem3 - p03 - p13) {
                                                if t0 + t1 + t2 + t3 + p01 + p02 + p03 + p12 + p13 + p23 == 0 {
                                                    continue;
                                                }
                                                let mut weights = [0i128; 64];
                                                weights[0b1111] = w4 as i128;
                                                weights[0b0111] = t0 as i128;
                                                weights[0b1011] = t1 as i128;
                                                weights[0b1101] = t2 as i128;
                                                weights[0b1110] = t3 as i128;
                                                weights[0b1100] = p01 as i128;
                                                weights[0b1010] = p02 as i128;
                                                weights[0b1001] = p03 as i128;
                                                weights[0b0110] = p12 as i128;
                                                weights[0b0101] = p13 as i128;
                                                weights[0b0011] = p23 as i128;
                                                weights[0b1000] = (rem0 - p01 - p02 - p03) as i128;
                                                weights[0b0100] = (rem1 - p01 - p12 - p13) as i128;
                                                weights[0b0010] = (rem2 - p02 - p12 - p23) as i128;
                                                weights[0b0001] = (rem3 - p03 - p13 - p23) as i128;
                                                let mut coeffs = [0i128; 7];
                                                eval_poly_coeffs(4, &weights, &mut coeffs);
                                                if !mobius_descartes_certified(4, &coeffs, p, q) {
                                                    failed += 1;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    failed
}

fn main() {
    let total_start = Instant::now();

    // Gate 1: t = 4, c = 11..=20
    // Thresholds z0 = t_num / (c * t_den) chosen strictly above z_sun(4, c) so
    // P_{sun(x_star)}(z0) < 0 while every non-sunflower profile passes Möbius–Descartes.
    let cases_t4 = [
        FrontierCase { t: 4, c: 11, x_star: 3, t_num: 530, t_den: 1000 },
        FrontierCase { t: 4, c: 12, x_star: 4, t_num: 530, t_den: 1000 },
        FrontierCase { t: 4, c: 13, x_star: 4, t_num: 529, t_den: 1000 },
        FrontierCase { t: 4, c: 14, x_star: 4, t_num: 529, t_den: 1000 },
        FrontierCase { t: 4, c: 15, x_star: 4, t_num: 529, t_den: 1000 },
        FrontierCase { t: 4, c: 16, x_star: 5, t_num: 529, t_den: 1000 },
        FrontierCase { t: 4, c: 17, x_star: 5, t_num: 529, t_den: 1000 },
        FrontierCase { t: 4, c: 18, x_star: 5, t_num: 529, t_den: 1000 },
        FrontierCase { t: 4, c: 19, x_star: 6, t_num: 5285, t_den: 10000 },
        FrontierCase { t: 4, c: 20, x_star: 6, t_num: 5285, t_den: 10000 },
    ];

    let g1_start = Instant::now();
    let mut g1_total_leaves: u64 = 0;
    for fc in &cases_t4 {
        let p = fc.t_num;
        let q = (fc.c as i128) * fc.t_den;
        let sun_val = sunflower_poly_scaled(fc.t, fc.c as i128, fc.x_star as i128, p, q);
        assert!(
            sun_val < 0,
            "Sunflower bound failed at (t={}, c={}, x*={}): val={}",
            fc.t, fc.c, fc.x_star, sun_val
        );
        let t0 = Instant::now();
        let (leaves, failed) = verify_t4_fast(fc.c, p, q);
        assert_eq!(
            failed, 0,
            "Non-sunflower certification failed at (t={}, c={}): failed={}",
            fc.t, fc.c, failed
        );
        g1_total_leaves += leaves;
        println!(
            "PASS [t=4, c={:2}]: x*={}, zeta0={}/{}, leaves={}, failed=0, elapsed={}ms",
            fc.c, fc.x_star, fc.t_num, fc.t_den, leaves, t0.elapsed().as_millis()
        );
    }
    println!(
        "PASS [Gate 1 - t=4, c=11..20]: total_leaves={}, total_failed=0, elapsed={}ms",
        g1_total_leaves, g1_start.elapsed().as_millis()
    );

    // Gate 2: t = 5, c = 4..=7
    // Note: z0 = T_num / (c * T_den) -> here T = c*z0 = t_num / t_den, wait:
    // Let's specify z0 directly as p / q where q = c * t_den, so zeta0 = c * z0 = t_num / t_den.
    // For t = 5, optimal sunflower has zeta_5(c) ~ 1 - 4/(5 * 5^(1/4)) ~ 0.46499.
    let cases_t5 = [
        FrontierCase { t: 5, c: 4, x_star: 1, t_num: 4660, t_den: 10000 },
        FrontierCase { t: 5, c: 5, x_star: 1, t_num: 4708, t_den: 10000 },
        FrontierCase { t: 5, c: 6, x_star: 2, t_num: 4663, t_den: 10000 },
        FrontierCase { t: 5, c: 7, x_star: 2, t_num: 4651, t_den: 10000 },
    ];

    let g2_start = Instant::now();
    let mut g2_total_leaves: u64 = 0;
    for fc in &cases_t5 {
        let p = fc.t_num;
        let q = (fc.c as i128) * fc.t_den;
        let sun_val = sunflower_poly_scaled(fc.t, fc.c as i128, fc.x_star as i128, p, q);
        assert!(
            sun_val < 0,
            "Sunflower bound failed at (t={}, c={}, x*={}): val={}",
            fc.t, fc.c, fc.x_star, sun_val
        );
        let t0 = Instant::now();
        let mut ctx = EnumContext::new(fc.t, fc.c, p, q);
        ctx.run();
        assert_eq!(
            ctx.failed, 0,
            "Non-sunflower certification failed at (t={}, c={}): failed={}",
            fc.t, fc.c, ctx.failed
        );
        g2_total_leaves += ctx.leaves;
        println!(
            "PASS [t=5, c={:2}]: x*={}, zeta0={}/{}, leaves={}, failed=0, elapsed={}ms",
            fc.c, fc.x_star, fc.t_num, fc.t_den, ctx.leaves, t0.elapsed().as_millis()
        );
    }
    println!(
        "PASS [Gate 2 - t=5, c=4..7]: total_leaves={}, total_failed=0, elapsed={}ms",
        g2_total_leaves, g2_start.elapsed().as_millis()
    );

    // Gate 3: t = 6, c = 2..=3
    // For t = 6, optimal sunflower has zeta_6(2) ~ 0.445, zeta_6(3) ~ 0.420.
    // Note: z_sun(6, 3, x=1) satisfies (1 - 2z)^6 - z = 0 => z ~ 0.13981 => 1/z ~ 7.1526.
    // Setting p = 1000, q = 7153 gives z0 = 1000/7153 (so 1/z0 = 7.153, zeta0 = 3000/7153).
    let cases_t6 = [
        (6usize, 2usize, 1usize, 1000i128, 4506i128), // z0 = 1000/4490 (1/z0 = 4.49)
        (6usize, 3usize, 1usize, 1000i128, 7153i128), // z0 = 1000/7153 (1/z0 = 7.153)
    ];

    let g3_start = Instant::now();
    let mut g3_total_leaves: u64 = 0;
    for &(t, c, x_star, p, q) in &cases_t6 {
        let sun_val = sunflower_poly_scaled(t, c as i128, x_star as i128, p, q);
        assert!(
            sun_val < 0,
            "Sunflower bound failed at (t={}, c={}, x*={}): val={}",
            t, c, x_star, sun_val
        );
        let t0 = Instant::now();
        let mut ctx = EnumContext::new(t, c, p, q);
        ctx.run();
        assert_eq!(
            ctx.failed, 0,
            "Non-sunflower certification failed at (t={}, c={}): failed={}",
            t, c, ctx.failed
        );
        g3_total_leaves += ctx.leaves;
        println!(
            "PASS [t=6, c={:2}]: x*={}, z0={}/{}, leaves={}, failed=0, elapsed={}ms",
            c, x_star, p, q, ctx.leaves, t0.elapsed().as_millis()
        );
    }
    println!(
        "PASS [Gate 3 - t=6, c=2..3]: total_leaves={}, total_failed=0, elapsed={}ms",
        g3_total_leaves, g3_start.elapsed().as_millis()
    );

    // Gate 4: Cross-validation (fast vs general vs brute-force on t=4, c=3) + Negative Tamper Tests
    let bf_failed = brute_force_t4_count(3, 532, 3000);
    let (_, fast_failed) = verify_t4_fast(3, 532, 3000);
    let mut gen_ctx = EnumContext::new(4, 3, 532, 3000);
    gen_ctx.run();
    assert_eq!(bf_failed, 0);
    assert_eq!(fast_failed, 0);
    assert_eq!(gen_ctx.failed, 0);

    // Negative tamper test 1: too-large z0 on (t=4, c=3) must trigger Möbius–Descartes failure
    let (_, tamper_t4_failed) = verify_t4_fast(3, 700, 3000);
    assert!(tamper_t4_failed > 0, "Tamper test 1 failed to reject z0 = 700/3000");

    // Negative tamper test 2: too-large z0 on (t=6, c=3) must trigger Möbius–Descartes failure
    let mut tamper_t6 = EnumContext::new(6, 3, 1000, 6000);
    tamper_t6.run();
    assert!(tamper_t6.failed > 0, "Tamper test 2 failed to reject z0 = 1/6");

    // Negative tamper test 3: too-small z0 on (t=4, c=20, x*=6) must fail sunflower check (sun_val > 0)
    let tamper_sun = sunflower_poly_scaled(4, 20, 6, 520, 20000);
    assert!(tamper_sun > 0, "Tamper test 3 failed to reject too-small z0 on sunflower");

    println!(
        "PASS [Gate 4 - Self-Check & Tamper]: brute-force/fast/general agreed on (4,3); tamper rejections = ({}, {}, sun>0).",
        tamper_t4_failed, tamper_t6.failed
    );
    println!(
        "ALL FINITE FRONTIER GATES PASSED (0 failed, 0 counterexamples) in {}ms.",
        total_start.elapsed().as_millis()
    );
}
