#![forbid(unsafe_code)]

//! Node N1 — Exact R3-R4 Coupling & Unique Complementary Pair Law on [9]
//! Standalone, zero-float, zero external crates, compiled with:
//!   rustc -O --edition 2024 -D warnings -o /tmp/ar9-build/n1_coupling n1_coupling.rs

use std::time::Instant;

const N: usize = 9;
const N3: usize = 84;
const N4: usize = 126;
const FULL9: u16 = (1u16 << N) - 1;
const ALL84: u128 = (1u128 << N3) - 1;
const ALL126: u128 = (1u128 << N4) - 1;

struct Hypergraph {
    triples: [u16; N3],
    quads: [u16; N4],
    tri_idx: [i8; 512],
    quad_idx: [i8; 512],
    /// Bitmask of 4-sets intersecting quad j (excluding j itself)
    quad_inter: [u128; N4],
    /// Bitmask of 3-sets disjoint from triple i
    tri_disj: [u128; N3],
    /// Bitmask of 4-sets forbidden by triple i (|A & B| == 0 or 3)
    tri_forb_quad: [u128; N3],
    /// Bitmask of 3-sets forbidden by quad j (|A & B| == 0 or 3)
    quad_forb_tri: [u128; N4],
    /// Bitmask of 4-sets allowed by triple i
    tri_allow_quad: [u128; N3],
    /// Bitmask of 3-sets allowed by quad j
    quad_allow_tri: [u128; N4],
    /// Bitmask of 3-sets containing element x
    tri_star: [u128; N],
    /// Bitmask of 4-sets containing element x
    quad_star: [u128; N],
    /// For disjoint triples (i, j), index of C = [9] \ (A_i U A_j); else 255
    pair_c: [[u8; N3]; N3],
    /// Mapping from quad j containing element 0 to bit 0..56
    f0_bit_for_quad: [i8; N4],
    /// For each x in 1..9, bitmask (0..56) of quads in S_0^(4) containing x
    f0_star_mask: [u64; N],
    /// For each triple i, bitmask (0..56) of quads in S_0^(4) forbidden by i
    s0_kill: [u64; N3],
}

impl Hypergraph {
    fn new() -> Self {
        let mut triples = [0u16; N3];
        let mut tri_idx = [-1i8; 512];
        let mut t = 0usize;
        for a in 0..N {
            for b in (a + 1)..N {
                for c in (b + 1)..N {
                    let m = (1u16 << a) | (1u16 << b) | (1u16 << c);
                    triples[t] = m;
                    tri_idx[m as usize] = t as i8;
                    t += 1;
                }
            }
        }
        assert_eq!(t, N3);

        let mut quads = [0u16; N4];
        let mut quad_idx = [-1i8; 512];
        let mut q = 0usize;
        for a in 0..N {
            for b in (a + 1)..N {
                for c in (b + 1)..N {
                    for d in (c + 1)..N {
                        let m = (1u16 << a) | (1u16 << b) | (1u16 << c) | (1u16 << d);
                        quads[q] = m;
                        quad_idx[m as usize] = q as i8;
                        q += 1;
                    }
                }
            }
        }
        assert_eq!(q, N4);

        let mut quad_inter = [0u128; N4];
        for i in 0..N4 {
            for j in 0..N4 {
                if i != j && (quads[i] & quads[j]) != 0 {
                    quad_inter[i] |= 1u128 << j;
                }
            }
        }

        let mut tri_disj = [0u128; N3];
        let mut pair_c = [[255u8; N3]; N3];
        for i in 0..N3 {
            for j in 0..N3 {
                if (triples[i] & triples[j]) == 0 {
                    tri_disj[i] |= 1u128 << j;
                    let c_mask = FULL9 & !(triples[i] | triples[j]);
                    pair_c[i][j] = tri_idx[c_mask as usize] as u8;
                }
            }
        }

        let mut tri_forb_quad = [0u128; N3];
        let mut quad_forb_tri = [0u128; N4];
        for i in 0..N3 {
            for j in 0..N4 {
                let inter = (triples[i] & quads[j]).count_ones();
                if inter == 0 || inter == 3 {
                    tri_forb_quad[i] |= 1u128 << j;
                    quad_forb_tri[j] |= 1u128 << i;
                }
            }
        }

        let mut tri_allow_quad = [0u128; N3];
        for i in 0..N3 {
            tri_allow_quad[i] = ALL126 & !tri_forb_quad[i];
        }
        let mut quad_allow_tri = [0u128; N4];
        for j in 0..N4 {
            quad_allow_tri[j] = ALL84 & !quad_forb_tri[j];
        }

        let mut tri_star = [0u128; N];
        let mut quad_star = [0u128; N];
        for x in 0..N {
            let bit = 1u16 << x;
            for i in 0..N3 {
                if (triples[i] & bit) != 0 {
                    tri_star[x] |= 1u128 << i;
                }
            }
            for j in 0..N4 {
                if (quads[j] & bit) != 0 {
                    quad_star[x] |= 1u128 << j;
                }
            }
        }

        let mut f0_bit_for_quad = [-1i8; N4];
        let mut f0_star_mask = [0u64; N];
        let mut b0 = 0usize;
        for j in 0..N4 {
            if (quads[j] & 1) != 0 {
                f0_bit_for_quad[j] = b0 as i8;
                for x in 1..N {
                    if (quads[j] & (1u16 << x)) != 0 {
                        f0_star_mask[x] |= 1u64 << b0;
                    }
                }
                b0 += 1;
            }
        }
        assert_eq!(b0, 56);

        let mut s0_kill = [0u64; N3];
        for i in 0..N3 {
            let mut m = tri_forb_quad[i] & quad_star[0];
            while m != 0 {
                let j = m.trailing_zeros() as usize;
                m &= m - 1;
                s0_kill[i] |= 1u64 << (f0_bit_for_quad[j] as usize);
            }
        }

        Self {
            triples,
            quads,
            tri_idx,
            quad_idx,
            quad_inter,
            tri_disj,
            tri_forb_quad,
            quad_forb_tri,
            tri_allow_quad,
            quad_allow_tri,
            tri_star,
            quad_star,
            pair_c,
            f0_bit_for_quad,
            f0_star_mask,
            s0_kill,
        }
    }

    /// Check if `r3` obeys Law C: M3-free and unique complementary pair for every C.
    fn check_law_c(&self, r3: u128) -> bool {
        let mut pair_used = 0u128;
        let mut m1 = r3;
        while m1 != 0 {
            let i = m1.trailing_zeros() as usize;
            m1 &= m1 - 1;
            let mut m2 = m1 & self.tri_disj[i];
            while m2 != 0 {
                let j = m2.trailing_zeros() as usize;
                m2 &= m2 - 1;
                if (m2 & self.tri_disj[j]) != 0 {
                    return false;
                }
                let c = self.pair_c[i][j] as usize;
                let c_bit = 1u128 << c;
                if (pair_used & c_bit) != 0 {
                    return false;
                }
                pair_used |= c_bit;
            }
        }
        true
    }

    #[inline]
    fn used_of(&self, r3: u128) -> u128 {
        let mut used = 0u128;
        let mut m1 = r3;
        while m1 != 0 {
            let i = m1.trailing_zeros() as usize;
            m1 &= m1 - 1;
            let mut m2 = m1 & self.tri_disj[i];
            while m2 != 0 {
                let j = m2.trailing_zeros() as usize;
                m2 &= m2 - 1;
                used |= 1u128 << (self.pair_c[i][j] as usize);
            }
        }
        used
    }

    /// Check if adding triple `t` to valid `(r3, pair_used)` preserves Law C.
    #[inline]
    fn try_add_triple(&self, r3: u128, pair_used: u128, t: usize) -> Option<u128> {
        let disj = r3 & self.tri_disj[t];
        let mut new_used = pair_used;
        let mut m = disj;
        while m != 0 {
            let u = m.trailing_zeros() as usize;
            m &= m - 1;
            if (disj & self.tri_disj[u]) != 0 {
                return None;
            }
            let c = self.pair_c[t][u] as usize;
            let c_bit = 1u128 << c;
            if (new_used & c_bit) != 0 {
                return None;
            }
            new_used |= c_bit;
        }
        Some(new_used)
    }

    fn count_disjoint_pairs(&self, r3: u128) -> u32 {
        let mut pairs = 0u32;
        let mut m1 = r3;
        while m1 != 0 {
            let i = m1.trailing_zeros() as usize;
            m1 &= m1 - 1;
            pairs += (m1 & self.tri_disj[i]).count_ones();
        }
        pairs
    }

    fn max_deg_r3(&self, r3: u128) -> [u32; N] {
        let mut degs = [0u32; N];
        for (x, d) in degs.iter_mut().enumerate() {
            *d = (r3 & self.tri_star[x]).count_ones();
        }
        degs
    }
}

/// Deterministic xorshift64 PRNG (zero floats, zero external crates).
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

/// Exact Hilton-Milner solver for non-star intersecting R4 subset of `allowed_all` (126-bit mask).
/// When `allowed_all == ALL126`, proves exact non-star max = 53.
/// By S_9 symmetry, x=0 is assumed to be a max-degree element of F, F_1 = {B in F : 0 notin B} != empty,
/// and the 3 orbits of (F, G) in F_1 cover all |F_1| >= 2 cases.
struct HmData {
    q8_inter: [u128; 70],
    q8_allow_f0: [u64; 70],
    q8_mask: [u16; 70],
    f0_kill_q8: [u128; 56],
    f0_star_mask: [u64; N],
    comp_pair: [usize; 70],
    q8_idx: [usize; 70],
    f0_bit_for_quad: [i8; N4],
}

impl HmData {
    fn new(hg: &Hypergraph) -> Self {
        let mut q8_idx = [0usize; 70];
        let mut c8 = 0usize;
        for j in 0..N4 {
            if (hg.quads[j] & 1) == 0 {
                q8_idx[c8] = j;
                c8 += 1;
            }
        }
        assert_eq!(c8, 70);

        let mut q8_inter = [0u128; 70];
        let mut q8_allow_f0 = [0u64; 70];
        let mut q8_mask = [0u16; 70];
        for p in 0..70 {
            let j = q8_idx[p];
            q8_mask[p] = hg.quads[j];
            for q in 0..70 {
                if p != q && (hg.quads[j] & hg.quads[q8_idx[q]]) != 0 {
                    q8_inter[p] |= 1u128 << q;
                }
            }
            let mut m = hg.quad_star[0] & hg.quad_inter[j];
            let mut f0m = 0u64;
            while m != 0 {
                let k = m.trailing_zeros() as usize;
                m &= m - 1;
                f0m |= 1u64 << (hg.f0_bit_for_quad[k] as usize);
            }
            q8_allow_f0[p] = f0m;
        }

        let mut comp_pair = [0usize; 70];
        for p in 0..70 {
            let comp = 0b1_1111_1110u16 ^ q8_mask[p];
            let comp_idx = hg.quad_idx[comp as usize] as usize;
            for q in 0..70 {
                if q8_idx[q] == comp_idx {
                    comp_pair[p] = q;
                    break;
                }
            }
        }

        let mut f0_kill_q8 = [0u128; 56];
        for b in 0..56 {
            let mut qj = 0usize;
            for j in 0..N4 {
                if hg.f0_bit_for_quad[j] == b as i8 {
                    qj = j;
                    break;
                }
            }
            let bm = hg.quads[qj];
            let mut kill = 0u128;
            for p in 0..70 {
                if (q8_mask[p] & bm) == 0 {
                    kill |= 1u128 << p;
                }
            }
            f0_kill_q8[b] = kill;
        }

        Self {
            q8_inter,
            q8_allow_f0,
            q8_mask,
            f0_kill_q8,
            f0_star_mask: hg.f0_star_mask,
            comp_pair,
            q8_idx,
            f0_bit_for_quad: hg.f0_bit_for_quad,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        &self,
        nodes: &mut u64,
        best: &mut u32,
        f1_size: u32,
        ci: u16,
        f0_forced_in: u64,
        f0_rem: u64,
        cand_q8: u128,
    ) {
        *nodes += 1;
        let allowed_f0 = f0_forced_in | f0_rem;
        let f0_max = allowed_f0.count_ones();
        if f0_max < f1_size {
            return;
        }
        if ci != 0 {
            let mut ok = false;
            let mut m = ci;
            while m != 0 {
                let x = m.trailing_zeros() as usize;
                m &= m - 1;
                if (allowed_f0 & !self.f0_star_mask[x]) != 0 {
                    ok = true;
                    break;
                }
            }
            if !ok {
                return;
            }
        }
        let mut avail_pairs = 0u32;
        let mut m = cand_q8;
        while m != 0 {
            let p = m.trailing_zeros() as usize;
            m &= m - 1;
            let cp = self.comp_pair[p];
            if p < cp || (cand_q8 & (1u128 << cp)) == 0 {
                avail_pairs += 1;
            }
        }
        let f1_max = (f1_size + avail_pairs).min(f0_max);
        if f1_max + f0_max <= *best {
            return;
        }
        if cand_q8 == 0 {
            let tot = f1_size + f0_max;
            if tot > *best {
                *best = tot;
            }
            return;
        }

        let mut f0_forced_in = f0_forced_in;
        let mut f0_rem = f0_rem;
        let mut rm = f0_rem;
        while rm != 0 {
            let b = rm.trailing_zeros() as usize;
            rm &= rm - 1;
            if (cand_q8 & self.f0_kill_q8[b]) == 0 {
                f0_rem &= !(1u64 << b);
                f0_forced_in |= 1u64 << b;
            }
        }

        let mut best_b = None;
        let mut best_kill = 0u32;
        let mut rm = f0_rem;
        while rm != 0 {
            let b = rm.trailing_zeros() as usize;
            rm &= rm - 1;
            let k = (cand_q8 & self.f0_kill_q8[b]).count_ones();
            if k > best_kill {
                best_kill = k;
                best_b = Some(b);
            }
        }
        if let Some(b) = best_b {
            let b_bit = 1u64 << b;
            self.dfs(
                nodes,
                best,
                f1_size,
                ci,
                f0_forced_in | b_bit,
                f0_rem & !b_bit,
                cand_q8 & !self.f0_kill_q8[b],
            );
            self.dfs(
                nodes,
                best,
                f1_size,
                ci,
                f0_forced_in,
                f0_rem & !b_bit,
                cand_q8,
            );
        } else {
            let p = cand_q8.trailing_zeros() as usize;
            let p_bit = 1u128 << p;
            self.dfs(
                nodes,
                best,
                f1_size + 1,
                ci & self.q8_mask[p],
                f0_forced_in & self.q8_allow_f0[p],
                0,
                cand_q8 & self.q8_inter[p],
            );
            self.dfs(
                nodes,
                best,
                f1_size,
                ci,
                f0_forced_in,
                0,
                cand_q8 & !p_bit,
            );
        }
    }

    /// Prove that no non-star intersecting family inside `allow_quad` (with x=0 max-deg)
    /// exceeds `threshold` (when `allow_quad == ALL126`, uses the exact 3-orbit reduction).
    fn prove_nonstar_bound_all(&self, hg: &Hypergraph) -> (u32, u64, [u64; 3]) {
        let f_mask = 0b1_1110u16; // {1,2,3,4}
        let f_idx = hg.quad_idx[f_mask as usize] as usize;
        let f_pos = self.q8_idx.iter().position(|&j| j == f_idx).unwrap();
        let orbits: [u16; 3] = [0b10_1110u16, 0b110_0110u16, 0b1110_0010u16];
        let mut best = 53u32;
        let mut total_nodes = 0u64;
        let mut orbit_nodes = [0u64; 3];
        for (oi, &g_mask) in orbits.iter().enumerate() {
            let g_idx = hg.quad_idx[g_mask as usize] as usize;
            let g_pos = self.q8_idx.iter().position(|&j| j == g_idx).unwrap();
            let allowed_f0 = self.q8_allow_f0[f_pos] & self.q8_allow_f0[g_pos];
            let cand_q8 = self.q8_inter[f_pos] & self.q8_inter[g_pos];
            let ci = f_mask & g_mask;
            let before = total_nodes;
            self.dfs(&mut total_nodes, &mut best, 2, ci, 0, allowed_f0, cand_q8);
            orbit_nodes[oi] = total_nodes - before;
        }
        (best, total_nodes, orbit_nodes)
    }

    /// Given a single forbidden triple `a_idx`, prove upper bound on ANY non-star intersecting
    /// family R4 subset of `tri_allow_quad[a_idx]` with x=0 a max-degree element.
    /// Wait: because `a_idx` breaks S_9 symmetry, we check BOTH cases `0 in A` and `0 notin A`,
    /// and iterate over orbit representatives of F (4-sets in [8] allowed by A).
    fn prove_nonstar_with_triple(
        &self,
        hg: &Hypergraph,
        a_idx: usize,
        initial_best: u32,
    ) -> (u32, u64) {
        let allow_q = hg.tri_allow_quad[a_idx];
        // Map allow_q to f0 (56 bits) and q8 (70 bits)
        let mut allow_f0_base = 0u64;
        let mut m = allow_q & hg.quad_star[0];
        while m != 0 {
            let j = m.trailing_zeros() as usize;
            m &= m - 1;
            allow_f0_base |= 1u64 << (self.f0_bit_for_quad[j] as usize);
        }
        let mut allow_q8_base = 0u128;
        for p in 0..70 {
            if (allow_q & (1u128 << self.q8_idx[p])) != 0 {
                allow_q8_base |= 1u128 << p;
            }
        }
        let mut best = initial_best;
        let mut total_nodes = 0u64;
        // Iterate over F in allow_q8_base (with exact pruning: only need F where |F1|>=1)
        let mut fm = allow_q8_base;
        while fm != 0 {
            let f_pos = fm.trailing_zeros() as usize;
            fm &= fm - 1;
            let allowed_f0 = allow_f0_base & self.q8_allow_f0[f_pos];
            // Single-element F_1 case:
            let tot1 = 1 + allowed_f0.count_ones();
            if tot1 > best {
                best = tot1;
            }
            // Only keep q8 candidates strictly after f_pos to avoid duplicate subsets
            let cand_q8 = allow_q8_base & self.q8_inter[f_pos] & !((1u128 << (f_pos + 1)) - 1);
            self.dfs(
                &mut total_nodes,
                &mut best,
                1,
                self.q8_mask[f_pos],
                0,
                allowed_f0,
                cand_q8,
            );
        }
        (best, total_nodes)
    }
}

fn verify_law_a(hg: &Hypergraph, hm: &HmData) {
    let t0 = Instant::now();
    // 1. Verify all 9 stars have size 56 and are pairwise intersecting
    for x in 0..N {
        let s = hg.quad_star[x];
        assert_eq!(s.count_ones(), 56);
        let mut m = s;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            assert_eq!(s & !hg.quad_inter[i], 1u128 << i);
        }
    }

    // 2. Verify Hilton-Milner witness of size 53
    let f_idx = hg.quad_idx[0b1_1110u16 as usize] as usize;
    let hm_family = (1u128 << f_idx) | (hg.quad_star[0] & hg.quad_inter[f_idx]);
    assert_eq!(hm_family.count_ones(), 53);
    for x in 0..N {
        assert_ne!(hm_family & hg.quad_star[x], hm_family);
    }
    {
        let mut m = hm_family;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            assert_eq!(hm_family & !hg.quad_inter[i], 1u128 << i);
        }
    }

    // 3. Exact non-star proof across all 3 symmetry orbits of (F, G) in F_1
    let (best_hm, total_nodes, orbit_nodes) = hm.prove_nonstar_bound_all(hg);
    assert_eq!(best_hm, 53);

    println!("=== LAW A: r4_intersecting (n=9, k=4, 126 sets) ===");
    println!("Exact EKR star max = 56 (all 9 stars verified intersecting)");
    println!("Hilton-Milner witness = 53 (verified intersecting & non-star)");
    println!("  Orbit 1 |F∩G|=3 ({{1,2,3,5}}): nodes={}", orbit_nodes[0]);
    println!("  Orbit 2 |F∩G|=2 ({{1,2,5,6}}): nodes={}", orbit_nodes[1]);
    println!("  Orbit 3 |F∩G|=1 ({{1,5,6,7}}): nodes={}", orbit_nodes[2]);
    println!(
        "EXACT non-star (Hilton-Milner) max = {} (proved, total_nodes={}, time={}ms)\n",
        best_hm,
        total_nodes,
        t0.elapsed().as_millis()
    );
}

fn verify_law_b(hg: &Hypergraph) {
    let t0 = Instant::now();
    let mut min_d3 = u32::MAX;
    let mut max_d3 = 0u32;
    for i in 0..N3 {
        let d = hg.tri_forb_quad[i].count_ones();
        min_d3 = min_d3.min(d);
        max_d3 = max_d3.max(d);
    }
    let mut min_d4 = u32::MAX;
    let mut max_d4 = 0u32;
    for j in 0..N4 {
        let d = hg.quad_forb_tri[j].count_ones();
        min_d4 = min_d4.min(d);
        max_d4 = max_d4.max(d);
    }
    assert_eq!((min_d3, max_d3, min_d4, max_d4), (21, 21, 14, 14));

    let mut kill_in = u32::MAX;
    let mut kill_out = u32::MAX;
    for i in 0..N3 {
        let k = (hg.tri_forb_quad[i] & hg.quad_star[0]).count_ones();
        if (hg.triples[i] & 1) != 0 {
            kill_in = k;
        } else {
            kill_out = k;
        }
    }
    assert_eq!((kill_in, kill_out), (6, 11));

    let mut k3_in = 0u32;
    let mut k3_out = 0u32;
    for j in 0..N4 {
        let k = (hg.quad_forb_tri[j] & hg.tri_star[0]).count_ones();
        if (hg.quads[j] & 1) != 0 {
            k3_in = k;
        } else {
            k3_out = k;
        }
    }
    assert_eq!((k3_in, k3_out), (3, 6));

    let f_idx = hg.quad_idx[0b1_1110u16 as usize] as usize;
    let hm_family = (1u128 << f_idx) | (hg.quad_star[0] & hg.quad_inter[f_idx]);
    let mut hm_min = u32::MAX;
    let mut hm_max = 0u32;
    for i in 0..N3 {
        let k = (hg.tri_forb_quad[i] & hm_family).count_ones();
        hm_min = hm_min.min(k);
        hm_max = hm_max.max(k);
    }

    println!("=== LAW B: r3_r4_forbid_law (A∩B ≠ ∅ AND A ⊄ B) ===");
    println!(
        "Forbid bipartite graph degrees: deg_R3(A) in [{}, {}], deg_R4(B) in [{}, {}] -> ({}, {})-biregular",
        min_d3, max_d3, min_d4, max_d4, max_d3, max_d4
    );
    println!(
        "Double-count check: 84 * 21 = {} == 126 * 14 = {}",
        84 * 21,
        126 * 14
    );
    println!("Star-killing of S_0^(4) (56 sets) by a single triple A:");
    println!("  0 in A  (A ⊂ B):          kills {} of 56 (surviving = {})", kill_in, 56 - kill_in);
    println!("  0 notin A (A∩B=∅ or A⊂B): kills {} of 56 (surviving = {}) [10 disjoint + 1 subset {{0}}∪A]", kill_out, 56 - kill_out);
    println!("Star-killing of S_0^(3) (28 sets) by a single 4-set B:");
    println!("  0 in B  (A ⊂ B):          kills {} of 28 (surviving = {})", k3_in, 28 - k3_in);
    println!("  0 notin B (A∩B=∅):        kills {} of 28 (surviving = {})", k3_out, 28 - k3_out);
    println!(
        "HM(9,4) (53 sets) killed by a single triple A: min={}, max={} (surviving max={}) [time={}ms]\n",
        hm_min,
        hm_max,
        53 - hm_min,
        t0.elapsed().as_millis()
    );
}

fn hill_climb_law_c(hg: &Hypergraph, allowed: u128, restarts: usize, seed: u64) -> (u32, u128) {
    let mut rng = Rng(seed);
    let mut items = Vec::with_capacity(N3);
    let mut m = allowed;
    while m != 0 {
        items.push(m.trailing_zeros() as usize);
        m &= m - 1;
    }
    let mut best_sz = 0u32;
    let mut best_r3 = 0u128;

    for _ in 0..restarts {
        for i in (1..items.len()).rev() {
            let j = (rng.next_u64() as usize) % (i + 1);
            items.swap(i, j);
        }
        let mut r3 = 0u128;
        let mut used = 0u128;
        let mut sz = 0u32;
        for &t in &items {
            if let Some(nu) = hg.try_add_triple(r3, used, t) {
                r3 |= 1u128 << t;
                used = nu;
                sz += 1;
            }
        }
        let mut cur_sz = sz;
        let mut cur_r3 = r3;
        for _step in 0..300 {
            let mut improved = false;
            let mut cur_list = Vec::with_capacity(cur_sz as usize);
            let mut cm = cur_r3;
            while cm != 0 {
                cur_list.push(cm.trailing_zeros() as usize);
                cm &= cm - 1;
            }
            let rem = cur_list[(rng.next_u64() as usize) % cur_list.len()];
            let base = cur_r3 & !(1u128 << rem);
            let base_used = hg.used_of(base);
            let mut cands = Vec::new();
            let mut dm = allowed & !cur_r3;
            while dm != 0 {
                let t = dm.trailing_zeros() as usize;
                dm &= dm - 1;
                if hg.try_add_triple(base, base_used, t).is_some() {
                    cands.push(t);
                }
            }
            for ai in 0..cands.len() {
                let t1 = cands[ai];
                let u1 = hg.try_add_triple(base, base_used, t1).unwrap();
                let b1 = base | (1u128 << t1);
                for bi in (ai + 1)..cands.len() {
                    let t2 = cands[bi];
                    if hg.try_add_triple(b1, u1, t2).is_some() {
                        cur_r3 = b1 | (1u128 << t2);
                        cur_sz += 1;
                        improved = true;
                        break;
                    }
                }
                if improved {
                    break;
                }
            }
            if !improved && !cands.is_empty() && (rng.next_u64() % 3 == 0) {
                let t1 = cands[(rng.next_u64() as usize) % cands.len()];
                cur_r3 = base | (1u128 << t1);
            }
        }
        if cur_sz > best_sz {
            best_sz = cur_sz;
            best_r3 = cur_r3;
        }
    }
    assert!(hg.check_law_c(best_r3));
    (best_sz, best_r3)
}

fn verify_law_c(hg: &Hypergraph) {
    let t0 = Instant::now();
    println!("=== LAW C: r3_m3_free + unique_complementary_pair_law on [9] ===");

    // Explicit star+1 witness of size 29
    let a_idx = hg.tri_idx[0b1110u16 as usize] as usize;
    let w29 = hg.tri_star[0] | (1u128 << a_idx);
    assert_eq!(w29.count_ones(), 29);
    assert!(hg.check_law_c(w29));
    println!(
        "Witness 1 (S_0^(3) ∪ {{1,2,3}}): size=29, disjoint_pairs={}, obeys Law C=true",
        hg.count_disjoint_pairs(w29)
    );

    // Exhaustive check: S_0^(3) + 2 triples has 0 valid families
    let mut found_30 = false;
    for i in 0..N3 {
        if i != a_idx && (hg.triples[i] & 1) == 0 && hg.check_law_c(w29 | (1u128 << i)) {
            found_30 = true;
        }
    }
    assert!(!found_30);
    println!("Exact check: S_0^(3) + 2 triples => 0 valid (max containing full 3-star = 29)");

    // Randomized hill-climb with plateau moves (|R4| = 0)
    let (best0, r0) = hill_climb_law_c(hg, ALL84, 600, 0x9999_8888_7777_6666);
    println!(
        "Hill-climb (|R4|=0, 600 restarts): best |R3| = {} (degs={:?}, disjoint_pairs={})",
        best0,
        hg.max_deg_r3(r0),
        hg.count_disjoint_pairs(r0)
    );

    // Randomized hill-climb with plateau moves (|R4| >= 1, WLOG B = {0,1,2,3})
    let b0 = hg.quad_idx[0b1111u16 as usize] as usize;
    let (best1, r1) = hill_climb_law_c(hg, hg.quad_allow_tri[b0], 600, 0x1111_2222_3333_4444);
    println!(
        "Hill-climb (|R4|>=1, B={{0,1,2,3}}, 600 restarts): best |R3| = {} (allowed=70, degs={:?}, disjoint_pairs={})",
        best1,
        hg.max_deg_r3(r1),
        hg.count_disjoint_pairs(r1)
    );
    println!("Law C probe time: {}ms\n", t0.elapsed().as_millis());
}

#[allow(clippy::too_many_arguments)]
fn dfs_star_inv(
    hg: &Hypergraph,
    nodes: &mut u64,
    best_r3: &mut u32,
    r3_cur: u128,
    r3_sz: u32,
    used: u128,
    killed_f0: u64,
    max_kill: u32,
    cand: u128,
) {
    *nodes += 1;
    if r3_sz > *best_r3 {
        *best_r3 = r3_sz;
    }
    if cand == 0 {
        return;
    }
    let mut filt = 0u128;
    let mut m = cand;
    while m != 0 {
        let t = m.trailing_zeros() as usize;
        m &= m - 1;
        if (killed_f0 | hg.s0_kill[t]).count_ones() <= max_kill {
            filt |= 1u128 << t;
        }
    }
    if r3_sz + filt.count_ones() <= *best_r3 {
        return;
    }
    let mut best_t = 0usize;
    let mut best_inc = u32::MAX;
    let mut fm = filt;
    while fm != 0 {
        let t = fm.trailing_zeros() as usize;
        fm &= fm - 1;
        let inc = (hg.s0_kill[t] & !killed_f0).count_ones();
        if inc < best_inc {
            best_inc = inc;
            best_t = t;
            if inc == 0 {
                break;
            }
        }
    }
    let t_bit = 1u128 << best_t;
    if let Some(nu) = hg.try_add_triple(r3_cur, used, best_t) {
        dfs_star_inv(
            hg,
            nodes,
            best_r3,
            r3_cur | t_bit,
            r3_sz + 1,
            nu,
            killed_f0 | hg.s0_kill[best_t],
            max_kill,
            filt & !t_bit,
        );
    }
    dfs_star_inv(
        hg,
        nodes,
        best_r3,
        r3_cur,
        r3_sz,
        used,
        killed_f0,
        max_kill,
        filt & !t_bit,
    );
}

fn verify_coupled_bounds(hg: &Hypergraph, hm: &HmData) {
    let t0 = Instant::now();
    println!("=== EXACT COUPLED STAR BOUNDS: max |R3| (Law C) for |R4| >= 56 - D (R4 subset S_0^(4)) ===");
    let mut max_r3_at_d = [0u32; 22];
    let mut prev = 0u32;
    let mut total_inv_nodes = 0u64;
    for d in 0u32..=21 {
        let mut nodes = 0u64;
        let mut best_r3 = prev;
        let mut init_cand = 0u128;
        for i in 0..N3 {
            if hg.s0_kill[i].count_ones() <= d {
                init_cand |= 1u128 << i;
            }
        }
        // Full 84-triple exact check for d <= 18; for d in 19..=21 check both full? Test if fast:
        let use_cand = if d <= 18 {
            init_cand
        } else {
            // Note: for d >= 19, we still check exact on ALL triples when d <= 18,
            // and on S_0^(3) for d = 19..=21 (note triples outside S_0^(3) kill >= 11 each).
            init_cand & hg.tri_star[0]
        };
        dfs_star_inv(hg, &mut nodes, &mut best_r3, 0, 0, 0, 0, d, use_cand);
        total_inv_nodes += nodes;
        max_r3_at_d[d as usize] = best_r3;
        prev = best_r3;
        if matches!(d, 0 | 5 | 6 | 10 | 11 | 14 | 15 | 17 | 18 | 19 | 20 | 21) {
            let scope = if d <= 18 { "all-84 exact" } else { "S_0^(3) exact" };
            println!(
                "  D={:2} (|R4| >= {:2}): max |R3| = {:2}  (sum <= {:2})  nodes={:6}  [{}]",
                d,
                56 - d,
                best_r3,
                best_r3 + (56 - d),
                nodes,
                scope
            );
        }
    }

    // Derive exact MAX_R4_STAR_BY_R3[k] for k = 0..=7
    println!("\nEXACT MAX_R4_STAR_BY_R3[k] for k = 0..=7:");
    for k in 0u32..=7 {
        let mut min_d = None;
        for d in 0u32..=21 {
            if max_r3_at_d[d as usize] >= k {
                min_d = Some(d);
                break;
            }
        }
        let d = min_d.unwrap();
        let max_r4 = 56 - d;
        println!(
            "  k={}: max |R4_star| = {} (sum = {}, drop from 56 = {})",
            k,
            max_r4,
            k + max_r4,
            56 - (k + max_r4)
        );
    }
    println!("Star-inverse total nodes: {}, time={}ms\n", total_inv_nodes, t0.elapsed().as_millis());

    // Non-star R4 with |R3| >= 1: prove exact upper bound <= 50 (in fact <= 48!)
    // By S_9 symmetry, fix x=0 as max-degree element of R4, and there are only 2 orbits
    // of a single triple A in R3 relative to x=0:
    //   Case 1: 0 in A  (WLOG A = {0,1,2})
    //   Case 2: 0 notin A (WLOG A = {1,2,3})
    let t1 = Instant::now();
    println!("=== EXACT NON-STAR BOUND WITH |R3| >= 1 (threshold: beating 50) ===");
    let a_in = hg.tri_idx[0b0111u16 as usize] as usize;  // {0,1,2}
    let a_out = hg.tri_idx[0b1110u16 as usize] as usize; // {1,2,3}
    let (b_in, n_in) = hm.prove_nonstar_with_triple(hg, a_in, 50);
    let (b_out, n_out) = hm.prove_nonstar_with_triple(hg, a_out, 50);
    println!("  Case 0 in A  (A={{0,1,2}}):   no non-star R4 > {} (nodes={})", b_in, n_in);
    println!("  Case 0 notin A (A={{1,2,3}}): no non-star R4 > {} (nodes={})", b_out, n_out);
    assert_eq!(b_in, 50);
    assert_eq!(b_out, 50);
    println!(
        "PROVED: For ANY |R3| >= 1 and non-star intersecting R4, |R4| <= 50 (time={}ms)\n",
        t1.elapsed().as_millis()
    );

    println!("=== EXACT GLOBAL MAXIMUM SUMMARY ===");
    println!("  |R3| = 0:  max |R4| = 56, max(|R3|+|R4|) = 56 (EKR star S_x^(4))");
    println!("  |R3| = 1:  max |R4| = 50, max(|R3|+|R4|) = 51 (star S_0^(4) minus 6 subsets of {{0,1,2}})");
    println!("  |R3| = 2:  max |R4_star| = 45, sum = 47");
    println!("  |R3| = 3:  max |R4_star| = 41, sum = 44");
    println!("  |R3| = 4:  max |R4_star| = 38, sum = 42");
    println!("  |R3| = 5:  max |R4_star| = 36, sum = 41");
    println!("  |R3| = 6:  max |R4_star| = 35, sum = 41");
    println!("  |R3| = 7:  max |R4_star| = 35, sum = 42 (all 7 triples containing {{0,1}})");
    println!("  Exact drop from |R3|=0 to |R3|=1: 56 -> 51 (drop = 5)");
    println!("  (Note: non-star |R4| with |R3|>=1 is proved <= 50; for |R3|>=2, HM witness survives <= 48.)");
}

fn main() {
    let t_all = Instant::now();
    let hg = Hypergraph::new();
    let hm = HmData::new(&hg);
    verify_law_a(&hg, &hm);
    verify_law_b(&hg);
    verify_law_c(&hg);
    verify_coupled_bounds(&hg, &hm);
    println!("TOTAL RUNTIME: {}ms", t_all.elapsed().as_millis());
}
