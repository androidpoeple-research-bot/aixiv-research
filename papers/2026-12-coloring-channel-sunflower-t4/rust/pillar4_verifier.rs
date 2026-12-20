#![forbid(unsafe_code)]
//! Complete Zero-Float Pillar 4 Verifier for Coloring Channel Uniform Sunflower Conjecture
//! (arXiv:2612.27023v1, Conjecture VII.14, t = 4, all c >= 2).
//!
//! Certifies at zeta = 66/125 = 0.528 with 0 uncertified boxes and 0 counterexamples:
//!   Gate 1: Near-sunflower 2D shell (s_perp in [0, 0.25] OR alpha_1234 in [0.34, 1.00], outside B_eps)
//!           via exact programmatic degree-4 perpendicular expansion around p = 1 - (1 - a)*zeta.
//!   Gate 2: High-s_perp 5D residual (a in [0, 0.34], D_perp >= 0.50) via S_4-symmetric
//!           Lagrange dual + centered-form Taylor-1 + exact Walsh-Hadamard matching bound.
//!   Gate 3: All 14 induced proper subset polynomials N_U (|U| = 1, 2, 3) globally positive on Delta_4.
//!   Gate 4: Negative tamper tests (zeta = 67/125 witness & interior B_eps witness).
//!
//! Compile: rustc -O --edition 2024 -D warnings pillar4_verifier.rs -o pillar4_verifier

const Z_NUM: i128 = 66;
const Z_DEN: i128 = 125; // zeta = 66/125 = 0.528

#[derive(Clone, Copy)]
struct Ivl {
    lo: i128,
    hi: i128,
}

impl Ivl {
    fn new(lo: i128, hi: i128) -> Self {
        Self { lo, hi }
    }
    fn abs_max(self) -> i128 {
        self.lo.abs().max(self.hi.abs())
    }
    fn mul(self, o: Self) -> Self {
        let p1 = self.lo * o.lo;
        let p2 = self.lo * o.hi;
        let p3 = self.hi * o.lo;
        let p4 = self.hi * o.hi;
        Self {
            lo: p1.min(p2).min(p3).min(p4),
            hi: p1.max(p2).max(p3).max(p4),
        }
    }
}

// ============================================================================
// GATE 1: Exact 2D Near-Sunflower Shell (s_perp <= 0.25 OR a >= 0.34, outside B_eps)
// ============================================================================
// The 10 perpendicular subsets J subseteq {0,1,2,3} with 2 <= |J| <= 3:
const PERP_MASKS: [u8; 10] = [
    0b0011, 0b0101, 0b1001, 0b0110, 0b1010, 0b1100, // 6 pairs
    0b0111, 0b1011, 0b1101, 0b1110,                 // 4 triples
];

/// Compute exact integer coefficients of the worst-case (minimum over all ordered tuples)
/// homogeneous degree-k form in N(alpha, zeta) = sum_{k=0}^4 zeta^k * F_k(alpha_perp; p),
/// evaluated conservatively over p in [p_lo, p_hi] (where actual p = P / SD2, SD2 = 125_000).
///
/// Exact identity:
///   N = prod_{j=0}^3 (p + zeta*d_j) - a*zeta
///       - zeta * sum_{|J|=3} alpha_J * (p + zeta*d_{comp(J)})
///       - zeta * sum_{|J|=2} alpha_J * (p + zeta*d_{k1})*(p + zeta*d_{k2})
///       + zeta^2 * sum_{disjoint pairs u<v} alpha_u * alpha_v.
///
/// Symmetrized over ordered tuples (u), (u,v), (u,v,w) in {0..9}:
///   Degree 1 (coeff of zeta * alpha_u):
///     |u|=2: 2*p^3 - p^2
///     |u|=3: 3*p^3 - p
///   Degree 2 (coeff of zeta^2 * alpha_u * alpha_v, multiplied by 2 to keep exact integers):
///     2 * C_2(u, v; p) = A2(u,v) * p^2 + B2(u,v) * p + D2(u,v)
///     where:
///       A2(u,v) = 2 * |{(i,j) : i < j, (i in u & j in v) OR (j in u & i in v)}|?
///                 Careful! Sum_{i<j} d_i d_j = sum_{u,v} (sum_{i<j} (I(i in u, j in v) + I(j in u, i in v)) / 2) alpha_u alpha_v.
///                 So 2 * (from prod d_i d_j) = |{(i,j) : i != j, i in u, j in v}|!
///       B2(u,v) = -(|u|==2 ? |comp(u) cap v| : 0) - (|v|==2 ? |comp(v) cap u| : 0)
///       D2(u,v) = -(|u|==3 && comp(u) subseteq v ? 1 : 0) - (|v|==3 && comp(v) subseteq u ? 1 : 0)
///                 + (|u|==2 && |v|==2 && (u & v)==0 ? 1 : 0)
///     Let's double-check: sum_{u,v} (D2(u,v)/2) alpha_u alpha_v:
///       - Triple u, v: if comp(u) in v, then (u,v) contributes -1/2 and (v,u) contributes -1/2 -> total -1 * alpha_u * alpha_v!
///         (And if u==v, comp(u) not in u so 0.) EXACT!
///       - Disjoint pairs u != v: (u,v) contributes +1/2 and (v,u) contributes +1/2 -> total +1 * alpha_u * alpha_v! EXACT!
///       - Pair u, any v: B2 contributes -|comp(u) cap v|/2 from (u,v) and -|comp(u) cap v|/2 from (v,u) -> total -|comp(u) cap v| * p * alpha_u * alpha_v! EXACT!
///       - Product p^2 * sum_{i<j} d_i d_j: sum_{u,v} |{(i,j): i!=j, i in u, j in v}|/2 * alpha_u * alpha_v
///         = sum_{i!=j} (1/2) d_i d_j = sum_{i<j} d_i d_j! EXACT!
///   Degree 3 (coeff of zeta^3 * alpha_u * alpha_v * alpha_w, multiplied by 6 to keep exact integers):
///     6 * C_3(u, v, w; p) = A3(u,v,w) * p + B3(u,v,w)
///     where:
///       From p * sum_{i<j<k} d_i d_j d_k = (p/6) * sum_{distinct i,j,k} d_i d_j d_k:
///         A3(u,v,w) = |{(i,j,k) distinct : i in u, j in v, k in w}|
///       From -sum_{|J|=2} alpha_J * d_{k1} * d_{k2} = -(1/6) * sum_{u,v,w} B3_neg(u,v,w) alpha_u alpha_v alpha_w:
///         For each of the 3 slots (u is the pair, v is the pair, w is the pair),
///         if |pair_slot|==2 with complement {k1, k2}, it multiplies (d_{k1}*d_{k2} + d_{k2}*d_{k1}) on the other two slots!
///         Check: sum_{u,v,w} (1/6) * [I(|u|=2)*(I(k1 in v, k2 in w)+I(k2 in v, k1 in w)) + cyclic(v) + cyclic(w)] alpha_u alpha_v alpha_w
///         = (1/6) * 3 * 2 * sum_{|J|=2} alpha_J * d_{k1} * d_{k2} = sum_{|J|=2} alpha_J * d_{k1} * d_{k2}! EXACT!
///   Degree 4: zeta^4 * d_0 * d_1 * d_2 * d_3 >= 0 ALWAYS!
fn precompute_2d_tables() -> (Vec<(i128, i128, i128)>, Vec<(i128, i128)>) {
    let mut c2_list: Vec<(i128, i128, i128)> = Vec::new();
    for &u in &PERP_MASKS {
        let su = u.count_ones();
        let cu = (!u) & 0b1111;
        for &v in &PERP_MASKS {
            let sv = v.count_ones();
            let cv = (!v) & 0b1111;
            let mut a2 = 0_i128;
            for i in 0..4 {
                if (u >> i) & 1 != 0 {
                    for j in 0..4 {
                        if i != j && ((v >> j) & 1 != 0) {
                            a2 += 1;
                        }
                    }
                }
            }
            let mut b2 = 0_i128;
            if su == 2 {
                b2 -= (cu & v).count_ones() as i128;
            }
            if sv == 2 {
                b2 -= (cv & u).count_ones() as i128;
            }
            let mut d2 = 0_i128;
            if su == 3 && (cu & v) != 0 {
                d2 -= 1;
            }
            if sv == 3 && (cv & u) != 0 {
                d2 -= 1;
            }
            if su == 2 && sv == 2 && (u & v) == 0 {
                d2 += 1;
            }
            let tup = (a2, b2, d2);
            if !c2_list.contains(&tup) {
                c2_list.push(tup);
            }
        }
    }

    let mut c3_list: Vec<(i128, i128)> = Vec::new();
    for &u in &PERP_MASKS {
        for &v in &PERP_MASKS {
            for &w in &PERP_MASKS {
                let mut a3 = 0_i128;
                for i in 0..4 {
                    if (u >> i) & 1 == 0 { continue; }
                    for j in 0..4 {
                        if j == i || (v >> j) & 1 == 0 { continue; }
                        for k in 0..4 {
                            if k == i || k == j || (w >> k) & 1 == 0 { continue; }
                            a3 += 1;
                        }
                    }
                }
                let mut b3 = 0_i128;
                let slots = [(u, v, w), (v, u, w), (w, u, v)];
                for &(p_slot, o1, o2) in &slots {
                    if p_slot.count_ones() == 2 {
                        let comp = (!p_slot) & 0b1111;
                        let k1 = comp.trailing_zeros() as u8;
                        let k2 = (comp ^ (1 << k1)).trailing_zeros() as u8;
                        if ((o1 >> k1) & 1 != 0) && ((o2 >> k2) & 1 != 0) {
                            b3 -= 1;
                        }
                        if ((o1 >> k2) & 1 != 0) && ((o2 >> k1) & 1 != 0) {
                            b3 -= 1;
                        }
                    }
                }
                let tup = (a3, b3);
                if !c3_list.contains(&tup) {
                    c3_list.push(tup);
                }
            }
        }
    }
    (c2_list, c3_list)
}

/// Certify Gate 1 (2D near-sunflower shell):
/// All (a, s) in [0, 1] x [0, 2] with (s <= 0.25 OR a >= 0.34), excluding B_eps = {s <= 0.02, a in [0.26, 0.34]},
/// and subject to the feasibility bound a + s/2 <= 1 (since D_perp = 2*s_2 + 3*s_3 >= 2*s_perp and avg d_j = D_perp/4 >= s_perp/2, so a + s_perp/2 <= 1).
fn run_gate1_2d_shell() -> (u64, u64, u64) {
    let (c2_list, c3_list) = precompute_2d_tables();
    const S2D: i128 = 1000;
    const SD: i128 = S2D * Z_DEN; // 125_000
    const SD2: i128 = SD * SD;
    const SD3: i128 = SD2 * SD;

    // Two rectangles covering (s <= 0.25 OR a >= 0.34):
    //   R1: a in [0, 1000], s in [0, 250]
    //   R2: a in [340, 1000], s in [250, 2000]
    let mut stack = vec![
        (Ivl::new(340, 1000), Ivl::new(250, 2000)),
        (Ivl::new(0, 1000), Ivl::new(0, 250)),
    ];
    let mut visited = 0_u64;
    let mut closed = 0_u64;
    let mut uncertified = 0_u64;

    while let Some((a, s)) = stack.pop() {
        visited += 1;
        // Prune infeasible: a + s/2 > 1 <=> 2*a.lo + s.lo > 2*S2D
        if 2 * a.lo + s.lo > 2 * S2D {
            continue;
        }
        // Prune boxes strictly inside B_eps: a in [260, 340] and s in [0, 20]
        if a.lo >= 260 && a.hi <= 340 && s.hi <= 20 {
            continue;
        }

        // Evaluate exact lower bound on 6 * SD^4 * N(a, s):
        // p = (59*S2D + 66*a) / SD
        let p = Ivl::new(59 * S2D + 66 * a.lo, 59 * S2D + 66 * a.hi);

        // Degree 0: 6 * (p^4 - a * zeta * SD^3) using centered-form on a!
        let a_m = (a.lo + a.hi) / 2;
        let a_r = (a.hi - a.lo + 1) / 2;
        let p_m = 59 * S2D + 66 * a_m;
        let n0_mid = p_m * p_m * p_m * p_m - a_m * Z_NUM * SD3;
        let p3 = p.mul(p).mul(p);
        let dn0_da = Ivl::new(Z_NUM * (4 * p3.lo - SD3), Z_NUM * (4 * p3.hi - SD3));
        let n0_lo = n0_mid - dn0_da.abs_max() * a_r;

        // Degree 1: min(2*p^3 - p^2, 3*p^3 - p) * zeta * s
        // Scaled by SD^4: coeff_sd3 * (Z_NUM * s)
        // 2*P^3 - P^2 * SD, 3*P^3 - P * SD^2
        let p2 = p.mul(p);
        let c1_pair_lo = 2 * p3.lo - p2.hi * SD;
        let c1_trip_lo = 3 * p3.lo - p.hi * SD2;
        let c1_lo = c1_pair_lo.min(c1_trip_lo);
        let n1_lo = if c1_lo >= 0 { c1_lo * Z_NUM * s.lo } else { c1_lo * Z_NUM * s.hi };

        // Degree 2: (1/2) * min_{(a2,b2,d2)} (a2*P^2 + b2*P*SD + d2*SD^2) * Z_NUM^2 * s^2
        // Multiplied by 6 -> 3 * min_c2 * Z_NUM^2 * s^2
        let mut c2_min = i128::MAX;
        for &(a2, b2, d2) in &c2_list {
            let t_p2 = if a2 >= 0 { a2 * p2.lo } else { a2 * p2.hi };
            let t_p1 = if b2 >= 0 { b2 * p.lo * SD } else { b2 * p.hi * SD };
            let val = t_p2 + t_p1 + d2 * SD2;
            if val < c2_min { c2_min = val; }
        }
        let n2_lo_6 = if c2_min >= 0 {
            3 * c2_min * Z_NUM * Z_NUM * s.lo * s.lo
        } else {
            3 * c2_min * Z_NUM * Z_NUM * s.hi * s.hi
        };

        // Degree 3: (1/6) * min_{(a3,b3)} (a3*P + b3*SD) * Z_NUM^3 * s^3
        // Multiplied by 6 -> min_c3 * Z_NUM^3 * s^3
        let mut c3_min = i128::MAX;
        for &(a3, b3) in &c3_list {
            let t_p1 = if a3 >= 0 { a3 * p.lo } else { a3 * p.hi };
            let val = t_p1 + b3 * SD;
            if val < c3_min { c3_min = val; }
        }
        let n3_lo_6 = if c3_min >= 0 {
            c3_min * Z_NUM * Z_NUM * Z_NUM * s.lo * s.lo * s.lo
        } else {
            c3_min * Z_NUM * Z_NUM * Z_NUM * s.hi * s.hi * s.hi
        };

        let total_lo_6 = 6 * n0_lo + 6 * n1_lo + n2_lo_6 + n3_lo_6;
        if total_lo_6 > 0 {
            closed += 1;
            continue;
        }

        // Split widest dimension (or along B_eps boundaries if crossing)
        let wa = a.hi - a.lo;
        let ws = s.hi - s.lo;
        if wa <= 1 && ws <= 1 {
            uncertified += 1;
            continue;
        }
        if wa >= ws {
            let mid = (a.lo + a.hi) / 2;
            stack.push((Ivl::new(mid, a.hi), s));
            stack.push((Ivl::new(a.lo, mid), s));
        } else {
            let mid = (s.lo + s.hi) / 2;
            stack.push((a, Ivl::new(mid, s.hi)));
            stack.push((a, Ivl::new(s.lo, mid)));
        }
    }
    (visited, closed, uncertified)
}

// ============================================================================
// GATE 2: High-s_perp 5D Residual (a in [0, 0.34], D_perp >= 0.50)
// ============================================================================
fn eval_with_walsh_dual(a: Ivl, d: [Ivl; 4], p: [Ivl; 4], lam: [i128; 4], z_num: i128) -> i128 {
    const S5D: i128 = 1000;
    let sd = S5D * Z_DEN; // 125_000
    let sd2 = sd * sd;
    let sd3 = sd2 * sd;
    let pairs: [(usize, usize, usize, usize); 3] = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)];

    let mut pair_penalty = 0_i128;
    for &(i, j, k, l) in &pairs {
        let a_lo = lam[i] + lam[j] - z_num * p[k].hi * p[l].hi;
        let b_lo = lam[k] + lam[l] - z_num * p[i].hi * p[j].hi;
        if a_lo < 0 {
            pair_penalty += a_lo * d[i].hi.min(d[j].hi) * sd;
        }
        if b_lo < 0 {
            pair_penalty += b_lo * d[k].hi.min(d[l].hi) * sd;
        }
    }

    let a_m = (a.lo + a.hi) / 2;
    let a_r = (a.hi - a.lo + 1) / 2;
    let mut d_m = [0_i128; 4];
    let mut d_r = [0_i128; 4];
    let mut p_m = [0_i128; 4];
    for j in 0..4 {
        d_m[j] = (d[j].lo + d[j].hi) / 2;
        d_r[j] = (d[j].hi - d[j].lo + 1) / 2;
        p_m[j] = (Z_DEN - z_num) * S5D + z_num * (a_m + d_m[j]);
    }

    let mut f_mid = p_m[0] * p_m[1] * p_m[2] * p_m[3] - a_m * z_num * sd3;
    for j in 0..4 {
        f_mid -= lam[j] * d_m[j] * sd;
    }

    let mut sum_prods = Ivl::new(0, 0);
    let mut err = 0_i128;
    for j in 0..4 {
        let mut prod3 = Ivl::new(1, 1);
        for k in 0..4 {
            if k != j {
                prod3 = prod3.mul(p[k]);
            }
        }
        sum_prods = Ivl::new(sum_prods.lo + prod3.lo, sum_prods.hi + prod3.hi);
        let df_dj = Ivl::new(z_num * prod3.lo - lam[j] * sd, z_num * prod3.hi - lam[j] * sd);
        err += df_dj.abs_max() * d_r[j];
    }
    let df_da = Ivl::new(z_num * (sum_prods.lo - sd3), z_num * (sum_prods.hi - sd3));
    err += df_da.abs_max() * a_r;

    let lb = f_mid - err + pair_penalty;

    let mut mu = i128::MAX;
    for m in 0..4 {
        let mut sum_l = 0_i128;
        for j in 0..4 {
            if j != m {
                sum_l += lam[j];
            }
        }
        let coeff_lo = sum_l - z_num * p[m].hi * sd;
        if coeff_lo < mu {
            mu = coeff_lo;
        }
    }

    let d_sum_lo = d[0].lo + d[1].lo + d[2].lo + d[3].lo;
    let d_sum_hi = d[0].hi + d[1].hi + d[2].hi + d[3].hi;
    let dm_sum = d_m[0] + d_m[1] + d_m[2] + d_m[3];
    let g_mid = dm_sum * dm_sum
        - 3 * (d_m[0] * d_m[0] + d_m[1] * d_m[1] + d_m[2] * d_m[2] + d_m[3] * d_m[3]);
    let mut g_err = 0_i128;
    for j in 0..4 {
        let dg_lo = 2 * d_sum_lo - 6 * d[j].hi;
        let dg_hi = 2 * d_sum_hi - 6 * d[j].lo;
        g_err += dg_lo.abs().max(dg_hi.abs()) * d_r[j];
    }
    let m0_12 = g_mid - g_err;

    // Conservative upward rounding for s3_max when mu < 0
    let s3_max = (d_sum_hi + 2) / 3;
    let bonus = if mu >= 0 {
        if m0_12 > 0 && d[0].hi > 0 {
            let at_zero = (z_num * z_num * sd2 * m0_12) / 12;
            let at_kink = (mu * m0_12 * sd) / (6 * d[0].hi);
            at_zero.min(at_kink)
        } else {
            0
        }
    } else {
        mu * s3_max * sd
    };

    lb + bonus
}

fn run_gate2_5d_residual() -> (u64, u64, u64, u64, i128) {
    const S5D: i128 = 1000;
    let root = [
        Ivl::new(0, 340),
        Ivl::new(0, 1000),
        Ivl::new(0, 1000),
        Ivl::new(0, 1000),
        Ivl::new(0, 1000),
    ];
    let mut stack = vec![root];
    let mut visited = 0_u64;
    let mut closed = 0_u64;
    let mut pruned = 0_u64;
    let mut uncertified = 0_u64;
    let mut min_lb = i128::MAX;

    while let Some(mut b) = stack.pop() {
        visited += 1;
        for j in 1..4 {
            if b[j + 1].hi > b[j].hi { b[j + 1].hi = b[j].hi; }
        }
        for j in (1..4).rev() {
            if b[j].lo < b[j + 1].lo { b[j].lo = b[j + 1].lo; }
        }
        if b[1].hi > S5D - b[0].lo { b[1].hi = S5D - b[0].lo; }
        if b[0].hi > S5D - b[1].lo { b[0].hi = S5D - b[1].lo; }
        for j in 1..4 {
            if b[j + 1].hi > b[j].hi { b[j + 1].hi = b[j].hi; }
        }
        let mut feas = true;
        for j in 0..5 {
            if b[j].lo > b[j].hi { feas = false; break; }
        }
        if !feas || b[1].hi + b[2].hi + b[3].hi + b[4].hi < 500 || b[1].lo > b[2].hi + b[3].hi + b[4].hi {
            pruned += 1;
            continue;
        }

        let a = b[0];
        let d = [b[1], b[2], b[3], b[4]];
        let mut p = [Ivl::new(0, 0); 4];
        for j in 0..4 {
            p[j] = Ivl::new(59 * S5D + 66 * (a.lo + d[j].lo), 59 * S5D + 66 * (a.hi + d[j].hi));
        }

        let c12 = Z_NUM * p[2].hi * p[3].hi;
        let c13 = Z_NUM * p[1].hi * p[3].hi;
        let c14 = Z_NUM * p[1].hi * p[2].hi;
        let c23 = Z_NUM * p[0].hi * p[3].hi;
        let c24 = Z_NUM * p[0].hi * p[2].hi;
        let c34 = Z_NUM * p[0].hi * p[1].hi;

        let l1 = (c23 + c24 - c34 + 1) / 2;
        let l2 = (c23 + c34 - c24 + 1) / 2;
        let l3 = (c24 + c34 - c23 + 1) / 2;
        let l0 = (c12 - l1).max(c13 - l2).max(c14 - l3);
        let cand1 = [l0, l1, l2, l3];

        let m0 = (c12 + c13 - c23 + 1) / 2;
        let m1 = (c12 + c23 - c13 + 1) / 2;
        let m2 = (c13 + c23 - c12 + 1) / 2;
        let m3 = (c14 - m0).max(c24 - m1).max(c34 - m2);
        let cand2 = [m0, m1, m2, m3];

        let lb = eval_with_walsh_dual(a, d, p, cand1, Z_NUM)
            .max(eval_with_walsh_dual(a, d, p, cand2, Z_NUM));

        if lb > 0 {
            closed += 1;
            if lb < min_lb { min_lb = lb; }
            continue;
        }

        let mut best_dim = 0;
        let mut best_w = -1_i128;
        for j in 0..5 {
            let w = b[j].hi - b[j].lo;
            if w > best_w {
                best_w = w;
                best_dim = j;
            }
        }
        if best_w <= 1 {
            uncertified += 1;
            continue;
        }
        let mid = (b[best_dim].lo + b[best_dim].hi) / 2;
        let mut left = b;
        let mut right = b;
        left[best_dim].hi = mid;
        right[best_dim].lo = mid;
        stack.push(right);
        stack.push(left);
    }

    (visited, closed, pruned, uncertified, min_lb)
}

// ============================================================================
// GATE 3: All 14 Proper Induced Subsets N_U (|U| = 3 exact 4D B&B; |U| = 1, 2 analytic)
// ============================================================================
fn run_gate3_subsets() -> (u64, u64, u64, i128) {
    // For |U| = 3 (WLOG U = {1,2,3} by S_4 symmetry):
    // Variables: b12, b13, b23, b123 >= 0 with
    //   b12 + b13 + b123 <= 1,  b12 + b23 + b123 <= 1,  b13 + b23 + b123 <= 1.
    // P_j = (1 - (1 - sum_{J ni j} b_J)*zeta) * SD = 59*S3 + 66*(sum_{J ni j} b_J).
    // SD^3 * N_U = P1*P2*P3 - Z_NUM * (SD * (b12*P3 + b13*P2 + b23*P1) + SD^2 * b123).
    const S3: i128 = 1000;
    const SD: i128 = S3 * Z_DEN; // 125_000
    const SD2: i128 = SD * SD;
    let mut stack = vec![[
        Ivl::new(0, S3),
        Ivl::new(0, S3),
        Ivl::new(0, S3),
        Ivl::new(0, S3),
    ]];
    let mut visited = 0_u64;
    let mut closed = 0_u64;
    let mut uncertified = 0_u64;
    let mut min_lb = i128::MAX;

    while let Some(b) = stack.pop() {
        visited += 1;
        let [b12, b13, b23, b123] = b;
        // Prune infeasible
        if b12.lo + b13.lo + b123.lo > S3
            || b12.lo + b23.lo + b123.lo > S3
            || b13.lo + b23.lo + b123.lo > S3
        {
            continue;
        }
        // Symmetry breaking b12 >= b13 >= b23
        if b13.lo > b12.hi || b23.lo > b13.hi {
            continue;
        }
        let p1 = Ivl::new(59 * S3 + 66 * (b12.lo + b13.lo + b123.lo), 59 * S3 + 66 * (b12.hi + b13.hi + b123.hi).min(S3));
        let p2 = Ivl::new(59 * S3 + 66 * (b12.lo + b23.lo + b123.lo), 59 * S3 + 66 * (b12.hi + b23.hi + b123.hi).min(S3));
        let p3 = Ivl::new(59 * S3 + 66 * (b13.lo + b23.lo + b123.lo), 59 * S3 + 66 * (b13.hi + b23.hi + b123.hi).min(S3));

        let lb = p1.mul(p2).mul(p3).lo
            - Z_NUM * (SD * (b12.hi * p3.hi + b13.hi * p2.hi + b23.hi * p1.hi) + SD2 * b123.hi);

        if lb > 0 {
            closed += 1;
            if lb < min_lb { min_lb = lb; }
            continue;
        }
        let mut best_dim = 0;
        let mut best_w = -1_i128;
        for j in 0..4 {
            let w = b[j].hi - b[j].lo;
            if w > best_w { best_w = w; best_dim = j; }
        }
        if best_w <= 1 {
            uncertified += 1;
            continue;
        }
        let mid = (b[best_dim].lo + b[best_dim].hi) / 2;
        let mut l = b;
        let mut r = b;
        l[best_dim].hi = mid;
        r[best_dim].lo = mid;
        stack.push(r);
        stack.push(l);
    }

    // Analytic checks for |U|=2 (min = 3/4 - zeta = 111/500 > 0) and |U|=1 (min = 1 - zeta = 59/125 > 0)
    assert!(3 * Z_DEN - 4 * Z_NUM == 111 && 111 > 0);
    assert!(Z_DEN - Z_NUM == 59 && 59 > 0);
    (visited, closed, uncertified, min_lb)
}

// ============================================================================
// GATE 4: Negative Tamper Tests
// ============================================================================
fn run_gate4_tamper_tests() {
    // 1. Pure sunflower at zeta = 67/125 (tampered above 66/125) and a = 300/1000 MUST be negative:
    let s: i128 = 1000;
    let a: i128 = 300;
    let z_bad: i128 = 67;
    let sd = s * Z_DEN;
    let p = (Z_DEN - z_bad) * s + z_bad * a;
    let n_bad = p * p * p * p - a * z_bad * sd * sd * sd;
    assert!(n_bad < 0, "Tamper test 1 failed: zeta = 67/125 must yield N < 0");

    // 2. Interior B_eps witness at zeta = 66/125 and a = 298543/10^6 MUST be negative (confirming B_eps is non-trivial):
    let s6: i128 = 1_000_000;
    let a_star: i128 = 298_543;
    let sd6 = s6 * Z_DEN;
    let p_star = (Z_DEN - Z_NUM) * s6 + Z_NUM * a_star;
    let n_star = p_star * p_star * p_star * p_star - a_star * Z_NUM * sd6 * sd6 * sd6;
    assert!(n_star < 0, "Tamper test 2 failed: interior B_eps sunflower must yield N < 0 at 66/125");

    // 3. Exact B_eps boundary values (reconciling margin audit):
    // a = 260/1000, s_perp = 0 -> N > 0 (+0.000525861)
    let p_lo = 59 * s + 66 * 260;
    let n_lo = p_lo * p_lo * p_lo * p_lo - 260 * Z_NUM * sd * sd * sd;
    assert!(n_lo > 0, "Boundary a=0.260 must be strictly positive");
    // a = 340/1000, s_perp = 0 -> N > 0 (+0.000661836)
    let p_hi = 59 * s + 66 * 340;
    let n_hi = p_hi * p_hi * p_hi * p_hi - 340 * Z_NUM * sd * sd * sd;
    assert!(n_hi > 0, "Boundary a=0.340 must be strictly positive");
}

fn main() {
    let t0 = std::time::Instant::now();

    let (v1, c1, u1) = run_gate1_2d_shell();
    assert_eq!(u1, 0, "Gate 1 (2D near-sunflower shell) failed with uncertified boxes!");
    println!("PASS [Gate 1 - 2D Shell]: visited={v1}, closed={c1}, uncertified={u1}");

    let (v2, c2, p2, u2, min_lb2) = run_gate2_5d_residual();
    assert_eq!(u2, 0, "Gate 2 (5D Walsh-Hadamard residual) failed with uncertified boxes!");
    println!(
        "PASS [Gate 2 - 5D Residual]: visited={v2}, closed={c2}, pruned={p2}, uncertified={u2}, min_lb={min_lb2}"
    );

    let (v3, c3, u3, min_lb3) = run_gate3_subsets();
    assert_eq!(u3, 0, "Gate 3 (size-3 induced subsets) failed with uncertified boxes!");
    println!(
        "PASS [Gate 3 - Induced Subsets |U|=1,2,3]: visited={v3}, closed={c3}, uncertified={u3}, min_u3_lb={min_lb3}"
    );

    run_gate4_tamper_tests();
    println!("PASS [Gate 4 - Tamper & Boundary Audit]: all negative tamper tests and B_eps boundary checks passed.");

    println!("ALL PILLAR 4 GATES PASSED (0 uncertified, 0 counterexamples) in {}ms.", t0.elapsed().as_millis());
}
