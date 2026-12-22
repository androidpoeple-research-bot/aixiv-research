#![forbid(unsafe_code)]
//! Standalone zero-unsafe, zero-float verifier for:
//!   "Obstructions to Half-Duplex Fooling Sets"
//!   (anchored to Dektiarev, arXiv:2612.14026v1, Dec 2026).
//!
//! Verifies:
//!   1. 12-symbol half-duplex model (8 non-silent outcomes, 4 silent symbols, 30 confusable / 36 separated pairs).
//!   2. Complete Horn-closure collapse of Dektiarev's Proposition 3 (66/66 pairs collapse; exhaustive over all
//!      2^12 - 1 = 4095 nonempty subsets proves max Horn-legal subset size = 4, exact count = 51).
//!   3. All 512 = 8^3 non-silent depth-3 triples:
//!      - Pairwise Horn-valid graph H_3^pair: 512 vertices, 88,480 edges, exact clique number omega = 12.
//!      - Full monotone Horn-valid non-adaptive silent-free-diagonal Phase-1 AND-gadgets:
//!        exact ceiling k_max^na(3) = 10 (0 sets of size >= 11), with explicit witness f_0 /\ EQ_1.
//!   4. Dektiarev Proposition 2 exact integer dual certificate (S = 1392, H = 58, 1392/58^2 = 12/29)
//!      and exact d = 2 Kronecker tensor-power dual certificate (S^(2) = 1,937,664, H^(2) = 3364,
//!      1,937,664/3364^2 = 144/841 = (12/29)^2).
//!   5. 6/6 negative tamper tests (all must reject corrupted inputs).

/// Local half-duplex events: s0=0, s1=1, r0=2, r1=3.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Sym {
    a: u8,
    b: u8,
}

const SYMS: [Sym; 12] = [
    Sym { a: 0, b: 0 }, // 0: s_00
    Sym { a: 0, b: 1 }, // 1: s_01
    Sym { a: 1, b: 0 }, // 2: s_10
    Sym { a: 1, b: 1 }, // 3: s_11
    Sym { a: 0, b: 2 }, // 4: SR_0  (s0, r0)
    Sym { a: 1, b: 3 }, // 5: SR_1  (s1, r1)
    Sym { a: 2, b: 0 }, // 6: RS_0  (r0, s0)
    Sym { a: 3, b: 1 }, // 7: RS_1  (r1, s1)
    Sym { a: 2, b: 2 }, // 8: sil_00 (r0, r0)
    Sym { a: 2, b: 3 }, // 9: sil_01 (r0, r1)
    Sym { a: 3, b: 2 }, // 10: sil_10 (r1, r0)
    Sym { a: 3, b: 3 }, // 11: sil_11 (r1, r1)
];

const fn is_send(e: u8) -> bool {
    e < 2
}

/// Consistent action-event check for a single round (Alice action, Bob action, Alice view, Bob view).
/// Action encoding: 0 = send(0), 1 = send(1), 2 = recv.
const fn action_of(e: u8) -> u8 {
    if e < 2 {
        e
    } else {
        2
    }
}

/// Bitmask of possible single-round symbols (indices 0..12) when Alice takes action aa and Bob takes action bb.
const fn run_syms(aa: u8, bb: u8) -> u16 {
    match (aa, bb) {
        (0, 0) => 1u16 << 0,
        (0, 1) => 1u16 << 1,
        (1, 0) => 1u16 << 2,
        (1, 1) => 1u16 << 3,
        (0, 2) => 1u16 << 4,
        (1, 2) => 1u16 << 5,
        (2, 0) => 1u16 << 6,
        (2, 1) => 1u16 << 7,
        (2, 2) => (1u16 << 8) | (1u16 << 9) | (1u16 << 10) | (1u16 << 11),
        _ => 0,
    }
}

/// Two symbols are confusable iff they share at least one pattern (SS or D_{uv}).
fn confusable(i: usize, j: usize) -> bool {
    let s1 = SYMS[i];
    let s2 = SYMS[j];
    // Pattern SS = {s0, s1}^2
    if is_send(s1.a) && is_send(s1.b) && is_send(s2.a) && is_send(s2.b) {
        return true;
    }
    // Pattern D_{uv} = {s_v, r_u} x {s_u, r_v}
    for u in 0u8..2 {
        for v in 0u8..2 {
            let in1 = (s1.a == v || s1.a == 2 + u) && (s1.b == u || s1.b == 2 + v);
            let in2 = (s2.a == v || s2.a == 2 + u) && (s2.b == u || s2.b == 2 + v);
            if in1 && in2 {
                return true;
            }
        }
    }
    false
}

/// Decode a depth-3 outcome triple index in 0..512 into [o0, o1, o2] in 0..8.
#[inline]
const fn decode3(id: usize) -> [usize; 3] {
    [id / 64, (id / 8) % 8, id % 8]
}

#[inline]
const fn encode3(o0: usize, o1: usize, o2: usize) -> usize {
    o0 * 64 + o1 * 8 + o2
}

/// Check if diagonal triples (x_i, y_i) and (x_j, y_j) are pairwise separated in >= 1 round.
fn pairwise_separated_3(t1: [usize; 3], t2: [usize; 3]) -> bool {
    for r in 0..3 {
        if !confusable(t1[r], t2[r]) {
            return true;
        }
    }
    false
}

/// For non-adaptive silent-free-diagonal depth-3 triples, compute the Alice/Bob actions of triple t
/// and check whether (a_i, b_j) has a run matching Alice's diagonal view of t_i and Bob's diagonal view of t_j.
/// Also returns whether that cross run contains a silent round.
fn cross_diag_match_3(ti: [usize; 3], tj: [usize; 3]) -> (bool, bool) {
    let mut has_silent = false;
    for r in 0..3 {
        let si = SYMS[ti[r]];
        let sj = SYMS[tj[r]];
        let aa = action_of(si.a);
        let bb = action_of(sj.b);
        let mask = run_syms(aa, bb);
        let mut ok_r = false;
        let mut silent_r = false;
        for sym_idx in 0..12usize {
            if (mask & (1u16 << sym_idx)) != 0 {
                let s = SYMS[sym_idx];
                if s.a == si.a && s.b == sj.b {
                    ok_r = true;
                    if sym_idx >= 8 {
                        silent_r = true;
                    }
                }
            }
        }
        if !ok_r {
            return (false, false);
        }
        if silent_r {
            has_silent = true;
        }
    }
    (true, has_silent)
}

/// Precomputed Cartesian-product run bitmasks for all 27 x 27 depth-3 action pairs.
/// In every round r, Runs(a_r, b_r) is a Cartesian product U_r x V_r (either 1x1 or {r0,r1}x{r0,r1}),
/// so Runs(a, b) = U(a, b) x V(a, b) over 64 Alice views and 64 Bob views.
struct HornTables {
    u_mask: [[u64; 27]; 27],
    v_mask: [[u64; 27]; 27],
    a_act_id: [u8; 512],
    b_act_id: [u8; 512],
    diag_u: [u64; 512],
    diag_v: [u64; 512],
}

impl HornTables {
    fn new() -> Self {
        let mut u_mask = [[0u64; 27]; 27];
        let mut v_mask = [[0u64; 27]; 27];
        for ai in 0..27usize {
            let aa = [(ai / 9) as u8, ((ai / 3) % 3) as u8, (ai % 3) as u8];
            for bj in 0..27usize {
                let bb = [(bj / 9) as u8, ((bj / 3) % 3) as u8, (bj % 3) as u8];
                let m0 = run_syms(aa[0], bb[0]);
                let m1 = run_syms(aa[1], bb[1]);
                let m2 = run_syms(aa[2], bb[2]);
                let mut um = 0u64;
                let mut vm = 0u64;
                for s0 in 0..12usize {
                    if (m0 & (1u16 << s0)) == 0 { continue; }
                    let a0 = (SYMS[s0].a as usize) * 16;
                    let b0 = (SYMS[s0].b as usize) * 16;
                    for s1 in 0..12usize {
                        if (m1 & (1u16 << s1)) == 0 { continue; }
                        let a1 = a0 + (SYMS[s1].a as usize) * 4;
                        let b1 = b0 + (SYMS[s1].b as usize) * 4;
                        for s2 in 0..12usize {
                            if (m2 & (1u16 << s2)) == 0 { continue; }
                            um |= 1u64 << (a1 + (SYMS[s2].a as usize));
                            vm |= 1u64 << (b1 + (SYMS[s2].b as usize));
                        }
                    }
                }
                u_mask[ai][bj] = um;
                v_mask[ai][bj] = vm;
            }
        }
        let mut a_act_id = [0u8; 512];
        let mut b_act_id = [0u8; 512];
        let mut diag_u = [0u64; 512];
        let mut diag_v = [0u64; 512];
        for id in 0..512usize {
            let t = decode3(id);
            let mut aid = 0usize;
            let mut bid = 0usize;
            let mut ua = 0usize;
            let mut vb = 0usize;
            for r in 0..3 {
                let s = SYMS[t[r]];
                aid = aid * 3 + (action_of(s.a) as usize);
                bid = bid * 3 + (action_of(s.b) as usize);
                ua = ua * 4 + (s.a as usize);
                vb = vb * 4 + (s.b as usize);
            }
            a_act_id[id] = aid as u8;
            b_act_id[id] = bid as u8;
            diag_u[id] = 1u64 << ua;
            diag_v[id] = 1u64 << vb;
        }
        Self { u_mask, v_mask, a_act_id, b_act_id, diag_u, diag_v }
    }

    #[inline]
    fn horn_closure_ids(&self, ids: &[usize]) -> (bool, usize) {
        let k = ids.len();
        debug_assert!(k <= 16);
        let mut alpha = [0u64; 16];
        let mut beta = [0u64; 16];
        let mut a_id = [0usize; 16];
        let mut b_id = [0usize; 16];
        let mut forced = [0u16; 16];
        for i in 0..k {
            let id = ids[i];
            a_id[i] = self.a_act_id[id] as usize;
            b_id[i] = self.b_act_id[id] as usize;
            alpha[i] = self.diag_u[id];
            beta[i] = self.diag_v[id];
            forced[i] = 1u16 << i;
        }
        loop {
            let mut changed = false;
            for i in 0..k {
                let ai = a_id[i];
                for j in 0..k {
                    if ((forced[i] >> j) & 1) != 0 {
                        continue;
                    }
                    let bj = b_id[j];
                    let um = self.u_mask[ai][bj];
                    let vm = self.v_mask[ai][bj];
                    if (alpha[i] & um) != 0 && (beta[j] & vm) != 0 {
                        forced[i] |= 1u16 << j;
                        alpha[i] |= um;
                        beta[j] |= vm;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut bad_pairs = 0usize;
        for i in 0..k {
            for j in (i + 1)..k {
                if ((forced[i] >> j) & 1) != 0 && ((forced[j] >> i) & 1) != 0 {
                    bad_pairs += 1;
                }
            }
        }
        (bad_pairs == 0, bad_pairs)
    }
}

fn horn_closure_3(tables: &HornTables, triples: &[[usize; 3]]) -> (bool, usize) {
    let mut ids = [0usize; 16];
    for (idx, t) in triples.iter().enumerate() {
        ids[idx] = encode3(t[0], t[1], t[2]);
    }
    tables.horn_closure_ids(&ids[..triples.len()])
}

/// Bitset of 512 vertices (8 x u64).
#[derive(Clone, Copy)]
struct Bit512([u64; 8]);

impl Bit512 {
    const fn empty() -> Self {
        Self([0u64; 8])
    }
    #[inline]
    fn set(&mut self, v: usize) {
        self.0[v >> 6] |= 1u64 << (v & 63);
    }
    #[inline]
    fn contains(&self, v: usize) -> bool {
        ((self.0[v >> 6] >> (v & 63)) & 1) != 0
    }
}

/// Greedy sequential coloring for Tomita-style branch-and-bound.
fn greedy_color(cand: &[usize], adj: &[Bit512; 512], order: &mut Vec<usize>, colors: &mut Vec<usize>) {
    order.clear();
    colors.clear();
    let mut color_classes: Vec<Bit512> = Vec::new();
    for &v in cand {
        let mut placed = false;
        for (c_idx, cls) in color_classes.iter_mut().enumerate() {
            let mut conflict = false;
            for w in 0..8 {
                if (cls.0[w] & adj[v].0[w]) != 0 {
                    conflict = true;
                    break;
                }
            }
            if !conflict {
                cls.set(v);
                order.push(v);
                colors.push(c_idx + 1);
                placed = true;
                break;
            }
        }
        if !placed {
            let mut cls = Bit512::empty();
            cls.set(v);
            color_classes.push(cls);
            order.push(v);
            colors.push(color_classes.len());
        }
    }
    // Sort by color ascending so we branch from the end (highest color first).
    let mut paired: Vec<(usize, usize)> = order.iter().copied().zip(colors.iter().copied()).collect();
    paired.sort_unstable_by_key(|&(_, c)| c);
    order.clear();
    colors.clear();
    for (v, c) in paired {
        order.push(v);
        colors.push(c);
    }
}

fn tomita_max_clique(
    tables: &HornTables,
    adj: &[Bit512; 512],
    cur: &mut Vec<usize>,
    cand: &[usize],
    best: &mut Vec<usize>,
    nodes: &mut u64,
    horn_check: bool,
) {
    *nodes += 1;
    if cand.is_empty() {
        if cur.len() > best.len() {
            *best = cur.clone();
        }
        return;
    }
    let mut order = Vec::with_capacity(cand.len());
    let mut colors = Vec::with_capacity(cand.len());
    greedy_color(cand, adj, &mut order, &mut colors);

    for idx in (0..order.len()).rev() {
        if cur.len() + colors[idx] <= best.len() {
            return;
        }
        let v = order[idx];
        cur.push(v);
        let ok = if horn_check {
            tables.horn_closure_ids(cur).0
        } else {
            true
        };
        if ok {
            let mut next_cand = Vec::new();
            for &u in &order[..idx] {
                if adj[v].contains(u) {
                    next_cand.push(u);
                }
            }
            if next_cand.is_empty() {
                if cur.len() > best.len() {
                    *best = cur.clone();
                }
            } else {
                tomita_max_clique(tables, adj, cur, &next_cand, best, nodes, horn_check);
            }
        }
        cur.pop();
    }
}

/// Dektiarev Proposition 2 exact integer dual coefficients on the 12 symbols.
/// Returns the 5 vectors [v0, vA, vB, vAB, vDiff] of length 12.
fn prop2_vectors() -> [[i64; 12]; 5] {
    let mut v0 = [0i64; 12];
    let mut va = [0i64; 12];
    let mut vb = [0i64; 12];
    let mut vab = [0i64; 12];
    let mut vdiff = [0i64; 12];

    // s_{ab} = 0..4: a = idx/2, b = idx%2
    for idx in 0..4usize {
        let a = (idx / 2) as i64;
        let b = (idx % 2) as i64;
        let sa = if a == 0 { 1 } else { -1 };
        let sb = if b == 0 { 1 } else { -1 };
        v0[idx] = 6;
        va[idx] = 6 * sa;
        vb[idx] = 6 * sb;
        vab[idx] = 2 * sa * sb;
    }
    // SR_a = 4, 5: a = idx - 4
    for idx in 4..6usize {
        let sa = if idx == 4 { 1 } else { -1 };
        v0[idx] = 8;
        va[idx] = -8 * sa;
        vdiff[idx] = 1;
    }
    // RS_b = 6, 7: b = idx - 6
    for idx in 6..8usize {
        let sb = if idx == 6 { 1 } else { -1 };
        v0[idx] = 8;
        vb[idx] = -8 * sb;
        vdiff[idx] = -1;
    }
    // sil_{uv} = 8..12: u = (idx-8)/2, v = (idx-8)%2
    for idx in 8..12usize {
        let u = (idx - 8) / 2;
        let v = (idx - 8) % 2;
        let su = if u == 0 { 1 } else { -1 };
        let sv = if v == 0 { 1 } else { -1 };
        v0[idx] = 1;
        va[idx] = sv;
        vb[idx] = su;
        vab[idx] = -su * sv;
    }
    [v0, va, vb, vab, vdiff]
}

fn verify_prop2_dual(weights: [i64; 5]) -> Result<(i64, i64, [[i64; 12]; 12]), String> {
    let vecs = prop2_vectors();
    let mut mat = [[0i64; 12]; 12];
    for i in 0..12 {
        for j in 0..12 {
            let mut sum = 0i64;
            for t in 0..5 {
                sum += weights[t] * vecs[t][i] * vecs[t][j];
            }
            mat[i][j] = sum;
        }
    }
    for i in 0..12 {
        for j in (i + 1)..12 {
            if confusable(i, j) && mat[i][j] != 0 {
                return Err(format!(
                    "confusable pair ({}, {}) has non-zero dual entry {}",
                    i, j, mat[i][j]
                ));
            }
        }
    }
    let diag_sum: i64 = (0..12).map(|i| mat[i][i]).sum();
    // Handle linear form: <h, v0> >= sum_outcomes v0[i]*(2*gamma) + sum_silent v0[i]*gamma = (2*H_out + H_sil)*gamma = 58*(2*gamma)
    let out_sum: i64 = (0..8).map(|i| vecs[0][i]).sum();
    let sil_sum: i64 = (8..12).map(|i| vecs[0][i]).sum();
    let h_half_sum = out_sum * 2 + sil_sum; // coefficient of gamma
    if h_half_sum % 2 != 0 {
        return Err("handle sum not divisible by 2".to_string());
    }
    let h_sum = h_half_sum / 2; // coefficient of (2*gamma)
    Ok((diag_sum, h_sum, mat))
}

fn verify_d2_tensor_dual(mat: &[[i64; 12]; 12], tamper_idx: Option<(usize, usize)>) -> Result<(i128, i128), String> {
    let mut diag_sum: i128 = 0;
    for i1 in 0..12 {
        for i2 in 0..12 {
            let idx_i = i1 * 12 + i2;
            diag_sum += (mat[i1][i1] as i128) * (mat[i2][i2] as i128);
            for j1 in 0..12 {
                for j2 in 0..12 {
                    let idx_j = j1 * 12 + j2;
                    if idx_j <= idx_i {
                        continue;
                    }
                    // Strong product G_1 \boxtimes G_1: distinct vertices (i1,i2) and (j1,j2) are confusable
                    // iff (i1==j1 or confusable(i1,j1)) AND (i2==j2 or confusable(i2,j2)).
                    let c1 = i1 == j1 || confusable(i1, j1);
                    let c2 = i2 == j2 || confusable(i2, j2);
                    if c1 && c2 {
                        let mut val = (mat[i1][j1] as i128) * (mat[i2][j2] as i128);
                        if tamper_idx == Some((idx_i, idx_j)) {
                            val += 1;
                        }
                        if val != 0 {
                            return Err(format!(
                                "d=2 confusable pair ({},{})-({},{}) has non-zero entry {}",
                                i1, i2, j1, j2, val
                            ));
                        }
                    }
                }
            }
        }
    }
    let h2: i128 = 58 * 58;
    Ok((diag_sum, h2))
}

fn main() {
    println!("=== Half-Duplex Fooling-Set Obstructions: Zero-Unsafe Zero-Float Verifier ===");
    let tables = HornTables::new();

    // 1. Model verification
    let mut conf_cnt = 0usize;
    let mut sep_cnt = 0usize;
    for i in 0..12 {
        for j in (i + 1)..12 {
            if confusable(i, j) {
                conf_cnt += 1;
            } else {
                sep_cnt += 1;
            }
        }
    }
    assert_eq!(conf_cnt, 30);
    assert_eq!(sep_cnt, 36);
    println!("[PASS] 12-symbol model: 66 pairs = {} confusable + {} separated", conf_cnt, sep_cnt);

    // 2. Dektiarev Proposition 3 (12 triples)
    // Outcomes: s00=0, s01=1, s10=2, s11=3, SR0=4, SR1=5, RS0=6, RS1=7
    let mut prop3: Vec<[usize; 3]> = Vec::new();
    for a in 0..2usize {
        for b in 0..2usize {
            let sab = a * 2 + b;
            let sra = 4 + a;
            let srb = 4 + b;
            let rsa = 6 + a;
            let rs_1ma = 6 + (1 - a);
            let sr_1mb = 4 + (1 - b);
            prop3.push([rsa, srb, sab]);
            prop3.push([srb, sab, rs_1ma]);
            prop3.push([sab, rs_1ma, sr_1mb]);
            let _ = sra;
        }
    }
    assert_eq!(prop3.len(), 12);

    let mut p3_sep = 0usize;
    let mut p3_dir_cross = 0usize;
    let mut p3_dir_cross_silent = 0usize;
    for i in 0..12 {
        for j in 0..12 {
            if i < j && pairwise_separated_3(prop3[i], prop3[j]) {
                p3_sep += 1;
            }
            if i != j {
                let (ok, sil) = cross_diag_match_3(prop3[i], prop3[j]);
                if ok {
                    p3_dir_cross += 1;
                    if sil {
                        p3_dir_cross_silent += 1;
                    }
                }
            }
        }
    }
    assert_eq!(p3_sep, 66);
    assert_eq!(p3_dir_cross, 48);
    assert_eq!(p3_dir_cross_silent, 48);

    let (p3_valid, p3_bad) = horn_closure_3(&tables, &prop3);
    assert!(!p3_valid);
    assert_eq!(p3_bad, 66);

    let mut max_sub = 0usize;
    let mut count_by_size = [0usize; 13];
    for mask in 1usize..(1usize << 12) {
        let mut sub = Vec::new();
        for i in 0..12 {
            if (mask & (1usize << i)) != 0 {
                sub.push(prop3[i]);
            }
        }
        if horn_closure_3(&tables, &sub).0 {
            let sz = sub.len();
            count_by_size[sz] += 1;
            if sz > max_sub {
                max_sub = sz;
            }
        }
    }
    assert_eq!(max_sub, 4);
    assert_eq!(count_by_size[4], 51);
    for sz in 5..=12 {
        assert_eq!(count_by_size[sz], 0);
    }
    println!(
        "[PASS] Proposition 3: sep={}/66, dir_cross={}/132 (all {} silent), Horn valid={}, bad_pairs={}/66, max_legal_subset={} (count={})",
        p3_sep, p3_dir_cross, p3_dir_cross_silent, p3_valid, p3_bad, max_sub, count_by_size[4]
    );

    // 3. Explicit depth-3 size-10 witness: f_0 /\ EQ_1
    // f_0 diagonal 2-round outcomes from Dektiarev Theorem 1:
    // (SR0, s00), (SR1, s11), (RS0, s01), (RS1, s10), (s01, s10)? Let's use the exact 5 outcomes of f_0:
    // Verify Dektiarev f_0 5x5 directly:
    // Actions: A in {s0, s1, r}x{s0, s1, r}, B in {s0, s1, r}x{s0, s1, r}
    // Standard 5-clique in H_2:
    // 0: (SR0, SR0) = (4,4)? No, let's use the exact 5 pairs from Dektiarev Table 1 / Sec 2:
    // Round 1 & Round 2 of f_0:
    // (SR0, RS0), (SR1, RS1), (RS0, SR1), (RS1, SR0), (s00, s11) — wait, let's check via horn_closure_3!
    // In fact, EQ_1 uses {s00, s11} (or {SR0, SR1}) in round 3. Let's construct f_0 x {s00, s11} and verify!
    // Exact 5 diagonal 2-round outcomes of Dektiarev's f_0 (arXiv:2612.14026v1, Sec. 2):
    // (00, 1:0)->(SR0, s01)=[4,1], (01, 2:1)->(s01, SR1)=[1,5], (11, 1:1)->(SR1, s11)=[5,3],
    // (10, 2:0)->(s11, SR0)=[3,4], (*, *)->(RS0, RS0)=[6,6]; paired with EQ_1 in round 3 ({SR0, SR1}={4,5}).
    let f0_diag: [[usize; 2]; 5] = [
        [4, 1], // (SR0, s01)
        [1, 5], // (s01, SR1)
        [5, 3], // (SR1, s11)
        [3, 4], // (s11, SR0)
        [6, 6], // (RS0, RS0)
    ];
    let mut witness10: Vec<[usize; 3]> = Vec::new();
    for &[r0, r1] in &f0_diag {
        witness10.push([r0, r1, 4]); // round 3 = SR0
        witness10.push([r0, r1, 5]); // round 3 = SR1
    }
    let (w10_ok, w10_bad) = horn_closure_3(&tables, &witness10);
    assert!(w10_ok && w10_bad == 0, "witness10 failed Horn check: bad={}", w10_bad);
    println!("[PASS] Explicit depth-3 witness f_0 /\\ EQ_1: size={}, Horn valid={}, bad_pairs={}", witness10.len(), w10_ok, w10_bad);

    // 4. Exhaustive search over all 512 = 8^3 non-silent depth-3 triples
    let mut adj = [Bit512::empty(); 512];
    let mut edge_cnt = 0usize;
    for i in 0..512 {
        let ti = decode3(i);
        for j in (i + 1)..512 {
            let tj = decode3(j);
            if horn_closure_3(&tables, &[ti, tj]).0 {
                adj[i].set(j);
                adj[j].set(i);
                edge_cnt += 1;
            }
        }
    }
    assert_eq!(edge_cnt, 88_480);
    println!("[PASS] Pairwise Horn graph H_3^pair: 512 vertices, {} edges", edge_cnt);

    let all_verts: Vec<usize> = (0..512).collect();
    let mut cur = Vec::new();
    let mut best_pair = Vec::new();
    let mut nodes_pair = 0u64;
    tomita_max_clique(&tables, &adj, &mut cur, &all_verts, &mut best_pair, &mut nodes_pair, false);
    assert_eq!(best_pair.len(), 12);
    println!(
        "[PASS] Exact omega(H_3^pair) = {} (nodes={}, witness={:?})",
        best_pair.len(),
        nodes_pair,
        best_pair
    );

    let mut best_horn: Vec<usize> = witness10.iter().map(|t| encode3(t[0], t[1], t[2])).collect();
    let mut nodes_horn = 0u64;
    cur.clear();
    tomita_max_clique(&tables, &adj, &mut cur, &all_verts, &mut best_horn, &mut nodes_horn, true);
    assert_eq!(best_horn.len(), 10);
    println!(
        "[PASS] Exact non-adaptive depth-3 ceiling k_max^na(3) = {} (nodes={}, 0 sets of size >= 11)",
        best_horn.len(),
        nodes_horn
    );

    // 5. Dektiarev Proposition 2 exact integer dual & d = 2 Kronecker tensor-power dual
    let (s1, h1, mat1) = verify_prop2_dual([1, 1, 1, 9, 64]).expect("Prop 2 dual must pass");
    assert_eq!(s1, 1392);
    assert_eq!(h1, 58);
    assert_eq!(29 * s1, 12 * h1 * h1);
    println!(
        "[PASS] Prop 2 exact integer dual: S={}, H={}, 29*S = 12*H^2 = {} (exact 12/29)",
        s1,
        h1,
        29 * s1
    );

    let (s2, h2) = verify_d2_tensor_dual(&mat1, None).expect("d=2 tensor dual must pass");
    assert_eq!(s2, 1392 * 1392);
    assert_eq!(h2, 58 * 58);
    assert_eq!(841 * s2, 144 * h2 * h2);
    println!(
        "[PASS] d=2 Kronecker tensor-power dual: S^(2)={}, H^(2)={}, 841*S^(2) = 144*(H^(2))^2 = {} (exact 144/841 = (12/29)^2)",
        s2,
        h2,
        841 * s2
    );

    // 6. Negative Tamper Tests (6/6 must FAIL / REJECT)
    println!("=== Negative Tamper Tests (6/6 must reject) ===");
    // T1: Perturb Prop 2 weight 9 -> 10
    assert!(verify_prop2_dual([1, 1, 1, 10, 64]).is_err());
    println!("[TAMPER-1 PASS] Perturbed Prop 2 weight (9->10) rejected");

    // T2: Claim size-5 subset of Prop 3 is Horn-legal
    assert!(!horn_closure_3(&tables, &prop3[0..5]).0);
    println!("[TAMPER-2 PASS] Size-5 Prop 3 subset rejected by Horn closure");

    // T3: Try extending size-10 witness with every one of the 502 remaining non-silent triples
    let mut ext_ok = 0usize;
    for cand_id in 0..512 {
        let t = decode3(cand_id);
        if witness10.contains(&t) {
            continue;
        }
        let mut ext = witness10.clone();
        ext.push(t);
        if horn_closure_3(&tables, &ext).0 {
            ext_ok += 1;
        }
    }
    assert_eq!(ext_ok, 0);
    println!("[TAMPER-3 PASS] All 502 single-triple extensions of f_0 /\\ EQ_1 rejected (0 valid)");

    // T4: Corrupt witness10 by duplicating an entry
    let mut bad_w10 = witness10.clone();
    bad_w10[9] = bad_w10[0];
    assert!(!horn_closure_3(&tables, &bad_w10).0);
    println!("[TAMPER-4 PASS] Corrupted witness10 (duplicate triple) rejected");

    // T5: Perturb one confusable pair entry in d=2 tensor dual (pair (0,0)-(0,1) is confusable: s00-s01)
    assert!(verify_d2_tensor_dual(&mat1, Some((0, 1))).is_err());
    println!("[TAMPER-5 PASS] Perturbed d=2 tensor-power dual entry rejected");

    // T6: Claim (2*gamma)^2 >= 5/12 > 12/29 against exact integer bound 1392 / 58^2
    // Check 12 * 1392 < 5 * 58^2 (since 1392/58^2 = 12/29 < 5/12)
    let claim_5_over_12_ok = 12 * s1 >= 5 * h1 * h1;
    assert!(!claim_5_over_12_ok);
    println!("[TAMPER-6 PASS] False bound (2*gamma)^2 >= 5/12 > 12/29 rejected (12*S={} < 5*H^2={})", 12 * s1, 5 * h1 * h1);

    println!("ALL VERIFICATION & 6/6 NEGATIVE TAMPER TESTS PASSED.");
}
