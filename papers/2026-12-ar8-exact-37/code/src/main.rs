#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::process;
use std::time::{Duration, Instant};

const R: usize = 8;
const FULL_MASK: usize = (1usize << R) - 1; // 255
const N: usize = (1usize << (R - 1)) - 1; // 127

#[inline]
fn min_sz(v: usize) -> usize {
    let s = v.count_ones() as usize;
    s.min(R - s)
}

#[inline]
fn triple_third(u: usize, v: usize) -> Option<usize> {
    if (u & v) == 0 {
        Some(u | v)
    } else if (u & v) == u {
        Some(v ^ u)
    } else if (u & v) == v {
        Some(u ^ v)
    } else {
        None
    }
}

#[inline]
fn canon(mask: usize) -> usize {
    let top = 1usize << (R - 1);
    if (mask & top) != 0 {
        FULL_MASK ^ mask
    } else {
        mask
    }
}

#[inline]
fn r3_forbids_r4(a: u8, b: u8, include_subset: bool) -> bool {
    if include_subset {
        (a & b) == 0 || (a & b) == a
    } else {
        (a & b) == 0
    }
}

fn build_s3_s4() -> (Vec<u8>, Vec<u8>) {
    let mut s3: Vec<u8> = Vec::with_capacity(56);
    for a in 0..R {
        for b in (a + 1)..R {
            for c in (b + 1)..R {
                s3.push((1u8 << a) | (1u8 << b) | (1u8 << c));
            }
        }
    }
    let mut s4: Vec<u8> = Vec::with_capacity(35);
    for a in 0..(R - 1) {
        for b in (a + 1)..(R - 1) {
            for c in (b + 1)..(R - 1) {
                for d in (c + 1)..(R - 1) {
                    s4.push((1u8 << a) | (1u8 << b) | (1u8 << c) | (1u8 << d));
                }
            }
        }
    }
    (s3, s4)
}

fn build_biregular_incidence(
    s3: &[u8],
    s4: &[u8],
    include_subset: bool,
    enable_forb: bool,
) -> ([u64; 56], [u64; 56], Result<(), String>) {
    let mut adj3 = [0u64; 56];
    for i in 0..56 {
        for j in 0..56 {
            if i != j && (s3[i] & s3[j]) != 0 {
                adj3[i] |= 1u64 << j;
            }
        }
    }
    let mut forb = [0u64; 56];
    let mut col_deg = [0usize; 35];
    let mut err: Option<String> = None;

    for i in 0..56 {
        let a = s3[i];
        let mut m = 0u64;
        if enable_forb {
            for j in 0..35 {
                let b = s4[j];
                if r3_forbids_r4(a, b, include_subset) {
                    m |= 1u64 << j;
                    col_deg[j] += 1;
                }
            }
        }
        if err.is_none() && m.count_ones() != 5 {
            err = Some(format!(
                "Row regularity violation: |F(S3[{}])| = {} != 5",
                i,
                m.count_ones()
            ));
        }
        forb[i] = m;
    }

    if err.is_none() {
        for (j, &d) in col_deg.iter().enumerate() {
            if d != 8 {
                err = Some(format!(
                    "Column regularity violation: |F^-1(S4[{}])| = {} != 8",
                    j, d
                ));
                break;
            }
        }
    }

    let status = match err {
        Some(msg) => Err(msg),
        None => Ok(()),
    };
    (adj3, forb, status)
}

fn star_lower_bounds(s3: &[u8], forb: &[u64; 56]) -> [usize; 22] {
    // Colex-first edges on {1..7} maximize surviving triangles in G^c (Kruskal-Katona).
    // Taking the remaining k pairs unioned with {0} gives an explicit intersecting R3 of size k.
    let mut pairs_colex: Vec<(usize, usize)> = Vec::with_capacity(21);
    for b in 2..R {
        for a in 1..b {
            pairs_colex.push((a, b));
        }
    }
    assert_eq!(pairs_colex.len(), 21);

    let mut star_lb = [0usize; 22];
    for k in 0..=21 {
        let m = 21 - k;
        let mut union_forb = 0u64;
        for &(a, b) in &pairs_colex[m..] {
            let mask = (1u8 << 0) | (1u8 << a) | (1u8 << b);
            let idx = s3.iter().position(|&x| x == mask).expect("star triple in S3");
            union_forb |= forb[idx];
        }
        let realized_r4 = 35 - union_forb.count_ones() as usize;
        // Cross-check against Kruskal-Katona closed form C(x,3) + C(y,2)
        let mut x = 0usize;
        while (x + 1) * x / 2 <= m {
            x += 1;
        }
        let y = if x >= 1 { m - x * (x - 1) / 2 } else { 0 };
        let c3 = if x >= 3 {
            (x * (x - 1) * (x - 2)) / 6
        } else {
            0
        };
        let c2 = if y >= 2 { (y * (y - 1)) / 2 } else { 0 };
        let kk_tri = c3 + c2;
        assert_eq!(
            realized_r4, kk_tri,
            "Star colex family at k={} realized {} != KK {}",
            k, realized_r4, kk_tri
        );
        star_lb[k] = realized_r4;
    }
    star_lb
}

#[allow(clippy::too_many_arguments)]
fn exists_with_budget(
    adj3: &[u64; 56],
    forb: &[u64; 56],
    k: usize,
    cur_k: usize,
    cand: u64,
    cur_forb: u64,
    budget: u32,
    nodes: &mut u64,
) -> bool {
    *nodes += 1;
    if cur_k == k {
        return true;
    }
    let rem = k - cur_k;
    if (cand.count_ones() as usize) < rem {
        return false;
    }
    if cur_forb.count_ones() > budget {
        return false;
    }
    let mut fcand = 0u64;
    let mut tmp = cand;
    while tmp != 0 {
        let v = tmp.trailing_zeros() as usize;
        tmp &= tmp - 1;
        if (cur_forb | forb[v]).count_ones() <= budget {
            fcand |= 1u64 << v;
        }
    }
    if (fcand.count_ones() as usize) < rem {
        return false;
    }
    while fcand != 0 {
        if (fcand.count_ones() as usize) < rem {
            return false;
        }
        let mut best_v = 0usize;
        let mut best_score = (0u32, u32::MAX);
        let mut t2 = fcand;
        while t2 != 0 {
            let v = t2.trailing_zeros() as usize;
            t2 &= t2 - 1;
            let marg = (forb[v] & !cur_forb).count_ones();
            let deg = (adj3[v] & fcand).count_ones();
            if marg > best_score.0 || (marg == best_score.0 && deg < best_score.1) {
                best_score = (marg, deg);
                best_v = v;
            }
        }
        let v = best_v;
        fcand &= !(1u64 << v);
        let next_forb = cur_forb | forb[v];
        if next_forb.count_ones() <= budget
            && exists_with_budget(
                adj3,
                forb,
                k,
                cur_k + 1,
                fcand & adj3[v],
                next_forb,
                budget,
                nodes,
            )
        {
            return true;
        }
    }
    false
}

fn compute_exact_max_r4(
    s3: &[u8],
    adj3: &[u64; 56],
    forb: &[u64; 56],
    star_lb: &[usize; 22],
    use_symmetry: bool,
    k_limit: usize,
) -> ([usize; 22], u64) {
    let mut exact_max_r4 = [0usize; 22];
    exact_max_r4[0] = 35;
    let mut total_nodes = 0u64;

    let idx_012 = s3.iter().position(|&x| x == 0b0000_0111).unwrap();
    let idx_013 = s3.iter().position(|&x| x == 0b0000_1011).unwrap();
    let idx_034 = s3.iter().position(|&x| x == 0b0001_1001).unwrap();

    let mut lin_adj = [0u64; 56];
    for i in 0..56 {
        for j in 0..56 {
            if i != j && (s3[i] & s3[j]).count_ones() == 1 {
                lin_adj[i] |= 1u64 << j;
            }
        }
    }
    let mut linear_cand = 0u64;
    let mut tmp = adj3[idx_012];
    while tmp != 0 {
        let v = tmp.trailing_zeros() as usize;
        tmp &= tmp - 1;
        if (s3[idx_012] & s3[v]).count_ones() == 1 {
            linear_cand |= 1u64 << v;
        }
    }

    for k in 1..=k_limit {
        let mut cur_best_r4 = star_lb[k];
        while cur_best_r4 < 35 {
            let target_r4 = cur_best_r4 + 1;
            let budget = (35 - target_r4) as u32;
            let found = if !use_symmetry {
                let all56 = (1u64 << 56) - 1;
                exists_with_budget(adj3, forb, k, 0, all56, 0, budget, &mut total_nodes)
            } else if k == 1 {
                total_nodes += 1;
                forb[idx_012].count_ones() <= budget
            } else {
                let mut f = false;
                // Case A: at least one pair shares 2 elements -> WLOG {0,1,2} and {0,1,3}
                let f_a = forb[idx_012] | forb[idx_013];
                if f_a.count_ones() <= budget {
                    let c_a = adj3[idx_012] & adj3[idx_013];
                    f = exists_with_budget(adj3, forb, k, 2, c_a, f_a, budget, &mut total_nodes);
                }
                // Case B: linear intersecting family (every pair shares 1 element) -> WLOG {0,1,2} and {0,3,4}
                if !f {
                    let f_b = forb[idx_012] | forb[idx_034];
                    if f_b.count_ones() <= budget {
                        let c_b = linear_cand & lin_adj[idx_034];
                        f = exists_with_budget(
                            &lin_adj,
                            forb,
                            k,
                            2,
                            c_b,
                            f_b,
                            budget,
                            &mut total_nodes,
                        );
                    }
                }
                f
            };
            if found {
                cur_best_r4 = target_r4;
            } else {
                break;
            }
        }
        exact_max_r4[k] = cur_best_r4;
    }

    (exact_max_r4, total_nodes)
}

fn brute_force_max_r4_0_to_4(adj3: &[u64; 56], forb: &[u64; 56]) -> ([usize; 5], [u64; 5]) {
    let mut best_r4 = [0usize; 5];
    let mut counts = [0u64; 5];

    // k = 0
    best_r4[0] = 35;
    counts[0] = 1;

    // k = 1 (all 56 singletons, no symmetry breaking)
    let mut min_f1 = 36u32;
    for i1 in 0..56 {
        counts[1] += 1;
        min_f1 = min_f1.min(forb[i1].count_ones());
    }
    best_r4[1] = 35 - min_f1 as usize;

    // k = 2 (all intersecting pairs i1 < i2, no symmetry breaking)
    let mut min_f2 = 36u32;
    for i1 in 0..56 {
        let mut m2 = adj3[i1] >> (i1 + 1);
        while m2 != 0 {
            let off = m2.trailing_zeros() as usize;
            m2 &= m2 - 1;
            let i2 = i1 + 1 + off;
            counts[2] += 1;
            min_f2 = min_f2.min((forb[i1] | forb[i2]).count_ones());
        }
    }
    best_r4[2] = 35 - min_f2 as usize;

    // k = 3 (all intersecting triples i1 < i2 < i3, no symmetry breaking)
    let mut min_f3 = 36u32;
    for i1 in 0..56 {
        let mut m2 = adj3[i1] >> (i1 + 1);
        while m2 != 0 {
            let off2 = m2.trailing_zeros() as usize;
            m2 &= m2 - 1;
            let i2 = i1 + 1 + off2;
            let f12 = forb[i1] | forb[i2];
            let mut m3 = (adj3[i1] & adj3[i2]) >> (i2 + 1);
            while m3 != 0 {
                let off3 = m3.trailing_zeros() as usize;
                m3 &= m3 - 1;
                let i3 = i2 + 1 + off3;
                counts[3] += 1;
                min_f3 = min_f3.min((f12 | forb[i3]).count_ones());
            }
        }
    }
    best_r4[3] = 35 - min_f3 as usize;

    // k = 4 (all intersecting 4-families i1 < i2 < i3 < i4, no symmetry breaking)
    let mut min_f4 = 36u32;
    for i1 in 0..56 {
        let mut m2 = adj3[i1] >> (i1 + 1);
        while m2 != 0 {
            let off2 = m2.trailing_zeros() as usize;
            m2 &= m2 - 1;
            let i2 = i1 + 1 + off2;
            let f12 = forb[i1] | forb[i2];
            let a12 = adj3[i1] & adj3[i2];
            let mut m3 = a12 >> (i2 + 1);
            while m3 != 0 {
                let off3 = m3.trailing_zeros() as usize;
                m3 &= m3 - 1;
                let i3 = i2 + 1 + off3;
                let f123 = f12 | forb[i3];
                let mut m4 = (a12 & adj3[i3]) >> (i3 + 1);
                while m4 != 0 {
                    let off4 = m4.trailing_zeros() as usize;
                    m4 &= m4 - 1;
                    let i4 = i3 + 1 + off4;
                    counts[4] += 1;
                    min_f4 = min_f4.min((f123 | forb[i4]).count_ones());
                }
            }
        }
    }
    best_r4[4] = 35 - min_f4 as usize;

    (best_r4, counts)
}

fn witness_coloring_r8() -> Vec<usize> {
    let m = (R + 1) / 2; // 4
    let mut col = vec![0usize; FULL_MASK + 1];
    let mut next_c = 10usize;
    for s in 1..=N {
        let sz = s.count_ones() as usize;
        let c = if sz == m {
            let v = next_c;
            next_c += 1;
            v
        } else {
            let rem = sz % m;
            if rem == 2 { 1 } else { 0 }
        };
        col[s] = c;
        col[FULL_MASK ^ s] = c;
    }
    col
}

fn verify_complement_symmetry(col: &[usize]) -> Result<(), String> {
    if col.len() != FULL_MASK + 1 {
        return Err(format!("Invalid full coloring length: {}", col.len()));
    }
    for s in 1..FULL_MASK {
        let comp = FULL_MASK ^ s;
        if col[s] != col[comp] {
            return Err(format!(
                "Complement symmetry broken at s={:#010b}: col[s]={} != col[~s]={}",
                s, col[s], col[comp]
            ));
        }
    }
    Ok(())
}

fn verify_rpf_3part(col: &[usize]) -> Result<(usize, usize), String> {
    let mut checked = 0usize;
    for a in 1..=N {
        let mut b = (N ^ a) & N;
        while b > 0 {
            if a < b {
                let c = a | b;
                checked += 1;
                if col[a] != col[b] && col[a] != col[c] && col[b] != col[c] {
                    return Err(format!(
                        "Rainbow 3-partition: ({:#b}, {:#b}, {:#b}) -> colors ({}, {}, {})",
                        a, b, c, col[a], col[b], col[c]
                    ));
                }
            }
            b = (b - 1) & (N ^ a);
        }
    }
    let uniq: HashSet<usize> = col[1..FULL_MASK].iter().copied().collect();
    Ok((uniq.len(), checked))
}

fn verify_all_k_partitions(col: &[usize]) -> Result<(usize, usize, usize, usize, usize), String> {
    let mut total_parts = 0usize;
    let mut k1 = 0usize;
    let mut k2 = 0usize;
    let mut k3 = 0usize;
    let mut k_ge_3 = 0usize;

    let mut blocks = [0usize; R];
    fn rec(
        elem: usize,
        num_blocks: usize,
        blocks: &mut [usize; R],
        col: &[usize],
        total_parts: &mut usize,
        k1: &mut usize,
        k2: &mut usize,
        k3: &mut usize,
        k_ge_3: &mut usize,
    ) -> Result<(), String> {
        if elem == R {
            *total_parts += 1;
            match num_blocks {
                1 => *k1 += 1,
                2 => *k2 += 1,
                3 => *k3 += 1,
                _ => {}
            }
            if num_blocks >= 3 {
                *k_ge_3 += 1;
                let mut seen = [0usize; R];
                let mut distinct = 0usize;
                for &blk in &blocks[..num_blocks] {
                    let c = col[blk];
                    if !seen[..distinct].contains(&c) {
                        seen[distinct] = c;
                        distinct += 1;
                    }
                }
                if distinct == num_blocks {
                    return Err(format!(
                        "Rainbow {}-partition found: {:?}",
                        num_blocks,
                        &blocks[..num_blocks]
                    ));
                }
            }
            return Ok(());
        }
        let bit = 1usize << elem;
        for i in 0..num_blocks {
            blocks[i] |= bit;
            rec(
                elem + 1,
                num_blocks,
                blocks,
                col,
                total_parts,
                k1,
                k2,
                k3,
                k_ge_3,
            )?;
            blocks[i] ^= bit;
        }
        blocks[num_blocks] = bit;
        rec(
            elem + 1,
            num_blocks + 1,
            blocks,
            col,
            total_parts,
            k1,
            k2,
            k3,
            k_ge_3,
        )?;
        blocks[num_blocks] = 0;
        Ok(())
    }

    rec(
        0,
        0,
        &mut blocks,
        col,
        &mut total_parts,
        &mut k1,
        &mut k2,
        &mut k3,
        &mut k_ge_3,
    )?;
    Ok((total_parts, k1, k2, k3, k_ge_3))
}

fn check_feasible(
    sing_col: &[usize; R],
    c1: usize,
    reps: &[usize],
    enforce_pair_confinement: bool,
    run_propagation: bool,
) -> bool {
    let k = c1 + reps.len();
    if k == 0 {
        return true;
    }
    debug_assert!(k < 63, "color count {} exceeds u64 mask", k);
    let other_bit = 1u64 << k;
    let mut allowed = [other_bit; N + 1];
    let c1_mask = (1u64 << c1) - 1;
    let mut min_sz_rep = [0usize; 64];
    for (i, &u) in reps.iter().enumerate() {
        min_sz_rep[i] = min_sz(u);
    }
    for v in 1..=N {
        let sv = min_sz(v);
        let mut m = other_bit | c1_mask;
        for i in 0..reps.len() {
            if sv >= min_sz_rep[i] {
                m |= 1u64 << (c1 + i);
            }
        }
        allowed[v] = m;
    }

    let mut queue = [0usize; N + 1];
    let mut in_q = [false; N + 1];
    let mut head = 0usize;
    let mut tail = 0usize;

    if enforce_pair_confinement {
        for x in 0..R {
            let v = canon(1usize << x);
            allowed[v] = 1u64 << sing_col[x];
            if !in_q[v] {
                queue[tail] = v;
                tail = (tail + 1) & 127;
                in_q[v] = true;
            }
        }
    }
    for (i, &u) in reps.iter().enumerate() {
        let bit = 1u64 << (c1 + i);
        if (allowed[u] & bit) == 0 {
            return false;
        }
        allowed[u] = bit;
        if !in_q[u] {
            queue[tail] = u;
            tail = (tail + 1) & 127;
            in_q[u] = true;
        }
    }

    if !run_propagation {
        return true;
    }

    while head != tail {
        let a = queue[head];
        head = (head + 1) & 127;
        in_q[a] = false;
        let ma = allowed[a];
        if ma == 0 {
            return false;
        }
        if (ma & other_bit) != 0 {
            continue;
        }
        for b in 1..=N {
            let mb = allowed[b];
            if (mb & other_bit) != 0 {
                continue;
            }
            if (ma & mb) != 0 {
                continue;
            }
            if let Some(c) = triple_third(a, b) {
                let new_mc = allowed[c] & (ma | mb);
                if new_mc == 0 {
                    return false;
                }
                if new_mc != allowed[c] {
                    allowed[c] = new_mc;
                    if !in_q[c] {
                        queue[tail] = c;
                        tail = (tail + 1) & 127;
                        in_q[c] = true;
                    }
                }
            }
        }
    }
    true
}

fn build_compat() -> Vec<u128> {
    let mut compat = vec![0u128; N + 1];
    for u in 1..=N {
        for v in 1..=N {
            if u == v {
                continue;
            }
            let mut ok = true;
            if let Some(w) = triple_third(u, v)
                && min_sz(w) < min_sz(u).min(min_sz(v))
            {
                ok = false;
            }
            if ok {
                compat[u] |= 1u128 << (v - 1);
            }
        }
    }
    compat
}

fn clique_ub(compat: &[u128], mut cand: u128) -> usize {
    let mut colors = 0usize;
    while cand != 0 {
        colors += 1;
        let mut rem = cand;
        while rem != 0 {
            let b = rem.trailing_zeros() as usize;
            let v = b + 1;
            cand &= !(1u128 << b);
            rem &= !(1u128 << b);
            rem &= !compat[v];
        }
    }
    colors
}

fn gen_partitions(rem: usize, max_p: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if rem == 0 {
        out.push(cur.clone());
        return;
    }
    for p in (1..=rem.min(max_p)).rev() {
        cur.push(p);
        gen_partitions(rem - p, p, cur, out);
        cur.pop();
    }
}

#[inline]
fn split_sizes(mask: u128, s2: u128, s3: u128, s4: u128) -> (usize, usize, usize) {
    (
        (mask & s2).count_ones() as usize,
        (mask & s3).count_ones() as usize,
        (mask & s4).count_ones() as usize,
    )
}

#[inline]
fn n1_total_ub(
    exact_max_r4: &[usize; 22],
    cur2: usize,
    cur3: usize,
    cur4: usize,
    rem2: usize,
    rem3: usize,
    rem4: usize,
) -> usize {
    let max_t = (cur3 + rem3).min(21);
    let max_r4_pool = cur4 + rem4;
    let mut best_34 = 0usize;
    for t in cur3..=max_t {
        let r4_bound = exact_max_r4[t].min(max_r4_pool);
        if r4_bound >= cur4 {
            let s = t + r4_bound;
            if s > best_34 {
                best_34 = s;
            }
        }
    }
    cur2 + rem2 + best_34
}

struct SearchCtx<'a> {
    sing_col: &'a [usize; R],
    c1: usize,
    compat: &'a [u128],
    exact_max_r4: &'a [usize; 22],
    s2: u128,
    s3: u128,
    s4: u128,
    target_extra: usize,
    deadline: Instant,
    nodes: u64,
    best_depth: usize,
    found: bool,
    found_reps: Vec<usize>,
    timed_out: bool,
}

fn dfs(
    ctx: &mut SearchCtx<'_>,
    mut cand: u128,
    reps: &mut Vec<usize>,
    cur2: usize,
    cur3: usize,
    cur4: usize,
) {
    ctx.nodes += 1;
    if ctx.found || ctx.timed_out {
        return;
    }
    if (ctx.nodes & 4095) == 0 && Instant::now() >= ctx.deadline {
        ctx.timed_out = true;
        return;
    }
    if reps.len() > ctx.best_depth {
        ctx.best_depth = reps.len();
    }
    let (r2, r3, r4) = split_sizes(cand, ctx.s2, ctx.s3, ctx.s4);
    if n1_total_ub(ctx.exact_max_r4, cur2, cur3, cur4, r2, r3, r4) < ctx.target_extra {
        return;
    }
    if reps.len() + clique_ub(ctx.compat, cand) < ctx.target_extra {
        return;
    }
    if !check_feasible(ctx.sing_col, ctx.c1, reps, true, true) {
        return;
    }
    if reps.len() >= ctx.target_extra {
        ctx.found = true;
        ctx.found_reps = reps.clone();
        return;
    }

    while cand != 0 {
        if ctx.found || ctx.timed_out {
            return;
        }
        let (r2, r3, r4) = split_sizes(cand, ctx.s2, ctx.s3, ctx.s4);
        if n1_total_ub(ctx.exact_max_r4, cur2, cur3, cur4, r2, r3, r4) < ctx.target_extra {
            return;
        }
        if reps.len() + clique_ub(ctx.compat, cand) < ctx.target_extra {
            return;
        }

        let s2_cand = cand & ctx.s2;
        let pool = if s2_cand != 0 { s2_cand } else { cand };
        let mut best_v = 0usize;
        let mut best_deg = usize::MAX;
        let mut tmp = pool;
        while tmp != 0 {
            let b = tmp.trailing_zeros() as usize;
            let v = b + 1;
            tmp &= tmp - 1;
            let d = (ctx.compat[v] & cand).count_ones() as usize;
            if d < best_deg {
                best_deg = d;
                best_v = v;
            }
        }
        let v = best_v;
        cand &= !(1u128 << (v - 1));
        let mut new_cand = cand & ctx.compat[v];
        for &u in reps.iter() {
            if let Some(w) = triple_third(u, v) {
                new_cand &= !(1u128 << (w - 1));
            }
        }
        let sv = min_sz(v);
        reps.push(v);
        dfs(
            ctx,
            new_cand,
            reps,
            cur2 + usize::from(sv == 2),
            cur3 + usize::from(sv == 3),
            cur4 + usize::from(sv == 4),
        );
        reps.pop();
    }
}

fn apply_seeds(
    init_cand: u128,
    compat: &[u128],
    seeds: &[usize],
) -> Option<(u128, Vec<usize>, usize, usize, usize)> {
    let mut cand = init_cand;
    let mut reps = Vec::new();
    let (mut c2, mut c3, mut c4) = (0usize, 0usize, 0usize);
    for &v in seeds {
        if (cand & (1u128 << (v - 1))) == 0 {
            return None;
        }
        cand &= !(1u128 << (v - 1));
        cand &= compat[v];
        for &u in &reps {
            if let Some(w) = triple_third(u, v) {
                cand &= !(1u128 << (w - 1));
            }
        }
        let sv = min_sz(v);
        c2 += usize::from(sv == 2);
        c3 += usize::from(sv == 3);
        c4 += usize::from(sv == 4);
        reps.push(v);
    }
    Some((cand, reps, c2, c3, c4))
}

struct SubcaseResult {
    found: bool,
    timed_out: bool,
    nodes: u64,
    best_depth: usize,
    elapsed_ms: u128,
    found_reps: Vec<usize>,
}

#[allow(clippy::too_many_arguments)]
fn run_subcase(
    sing_col: &[usize; R],
    c1: usize,
    init_cand: u128,
    compat: &[u128],
    exact_max_r4: &[usize; 22],
    s2: u128,
    s3: u128,
    s4: u128,
    target_extra: usize,
    seeds: &[usize],
    budget: Duration,
) -> SubcaseResult {
    let t0 = Instant::now();
    let Some((cand, mut reps, c2, c3, c4)) = apply_seeds(init_cand, compat, seeds) else {
        return SubcaseResult {
            found: false,
            timed_out: false,
            nodes: 0,
            best_depth: 0,
            elapsed_ms: t0.elapsed().as_millis(),
            found_reps: Vec::new(),
        };
    };
    let mut ctx = SearchCtx {
        sing_col,
        c1,
        compat,
        exact_max_r4,
        s2,
        s3,
        s4,
        target_extra,
        deadline: t0 + budget,
        nodes: 0,
        best_depth: reps.len(),
        found: false,
        found_reps: Vec::new(),
        timed_out: false,
    };
    dfs(&mut ctx, cand, &mut reps, c2, c3, c4);
    SubcaseResult {
        found: ctx.found,
        timed_out: ctx.timed_out,
        nodes: ctx.nodes,
        best_depth: ctx.best_depth,
        elapsed_ms: t0.elapsed().as_millis(),
        found_reps: ctx.found_reps,
    }
}

fn partition_to_sing_col(part: &[usize]) -> [usize; R] {
    let mut sing_col = [0usize; R];
    let mut idx = 0usize;
    for (c, &sz) in part.iter().enumerate() {
        for _ in 0..sz {
            sing_col[idx] = c;
            idx += 1;
        }
    }
    sing_col
}

fn build_init_cand(sing_col: &[usize; R], c1: usize) -> u128 {
    let mut init_cand = 0u128;
    for v in 1..=N {
        if min_sz(v) >= 2 && check_feasible(sing_col, c1, &[v], true, true) {
            init_cand |= 1u128 << (v - 1);
        }
    }
    init_cand
}

#[allow(clippy::too_many_arguments)]
fn run_partition_sweep(
    target_colors: usize,
    parts: &[Vec<usize>],
    compat: &[u128],
    exact_max_r4: &[usize; 22],
    s2: u128,
    s3: u128,
    s4: u128,
    per_subcase_budget: Duration,
    label_found: &str,
) -> (usize, usize, usize, u64, u128) {
    let t_sweep = Instant::now();
    println!(
        "{:<22} {:>2} {:>4} {:>4} {:>4} {:>4} {:>6} {:>7} {:>7} {:>10} {:>6} {:>10} {:>8}",
        "Partition", "c1", "tgt", "n2", "n3", "n4", "cand", "ub_n1", "ub_clq", "nodes", "best", "status", "ms"
    );
    println!("{}", "-".repeat(116));

    let mut closed = 0usize;
    let mut open = 0usize;
    let mut found_cnt = 0usize;
    let mut total_nodes = 0u64;

    for part in parts {
        let sing_col = partition_to_sing_col(part);
        let c1 = part.len();
        let target_extra = target_colors.saturating_sub(c1);
        let init_cand = build_init_cand(&sing_col, c1);
        let (n2, n3, n4) = split_sizes(init_cand, s2, s3, s4);
        let cand_cnt = init_cand.count_ones() as usize;
        let ub_n1 = c1 + n1_total_ub(exact_max_r4, 0, 0, 0, n2, n3, n4);
        let ub_clq = c1 + clique_ub(compat, init_cand);

        let t0 = Instant::now();
        let (found, timed_out, nodes, best_depth) = if *part == vec![8] {
            // [8]: c1=1. For TARGET=38 (tgt=37) or uniqueness with |R2|>=2, two distinct pairs
            // are up to S_8 either intersecting {0,1},{0,2} or disjoint {0,1},{2,3}.
            let subcases: &[(&str, &[usize])] = &[
                ("intersecting {0,1},{0,2}", &[0b0000_0011, 0b0000_0101]),
                ("disjoint     {0,1},{2,3}", &[0b0000_0011, 0b0000_1100]),
            ];
            let (mut f, mut to, mut nd, mut bd) = (false, false, 0u64, 0usize);
            for (name, seeds) in subcases {
                let res = run_subcase(
                    &sing_col,
                    c1,
                    init_cand,
                    compat,
                    exact_max_r4,
                    s2,
                    s3,
                    s4,
                    target_extra,
                    seeds,
                    per_subcase_budget,
                );
                let st = if res.found {
                    label_found
                } else if res.timed_out {
                    "OPEN"
                } else {
                    "CLOSED"
                };
                println!(
                    "  -> [8] subcase {:<26}: {:<10} | nodes={} | best={} | {} ms",
                    name, st, res.nodes, res.best_depth, res.elapsed_ms
                );
                f |= res.found;
                to |= res.timed_out;
                nd += res.nodes;
                bd = bd.max(res.best_depth);
            }
            (f, to, nd, bd)
        } else if *part == vec![7, 1] {
            // [7,1]: c1=2. For TARGET>=37 (tgt>=35), needs |R2|>=1 (since |R3|+|R4|<=31 unless |R3|=0, |R4|=35).
            // Check |R2|=0, |R3|=0, |R4|=35 explicitly when tgt==35, plus {0,1} and {0,7} up to S_7 x S_1.
            let (mut f, mut to, mut nd, mut bd) = (false, false, 0u64, 0usize);
            if target_extra <= 35 {
                let all_s4: Vec<usize> = (1..=N).filter(|&v| min_sz(v) == 4).collect();
                let r2_zero_ok = all_s4
                    .iter()
                    .all(|&v| (init_cand & (1u128 << (v - 1))) != 0)
                    && check_feasible(&sing_col, c1, &all_s4, true, true);
                println!(
                    "  -> [7,1] subcase r2=0 (all 35 S4)       : {:<10}",
                    if r2_zero_ok { label_found } else { "CLOSED" }
                );
                f |= r2_zero_ok;
                nd += 1;
                if r2_zero_ok {
                    bd = 35;
                }
            }
            let subcases: &[(&str, &[usize])] = &[
                ("within-7  {0,1}", &[0b0000_0011]),
                ("cross-7-1 {0,7}", &[canon(0b1000_0001)]),
            ];
            for (name, seeds) in subcases {
                let res = run_subcase(
                    &sing_col,
                    c1,
                    init_cand,
                    compat,
                    exact_max_r4,
                    s2,
                    s3,
                    s4,
                    target_extra,
                    seeds,
                    per_subcase_budget,
                );
                let st = if res.found {
                    label_found
                } else if res.timed_out {
                    "OPEN"
                } else {
                    "CLOSED"
                };
                println!(
                    "  -> [7,1] subcase {:<24}: {:<10} | nodes={} | best={} | {} ms",
                    name, st, res.nodes, res.best_depth, res.elapsed_ms
                );
                f |= res.found;
                to |= res.timed_out;
                nd += res.nodes;
                bd = bd.max(res.best_depth);
            }
            (f, to, nd, bd)
        } else if *part == vec![6, 2] {
            // [6,2]: c1=2. Check r2=0 (all 35 S4) explicitly when tgt<=35, plus {0,1}, {6,7}, {0,6} up to S_6 x S_2.
            let (mut f, mut to, mut nd, mut bd) = (false, false, 0u64, 0usize);
            if target_extra <= 35 {
                let all_s4: Vec<usize> = (1..=N).filter(|&v| min_sz(v) == 4).collect();
                let r2_zero_ok = all_s4
                    .iter()
                    .all(|&v| (init_cand & (1u128 << (v - 1))) != 0)
                    && check_feasible(&sing_col, c1, &all_s4, true, true);
                println!(
                    "  -> [6,2] subcase r2=0 (all 35 S4)       : {:<10}",
                    if r2_zero_ok { label_found } else { "CLOSED" }
                );
                f |= r2_zero_ok;
                nd += 1;
                if r2_zero_ok {
                    bd = 35;
                }
            }
            let subcases: &[(&str, &[usize])] = &[
                ("within-6  {0,1}", &[0b0000_0011]),
                ("within-2  {6,7}", &[canon(0b1100_0000)]),
                ("cross-6-2 {0,6}", &[0b0100_0001]),
            ];
            for (name, seeds) in subcases {
                let res = run_subcase(
                    &sing_col,
                    c1,
                    init_cand,
                    compat,
                    exact_max_r4,
                    s2,
                    s3,
                    s4,
                    target_extra,
                    seeds,
                    per_subcase_budget,
                );
                let st = if res.found {
                    label_found
                } else if res.timed_out {
                    "OPEN"
                } else {
                    "CLOSED"
                };
                println!(
                    "  -> [6,2] subcase {:<24}: {:<10} | nodes={} | best={} | {} ms",
                    name, st, res.nodes, res.best_depth, res.elapsed_ms
                );
                f |= res.found;
                to |= res.timed_out;
                nd += res.nodes;
                bd = bd.max(res.best_depth);
            }
            (f, to, nd, bd)
        } else if *part == vec![6, 1, 1] {
            // [6,1,1]: c1=3. Either |R2|=0 (forces |R3|=0 and |R4|>=target_extra since |R3|>=1 => |R3|+|R4|<=31<34)
            // or |R2|>=1 ({0,1}, {0,6}, {6,7} up to S_6 x S_2).
            let all_s4: Vec<usize> = (1..=N).filter(|&v| min_sz(v) == 4).collect();
            let mut r2_zero_ok = all_s4
                .iter()
                .all(|&v| (init_cand & (1u128 << (v - 1))) != 0)
                && check_feasible(&sing_col, c1, &all_s4, true, true);
            let mut r2_zero_nodes = 1u64;
            if target_extra <= 34 && !r2_zero_ok {
                for drop_idx in 0..all_s4.len() {
                    let sub34: Vec<usize> = all_s4
                        .iter()
                        .enumerate()
                        .filter(|&(idx, _)| idx != drop_idx)
                        .map(|(_, &v)| v)
                        .collect();
                    r2_zero_nodes += 1;
                    if sub34.iter().all(|&v| (init_cand & (1u128 << (v - 1))) != 0)
                        && check_feasible(&sing_col, c1, &sub34, true, true)
                    {
                        r2_zero_ok = true;
                        break;
                    }
                }
            }
            println!(
                "  -> [6,1,1] subcase r2=0 (|R4|>={})      : {:<10} | checks={}",
                target_extra,
                if r2_zero_ok { label_found } else { "CLOSED" },
                r2_zero_nodes
            );
            let subcases: &[(&str, &[usize])] = &[
                ("within-6  {0,1}", &[0b0000_0011]),
                ("cross-6-1 {0,6}", &[0b0100_0001]),
                ("pair-1-1  {6,7}", &[canon(0b1100_0000)]),
            ];
            let (mut f, mut to, mut nd, mut bd) = (
                r2_zero_ok,
                false,
                r2_zero_nodes,
                if r2_zero_ok { target_extra } else { 0 },
            );
            for (name, seeds) in subcases {
                let res = run_subcase(
                    &sing_col,
                    c1,
                    init_cand,
                    compat,
                    exact_max_r4,
                    s2,
                    s3,
                    s4,
                    target_extra,
                    seeds,
                    per_subcase_budget,
                );
                let st = if res.found {
                    label_found
                } else if res.timed_out {
                    "OPEN"
                } else {
                    "CLOSED"
                };
                println!(
                    "  -> [6,1,1] subcase {:<22}: {:<10} | nodes={} | best={} | {} ms",
                    name, st, res.nodes, res.best_depth, res.elapsed_ms
                );
                f |= res.found;
                to |= res.timed_out;
                nd += res.nodes;
                bd = bd.max(res.best_depth);
            }
            (f, to, nd, bd)
        } else {
            let res = run_subcase(
                &sing_col,
                c1,
                init_cand,
                compat,
                exact_max_r4,
                s2,
                s3,
                s4,
                target_extra,
                &[],
                per_subcase_budget,
            );
            (res.found, res.timed_out, res.nodes, res.best_depth)
        };
        let elapsed_ms = t0.elapsed().as_millis();
        total_nodes += nodes;

        let status = if found {
            found_cnt += 1;
            label_found
        } else if timed_out {
            open += 1;
            "OPEN"
        } else {
            closed += 1;
            "CLOSED"
        };

        let pstr = format!("{:?}", part);
        println!(
            "{:<22} {:>2} {:>4} {:>4} {:>4} {:>4} {:>6} {:>7} {:>7} {:>10} {:>6} {:>10} {:>8}",
            pstr, c1, target_extra, n2, n3, n4, cand_cnt, ub_n1, ub_clq, nodes, best_depth, status, elapsed_ms
        );
    }

    println!("{}", "-".repeat(116));
    (closed, open, found_cnt, total_nodes, t_sweep.elapsed().as_millis())
}

fn main() {
    let t_total = Instant::now();
    println!("==========================================================================================");
    println!("  ar*(8) = 37 EXACT ZERO-UNSAFE ZERO-FLOAT PRODUCTION VERIFIER");
    println!("==========================================================================================");

    // =========================================================================
    // BLOCK 1: Exact R3-R4 Coupling Table EXACT_MAX_R4[0..=21]
    // =========================================================================
    let t_b1 = Instant::now();
    println!("\n[BLOCK 1] Exact R3-R4 Coupling Table (EXACT_MAX_R4[0..=21])");
    let (s3, s4) = build_s3_s4();
    assert_eq!(s3.len(), 56);
    assert_eq!(s4.len(), 35);
    let (adj3, forb, reg_res) = build_biregular_incidence(&s3, &s4, true, true);
    if let Err(e) = reg_res {
        eprintln!("[FAIL] Biregular incidence check failed: {}", e);
        process::exit(1);
    }
    println!(
        "  [PASS] |S_3| = {}, |S_4| = {}, exact (5, 8)-biregular incidence verified.",
        s3.len(),
        s4.len()
    );

    let star_lb = star_lower_bounds(&s3, &forb);
    let (exact_max_r4, b1_nodes) = compute_exact_max_r4(&s3, &adj3, &forb, &star_lb, true, 21);

    let expected_table: [usize; 22] = [
        35, 30, 26, 23, 21, 20, 20, 16, 13, 11, 10, 10, 7, 5, 4, 4, 2, 1, 1, 0, 0, 0,
    ];
    assert_eq!(
        exact_max_r4, expected_table,
        "Computed EXACT_MAX_R4 differs from expected table!"
    );

    println!(
        "  {:>3} {:>8} {:>8} {:>8} {:>8}",
        "k", "max_r4", "k+r4", "star_lb", "min_forb"
    );
    for k in 0..=21 {
        println!(
            "  {:>3} {:>8} {:>8} {:>8} {:>8}",
            k,
            exact_max_r4[k],
            k + exact_max_r4[k],
            star_lb[k],
            35 - exact_max_r4[k]
        );
    }

    let t_bf = Instant::now();
    let (bf_max_r4, bf_counts) = brute_force_max_r4_0_to_4(&adj3, &forb);
    for k in 0..=4 {
        assert_eq!(
            bf_max_r4[k], exact_max_r4[k],
            "Brute-force mismatch at k={}: bf={} vs bb={}",
            k, bf_max_r4[k], exact_max_r4[k]
        );
    }
    println!(
        "  [PASS] Raw brute-force cross-check k=0..=4 (no symmetry breaking): {:?} | families={:?} | {} ms",
        bf_max_r4,
        bf_counts,
        t_bf.elapsed().as_millis()
    );

    let max_sum_all = (0..=21).map(|k| k + exact_max_r4[k]).max().unwrap();
    let max_sum_pos = (1..=21).map(|k| k + exact_max_r4[k]).max().unwrap();
    assert_eq!(max_sum_all, 35);
    assert_eq!(max_sum_pos, 31);
    println!(
        "  [PASS] EXACT_MAX_R4 = {:?}",
        exact_max_r4
    );
    println!(
        "  [PASS] Global max(|R_3| + |R_4|) = {} (uniquely at |R_3| = 0); for 1 <= |R_3| <= 21: max(|R_3| + |R_4|) = {} <= 31.",
        max_sum_all, max_sum_pos
    );
    println!(
        "  Block 1 runtime: {} ms (symmetry-reduced B&B nodes = {})",
        t_b1.elapsed().as_millis(),
        b1_nodes
    );

    // =========================================================================
    // BLOCK 2: Explicit 37-Color RPF Witness
    // =========================================================================
    let t_b2 = Instant::now();
    println!("\n[BLOCK 2] Explicit 37-Color RPF Witness");
    let w8 = witness_coloring_r8();
    verify_complement_symmetry(&w8).unwrap_or_else(|e| {
        eprintln!("[FAIL] {}", e);
        process::exit(1);
    });
    let (w_colors, checked_3part) = verify_rpf_3part(&w8).unwrap_or_else(|e| {
        eprintln!("[FAIL] {}", e);
        process::exit(1);
    });
    assert_eq!(w_colors, 37, "Expected 37 distinct colors in witness");
    assert_eq!(checked_3part, 966, "Expected 966 unordered 3-partitions");
    println!(
        "  [PASS] Surjectivity: {} distinct colors; complement symmetry f(S)=f([8]\\S) verified on all 254 proper nonempty subsets.",
        w_colors
    );
    println!(
        "  [PASS] 0 rainbow 3-partitions across all {} unordered 3-partitions of [8].",
        checked_3part
    );

    let (total_p, k1_p, k2_p, k3_p, k_ge_3_p) = verify_all_k_partitions(&w8).unwrap_or_else(|e| {
        eprintln!("[FAIL] {}", e);
        process::exit(1);
    });
    assert_eq!(total_p, 4140);
    assert_eq!(k1_p, 1);
    assert_eq!(k2_p, 127);
    assert_eq!(k3_p, 966);
    assert_eq!(k_ge_3_p, 4012);
    println!(
        "  [PASS] 0 rainbow k-partitions across ALL {} unordered partitions of [8] with k >= 3 (B_8={}, k=1:{}, k=2:{}, k=3:{}).",
        k_ge_3_p, total_p, k1_p, k2_p, k3_p
    );
    println!("  Block 2 runtime: {} ms", t_b2.elapsed().as_millis());

    // Precompute shared structures for Blocks 3-5
    let mut s2_mask = 0u128;
    let mut s3_mask = 0u128;
    let mut s4_mask = 0u128;
    for v in 1..=N {
        match min_sz(v) {
            2 => s2_mask |= 1u128 << (v - 1),
            3 => s3_mask |= 1u128 << (v - 1),
            4 => s4_mask |= 1u128 << (v - 1),
            _ => {}
        }
    }
    let compat = build_compat();
    let mut parts = Vec::new();
    gen_partitions(R, R, &mut Vec::new(), &mut parts);
    assert_eq!(parts.len(), 22);
    let per_subcase_budget = Duration::from_secs(60);

    // =========================================================================
    // BLOCK 3: Exhaustive Upper Bound ar*(8) <= 37 (TARGET = 38)
    // =========================================================================
    println!("\n[BLOCK 3] Exhaustive Upper Bound ar*(8) <= 37 (TARGET = 38)");
    let (b3_closed, b3_open, b3_found, b3_nodes, b3_ms) = run_partition_sweep(
        38,
        &parts,
        &compat,
        &exact_max_r4,
        s2_mask,
        s3_mask,
        s4_mask,
        per_subcase_budget,
        "FOUND>=38",
    );
    assert_eq!(b3_closed, 22);
    assert_eq!(b3_open, 0);
    assert_eq!(b3_found, 0);
    println!(
        "  [PASS] TARGET=38: {}/22 CLOSED, {} OPEN, {} FOUND>=38 | total nodes = {} | {} ms",
        b3_closed, b3_open, b3_found, b3_nodes, b3_ms
    );

    // =========================================================================
    // BLOCK 4: Exact Extremal Representative Uniqueness at 37 Colors (TARGET = 37)
    // =========================================================================
    println!("\n[BLOCK 4] Exact Extremal Representative Uniqueness at 37 Colors (TARGET = 37)");
    let (b4_closed, b4_open, b4_found, b4_nodes, b4_ms) = run_partition_sweep(
        37,
        &parts,
        &compat,
        &exact_max_r4,
        s2_mask,
        s3_mask,
        s4_mask,
        per_subcase_budget,
        "FOUND>=37",
    );
    assert_eq!(b4_closed, 22);
    assert_eq!(b4_open, 0);
    assert_eq!(b4_found, 0);
    println!(
        "  [PASS] TARGET=37 (all 21 non-[8] partitions + [8] with |R_2|>=2): {}/22 CLOSED, {} OPEN, {} FOUND>=37 | total nodes = {} | {} ms",
        b4_closed, b4_open, b4_found, b4_nodes, b4_ms
    );

    // Positive control on [8] with single pair {0,1} at TARGET = 37
    let t_pc = Instant::now();
    let sing_8 = partition_to_sing_col(&[8]);
    let init_cand_8 = build_init_cand(&sing_8, 1);
    let pc_res = run_subcase(
        &sing_8,
        1,
        init_cand_8,
        &compat,
        &exact_max_r4,
        s2_mask,
        s3_mask,
        s4_mask,
        36, // 37 - c1(1)
        &[0b0000_0011],
        per_subcase_budget,
    );
    assert!(pc_res.found, "Positive control must rediscover a 37-color representative set!");
    let pc_r2 = pc_res.found_reps.iter().filter(|&&v| min_sz(v) == 2).count();
    let pc_r3 = pc_res.found_reps.iter().filter(|&&v| min_sz(v) == 3).count();
    let pc_r4 = pc_res.found_reps.iter().filter(|&&v| min_sz(v) == 4).count();
    assert_eq!((1, pc_r2, pc_r3, pc_r4), (1, 1, 0, 35));
    println!(
        "  [PASS] Positive control [8] with {{0,1}} at TARGET=37: FOUND | signature (c1, |R_2|, |R_3|, |R_4|) = (1, {}, {}, {}) | nodes={} | {} ms",
        pc_r2,
        pc_r3,
        pc_r4,
        pc_res.nodes,
        t_pc.elapsed().as_millis()
    );

    // =========================================================================
    // BLOCK 5: 6 Genuine Live Fault-Injection / Negative Tamper Tests
    // =========================================================================
    let t_b5 = Instant::now();
    println!("\n[BLOCK 5] 6 Genuine Live Fault-Injection / Negative Tamper Tests");

    // T1: Corrupt 1 subset color in the 37-color witness -> witness verifier catches a rainbow 3-partition
    let mut bad_w8 = w8.clone();
    let target_s = 0b0000_0011usize; // {0,1}, normally color 1
    bad_w8[target_s] = 999;
    bad_w8[FULL_MASK ^ target_s] = 999;
    let t1_err = verify_rpf_3part(&bad_w8);
    assert!(t1_err.is_err(), "T1 failed: corrupted witness was not rejected!");
    println!(
        "  [PASS] T1 (corrupt 1 subset color in witness): caught -> {}",
        t1_err.unwrap_err()
    );

    // T2: Disable R3-R4 incompatibility check -> EXACT_MAX_R4[1] inflates from 30 to 35
    let (adj3_t2, forb_t2, _) = build_biregular_incidence(&s3, &s4, true, false);
    let (t2_table, _) = compute_exact_max_r4(&s3, &adj3_t2, &forb_t2, &star_lb, true, 1);
    assert_eq!(t2_table[1], 35, "T2 failed: expected inflated value 35, got {}", t2_table[1]);
    println!(
        "  [PASS] T2 (disable R3-R4 incompatibility check): EXACT_MAX_R4[1] inflated from {} to {} (caught).",
        exact_max_r4[1], t2_table[1]
    );

    // T3: Positive control at TARGET=37 on [8] with {0,1} -> finds valid 37-color family
    let t3_res = run_subcase(
        &sing_8,
        1,
        init_cand_8,
        &compat,
        &exact_max_r4,
        s2_mask,
        s3_mask,
        s4_mask,
        36,
        &[0b0000_0011],
        per_subcase_budget,
    );
    assert!(t3_res.found, "T3 failed: positive control did not find 37-color family!");
    println!(
        "  [PASS] T3 (positive control non-vacuousness): FOUND 37-color family on [8]+{{0,1}} (nodes={}, {} ms).",
        t3_res.nodes, t3_res.elapsed_ms
    );

    // T4: Drop complement-pair test (A subset B) from r3_forbids_r4 -> 5-regularity check fails
    let (_, _, t4_reg) = build_biregular_incidence(&s3, &s4, false, true);
    assert!(t4_reg.is_err(), "T4 failed: missing subset check did not break 5-regularity!");
    println!(
        "  [PASS] T4 (drop A subset B from r3_forbids_r4): caught -> {}",
        t4_reg.unwrap_err()
    );

    // T5: Relax pair_confinement (allow cross-class pair {0,7} on [7,1]) -> live feasibility check rejects
    let sing_71 = partition_to_sing_col(&[7, 1]);
    let cross_07 = canon(0b1000_0001);
    let t5_strict = check_feasible(&sing_71, 2, &[cross_07], true, true);
    let t5_relaxed = check_feasible(&sing_71, 2, &[cross_07], false, true);
    assert!(!t5_strict, "T5 failed: strict check should reject cross-class pair {{0,7}} on [7,1]!");
    assert!(t5_relaxed, "T5 failed: relaxed check should miss the violation!");
    println!(
        "  [PASS] T5 (relax pair_confinement on [7,1] pair {{0,7}}): strict={} (rejected), relaxed={} (missed violation).",
        t5_strict, t5_relaxed
    );

    // T6: Inject invalid 3-partition color assignment into check_feasible -> propagation detects contradiction
    // On [8] (c1=1), {0,1}, {2,3}, and {0,1,2,3} form a 3-partition ({0,1}, {2,3}, {4,5,6,7}).
    // Giving them 3 distinct representative colors violates allowed-set propagation.
    let p_01 = 0b0000_0011usize;
    let p_23 = 0b0000_1100usize;
    let q_0123 = 0b0000_1111usize;
    let t6_strict = check_feasible(&sing_8, 1, &[p_01, p_23, q_0123], true, true);
    let t6_no_prop = check_feasible(&sing_8, 1, &[p_01, p_23, q_0123], true, false);
    assert!(!t6_strict, "T6 failed: propagation should detect contradiction on rainbow 3-partition!");
    assert!(t6_no_prop, "T6 failed: disabling propagation should miss the contradiction!");
    println!(
        "  [PASS] T6 (invalid 3-partition {{0,1}}, {{2,3}}, {{0,1,2,3}} on [8]): prop={} (contradiction caught), no_prop={} (missed).",
        t6_strict, t6_no_prop
    );
    println!("  Block 5 runtime: {} ms", t_b5.elapsed().as_millis());

    println!("\n==========================================================================================");
    println!(
        "  ALL 5 BLOCKS PASSED | Total elapsed: {} ms",
        t_total.elapsed().as_millis()
    );
    println!("==========================================================================================");
}
