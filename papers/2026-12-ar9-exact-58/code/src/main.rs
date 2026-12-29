#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::env;
use std::process;
use std::time::{Duration, Instant};

const R: usize = 9;
const FULL_MASK: usize = (1usize << R) - 1; // 511
const TOP_BIT: usize = 1usize << (R - 1); // 256
const N: usize = (1usize << (R - 1)) - 1; // 255

// Canonical bitset for subsets v in 1..=255 (stored at bit index v - 1 in 0..255).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct BitSet256([u64; 4]);

impl BitSet256 {
    const EMPTY: Self = Self([0u64; 4]);

    #[inline]
    fn set(&mut self, v: usize) {
        let idx = v - 1;
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    fn clear(&mut self, v: usize) {
        let idx = v - 1;
        self.0[idx >> 6] &= !(1u64 << (idx & 63));
    }

    #[inline]
    fn contains(&self, v: usize) -> bool {
        let idx = v - 1;
        (self.0[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    #[inline]
    fn is_empty(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    fn count_ones(&self) -> usize {
        (self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()) as usize
    }

    #[inline]
    fn and(&self, other: &Self) -> Self {
        Self([
            self.0[0] & other.0[0],
            self.0[1] & other.0[1],
            self.0[2] & other.0[2],
            self.0[3] & other.0[3],
        ])
    }

    #[inline]
    fn and_assign(&mut self, other: &Self) {
        self.0[0] &= other.0[0];
        self.0[1] &= other.0[1];
        self.0[2] &= other.0[2];
        self.0[3] &= other.0[3];
    }

    #[inline]
    fn and_not_assign(&mut self, other: &Self) {
        self.0[0] &= !other.0[0];
        self.0[1] &= !other.0[1];
        self.0[2] &= !other.0[2];
        self.0[3] &= !other.0[3];
    }

    #[inline]
    fn and_count(&self, other: &Self) -> usize {
        ((self.0[0] & other.0[0]).count_ones()
            + (self.0[1] & other.0[1]).count_ones()
            + (self.0[2] & other.0[2]).count_ones()
            + (self.0[3] & other.0[3]).count_ones()) as usize
    }

    #[inline]
    fn for_each<F: FnMut(usize)>(&self, mut f: F) {
        for (wi, &word) in self.0.iter().enumerate() {
            let mut w = word;
            let base = (wi << 6) + 1;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                w &= w - 1;
                f(base + b);
            }
        }
    }
}

#[inline]
fn min_sz(v: usize) -> usize {
    let s = v.count_ones() as usize;
    s.min(R - s)
}

#[inline]
fn canon(mask: usize) -> usize {
    if (mask & TOP_BIT) != 0 {
        FULL_MASK ^ mask
    } else {
        mask
    }
}

// Returns the true 3-element subset mask in 0..=FULL_MASK for a canonical triple.
#[inline]
fn true_triple_mask(v: usize) -> usize {
    if v.count_ones() == 3 {
        v
    } else {
        FULL_MASK ^ v
    }
}

// For canonical u, v in 1..=255, returns Some(canon(w)) if {u, v, w} forms a 3-partition of [9].
#[inline]
fn triple_third(u: usize, v: usize) -> Option<usize> {
    if (u & v) == 0 {
        Some(canon(u | v))
    } else if (u & v) == u {
        Some(canon(v ^ u))
    } else if (u & v) == v {
        Some(canon(u ^ v))
    } else {
        None
    }
}

// Exact Law C check for a set of canonical 3-sets (represented by their true 3-element masks):
//   1. r3_m3_free: no 3 pairwise disjoint 3-sets.
//   2. unique_complementary_pair_law: no two distinct disjoint pairs {A1, B1} != {A2, B2}
//      share the same 6-element union A1 | B1 == A2 | B2.
fn r3_law_c_ok(triples_true: &[usize], new_t: usize) -> bool {
    let mut new_unions: Vec<usize> = Vec::new();
    for i in 0..triples_true.len() {
        let a = triples_true[i];
        if (a & new_t) == 0 {
            let u = a | new_t;
            // Check M3: is there a third triple b disjoint from both a and new_t?
            let comp3 = FULL_MASK ^ u;
            for j in (i + 1)..triples_true.len() {
                let b = triples_true[j];
                if b == comp3 {
                    return false;
                }
            }
            new_unions.push(u);
        }
    }
    if new_unions.is_empty() {
        return true;
    }
    // Check unique_complementary_pair_law against all existing disjoint pairs.
    for i in 0..triples_true.len() {
        let a = triples_true[i];
        for j in (i + 1)..triples_true.len() {
            let b = triples_true[j];
            if (a & b) == 0 {
                let u = a | b;
                if new_unions.contains(&u) {
                    return false;
                }
            }
        }
    }
    true
}

// Exact N1-proven global upper bound on |R4| as a function of |R3|:
//   - |R3| == 0: |R4| <= 56 (EKR star max on C(9,4)=126)
//   - |R3| >= 1: |R4| <= 50 (proved exhaustively for BOTH star and non-star intersecting R4)
const MAX_R4_EXACT_ZERO_R3: usize = 56;
const MAX_R4_EXACT_POS_R3: usize = 50;

#[inline]
fn n1_total_ub(cur2: usize, cur3: usize, cur4: usize, rem2: usize, rem3: usize, rem4: usize) -> usize {
    let max_r4_pool = cur4 + rem4;
    let mut best_34 = 0usize;
    if cur3 == 0 {
        // Option t = 0: |R4| <= 56
        let r4_0 = MAX_R4_EXACT_ZERO_R3.min(max_r4_pool);
        if r4_0 >= cur4 {
            best_34 = r4_0;
        }
    }
    // Option t >= 1: |R4| <= 50 (and |R3| <= 29 by Law C witness; safe upper bound on t is cur3+rem3)
    if cur3 + rem3 >= 1 {
        let r4_pos = MAX_R4_EXACT_POS_R3.min(max_r4_pool);
        if r4_pos >= cur4 {
            let s = (cur3 + rem3) + r4_pos;
            if s > best_34 {
                best_34 = s;
            }
        }
    }
    cur2 + rem2 + best_34
}

// Allowed-set propagation (soundness formalized in Lean 4):
// Whenever disjoint A, B have distinct assigned colors c_A != c_B, the complement
// [9] \ (A U B) must receive a color in {c_A, c_B}.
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
    assert!(k < 63, "color count {} exceeds u64 mask", k);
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
                tail = (tail + 1) & 255;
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
            tail = (tail + 1) & 255;
            in_q[u] = true;
        }
    }

    if !run_propagation {
        return true;
    }

    while head != tail {
        let a = queue[head];
        head = (head + 1) & 255;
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
                        tail = (tail + 1) & 255;
                        in_q[c] = true;
                    }
                }
            }
        }
    }
    true
}

fn build_compat() -> Vec<BitSet256> {
    let mut compat = vec![BitSet256::EMPTY; N + 1];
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
                compat[u].set(v);
            }
        }
    }
    compat
}

fn clique_ub(compat: &[BitSet256], mut cand: BitSet256) -> usize {
    let mut colors = 0usize;
    while !cand.is_empty() {
        colors += 1;
        let mut rem = cand;
        while !rem.is_empty() {
            // Find first bit in rem
            let mut picked = 0usize;
            for (wi, &word) in rem.0.iter().enumerate() {
                if word != 0 {
                    picked = (wi << 6) + (word.trailing_zeros() as usize) + 1;
                    break;
                }
            }
            cand.clear(picked);
            rem.clear(picked);
            rem.and_not_assign(&compat[picked]);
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

fn build_init_cand(sing_col: &[usize; R], c1: usize) -> BitSet256 {
    let mut init_cand = BitSet256::EMPTY;
    for v in 1..=N {
        if min_sz(v) >= 2 && check_feasible(sing_col, c1, &[v], true, true) {
            init_cand.set(v);
        }
    }
    init_cand
}

#[inline]
fn split_sizes(mask: &BitSet256, s2: &BitSet256, s3: &BitSet256, s4: &BitSet256) -> (usize, usize, usize) {
    (mask.and_count(s2), mask.and_count(s3), mask.and_count(s4))
}

struct SearchCtx<'a> {
    sing_col: &'a [usize; R],
    c1: usize,
    compat: &'a [BitSet256],
    s2: BitSet256,
    s3: BitSet256,
    s4: BitSet256,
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
    mut cand: BitSet256,
    reps: &mut Vec<usize>,
    triples_true: &mut Vec<usize>,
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
    let (r2, r3, r4) = split_sizes(&cand, &ctx.s2, &ctx.s3, &ctx.s4);
    if n1_total_ub(cur2, cur3, cur4, r2, r3, r4) < ctx.target_extra {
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

    while !cand.is_empty() {
        if ctx.found || ctx.timed_out {
            return;
        }
        let (r2, r3, r4) = split_sizes(&cand, &ctx.s2, &ctx.s3, &ctx.s4);
        if n1_total_ub(cur2, cur3, cur4, r2, r3, r4) < ctx.target_extra {
            return;
        }
        if reps.len() + clique_ub(ctx.compat, cand) < ctx.target_extra {
            return;
        }

        // Branch on S2 first (strongest propagation), then S3, then S4.
        let s2_cand = cand.and(&ctx.s2);
        let pool = if !s2_cand.is_empty() {
            s2_cand
        } else {
            let s3_cand = cand.and(&ctx.s3);
            if !s3_cand.is_empty() { s3_cand } else { cand }
        };
        let mut best_v = 0usize;
        let mut best_deg = usize::MAX;
        pool.for_each(|v| {
            let d = ctx.compat[v].and_count(&cand);
            if d < best_deg {
                best_deg = d;
                best_v = v;
            }
        });
        let v = best_v;
        cand.clear(v);
        let sv = min_sz(v);

        if sv == 3 {
            let tv = true_triple_mask(v);
            if !r3_law_c_ok(triples_true, tv) {
                continue;
            }
            let mut new_cand = cand.and(&ctx.compat[v]);
            for &u in reps.iter() {
                if let Some(w) = triple_third(u, v) {
                    new_cand.clear(w);
                }
            }
            reps.push(v);
            triples_true.push(tv);
            dfs(ctx, new_cand, reps, triples_true, cur2, cur3 + 1, cur4);
            triples_true.pop();
            reps.pop();
        } else {
            let mut new_cand = cand.and(&ctx.compat[v]);
            for &u in reps.iter() {
                if let Some(w) = triple_third(u, v) {
                    new_cand.clear(w);
                }
            }
            reps.push(v);
            dfs(
                ctx,
                new_cand,
                reps,
                triples_true,
                cur2 + usize::from(sv == 2),
                cur3,
                cur4 + usize::from(sv == 4),
            );
            reps.pop();
        }
    }
}

fn apply_seeds(
    init_cand: BitSet256,
    compat: &[BitSet256],
    seeds: &[usize],
) -> Option<(BitSet256, Vec<usize>, Vec<usize>, usize, usize, usize)> {
    let mut cand = init_cand;
    let mut reps = Vec::new();
    let mut triples_true = Vec::new();
    let (mut c2, mut c3, mut c4) = (0usize, 0usize, 0usize);
    for &v in seeds {
        if !cand.contains(v) {
            return None;
        }
        cand.clear(v);
        cand.and_assign(&compat[v]);
        for &u in &reps {
            if let Some(w) = triple_third(u, v) {
                cand.clear(w);
            }
        }
        let sv = min_sz(v);
        if sv == 3 {
            let tv = true_triple_mask(v);
            if !r3_law_c_ok(&triples_true, tv) {
                return None;
            }
            triples_true.push(tv);
            c3 += 1;
        } else if sv == 2 {
            c2 += 1;
        } else if sv == 4 {
            c4 += 1;
        }
        reps.push(v);
    }
    Some((cand, reps, triples_true, c2, c3, c4))
}

struct SubcaseResult {
    found: bool,
    timed_out: bool,
    nodes: u64,
    best_depth: usize,
    elapsed_ms: u128,
}

#[allow(clippy::too_many_arguments)]
fn run_subcase(
    sing_col: &[usize; R],
    c1: usize,
    init_cand: BitSet256,
    compat: &[BitSet256],
    s2: BitSet256,
    s3: BitSet256,
    s4: BitSet256,
    target_extra: usize,
    seeds: &[usize],
    budget: Duration,
) -> SubcaseResult {
    let t0 = Instant::now();
    let Some((cand, mut reps, mut triples_true, c2, c3, c4)) =
        apply_seeds(init_cand, compat, seeds)
    else {
        return SubcaseResult {
            found: false,
            timed_out: false,
            nodes: 0,
            best_depth: 0,
            elapsed_ms: t0.elapsed().as_millis(),
        };
    };
    let mut ctx = SearchCtx {
        sing_col,
        c1,
        compat,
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
    dfs(&mut ctx, cand, &mut reps, &mut triples_true, c2, c3, c4);
    SubcaseResult {
        found: ctx.found,
        timed_out: ctx.timed_out,
        nodes: ctx.nodes,
        best_depth: ctx.best_depth,
        elapsed_ms: t0.elapsed().as_millis(),
    }
}

// Explicit 58-color RPF witness f_58 on [9] (realized on partition [8,1] with star S_8^(4)):
// For each canonical subset s subseteq {0..7} (bit 8 clear, s in 1..=255):
//   - |s| == 5 (complements are the 56 4-sets containing 8): distinct colors 2..=57
//   - |s| in {1, 4, 6}: color 1 (includes singletons {0}..{7})
//   - |s| in {2, 3, 7, 8}: color 0 (includes {0..7}, complement of singleton {8})
// And col[FULL_MASK ^ s] = col[s] for complement symmetry. Total = 2 + 56 = 58 colors.
fn witness_coloring_f58() -> Vec<usize> {
    let mut col = vec![0usize; FULL_MASK + 1];
    let mut next_c = 2usize;
    for s in 1..=N {
        let c = match s.count_ones() {
            5 => {
                let v = next_c;
                next_c += 1;
                v
            }
            1 | 4 | 6 => 1,
            2 | 3 | 7 | 8 => 0,
            _ => unreachable!(),
        };
        col[s] = c;
        col[FULL_MASK ^ s] = c;
    }
    assert_eq!(next_c, 58);
    col
}

fn verify_complement_symmetry(col: &[usize]) -> Result<(), String> {
    for s in 1..FULL_MASK {
        if col[s] != col[FULL_MASK ^ s] {
            return Err(format!("Complement symmetry broken at s={}", s));
        }
    }
    Ok(())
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
            rec(elem + 1, num_blocks, blocks, col, total_parts, k1, k2, k3, k_ge_3)?;
            blocks[i] ^= bit;
        }
        blocks[num_blocks] = bit;
        rec(elem + 1, num_blocks + 1, blocks, col, total_parts, k1, k2, k3, k_ge_3)?;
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

fn run_controls() {
    println!("=== [CONTROLS] Positive Control f_58 & Negative Tamper Tests ===");
    let w58 = witness_coloring_f58();
    verify_complement_symmetry(&w58).expect("f_58 complement symmetry");
    let uniq: HashSet<usize> = w58[1..FULL_MASK].iter().copied().collect();
    assert_eq!(uniq.len(), 58, "f_58 must use exactly 58 distinct colors");
    let (total_p, k1, k2, k3, k_ge_3) =
        verify_all_k_partitions(&w58).expect("f_58 must have 0 rainbow partitions");
    assert_eq!((total_p, k1, k2, k3, k_ge_3), (21147, 1, 255, 3025, 20891));
    println!(
        "  [PASS] Positive control f_58: {} colors, 0 rainbow partitions across ALL {} >=3-part partitions (B_9={}, k=1:{}, k=2:{}, k=3:{}).",
        uniq.len(),
        k_ge_3,
        total_p,
        k1,
        k2,
        k3
    );

    // T1: Corrupt one non-star pair color in f_58 -> must catch a rainbow 3-partition.
    let mut bad_w = w58.clone();
    let p_01 = 0b0_0000_0011usize; // {0,1}, normally color 0
    bad_w[p_01] = 999;
    bad_w[FULL_MASK ^ p_01] = 999;
    let t1 = verify_all_k_partitions(&bad_w);
    assert!(t1.is_err(), "T1 failed: corrupted f_58 was not rejected!");
    println!("  [PASS] T1 (corrupt pair {{0,1}} in f_58): caught -> {}", t1.unwrap_err());

    // T2: Cross-class pair {0,8} on [8,1] -> pair confinement must reject.
    let sing_81 = partition_to_sing_col(&[8, 1]);
    let cross_08 = canon((1 << 0) | (1 << 8));
    let t2_strict = check_feasible(&sing_81, 2, &[cross_08], true, true);
    let t2_relaxed = check_feasible(&sing_81, 2, &[cross_08], false, true);
    assert!(!t2_strict && t2_relaxed, "T2 failed!");
    println!(
        "  [PASS] T2 (relax pair_confinement on [8,1] cross-pair {{0,8}}): strict={} (rejected), relaxed={} (missed).",
        t2_strict, t2_relaxed
    );

    // T3: Inject invalid 3-partition ({0,1}, {2,3}, {0,1,2,3}) on [9] -> propagation must reject.
    let sing_9 = partition_to_sing_col(&[9]);
    let p_01 = 0b0_0000_0011usize;
    let p_23 = 0b0_0000_1100usize;
    let q_0123 = 0b0_0000_1111usize;
    let t3_strict = check_feasible(&sing_9, 1, &[p_01, p_23, q_0123], true, true);
    let t3_no_prop = check_feasible(&sing_9, 1, &[p_01, p_23, q_0123], true, false);
    assert!(!t3_strict && t3_no_prop, "T3 failed!");
    println!(
        "  [PASS] T3 (rainbow 3-partition {{0,1}}, {{2,3}}, {{0,1,2,3}} on [9]): prop={} (caught), no_prop={} (missed).",
        t3_strict, t3_no_prop
    );

    // T4: Law C unique_complementary_pair_law violation: {0,1,2}, {3,4,5}, {0,1,3} -> disjoint pair {2,4,5} shares union {0..5}.
    let t4_existing = vec![0b000_000_111usize, 0b000_111_000usize, 0b000_001_011usize];
    let t4_bad = 0b000_110_100usize; // {2,4,5}
    assert!(!r3_law_c_ok(&t4_existing, t4_bad), "T4 failed: unique_complementary_pair_law missed!");
    let t4_good = 0b100_000_011usize; // {0,1,8}, shares no 6-union with {0..5}
    assert!(r3_law_c_ok(&t4_existing, t4_good), "T4 failed: valid triple rejected!");
    println!("  [PASS] T4 (unique_complementary_pair_law on [9]): duplicate 6-union rejected, valid triple accepted.");

    // T5: Law C M3 violation: {0,1,2}, {3,4,5}, {6,7,8}.
    let t5_existing = vec![0b000_000_111usize, 0b000_111_000usize];
    let t5_bad = 0b111_000_000usize;
    assert!(!r3_law_c_ok(&t5_existing, t5_bad), "T5 failed: M3 triple not rejected!");
    println!("  [PASS] T5 (r3_m3_free on [9]): disjoint triple {{0,1,2}},{{3,4,5}},{{6,7,8}} rejected.");
}

// Builds S_9 stabilizer seed subcases for a partition when exact symmetry breaking is sound.
// Returns None if a single unseeded DFS should be run.
fn symmetry_subcases(part: &[usize], target_extra: usize) -> Option<Vec<(String, Vec<usize>)>> {
    // [9]: c1=1, target_extra=58 > 56 -> forces |R2| >= 2.
    // Up to S_9, two distinct pairs are either intersecting ({0,1},{0,2}) or disjoint ({0,1},{2,3}).
    if part == [9] && target_extra > 56 {
        return Some(vec![
            (
                "intersecting {0,1},{0,2}".to_string(),
                vec![0b0_0000_0011, 0b0_0000_0101],
            ),
            (
                "disjoint     {0,1},{2,3}".to_string(),
                vec![0b0_0000_0011, 0b0_0000_1100],
            ),
        ]);
    }
    // Any partition with target_extra > 56 (i.e. c1=2 at TARGET=59):
    // Since max(|R3|+|R4|) = 56 < 57, |R2| >= 1 is strictly forced.
    // By pair confinement, the first pair must lie inside a single block of size >= 2.
    // By S_{p1} x S_{p2} x ..., pick one representative pair per distinct block size >= 2.
    if target_extra > 56 {
        let mut seen_sz = Vec::new();
        let mut offset = 0usize;
        let mut subcases = Vec::new();
        for &sz in part {
            if sz >= 2 && !seen_sz.contains(&sz) {
                seen_sz.push(sz);
                let p = canon((1usize << offset) | (1usize << (offset + 1)));
                subcases.push((
                    format!("within-{} {{{},{}}}", sz, offset, offset + 1),
                    vec![p],
                ));
            }
            offset += sz;
        }
        return Some(subcases);
    }
    None
}


struct FinalSubcase {
    part_idx: usize,
    label: &'static str,
    seeds: Vec<usize>,
    forbid_all_other_pairs: bool,
    extra_forbidden_pairs: Vec<usize>,
}

fn pair_mask(a: usize, b: usize) -> usize {
    canon((1usize << a) | (1usize << b))
}

fn build_final_subcases() -> Vec<FinalSubcase> {
    // Exhaustive decomposition of the remaining 2 partitions at TARGET=59:
    //   - idx=0 ([9]): intersecting {0,1},{0,2} already CLOSED in Run 52471468362;
    //     remaining R2 with |R2|>=2 must be a matching of size 2, 3, or 4.
    //   - idx=1 ([8,1]): |R2|>=1 inside {0..7}; exhaustive by graph structure of R2:
    //     |R2|=1, matchings M2/M3/M4, exact P3, contains K3, triangle-free K_{1,3},
    //     triangle-free max-deg-2 containing P4, or P3 component + disjoint edge.
    let mut p4_forbid = vec![pair_mask(1, 2)];
    for k in 3..8 {
        p4_forbid.push(pair_mask(0, k));
    }
    for k in 4..8 {
        p4_forbid.push(pair_mask(1, k));
    }

    let mut p3e_forbid = vec![pair_mask(1, 2)];
    for u in 0..3 {
        for v in 3..8 {
            p3e_forbid.push(pair_mask(u, v));
        }
    }

    vec![
        FinalSubcase {
            part_idx: 0,
            label: "[9]-M2",
            seeds: vec![pair_mask(0, 1), pair_mask(2, 3)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 0,
            label: "[9]-M3",
            seeds: vec![pair_mask(0, 1), pair_mask(2, 3), pair_mask(4, 5)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 0,
            label: "[9]-M4",
            seeds: vec![pair_mask(0, 1), pair_mask(2, 3), pair_mask(4, 5), pair_mask(6, 7)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-P1",
            seeds: vec![pair_mask(0, 1)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-M2",
            seeds: vec![pair_mask(0, 1), pair_mask(2, 3)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-M3",
            seeds: vec![pair_mask(0, 1), pair_mask(2, 3), pair_mask(4, 5)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-M4",
            seeds: vec![pair_mask(0, 1), pair_mask(2, 3), pair_mask(4, 5), pair_mask(6, 7)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-P3-exact",
            seeds: vec![pair_mask(0, 1), pair_mask(0, 2)],
            forbid_all_other_pairs: true,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-K3",
            seeds: vec![pair_mask(0, 1), pair_mask(0, 2), pair_mask(1, 2)],
            forbid_all_other_pairs: false,
            extra_forbidden_pairs: vec![],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-K13",
            seeds: vec![pair_mask(0, 1), pair_mask(0, 2), pair_mask(0, 3)],
            forbid_all_other_pairs: false,
            extra_forbidden_pairs: vec![pair_mask(1, 2), pair_mask(1, 3), pair_mask(2, 3)],
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-P4",
            seeds: vec![pair_mask(0, 1), pair_mask(0, 2), pair_mask(1, 3)],
            forbid_all_other_pairs: false,
            extra_forbidden_pairs: p4_forbid,
        },
        FinalSubcase {
            part_idx: 1,
            label: "[8,1]-P3+e",
            seeds: vec![pair_mask(0, 1), pair_mask(0, 2), pair_mask(3, 4)],
            forbid_all_other_pairs: false,
            extra_forbidden_pairs: p3e_forbid,
        },
    ]
}

fn solve_partition(
    idx: usize,
    part: &[usize],
    target: usize,
    compat: &[BitSet256],
    s2: BitSet256,
    s3: BitSet256,
    s4: BitSet256,
    budget: Duration,
    verbose: bool,
) -> (bool, bool, u64, usize, u128, usize, usize, usize, usize, usize, usize) {
    let sing_col = partition_to_sing_col(part);
    let c1 = part.len();
    let target_extra = target.saturating_sub(c1);
    let init_cand = build_init_cand(&sing_col, c1);
    let (n2, n3, n4) = split_sizes(&init_cand, &s2, &s3, &s4);
    let cand_cnt = init_cand.count_ones();
    let ub_n1 = c1 + n1_total_ub(0, 0, 0, n2, n3, n4);
    let ub_clq = c1 + clique_ub(compat, init_cand);

    let t0 = Instant::now();
    let (found, timed_out, nodes, best_depth) =
        if let Some(subcases) = symmetry_subcases(part, target_extra) {
            let (mut f, mut to, mut nd, mut bd) = (false, false, 0u64, 0usize);
            for (name, seeds) in &subcases {
                let rem_budget = budget.saturating_sub(t0.elapsed());
                let res = run_subcase(
                    &sing_col,
                    c1,
                    init_cand,
                    compat,
                    s2,
                    s3,
                    s4,
                    target_extra,
                    seeds,
                    if rem_budget.is_zero() {
                        Duration::from_millis(1)
                    } else {
                        rem_budget
                    },
                );
                if verbose {
                    let st = if res.found {
                        "FOUND"
                    } else if res.timed_out {
                        "TIMED_OUT"
                    } else {
                        "CLOSED"
                    };
                    println!(
                        "    -> [{}] subcase {:<26}: {:<9} | nodes={} | best={} | {} ms",
                        idx, name, st, res.nodes, res.best_depth, res.elapsed_ms
                    );
                }
                f |= res.found;
                to |= res.timed_out;
                nd += res.nodes;
                bd = bd.max(res.best_depth);
                if f {
                    break;
                }
            }
            (f, to, nd, bd)
        } else {
            let res = run_subcase(
                &sing_col,
                c1,
                init_cand,
                compat,
                s2,
                s3,
                s4,
                target_extra,
                &[],
                budget,
            );
            (res.found, res.timed_out, res.nodes, res.best_depth)
        };
    let ms = t0.elapsed().as_millis();
    (
        found, timed_out, nodes, best_depth, ms, n2, n3, n4, cand_cnt, ub_n1, ub_clq,
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut parts = Vec::new();
    gen_partitions(R, R, &mut Vec::new(), &mut parts);
    assert_eq!(parts.len(), 30);

    let mut list_partitions = false;
    let mut run_all = false;
    let mut verify_controls = false;
    let mut final_subcases = false;
    let mut target: usize = 59;
    let mut partition_idx: Option<usize> = None;
    let mut shard_index: Option<usize> = None;
    let mut shard_count: Option<usize> = None;
    let mut budget_secs: u64 = 2;

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--list-partitions" => list_partitions = true,
            "--all" => run_all = true,
            "--verify-controls" => verify_controls = true,
            "--final-subcases" => final_subcases = true,
            "--target" => {
                i += 1;
                target = args[i].parse().expect("invalid --target");
            }
            "--partition" => {
                i += 1;
                partition_idx = Some(args[i].parse().expect("invalid --partition"));
            }
            "--budget-secs" => {
                i += 1;
                budget_secs = args[i].parse().expect("invalid --budget-secs");
            }
            "--shard-index" => {
                i += 1;
                shard_index = Some(args[i].parse().expect("invalid --shard-index"));
            }
            "--shard-count" => {
                i += 1;
                shard_count = Some(args[i].parse().expect("invalid --shard-count"));
            }
            other => {
                eprintln!("Unknown argument: {}", other);
                process::exit(2);
            }
        }
        i += 1;
    }

    if list_partitions {
        for (idx, p) in parts.iter().enumerate() {
            println!("{:>2}: {:?} (c1={})", idx, p, p.len());
        }
        return;
    }

    if verify_controls {
        run_controls();
        if !run_all && partition_idx.is_none() && shard_index.is_none() {
            return;
        }
    }

    let mut s2 = BitSet256::EMPTY;
    let mut s3 = BitSet256::EMPTY;
    let mut s4 = BitSet256::EMPTY;
    for v in 1..=N {
        match min_sz(v) {
            2 => s2.set(v),
            3 => s3.set(v),
            4 => s4.set(v),
            _ => {}
        }
    }
    assert_eq!(s2.count_ones(), 36);
    assert_eq!(s3.count_ones(), 84);
    assert_eq!(s4.count_ones(), 126);

    let compat = build_compat();
    let budget = Duration::from_secs(budget_secs);

    if final_subcases {
        let cases = build_final_subcases();
        let (si, sc) = match (shard_index, shard_count) {
            (Some(i), Some(c)) => (i, c),
            _ => (0, 1),
        };
        if sc == 0 || si >= sc {
            eprintln!("Invalid shard {}/{}", si, sc);
            process::exit(2);
        }
        let mut results_json = String::from("{\n  \"mode\": \"final_subcases\",\n  \"shard_index\": ");
        results_json.push_str(&format!("{},\n  \"shard_count\": {},\n  \"target\": {},\n  \"subcases\": [\n", si, sc, target));
        let mut first_row = true;
        for (pos, scase) in cases.iter().enumerate() {
            if pos % sc != si {
                continue;
            }
            let part = &parts[scase.part_idx];
            let sing_col = partition_to_sing_col(part);
            let c1 = part.len();
            let target_extra = target.saturating_sub(c1);
            let mut init_cand = build_init_cand(&sing_col, c1);
            if scase.forbid_all_other_pairs {
                for v in 1..=N {
                    if s2.contains(v) && !scase.seeds.contains(&v) {
                        init_cand.clear(v);
                    }
                }
            }
            for &fpair in &scase.extra_forbidden_pairs {
                init_cand.clear(fpair);
            }
            let res = run_subcase(
                &sing_col,
                c1,
                init_cand,
                &compat,
                s2,
                s3,
                s4,
                target_extra,
                &scase.seeds,
                budget,
            );
            let status = if res.found {
                "FOUND"
            } else if res.timed_out {
                "TIMED_OUT"
            } else {
                "CLOSED"
            };
            println!(
                "FINAL_SHARD {}/{} | case={:>2} label={:<15} part={:?} tgt={} nodes={} best={} status={} ms={}",
                si, sc, pos, scase.label, part, target_extra, res.nodes, res.best_depth, status, res.elapsed_ms
            );
            if !first_row {
                results_json.push_str(",\n");
            }
            first_row = false;
            results_json.push_str(&format!(
                "    {{\"case\": {}, \"label\": \"{}\", \"partition\": \"{:?}\", \"tgt\": {}, \"nodes\": {}, \"best\": {}, \"status\": \"{}\", \"ms\": {}}}",
                pos, scase.label, part, target_extra, res.nodes, res.best_depth, status, res.elapsed_ms
            ));
        }
        results_json.push_str("\n  ]\n}\n");
        if let Ok(path) = env::var("OFFLOAD_RESULT_PATH") {
            std::fs::write(&path, &results_json).expect("failed to write OFFLOAD_RESULT_PATH");
        }
        return;
    }

    if let (Some(si), Some(sc)) = (shard_index, shard_count) {
        const HEAVY_PARTS: [usize; 13] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 18];
        if sc == 0 || si >= sc {
            eprintln!("Invalid shard {}/{}", si, sc);
            process::exit(2);
        }
        let mut results_json = String::from("{\n  \"shard_index\": ");
        results_json.push_str(&format!("{},\n  \"shard_count\": {},\n  \"target\": {},\n  \"partitions\": [\n", si, sc, target));
        let mut first_row = true;
        for (pos, &idx) in HEAVY_PARTS.iter().enumerate() {
            if pos % sc != si {
                continue;
            }
            let p = &parts[idx];
            let (found, timed_out, nodes, best, ms, n2, n3, n4, cand, ub_n1, ub_clq) =
                solve_partition(idx, p, target, &compat, s2, s3, s4, budget, true);
            let status = if found {
                "FOUND"
            } else if timed_out {
                "TIMED_OUT"
            } else {
                "CLOSED"
            };
            println!(
                "SHARD {}/{} | idx={:>2} part={:?} c1={} tgt={} n2={} n3={} n4={} cand={} ub_n1={} ub_clq={} nodes={} best={} status={} ms={}",
                si, sc, idx, p, p.len(), target.saturating_sub(p.len()), n2, n3, n4, cand, ub_n1, ub_clq, nodes, best, status, ms
            );
            if !first_row {
                results_json.push_str(",\n");
            }
            first_row = false;
            results_json.push_str(&format!(
                "    {{\"idx\": {}, \"partition\": \"{:?}\", \"c1\": {}, \"tgt\": {}, \"nodes\": {}, \"best\": {}, \"status\": \"{}\", \"ms\": {}}}",
                idx, p, p.len(), target.saturating_sub(p.len()), nodes, best, status, ms
            ));
        }
        results_json.push_str("\n  ]\n}\n");
        if let Ok(path) = env::var("OFFLOAD_RESULT_PATH") {
            std::fs::write(&path, &results_json).expect("failed to write OFFLOAD_RESULT_PATH");
        }
        return;
    }

    if let Some(idx) = partition_idx {
        if idx >= parts.len() {
            eprintln!("Partition index {} out of range 0..{}", idx, parts.len() - 1);
            process::exit(2);
        }
        let p = &parts[idx];
        let (found, timed_out, nodes, best, ms, n2, n3, n4, cand, ub_n1, ub_clq) =
            solve_partition(idx, p, target, &compat, s2, s3, s4, budget, true);
        let status = if found {
            "FOUND"
        } else if timed_out {
            "TIMED_OUT"
        } else {
            "CLOSED"
        };
        println!(
            "idx={:>2} part={:?} c1={} tgt={} n2={} n3={} n4={} cand={} ub_n1={} ub_clq={} nodes={} best={} status={} ms={}",
            idx, p, p.len(), target.saturating_sub(p.len()), n2, n3, n4, cand, ub_n1, ub_clq, nodes, best, status, ms
        );
        return;
    }

    if run_all {
        println!(
            "=== ar*(9) <= {} | ALL p(9)=30 PARTITIONS (budget={}s/partition) ===",
            target - 1,
            budget_secs
        );
        println!(
            "{:>3} {:<25} {:>2} {:>3} {:>3} {:>3} {:>4} {:>4} {:>6} {:>6} {:>10} {:>4} {:>10} {:>8}",
            "idx", "Partition", "c1", "tgt", "n2", "n3", "n4", "cand", "ub_n1", "ub_clq", "nodes", "best", "status", "ms"
        );
        println!("{}", "-".repeat(115));
        let mut closed = 0usize;
        let mut timed_out_list = Vec::new();
        let mut found_list = Vec::new();
        let mut total_nodes = 0u64;
        let t_all = Instant::now();
        for (idx, p) in parts.iter().enumerate() {
            let (found, timed_out, nodes, best, ms, n2, n3, n4, cand, ub_n1, ub_clq) =
                solve_partition(idx, p, target, &compat, s2, s3, s4, budget, false);
            total_nodes += nodes;
            let status = if found {
                found_list.push(idx);
                "FOUND"
            } else if timed_out {
                timed_out_list.push(idx);
                "TIMED_OUT"
            } else {
                closed += 1;
                "CLOSED"
            };
            println!(
                "{:>3} {:<25} {:>2} {:>3} {:>3} {:>3} {:>4} {:>4} {:>6} {:>6} {:>10} {:>4} {:>10} {:>8}",
                idx,
                format!("{:?}", p),
                p.len(),
                target.saturating_sub(p.len()),
                n2,
                n3,
                n4,
                cand,
                ub_n1,
                ub_clq,
                nodes,
                best,
                status,
                ms
            );
        }
        println!("{}", "-".repeat(115));
        println!(
            "SUMMARY: CLOSED={}/30 | TIMED_OUT={} {:?} | FOUND={} {:?} | total_nodes={} | total_ms={}",
            closed,
            timed_out_list.len(),
            timed_out_list,
            found_list.len(),
            found_list,
            total_nodes,
            t_all.elapsed().as_millis()
        );
        return;
    }

    // Default: run controls + help hint
    run_controls();
    println!("Use --list-partitions, --target 59 --partition <idx>, or --all --budget-secs <N>.");
}
