#![forbid(unsafe_code)]

//! Deterministic zero-float, zero-unsafe Rust verifier and UNSAT refutation-tree
//! certificate generator for:
//! "Exact Goodness Threshold and Arbitrarily Large Odd-Girth / Chromatic-Number
//!  Separation in Doubly Iterated Generalized Mycielskians"
//!
//! Usage:
//!   verify_goodness_threshold                (runs full verification + 6 tamper tests)
//!   verify_goodness_threshold --emit-lean <path>  (also writes Lean 4 CertData.lean)

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};

/// Undirected simple graph with canonical edge orientation (u < v).
struct Graph {
    n: usize,
    adj: Vec<Vec<(usize, usize, bool)>>, // (neighbor, edge_id, is_forward_u_lt_v)
    edges: Vec<(usize, usize)>,
}

impl Graph {
    fn new(n: usize) -> Self {
        Self {
            n,
            adj: vec![vec![]; n],
            edges: Vec::new(),
        }
    }

    fn add_edge(&mut self, u: usize, v: usize) {
        if u == v {
            return;
        }
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        if self.adj[a].iter().any(|&(w, _, _)| w == b) {
            return;
        }
        let eid = self.edges.len();
        self.edges.push((a, b));
        self.adj[a].push((b, eid, true));
        self.adj[b].push((a, eid, false));
    }
}

/// Vertex encoding matching Lean 4 `decodeVert r r1`:
/// - `0` => `none` (outer apex `ω₂`)
/// - `1 + b` (`0 ≤ b < r`) => `some (none, b)` (inner apex copies `(b, ω₁)`)
/// - `1 + r + (b * r1 + a) * (2*r + 1) + v` => `some (some (v, a), b)`
fn build_double_myc(r: usize, r1: usize) -> Graph {
    let m = 2 * r + 1;
    let n = 1 + r + r * r1 * m;
    let mut g = Graph::new(n);

    let apex2 = 0usize;
    let inner_apex = |b: usize| -> usize { 1 + b };
    let vtx = |b: usize, a: usize, v: usize| -> usize { 1 + r + (b * r1 + a) * m + v };

    // Edges of inner graph H = M_{r1}(C_{2r+1}), indexed as inner vertices:
    // inner_idx: 0..(r1*m) for (a, v), and r1*m for ω₁
    let inner_n = r1 * m + 1;
    let w1_idx = r1 * m;
    let mut h_edges: Vec<(usize, usize)> = Vec::new();
    for v in 0..m {
        let u = (v + 1) % m;
        h_edges.push((v, u)); // a = 0 to a = 0
        for a in 0..(r1 - 1) {
            h_edges.push((a * m + v, (a + 1) * m + u));
            h_edges.push(((a + 1) * m + v, a * m + u));
        }
    }
    for v in 0..m {
        h_edges.push((w1_idx, (r1 - 1) * m + v));
    }

    let lift = |b: usize, hx: usize| -> usize {
        if hx == w1_idx {
            inner_apex(b)
        } else {
            vtx(b, hx / m, hx % m)
        }
    };

    for &(hx, hy) in &h_edges {
        g.add_edge(lift(0, hx), lift(0, hy));
        for b in 0..(r - 1) {
            g.add_edge(lift(b, hx), lift(b + 1, hy));
            g.add_edge(lift(b + 1, hx), lift(b, hy));
        }
    }
    for hx in 0..inner_n {
        g.add_edge(apex2, lift(r - 1, hx));
    }
    g
}

/// 2D staircase-wedge coloring χ_{r, r1} matching Lean 4 `staircaseWedgeColor`.
fn staircase_wedge_color(r: usize, r1: usize, idx: usize) -> bool {
    if idx == 0 {
        return false;
    }
    if idx <= r {
        let b = idx - 1;
        return (r - b) % 2 == 1;
    }
    let m = 2 * r + 1;
    let rem = idx - 1 - r;
    let v = rem % m;
    let ab = rem / m;
    let a = ab % r1;
    let b = ab / r1;
    let f = (a + b + 1 <= r1)
        && (b <= v)
        && (v + b + 2 <= 2 * r)
        && ((v - b) % 2 == 0);
    let parity = (r - b) % 2 == 1;
    f ^ parity
}

fn is_peak(r: usize, r1: usize, idx: usize) -> bool {
    if idx <= r {
        return false;
    }
    let m = 2 * r + 1;
    let rem = idx - 1 - r;
    let v = rem % m;
    let ab = rem / m;
    let a = ab % r1;
    let b = ab / r1;
    b == r - 1 && a == r && v == r - 1
}

/// Peak-Source Staircase Orientation D_r on M_r(M_{2r-1}(C_{2r+1})).
/// `flip_tie = false` uses `u < v`; `flip_tie = true` uses `u > v` on non-peak mono edges.
/// `peak_out = true` is the valid peak-source rule; `peak_out = false` is a fault-injection mode.
fn peak_source_dir(
    r: usize,
    r1: usize,
    u: usize,
    v: usize,
    flip_tie: bool,
    peak_out: bool,
    apply_peak_rule: bool,
    corrupt_peak_color: bool,
) -> bool {
    let mut cu = staircase_wedge_color(r, r1, u);
    let mut cv = staircase_wedge_color(r, r1, v);
    if corrupt_peak_color {
        if is_peak(r, r1, u) {
            cu = !cu;
        }
        if is_peak(r, r1, v) {
            cv = !cv;
        }
    }
    if cu != cv {
        !cu
    } else if apply_peak_rule && is_peak(r, r1, u) {
        peak_out
    } else if apply_peak_rule && is_peak(r, r1, v) {
        !peak_out
    } else if flip_tie {
        u > v
    } else {
        u < v
    }
}

/// Enumerate all undirected simple g-cycles (deduplicated up to rotation and reversal),
/// storing `(edge_id, is_forward)` along each cycle, plus the vertex list.
fn enum_cycles(g: &Graph, g_len: usize) -> Vec<(Vec<usize>, Vec<(usize, bool)>)> {
    let mut raw: Vec<(Vec<usize>, Vec<(usize, bool)>)> = Vec::new();
    let mut visited = vec![false; g.n];
    let mut verts: Vec<usize> = Vec::with_capacity(g_len);
    let mut path: Vec<(usize, bool)> = Vec::with_capacity(g_len);

    fn dfs(
        g: &Graph,
        start: usize,
        curr: usize,
        depth: usize,
        g_len: usize,
        visited: &mut [bool],
        verts: &mut Vec<usize>,
        path: &mut Vec<(usize, bool)>,
        out: &mut Vec<(Vec<usize>, Vec<(usize, bool)>)>,
    ) {
        if depth == g_len - 1 {
            for &(nxt, eid, dir) in &g.adj[curr] {
                if nxt == start {
                    path.push((eid, dir));
                    out.push((verts.clone(), path.clone()));
                    path.pop();
                    break;
                }
            }
            return;
        }
        for &(nxt, eid, dir) in &g.adj[curr] {
            if nxt > start && !visited[nxt] {
                visited[nxt] = true;
                verts.push(nxt);
                path.push((eid, dir));
                dfs(g, start, nxt, depth + 1, g_len, visited, verts, path, out);
                path.pop();
                verts.pop();
                visited[nxt] = false;
            }
        }
    }

    for s in 0..g.n {
        visited[s] = true;
        verts.push(s);
        dfs(g, s, s, 0, g_len, &mut visited, &mut verts, &mut path, &mut raw);
        verts.pop();
        visited[s] = false;
    }
    raw.into_iter()
        .filter(|(_, c)| c[0].0 < c[g_len - 1].0)
        .collect()
}

/// Count bad g-cycles (transCount != 1) under an orientation specified on canonical edges.
fn count_bad_cycles(
    cycles: &[(Vec<usize>, Vec<(usize, bool)>)],
    edge_dir: &[bool], // true means u -> v for canonical (u < v)
) -> usize {
    let mut bad = 0usize;
    for (_, cyc) in cycles {
        let k = cyc.len();
        let mut trans = 0usize;
        for i in 0..k {
            let (e1, f1) = cyc[i];
            let (e2, f2) = cyc[(i + 1) % k];
            let d1 = if f1 { edge_dir[e1] } else { !edge_dir[e1] };
            let d2 = if f2 { edge_dir[e2] } else { !edge_dir[e2] };
            if d1 == d2 {
                trans += 1;
            }
        }
        if trans != 1 {
            bad += 1;
        }
    }
    bad
}

fn verify_dr_instance(
    r: usize,
    flip_tie: bool,
    peak_out: bool,
    apply_peak_rule: bool,
    corrupt_peak_color: bool,
) -> (usize, usize, usize, usize) {
    let r1 = 2 * r - 1;
    let g = build_double_myc(r, r1);
    let cycs = enum_cycles(&g, 2 * r + 1);
    let mut edge_dir = vec![false; g.edges.len()];
    for (eid, &(u, v)) in g.edges.iter().enumerate() {
        edge_dir[eid] = peak_source_dir(
            r,
            r1,
            u,
            v,
            flip_tie,
            peak_out,
            apply_peak_rule,
            corrupt_peak_color,
        );
    }
    let bad = count_bad_cycles(&cycs, &edge_dir);
    (g.n, g.edges.len(), cycs.len(), bad)
}

/// Explicit DPLL refutation tree for `¬ IsGoodAt`.
#[derive(Clone)]
enum RefTree {
    /// Conflict witnessed by cycle `cyc_idx` (either >= 2 same-dir pairs or 0 same-dir pairs when fully assigned).
    Conflict(usize),
    /// Unit propagation: `cyc_idx` already has 1 same-dir pair and forces `edge = val` (bool: true => +1, false => -1).
    Prop(usize, bool, usize, Box<RefTree>),
    /// Case split on `edge`: `left` assumes `edge = true` (+1), `right` assumes `edge = false` (-1).
    Branch(usize, Box<RefTree>, Box<RefTree>),
}

struct TreeBuilder<'a> {
    m: usize,
    cycles: &'a [(Vec<usize>, Vec<(usize, bool)>)],
    edge_cycles: Vec<Vec<usize>>,
    assign: Vec<i8>, // 0 = unset, 1 = true (u -> v), -1 = false (v -> u)
    branches: usize,
    props: usize,
    conflicts: usize,
}

impl<'a> TreeBuilder<'a> {
    fn new(m: usize, cycles: &'a [(Vec<usize>, Vec<(usize, bool)>)]) -> Self {
        let mut edge_cycles = vec![vec![]; m];
        for (ci, (_, cyc)) in cycles.iter().enumerate() {
            for &(eid, _) in cyc {
                edge_cycles[eid].push(ci);
            }
        }
        Self {
            m,
            cycles,
            edge_cycles,
            assign: vec![0; m],
            branches: 0,
            props: 0,
            conflicts: 0,
        }
    }

    /// Propagate and return `Err(conflict_cyc_idx)` or `Ok(list_of_(eid, val, reason_cyc))`.
    fn propagate(
        &mut self,
        trail: &mut Vec<usize>,
        mut queue: Vec<usize>,
    ) -> Result<Vec<(usize, bool, usize)>, (Vec<(usize, bool, usize)>, usize)> {
        let mut steps: Vec<(usize, bool, usize)> = Vec::new();
        while let Some(ci) = queue.pop() {
            let cyc = &self.cycles[ci].1;
            let k = cyc.len();
            let mut same_pairs = 0usize;
            let mut unset_cnt = 0usize;
            for i in 0..k {
                let (e1, d1) = cyc[i];
                let a1 = self.assign[e1];
                if a1 == 0 {
                    unset_cnt += 1;
                    continue;
                }
                let (e2, d2) = cyc[(i + 1) % k];
                let a2 = self.assign[e2];
                if a2 == 0 {
                    continue;
                }
                let s1 = if d1 { a1 } else { -a1 };
                let s2 = if d2 { a2 } else { -a2 };
                if s1 == s2 {
                    same_pairs += 1;
                    if same_pairs > 1 {
                        self.conflicts += 1;
                        return Err((steps, ci));
                    }
                }
            }
            if unset_cnt == 0 {
                if same_pairs != 1 {
                    self.conflicts += 1;
                    return Err((steps, ci));
                }
                continue;
            }
            if same_pairs == 1 {
                // Force every unassigned edge adjacent to an assigned edge in `cyc`
                let mut forced: Vec<(usize, i8)> = Vec::new();
                for i in 0..k {
                    let (e1, d1) = cyc[i];
                    let (e2, d2) = cyc[(i + 1) % k];
                    let a1 = self.assign[e1];
                    let a2 = self.assign[e2];
                    if a1 != 0 && a2 == 0 {
                        let s1 = if d1 { a1 } else { -a1 };
                        let want_a2 = if d2 { -s1 } else { s1 };
                        forced.push((e2, want_a2));
                    } else if a1 == 0 && a2 != 0 {
                        let s2 = if d2 { a2 } else { -a2 };
                        let want_a1 = if d1 { -s2 } else { s2 };
                        forced.push((e1, want_a1));
                    }
                }
                for (eid, val) in forced {
                    if self.assign[eid] == 0 {
                        self.assign[eid] = val;
                        trail.push(eid);
                        self.props += 1;
                        steps.push((eid, val == 1, ci));
                        for &nci in &self.edge_cycles[eid] {
                            queue.push(nci);
                        }
                    } else if self.assign[eid] != val {
                        self.conflicts += 1;
                        return Err((steps, ci));
                    }
                }
            }
        }
        Ok(steps)
    }

    fn wrap_props(steps: Vec<(usize, bool, usize)>, mut body: RefTree) -> RefTree {
        for (eid, val, ci) in steps.into_iter().rev() {
            body = RefTree::Prop(eid, val, ci, Box::new(body));
        }
        body
    }

    /// 1-step lookahead branching heuristic: probe top-24 candidate edges by testing
    /// both `e = +1` and `e = -1`. Immediately prefer any failed literal (one side conflicts),
    /// otherwise maximize `(min_props + 1) * (max_props + 1)` to minimize total tree size!
    fn pick_branch_edge(&mut self) -> Option<usize> {
        let mut cands: Vec<(u64, usize)> = Vec::new();
        for e in 0..self.m {
            if self.assign[e] != 0 {
                continue;
            }
            let mut score = 1u64;
            for &ci in &self.edge_cycles[e] {
                let cyc = &self.cycles[ci].1;
                let mut assigned_cnt = 0u64;
                for &(oe, _) in cyc {
                    if self.assign[oe] != 0 {
                        assigned_cnt += 1;
                    }
                }
                if assigned_cnt > 0 {
                    score += 1u64 << (assigned_cnt.min(6) * 2);
                } else {
                    score += 1;
                }
            }
            cands.push((score, e));
        }
        if cands.is_empty() {
            return None;
        }
        cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        cands.truncate(24);

        let mut best_e = cands[0].1;
        let mut best_metric: (u8, u64) = (0, 0);
        for &(_, e) in &cands {
            let mut scores = [0u64; 2];
            let mut conflicts = 0u8;
            for (idx, &val) in [1i8, -1i8].iter().enumerate() {
                let mut trail = vec![e];
                self.assign[e] = val;
                let q = self.edge_cycles[e].clone();
                match self.propagate(&mut trail, q) {
                    Err(_) => {
                        conflicts += 1;
                        scores[idx] = 10000;
                    }
                    Ok(steps) => {
                        scores[idx] = steps.len() as u64;
                    }
                }
                for te in trail {
                    self.assign[te] = 0;
                }
            }
            let lo = scores[0].min(scores[1]);
            let hi = scores[0].max(scores[1]);
            let metric = (conflicts, (lo + 1) * (hi + 1) + lo * 16);
            if metric > best_metric {
                best_metric = metric;
                best_e = e;
                if conflicts == 2 {
                    break;
                }
            }
        }
        Some(best_e)
    }

    fn refute(&mut self) -> Option<RefTree> {
        let e = self.pick_branch_edge()?;
        self.branches += 1;

        // Left branch: e = true (+1)
        let left_tree = {
            let mut trail = vec![e];
            self.assign[e] = 1;
            let q = self.edge_cycles[e].clone();
            let res = match self.propagate(&mut trail, q) {
                Err((steps, ci)) => Some(Self::wrap_props(steps, RefTree::Conflict(ci))),
                Ok(steps) => self.refute().map(|sub| Self::wrap_props(steps, sub)),
            };
            for te in trail {
                self.assign[te] = 0;
            }
            res?
        };

        // Right branch: e = false (-1)
        let right_tree = {
            let mut trail = vec![e];
            self.assign[e] = -1;
            let q = self.edge_cycles[e].clone();
            let res = match self.propagate(&mut trail, q) {
                Err((steps, ci)) => Some(Self::wrap_props(steps, RefTree::Conflict(ci))),
                Ok(steps) => self.refute().map(|sub| Self::wrap_props(steps, sub)),
            };
            for te in trail {
                self.assign[te] = 0;
            }
            res?
        };

        Some(RefTree::Branch(e, Box::new(left_tree), Box::new(right_tree)))
    }
}

/// Independent checker for a `RefTree` (mirrors Lean 4 `checkRefTree` exactly).
fn check_ref_tree(
    m: usize,
    cycles: &[(Vec<usize>, Vec<(usize, bool)>)],
    tree: &RefTree,
    assign: &mut [i8],
) -> bool {
    match tree {
        RefTree::Conflict(ci) => {
            if *ci >= cycles.len() {
                return false;
            }
            let cyc = &cycles[*ci].1;
            let k = cyc.len();
            let mut same_pairs = 0usize;
            let mut all_set = true;
            for i in 0..k {
                let (e1, d1) = cyc[i];
                let (e2, d2) = cyc[(i + 1) % k];
                if e1 >= m || e2 >= m {
                    return false;
                }
                let a1 = assign[e1];
                let a2 = assign[e2];
                if a1 == 0 {
                    all_set = false;
                }
                if a1 != 0 && a2 != 0 {
                    let s1 = if d1 { a1 } else { -a1 };
                    let s2 = if d2 { a2 } else { -a2 };
                    if s1 == s2 {
                        same_pairs += 1;
                    }
                }
            }
            same_pairs >= 2 || (all_set && same_pairs != 1)
        }
        RefTree::Prop(eid, val, ci, next) => {
            if *eid >= m || *ci >= cycles.len() || assign[*eid] != 0 {
                return false;
            }
            // Verify that setting `eid = !val` immediately causes `Conflict(ci)`!
            assign[*eid] = if *val { -1 } else { 1 };
            let bad_opp = check_ref_tree(m, cycles, &RefTree::Conflict(*ci), assign);
            if !bad_opp {
                assign[*eid] = 0;
                return false;
            }
            assign[*eid] = if *val { 1 } else { -1 };
            let ok = check_ref_tree(m, cycles, next, assign);
            assign[*eid] = 0;
            ok
        }
        RefTree::Branch(eid, left, right) => {
            if *eid >= m || assign[*eid] != 0 {
                return false;
            }
            assign[*eid] = 1;
            let ok_l = check_ref_tree(m, cycles, left, assign);
            assign[*eid] = -1;
            let ok_r = check_ref_tree(m, cycles, right, assign);
            assign[*eid] = 0;
            ok_l && ok_r
        }
    }
}


/// Dead-step pruning: remove any `Prop(e, _, _, next)` whose assigned edge `e` is never
/// referenced by any cycle in `next`. Returns `(pruned_tree, edges_used_in_pruned_tree)`.
fn prune_tree(
    tree: &RefTree,
    cycles: &[(Vec<usize>, Vec<(usize, bool)>)],
) -> (RefTree, HashSet<usize>) {
    match tree {
        RefTree::Conflict(ci) => {
            let mut used = HashSet::new();
            for &(e, _) in &cycles[*ci].1 {
                used.insert(e);
            }
            (RefTree::Conflict(*ci), used)
        }
        RefTree::Prop(e, v, ci, next) => {
            let (pnext, mut used) = prune_tree(next, cycles);
            if !used.contains(e) {
                return (pnext, used);
            }
            for &(ce, _) in &cycles[*ci].1 {
                used.insert(ce);
            }
            (RefTree::Prop(*e, *v, *ci, Box::new(pnext)), used)
        }
        RefTree::Branch(e, l, r) => {
            let (pl, ul) = prune_tree(l, cycles);
            if !ul.contains(e) {
                return (pl, ul);
            }
            let (pr, ur) = prune_tree(r, cycles);
            if !ur.contains(e) {
                return (pr, ur);
            }
            let mut used = ul;
            used.extend(ur);
            (RefTree::Branch(*e, Box::new(pl), Box::new(pr)), used)
        }
    }
}

fn collect_used_cycles(tree: &RefTree, out: &mut HashSet<usize>) {
    match tree {
        RefTree::Conflict(ci) => {
            out.insert(*ci);
        }
        RefTree::Prop(_, _, ci, next) => {
            out.insert(*ci);
            collect_used_cycles(next, out);
        }
        RefTree::Branch(_, l, r) => {
            collect_used_cycles(l, out);
            collect_used_cycles(r, out);
        }
    }
}

fn remap_tree(tree: &RefTree, cmap: &HashMap<usize, usize>) -> RefTree {
    match tree {
        RefTree::Conflict(ci) => RefTree::Conflict(cmap[ci]),
        RefTree::Prop(e, v, ci, next) => {
            RefTree::Prop(*e, *v, cmap[ci], Box::new(remap_tree(next, cmap)))
        }
        RefTree::Branch(e, l, r) => {
            RefTree::Branch(*e, Box::new(remap_tree(l, cmap)), Box::new(remap_tree(r, cmap)))
        }
    }
}

fn count_tree_nodes(tree: &RefTree) -> (usize, usize, usize) {
    match tree {
        RefTree::Conflict(_) => (0, 0, 1),
        RefTree::Prop(_, _, _, next) => {
            let (b, p, c) = count_tree_nodes(next);
            (b, p + 1, c)
        }
        RefTree::Branch(_, l, r) => {
            let (b1, p1, c1) = count_tree_nodes(l);
            let (b2, p2, c2) = count_tree_nodes(r);
            (b1 + b2 + 1, p1 + p2, c1 + c2)
        }
    }
}

#[derive(Clone)]
struct CompactCert {
    name: String,
    edges: Vec<(usize, usize)>,
    used_cycles: Vec<(Vec<usize>, Vec<(usize, bool)>)>,
    tree: RefTree,
}

fn build_unsat_cert(name: &str, r: usize, r1: usize) -> CompactCert {
    let g = build_double_myc(r, r1);
    let cycs = enum_cycles(&g, 2 * r + 1);
    let mut tb = TreeBuilder::new(g.edges.len(), &cycs);

    // Symmetry breaking on edge 0: global orientation reversal preserves IsAlternating,
    // so if e0 = true (+1) has a refutation tree, e0 = false (-1) is its exact negation!
    // Even cleaner for Lean: prove e0 = true has a refutation tree, and by `Orientation.reverse`
    // any orientation D has either `D.dir u0 v0 = true` or `D.reverse.dir u0 v0 = true`!
    let mut trail = vec![0usize];
    tb.assign[0] = 1;
    let q = tb.edge_cycles[0].clone();
    let full_tree = match tb.propagate(&mut trail, q) {
        Err((steps, ci)) => TreeBuilder::wrap_props(steps, RefTree::Conflict(ci)),
        Ok(steps) => {
            let sub = tb.refute().expect("Expected UNSAT instance!");
            TreeBuilder::wrap_props(steps, sub)
        }
    };
    for te in trail {
        tb.assign[te] = 0;
    }

    // Verify full_tree with assign[0] = 1
    let mut check_assign = vec![0i8; g.edges.len()];
    check_assign[0] = 1;
    assert!(
        check_ref_tree(g.edges.len(), &cycs, &full_tree, &mut check_assign),
        "RefTree self-check failed for {}",
        name
    );

    // Dead-step prune `full_tree` before compactifying
    let (full_tree, _) = prune_tree(&full_tree, &cycs);

    // Compactify: keep only cycles actually cited in `full_tree`
    let mut used_set = HashSet::new();
    collect_used_cycles(&full_tree, &mut used_set);
    let mut used_sorted: Vec<usize> = used_set.into_iter().collect();
    used_sorted.sort_unstable();
    let mut cmap = HashMap::new();
    let mut used_cycles = Vec::with_capacity(used_sorted.len());
    for (new_idx, old_idx) in used_sorted.into_iter().enumerate() {
        cmap.insert(old_idx, new_idx);
        used_cycles.push(cycs[old_idx].clone());
    }
    let compact_tree = remap_tree(&full_tree, &cmap);

    // Re-verify compact_tree
    let mut check_assign2 = vec![0i8; g.edges.len()];
    check_assign2[0] = 1;
    assert!(
        check_ref_tree(g.edges.len(), &used_cycles, &compact_tree, &mut check_assign2),
        "Compact RefTree self-check failed for {}",
        name
    );

    let (b, p, c) = count_tree_nodes(&compact_tree);
    println!(
        "[UNSAT CERT] {:12} (n={}, m={}, total_cycles={}): branches={}, props={}, conflicts={}, cited_cycles={}",
        name,
        g.n,
        g.edges.len(),
        cycs.len(),
        b,
        p,
        c,
        used_cycles.len()
    );

    CompactCert {
        name: name.to_string(),
        edges: g.edges,
        used_cycles,
        tree: compact_tree,
    }
}

fn tree_size(tree: &RefTree) -> usize {
    match tree {
        RefTree::Conflict(_) => 1,
        RefTree::Prop(_, _, _, next) => 1 + tree_size(next),
        RefTree::Branch(_, l, r) => 1 + tree_size(l) + tree_size(r),
    }
}

/// Emit `tree` as chunked private helper defs (each <= 80 nodes) so Lean elaborates
/// in O(1) recursion depth without needing large `maxRecDepth`.
fn emit_chunked_tree<W: Write>(
    w: &mut W,
    prefix: &str,
    tree: &RefTree,
    counter: &mut usize,
) -> std::io::Result<String> {
    fn write_inline<W: Write>(
        w: &mut W,
        prefix: &str,
        tree: &RefTree,
        budget: usize,
        counter: &mut usize,
        defs: &mut Vec<(String, String)>,
    ) -> std::io::Result<String> {
        if budget == 0 {
            let name = emit_def(w, prefix, tree, counter, defs)?;
            return Ok(name);
        }
        match tree {
            RefTree::Conflict(ci) => Ok(format!("(.conflict {})", ci)),
            RefTree::Prop(e, v, ci, next) => {
                let nxt = write_inline(w, prefix, next, budget - 1, counter, defs)?;
                Ok(format!("(.prop {} {} {} {})", e, if *v { "true" } else { "false" }, ci, nxt))
            }
            RefTree::Branch(e, l, r) => {
                let ls = tree_size(l);
                let rs = tree_size(r);
                let l_str = if ls > budget / 2 {
                    emit_def(w, prefix, l, counter, defs)?
                } else {
                    write_inline(w, prefix, l, budget / 2, counter, defs)?
                };
                let r_str = if rs > budget / 2 {
                    emit_def(w, prefix, r, counter, defs)?
                } else {
                    write_inline(w, prefix, r, budget / 2, counter, defs)?
                };
                Ok(format!("(.branch {} {} {})", e, l_str, r_str))
            }
        }
    }

    fn emit_def<W: Write>(
        w: &mut W,
        prefix: &str,
        tree: &RefTree,
        counter: &mut usize,
        defs: &mut Vec<(String, String)>,
    ) -> std::io::Result<String> {
        let expr = write_inline(w, prefix, tree, 60, counter, defs)?;
        let id = *counter;
        *counter += 1;
        let name = format!("{}_sub_{}", prefix, id);
        defs.push((name.clone(), expr));
        Ok(name)
    }

    let mut defs = Vec::new();
    let root_expr = write_inline(w, prefix, tree, 60, counter, &mut defs)?;
    for (name, expr) in defs {
        writeln!(w, "private def {} : RefTree := {}", name, expr)?;
    }
    Ok(root_expr)
}

#[allow(dead_code)]
fn write_tree_lean<W: Write>(w: &mut W, tree: &RefTree) -> std::io::Result<()> {
    match tree {
        RefTree::Conflict(ci) => write!(w, "(.conflict {})", ci),
        RefTree::Prop(e, v, ci, next) => {
            write!(w, "(.prop {} {} {} ", e, if *v { "true" } else { "false" }, ci)?;
            write_tree_lean(w, next)?;
            write!(w, ")")
        }
        RefTree::Branch(e, l, r) => {
            write!(w, "(.branch {} ", e)?;
            write_tree_lean(w, l)?;
            write!(w, " ")?;
            write_tree_lean(w, r)?;
            write!(w, ")")
        }
    }
}

fn write_bintree<T, W: Write, F: Fn(&mut W, &T) -> std::io::Result<()>>(
    w: &mut W,
    items: &[(usize, &T)],
    fmt_leaf: &F,
) -> std::io::Result<()> {
    if items.is_empty() {
        return write!(w, ".empty");
    }
    if items.len() == 1 && items[0].0 == 0 {
        write!(w, "(.leaf ")?;
        fmt_leaf(w, items[0].1)?;
        return write!(w, ")");
    }
    let mut left: Vec<(usize, &T)> = Vec::new();
    let mut right: Vec<(usize, &T)> = Vec::new();
    for &(idx, val) in items {
        if idx % 2 == 0 {
            left.push((idx / 2, val));
        } else {
            right.push((idx / 2, val));
        }
    }
    write!(w, "(.node ")?;
    write_bintree(w, &left, fmt_leaf)?;
    write!(w, " ")?;
    write_bintree(w, &right, fmt_leaf)?;
    write!(w, ")")
}

fn emit_lean_cert_data(path: &str, certs: &[CompactCert]) -> std::io::Result<()> {
    let file = File::create(path)?;
    let mut w = BufWriter::new(file);
    writeln!(w, "import RefTreeChecker")?;
    writeln!(w, "")?;
    writeln!(w, "/-!")?;
    writeln!(w, "# Compact Kernel-Checkable UNSAT Refutation Certificates")?;
    writeln!(w, "Auto-generated by `rust/verify_goodness_threshold.rs` (zero-float, zero-unsafe).")?;
    writeln!(w, "Every edge, cycle, and refutation step is verified by the Lean 4 kernel in `UnsatRefutation.lean`.")?;
    writeln!(w, "-/")?;
    writeln!(w, "")?;
    writeln!(w, "set_option maxRecDepth 20000")?;
    writeln!(w, "")?;
    writeln!(w, "namespace GoodnessThreshold")?;
    writeln!(w, "")?;
    for cert in certs {
        let prefix = cert.name.to_lowercase().replace('(', "_").replace(')', "");
        let edge_items: Vec<(usize, &(usize, usize))> = cert.edges.iter().enumerate().collect();
        writeln!(w, "def {}_edges : BinTree (Nat × Nat) :=", prefix)?;
        write!(w, "  ")?;
        write_bintree(&mut w, &edge_items, &|w, &(u, v)| write!(w, "({}, {})", u, v))?;
        writeln!(w, "")?;
        writeln!(w, "")?;

        let cyc_items: Vec<(usize, &(Vec<usize>, Vec<(usize, bool)>))> =
            cert.used_cycles.iter().enumerate().collect();
        // Split top 4 levels (up to 16 subtrees) into private defs so each def has <= 200 leaves!
        let mut cyc_cnt = 0usize;
        fn emit_chunked_bintree<T, W: Write, F: Fn(&mut W, &T) -> std::io::Result<()>>(
            w: &mut W,
            prefix: &str,
            ty: &str,
            items: &[(usize, &T)],
            fmt_leaf: &F,
            counter: &mut usize,
        ) -> std::io::Result<String> {
            if items.len() <= 120 {
                let id = *counter;
                *counter += 1;
                let name = format!("{}_csub_{}", prefix, id);
                write!(w, "private def {} : {} := ", name, ty)?;
                write_bintree(w, items, fmt_leaf)?;
                writeln!(w)?;
                return Ok(name);
            }
            let mut left: Vec<(usize, &T)> = Vec::new();
            let mut right: Vec<(usize, &T)> = Vec::new();
            for &(idx, val) in items {
                if idx % 2 == 0 {
                    left.push((idx / 2, val));
                } else {
                    right.push((idx / 2, val));
                }
            }
            let lname = emit_chunked_bintree(w, prefix, ty, &left, fmt_leaf, counter)?;
            let rname = emit_chunked_bintree(w, prefix, ty, &right, fmt_leaf, counter)?;
            Ok(format!("(.node {} {})", lname, rname))
        }
        let cyc_root = emit_chunked_bintree(
            &mut w,
            &prefix,
            "BinTree (List (Nat × Bool))",
            &cyc_items,
            &|w, (_, cyc)| {
                write!(w, "[")?;
                for (j, &(eid, dir)) in cyc.iter().enumerate() {
                    write!(w, "({}, {})", eid, if dir { "true" } else { "false" })?;
                    if j + 1 < cyc.len() {
                        write!(w, ", ")?;
                    }
                }
                write!(w, "]")
            },
            &mut cyc_cnt,
        )?;
        writeln!(w, "def {}_cycles : BinTree (List (Nat × Bool)) := {}", prefix, cyc_root)?;
        writeln!(w, "")?;

        let mut cnt = 0usize;
        let root_expr = emit_chunked_tree(&mut w, &prefix, &cert.tree, &mut cnt)?;
        writeln!(w, "def {}_tree : RefTree := {}", prefix, root_expr)?;
        writeln!(w, "")?;
    }
    writeln!(w, "end GoodnessThreshold")?;
    w.flush()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let emit_path = if args.len() >= 3 && args[1] == "--emit-lean" {
        Some(args[2].clone())
    } else {
        None
    };

    println!("=== PART 1: Exhaustive Verification of Peak-Source Orientation D_r (Theorem 1) ===");
    for &r in &[2usize, 3, 4] {
        let (n, m, c_cnt, bad_f) = verify_dr_instance(r, false, true, true, false);
        let (_, _, _, bad_t) = verify_dr_instance(r, true, true, true, false);
        println!(
            "r={} (M_{}(M_{}(C_{}))): n={}, m={}, {}-cycles={}, bad(tie=u<v)={}, bad(tie=u>v)={}",
            r,
            r,
            2 * r - 1,
            2 * r + 1,
            n,
            m,
            2 * r + 1,
            c_cnt,
            bad_f,
            bad_t
        );
        assert_eq!(bad_f, 0, "D_r failed for r={} (tie=u<v)", r);
        assert_eq!(bad_t, 0, "D_r failed for r={} (tie=u>v)", r);
    }

    println!("\n=== PART 2: Exact UNSAT Refutation-Tree Certificates (Theorem 3) ===");
    let cert_m2_2 = build_unsat_cert("m2_m2_c5", 2, 2);
    let cert_m3_3 = build_unsat_cert("m3_m3_c7", 3, 3);
    let cert_m3_4 = build_unsat_cert("m3_m4_c7", 3, 4);

    if let Some(ref p) = emit_path {
        emit_lean_cert_data(p, &[cert_m2_2.clone(), cert_m3_3.clone(), cert_m3_4.clone()])
            .expect("Failed to write Lean CertData");
        println!("[EMIT] Wrote Lean 4 certificates to {}", p);
    }

    println!("\n=== PART 3: 6 Live Fault-Injection Negative Tamper Tests ===");
    let mut tamper_passed = 0usize;

    // Tamper 1: Invert peak-source rule to peak-sink (peak_out = false) at r=2
    let (_, _, _, bad1) = verify_dr_instance(2, false, false, true, false);
    assert!(bad1 > 0, "Tamper 1 MUST fail!");
    println!("[TAMPER 1 PASS] Peak-sink inversion at r=2 detected: {} bad 5-cycles", bad1);
    tamper_passed += 1;

    // Tamper 2: Omit peak-source rule completely (apply_peak_rule = false) at r=3 with tie=u>v
    // At r=3, v_peak has higher rank than its mono neighbors (r-2, r-1, r-2/r), so tie=u<v gives sink!
    let (_, _, _, bad2) = verify_dr_instance(3, false, true, false, false);
    assert!(bad2 > 0, "Tamper 2 MUST fail!");
    println!("[TAMPER 2 PASS] Omitting peak-source rule at r=3 detected: {} bad 7-cycles", bad2);
    tamper_passed += 1;

    // Tamper 3: Corrupt color of v_peak in χ_{2,3} (making χ match ψ on Type I, breaking Type II!)
    let (_, _, _, bad3) = verify_dr_instance(2, false, true, true, true);
    assert!(bad3 > 0, "Tamper 3 MUST fail!");
    println!("[TAMPER 3 PASS] Corrupting χ(v_peak) at r=2 detected: {} bad 5-cycles", bad3);
    tamper_passed += 1;

    // Tamper 4: Drop the first cited cycle from M_2(M_2(C_5)) UNSAT certificate
    let mut assign4 = vec![0i8; cert_m2_2.edges.len()];
    assign4[0] = 1;
    let truncated_cycs = &cert_m2_2.used_cycles[..cert_m2_2.used_cycles.len() - 1];
    let ok4 = check_ref_tree(cert_m2_2.edges.len(), truncated_cycs, &cert_m2_2.tree, &mut assign4);
    assert!(!ok4, "Tamper 4 MUST fail!");
    println!("[TAMPER 4 PASS] Dropping cited cycle from M_2(M_2(C_5)) certificate rejected");
    tamper_passed += 1;

    // Tamper 5: Corrupt root edge assignment (start with assign[0] = -1 instead of +1) on M_3(M_3(C_7))
    // Wait: a polarity-inverted assignment shouldn't validate the unflipped tree!
    let mut assign5 = vec![0i8; cert_m3_3.edges.len()];
    assign5[0] = -1;
    let ok5 = check_ref_tree(cert_m3_3.edges.len(), &cert_m3_3.used_cycles, &cert_m3_3.tree, &mut assign5);
    assert!(!ok5, "Tamper 5 MUST fail!");
    println!("[TAMPER 5 PASS] Polarity-flipped root assumption on M_3(M_3(C_7)) tree rejected");
    tamper_passed += 1;

    // Tamper 6: Attempt to validate M_3(M_4(C_7)) tree with a corrupted propagation target
    let mut assign6 = vec![0i8; cert_m3_4.edges.len()];
    assign6[0] = 1;
    let corrupted_tree = match &cert_m3_4.tree {
        RefTree::Prop(e, v, ci, next) => RefTree::Prop(*e, !*v, *ci, next.clone()),
        RefTree::Branch(e, l, _) => RefTree::Branch(*e, l.clone(), Box::new(RefTree::Conflict(0))),
        RefTree::Conflict(_) => RefTree::Conflict(999999),
    };
    let ok6 = check_ref_tree(cert_m3_4.edges.len(), &cert_m3_4.used_cycles, &corrupted_tree, &mut assign6);
    assert!(!ok6, "Tamper 6 MUST fail!");
    println!("[TAMPER 6 PASS] Corrupted refutation node on M_3(M_4(C_7)) tree rejected");
    tamper_passed += 1;

    println!("\nALL CHECKS PASSED ({}/6 negative tamper tests detected).", tamper_passed);
}
