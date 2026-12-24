#![forbid(unsafe_code)]

//! Zero-float, `#![forbid(unsafe_code)]` independent computational verifier for:
//!   - Theorem 1: Universal Sub-Girth Double-Mycielskian Theorem (`max(a, b) mod 2`)
//!   - Theorem 2a: Critical-Boundary Sufficiency (`r1 >= 2r`, 2D Staircase-Wedge coloring)
//!   - Theorem 2b: Critical-Boundary Necessity (`r <= r1 <= 2r - 1`, exhaustive backtracking)
//!   - 6 Negative Tamper Tests confirming every mathematical boundary is sharp.
//!
//! Compile & run:
//!   rustc -O --edition 2024 -D warnings verify_double_mycielskian.rs -o /tmp/verify_double_mycielskian
//!   /tmp/verify_double_mycielskian

struct Graph {
    n: usize,
    adj: Vec<Vec<usize>>,
    adj_mat: Vec<Vec<bool>>,
}

impl Graph {
    fn new(n: usize) -> Self {
        Self {
            n,
            adj: vec![Vec::new(); n],
            adj_mat: vec![vec![false; n]; n],
        }
    }

    fn add_edge(&mut self, u: usize, v: usize) {
        if u != v && !self.adj_mat[u][v] {
            self.adj_mat[u][v] = true;
            self.adj_mat[v][u] = true;
            self.adj[u].push(v);
            self.adj[v].push(u);
        }
    }

    fn k2() -> Self {
        let mut g = Self::new(2);
        g.add_edge(0, 1);
        g
    }

    fn odd_cycle(m: usize) -> Self {
        let mut g = Self::new(m);
        for i in 0..m {
            g.add_edge(i, (i + 1) % m);
        }
        g
    }

    /// Generalized Mycielskian M_r(G):
    ///   vertex (v, b) = b * |V(G)| + v   for 0 <= b < r, 0 <= v < |V(G)|
    ///   apex omega    = r * |V(G)|
    fn gen_mycielskian(&self, r: usize) -> Self {
        let m = self.n;
        let total = r * m + 1;
        let apex = r * m;
        let mut out = Self::new(total);
        // Level 0 edges (base copy of G)
        for u in 0..m {
            for &v in &self.adj[u] {
                if u < v {
                    out.add_edge(u, v);
                }
            }
        }
        // Adjacent level edges: (u, b) ~ (v, b+1) iff u ~ v in G
        for b in 0..(r - 1) {
            for u in 0..m {
                for &v in &self.adj[u] {
                    out.add_edge(b * m + u, (b + 1) * m + v);
                }
            }
        }
        // Apex edges: omega ~ (v, r-1)
        for v in 0..m {
            out.add_edge(apex, (r - 1) * m + v);
        }
        out
    }

    /// Enumerate all canonical simple cycles of exact length `len` (up to rotation & reversal)
    /// and check whether `chi` has exact `mono_edges == 1` on every single one.
    /// Returns `(total_cycles, bad_cycles)`.
    fn verify_one_mono_cycles(&self, len: usize, chi: &[bool]) -> (u64, u64) {
        let mut total: u64 = 0;
        let mut bad: u64 = 0;
        let mut visited = vec![false; self.n];
        let mut path = Vec::with_capacity(len);

        #[allow(clippy::too_many_arguments)]
        fn dfs(
            g: &Graph,
            len: usize,
            chi: &[bool],
            start: usize,
            cur: usize,
            depth: usize,
            mono: usize,
            visited: &mut [bool],
            path: &mut Vec<usize>,
            total: &mut u64,
            bad: &mut u64,
        ) {
            if depth == len - 1 {
                if g.adj_mat[cur][start] && path[1] < cur {
                    let close_mono = usize::from(chi[cur] == chi[start]);
                    *total += 1;
                    if mono + close_mono != 1 {
                        *bad += 1;
                    }
                }
                return;
            }
            for &nxt in &g.adj[cur] {
                if nxt > start && !visited[nxt] {
                    visited[nxt] = true;
                    path.push(nxt);
                    let step_mono = usize::from(chi[cur] == chi[nxt]);
                    dfs(
                        g,
                        len,
                        chi,
                        start,
                        nxt,
                        depth + 1,
                        mono + step_mono,
                        visited,
                        path,
                        total,
                        bad,
                    );
                    path.pop();
                    visited[nxt] = false;
                }
            }
        }

        for start in 0..self.n {
            visited[start] = true;
            path.push(start);
            dfs(
                self,
                len,
                chi,
                start,
                start,
                0,
                0,
                &mut visited,
                &mut path,
                &mut total,
                &mut bad,
            );
            path.pop();
            visited[start] = false;
        }
        (total, bad)
    }

    /// Collect all simple cycles of exact length `len` for exhaustive necessity search.
    fn collect_cycles(&self, len: usize) -> Vec<Vec<usize>> {
        let mut cycles = Vec::new();
        let mut visited = vec![false; self.n];
        let mut path = Vec::with_capacity(len);

        fn dfs(
            g: &Graph,
            len: usize,
            start: usize,
            cur: usize,
            depth: usize,
            visited: &mut [bool],
            path: &mut Vec<usize>,
            cycles: &mut Vec<Vec<usize>>,
        ) {
            if depth == len - 1 {
                if g.adj_mat[cur][start] && path[1] < cur {
                    cycles.push(path.clone());
                }
                return;
            }
            for &nxt in &g.adj[cur] {
                if nxt > start && !visited[nxt] {
                    visited[nxt] = true;
                    path.push(nxt);
                    dfs(g, len, start, nxt, depth + 1, visited, path, cycles);
                    path.pop();
                    visited[nxt] = false;
                }
            }
        }

        for start in 0..self.n {
            visited[start] = true;
            path.push(start);
            dfs(self, len, start, start, 0, &mut visited, &mut path, &mut cycles);
            path.pop();
            visited[start] = false;
        }
        cycles
    }
}

/// Exhaustive backtracking solver for `1`-mono-`2`-colorability at length `len`.
/// Fixes `chi[apex] = false` by symmetry; orders vertices to prune as early as possible.
/// Returns `true` iff a valid `1`-mono-`2`-coloring exists.
fn exists_one_mono_coloring(g: &Graph, len: usize) -> bool {
    let cycles = g.collect_cycles(len);
    let n = g.n;
    // Order vertices: apex first, then BFS-like from highest cycle participation
    let mut deg_in_cycles = vec![0usize; n];
    for c in &cycles {
        for &v in c {
            deg_in_cycles[v] += 1;
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| {
        if a == n - 1 {
            std::cmp::Ordering::Less
        } else if b == n - 1 {
            std::cmp::Ordering::Greater
        } else {
            deg_in_cycles[b].cmp(&deg_in_cycles[a]).then(a.cmp(&b))
        }
    });
    let mut pos = vec![0usize; n];
    for (idx, &v) in order.iter().enumerate() {
        pos[v] = idx;
    }
    // Bucket each cycle by the maximum `pos` among its vertices (so it triggers the instant its last vertex is colored)
    let mut triggers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (ci, c) in cycles.iter().enumerate() {
        let max_p = c.iter().map(|&v| pos[v]).max().unwrap();
        triggers[max_p].push(ci);
    }

    let mut color = vec![false; n];
    fn backtrack(
        step: usize,
        order: &[usize],
        cycles: &[Vec<usize>],
        triggers: &[Vec<usize>],
        color: &mut [bool],
    ) -> bool {
        if step == order.len() {
            return true;
        }
        let v = order[step];
        let vals: &[bool] = if step == 0 { &[false] } else { &[false, true] };
        for &val in vals {
            color[v] = val;
            let mut ok = true;
            for &ci in &triggers[step] {
                let cyc = &cycles[ci];
                let mut mono = 0usize;
                for i in 0..cyc.len() {
                    let u = cyc[i];
                    let w = cyc[(i + 1) % cyc.len()];
                    if color[u] == color[w] {
                        mono += 1;
                    }
                }
                if mono != 1 {
                    ok = false;
                    break;
                }
            }
            if ok && backtrack(step + 1, order, cycles, triggers, color) {
                return true;
            }
        }
        false
    }

    backtrack(0, &order, &cycles, &triggers, &mut color)
}

/// Theorem 1 coloring `max(a, b) mod 2` for `M_r(M_r(H))`
fn max_parity_coloring(base_n: usize, r: usize) -> Vec<bool> {
    let m1 = r * base_n + 1;
    let total = r * m1 + 1;
    let mut chi = vec![false; total];
    let r_odd = (r % 2) == 1;
    chi[r * m1] = r_odd; // outer apex omega_2
    for b in 0..r {
        chi[b * m1 + r * base_n] = r_odd; // (omega_1, b)
        for a in 0..r {
            let val = (a.max(b) % 2) == 1;
            for v in 0..base_n {
                chi[b * m1 + a * base_n + v] = val;
            }
        }
    }
    chi
}

/// Theorem 2a coloring `staircaseWedgeColor` for `M_r(M_{r1}(C_{2r+1}))`
fn staircase_wedge_coloring(r: usize, r1: usize, use_staircase_bound: bool) -> Vec<bool> {
    let base_n = 2 * r + 1;
    let m1 = r1 * base_n + 1;
    let total = r * m1 + 1;
    let mut chi = vec![false; total];
    chi[r * m1] = false; // outer apex omega_2
    for b in 0..r {
        let parity = ((r - b) % 2) == 1;
        chi[b * m1 + r1 * base_n] = parity; // (omega_1, b): f = false
        for a in 0..r1 {
            for v in 0..base_n {
                let stair_ok = !use_staircase_bound || (a + b + 1 <= r1);
                let wedge_ok = b <= v && v + b + 2 <= 2 * r && (v - b) % 2 == 0;
                let f = stair_ok && wedge_ok;
                chi[b * m1 + a * base_n + v] = f ^ parity;
            }
        }
    }
    chi
}

fn main() {
    println!("=== Theorem 1: Universal Sub-Girth Double-Mycielskian Verification ===");
    for r in 1..=4 {
        let g = Graph::k2().gen_mycielskian(r).gen_mycielskian(r);
        let chi = max_parity_coloring(2, r);
        let (tot, bad) = g.verify_one_mono_cycles(2 * r + 1, &chi);
        println!("  M_{r}(M_{r}(K_2)): |V|={}, {}-cycles={}, bad={}", g.n, 2 * r + 1, tot, bad);
        assert!(tot > 0 && bad == 0, "Theorem 1 failed on M_{r}(M_{r}(K_2))");
    }
    {
        let r = 2;
        let g = Graph::odd_cycle(7).gen_mycielskian(r).gen_mycielskian(r);
        let chi = max_parity_coloring(7, r);
        let (tot, bad) = g.verify_one_mono_cycles(2 * r + 1, &chi);
        println!("  M_2(M_2(C_7)): |V|={}, 5-cycles={}, bad={}", g.n, tot, bad);
        assert!(tot > 0 && bad == 0, "Theorem 1 failed on M_2(M_2(C_7))");
    }

    println!("\n=== Theorem 2a: Critical-Boundary Sufficiency (r1 >= 2r) ===");
    for &(r, r1) in &[(1, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7)] {
        let g = Graph::odd_cycle(2 * r + 1).gen_mycielskian(r1).gen_mycielskian(r);
        let chi = staircase_wedge_coloring(r, r1, true);
        let (tot, bad) = g.verify_one_mono_cycles(2 * r + 1, &chi);
        println!(
            "  M_{r}(M_{r1}(C_{})): |V|={}, {}-cycles={}, bad={}",
            2 * r + 1,
            g.n,
            2 * r + 1,
            tot,
            bad
        );
        assert!(tot > 0 && bad == 0, "Theorem 2a failed on M_{r}(M_{r1}(C_{}))", 2 * r + 1);
    }

    println!("\n=== Theorem 2b: Critical-Boundary Necessity (r <= r1 <= 2r - 1, Exhaustive) ===");
    for &(r, r1) in &[(1, 1), (2, 2), (2, 3), (3, 3), (3, 4), (3, 5)] {
        let g = Graph::odd_cycle(2 * r + 1).gen_mycielskian(r1).gen_mycielskian(r);
        let exists = exists_one_mono_coloring(&g, 2 * r + 1);
        println!(
            "  M_{r}(M_{r1}(C_{})): |V|={}, 1-mono-2-colorable={}",
            2 * r + 1,
            g.n,
            exists
        );
        assert!(!exists, "Theorem 2b failed: unexpected coloring on M_{r}(M_{r1}(C_{}))", 2 * r + 1);
    }

    println!("\n=== Negative Tamper Tests (6 / 6 Must Fail) ===");
    // Tamper 1: Flip apex omega_2 in Theorem 1 on M_2(M_2(K_2))
    {
        let g = Graph::k2().gen_mycielskian(2).gen_mycielskian(2);
        let mut chi = max_parity_coloring(2, 2);
        let last = chi.len() - 1;
        chi[last] = !chi[last];
        let (_, bad) = g.verify_one_mono_cycles(5, &chi);
        assert!(bad > 0, "Tamper 1 was not caught!");
        println!("  [CAUGHT] Tamper 1 (flip omega_2 in M_2(M_2(K_2))): bad={bad}");
    }
    // Tamper 2: Drop staircase cutoff `a + b + 1 <= r1` on M_2(M_4(C_5))
    {
        let g = Graph::odd_cycle(5).gen_mycielskian(4).gen_mycielskian(2);
        let chi = staircase_wedge_coloring(2, 4, false);
        let (_, bad) = g.verify_one_mono_cycles(5, &chi);
        assert!(bad > 0, "Tamper 2 was not caught!");
        println!("  [CAUGHT] Tamper 2 (drop staircase cutoff on M_2(M_4(C_5))): bad={bad}");
    }
    // Tamper 3: Apply staircaseWedgeColor below threshold at M_2(M_3(C_5))
    {
        let g = Graph::odd_cycle(5).gen_mycielskian(3).gen_mycielskian(2);
        let chi = staircase_wedge_coloring(2, 3, true);
        let (_, bad) = g.verify_one_mono_cycles(5, &chi);
        assert!(bad > 0, "Tamper 3 was not caught!");
        println!("  [CAUGHT] Tamper 3 (sub-threshold M_2(M_3(C_5))): bad={bad}");
    }
    // Tamper 4: Apply staircaseWedgeColor below threshold at M_3(M_5(C_7))
    {
        let g = Graph::odd_cycle(7).gen_mycielskian(5).gen_mycielskian(3);
        let chi = staircase_wedge_coloring(3, 5, true);
        let (_, bad) = g.verify_one_mono_cycles(7, &chi);
        assert!(bad > 0, "Tamper 4 was not caught!");
        println!("  [CAUGHT] Tamper 4 (sub-threshold M_3(M_5(C_7))): bad={bad}");
    }
    // Tamper 5: Flip a single base vertex color on M_2(M_4(C_5))
    {
        let g = Graph::odd_cycle(5).gen_mycielskian(4).gen_mycielskian(2);
        let mut chi = staircase_wedge_coloring(2, 4, true);
        chi[0] = !chi[0];
        let (_, bad) = g.verify_one_mono_cycles(5, &chi);
        assert!(bad > 0, "Tamper 5 was not caught!");
        println!("  [CAUGHT] Tamper 5 (flip base vertex 0 on M_2(M_4(C_5))): bad={bad}");
    }
    // Tamper 6: Use min(a, b) % 2 instead of max(a, b) % 2 on M_2(M_2(K_2))
    {
        let g = Graph::k2().gen_mycielskian(2).gen_mycielskian(2);
        let m1 = 2 * 2 + 1;
        let mut chi = vec![false; 2 * m1 + 1];
        for b in 0..2 {
            for a in 0..2 {
                let val = (a.min(b) % 2) == 1;
                for v in 0..2 {
                    chi[b * m1 + a * 2 + v] = val;
                }
            }
        }
        let (_, bad) = g.verify_one_mono_cycles(5, &chi);
        assert!(bad > 0, "Tamper 6 was not caught!");
        println!("  [CAUGHT] Tamper 6 (min(a,b)%2 instead of max(a,b)%2 on M_2(M_2(K_2))): bad={bad}");
    }

    println!("\nALL POSITIVE AND NEGATIVE VERIFICATION GATES PASSED (0 floats, 0 unsafe).");
}
