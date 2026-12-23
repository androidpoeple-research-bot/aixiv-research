#![forbid(unsafe_code)]

//! Standalone zero-float, zero-unsafe verifier for:
//! "Universal Wedge 2-Coloring and Alternating Shortest Odd Cycles in Generalized Mycielskians"
//! (Complete affirmative settlement of Almasi-Simonyi Question 4, arXiv:2508.18487v1).
//!
//! Compile: rustc -O --edition 2024 -D warnings verify_mycielskian.rs -o /tmp/verify_mycielskian

use std::collections::VecDeque;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Graph {
    r: usize,
    k: usize,
    n: usize, // (2k+1)*r + 1
}

impl Graph {
    fn new(r: usize, k: usize) -> Self {
        assert!(r >= 1 && k >= 1);
        let n = (2 * k + 1) * r + 1;
        Self { r, k, n }
    }

    fn v_id(&self, v: usize, i: usize) -> usize {
        i * (2 * self.k + 1) + v
    }

    fn apex(&self) -> usize {
        self.r * (2 * self.k + 1)
    }

    fn decode(&self, id: usize) -> Option<(usize, usize)> {
        if id == self.apex() {
            None
        } else {
            let m = 2 * self.k + 1;
            Some((id % m, id / m))
        }
    }

    fn adj_list(&self) -> Vec<Vec<usize>> {
        let m = 2 * self.k + 1;
        let mut adj = vec![Vec::new(); self.n];
        // Level 0 cycle C_{2k+1}
        for v in 0..m {
            let u = (v + 1) % m;
            let a = self.v_id(v, 0);
            let b = self.v_id(u, 0);
            adj[a].push(b);
            adj[b].push(a);
        }
        // Inter-level edges: (v, i) -- (u, i+1) for u = v +- 1 mod (2k+1)
        for i in 0..(self.r - 1) {
            for v in 0..m {
                for &u in &[(v + 1) % m, (v + m - 1) % m] {
                    let a = self.v_id(v, i);
                    let b = self.v_id(u, i + 1);
                    adj[a].push(b);
                    adj[b].push(a);
                }
            }
        }
        // Apex edges: (v, r-1) -- apex
        let ap = self.apex();
        for v in 0..m {
            let a = self.v_id(v, self.r - 1);
            adj[a].push(ap);
            adj[ap].push(a);
        }
        for list in &mut adj {
            list.sort_unstable();
            list.dedup();
        }
        adj
    }

    /// Universal wedge 2-coloring chi_{r,k}: V -> bool (true = 1, false = 0).
    fn wedge_color(&self, id: usize) -> bool {
        match self.decode(id) {
            None => (self.r % 2) == 1,
            Some((v, i)) => {
                if i <= v && v <= 2 * self.k - i {
                    (v % 2) == 1
                } else {
                    (i % 2) == 1
                }
            }
        }
    }

    /// Induced orientation D_{r,k}:
    /// - Bichromatic edge: oriented from color 0 (false) to color 1 (true).
    /// - Monochromatic edge: oriented from smaller vertex id to larger vertex id.
    fn oriented_edge(&self, colors: &[bool], u: usize, v: usize) -> bool {
        if colors[u] != colors[v] {
            !colors[u] && colors[v]
        } else {
            u < v
        }
    }

    /// Exact odd girth via BFS parity-expanded graph.
    fn compute_odd_girth(&self, adj: &[Vec<usize>]) -> usize {
        let mut best = usize::MAX;
        let mut dist = vec![[usize::MAX; 2]; self.n];
        let mut queue = VecDeque::new();
        for s in 0..self.n {
            for d in &mut dist {
                *d = [usize::MAX; 2];
            }
            dist[s][0] = 0;
            queue.clear();
            queue.push_back((s, 0usize));
            while let Some((u, p)) = queue.pop_front() {
                let d = dist[u][p];
                if d + 1 >= best {
                    continue;
                }
                let np = 1 - p;
                for &w in &adj[u] {
                    if w == s && np == 1 {
                        if d + 1 < best {
                            best = d + 1;
                        }
                    }
                    if dist[w][np] == usize::MAX {
                        dist[w][np] = d + 1;
                        queue.push_back((w, np));
                    }
                }
            }
        }
        best
    }

    /// Verify exact monochromatic edge classification E_M (Theorem 1).
    fn verify_mono_classification(&self, adj: &[Vec<usize>], colors: &[bool]) -> usize {
        let mut mono_edges = 0usize;
        for u in 0..self.n {
            for &v in &adj[u] {
                if u >= v {
                    continue;
                }
                let is_mono = colors[u] == colors[v];
                let expected = match (self.decode(u), self.decode(v)) {
                    (Some((vu, 0)), Some((vv, 0))) => {
                        (vu == 0 && vv == 2 * self.k) || (vu == 2 * self.k && vv == 0)
                    }
                    (Some((vu, iu)), Some((vv, iv))) => {
                        let (va, ia, vb, ib) = if iu < iv {
                            (vu, iu, vv, iv)
                        } else {
                            (vv, iv, vu, iu)
                        };
                        assert_eq!(ib, ia + 1);
                        ia < self.k
                            && ((va == ia + 1 && vb == ia)
                                || (va == 2 * self.k - ia - 1 && vb == 2 * self.k - ia))
                    }
                    (Some((vu, iu)), None) | (None, Some((vu, iu))) => {
                        assert_eq!(iu, self.r - 1);
                        self.r - 1 <= vu
                            && vu <= 2 * self.k - (self.r - 1)
                            && (vu % 2) == (self.r % 2)
                    }
                    (None, None) => unreachable!(),
                };
                assert_eq!(
                    is_mono, expected,
                    "Mono edge mismatch on M_{}(C_{}) edge ({:?}, {:?})",
                    self.r,
                    2 * self.k + 1,
                    self.decode(u),
                    self.decode(v)
                );
                if is_mono {
                    mono_edges += 1;
                }
            }
        }
        // Check Theorem 1(iv): if r >= k+1, zero monochromatic apex edges
        if self.r >= self.k + 1 {
            let ap = self.apex();
            for &u in &adj[ap] {
                assert_ne!(
                    colors[u], colors[ap],
                    "Unexpected monochromatic apex edge for r >= k+1"
                );
            }
        }
        mono_edges
    }

    /// Exhaustively enumerate all simple undirected cycles of length `len` and check:
    /// (a) monoCount == 1 under `colors`
    /// (b) alternating under orientation `orient(u, v)`
    fn audit_all_cycles<F>(
        &self,
        adj: &[Vec<usize>],
        colors: &[bool],
        len: usize,
        orient: F,
    ) -> (usize, usize, usize)
    where
        F: Fn(usize, usize) -> bool,
    {
        // Precompute all-pairs shortest distances for pruning
        let mut dist = vec![vec![usize::MAX; self.n]; self.n];
        let mut queue = VecDeque::new();
        for s in 0..self.n {
            dist[s][s] = 0;
            queue.clear();
            queue.push_back(s);
            while let Some(u) = queue.pop_front() {
                let d = dist[s][u];
                for &w in &adj[u] {
                    if dist[s][w] == usize::MAX {
                        dist[s][w] = d + 1;
                        queue.push_back(w);
                    }
                }
            }
        }

        let mut total_cycles = 0usize;
        let mut bad_mono = 0usize;
        let mut bad_alt = 0usize;
        let mut path = Vec::with_capacity(len);
        let mut visited = vec![false; self.n];

        #[allow(clippy::too_many_arguments)]
        fn dfs<F>(
            adj: &[Vec<usize>],
            dist: &[Vec<usize>],
            colors: &[bool],
            orient: &F,
            start: usize,
            len: usize,
            path: &mut Vec<usize>,
            visited: &mut [bool],
            total: &mut usize,
            bad_mono: &mut usize,
            bad_alt: &mut usize,
        ) where
            F: Fn(usize, usize) -> bool,
        {
            let cur = *path.last().unwrap();
            let depth = path.len();
            if depth == len {
                if adj[cur].binary_search(&start).is_ok() {
                    // Canonicalize undirected orientation: path[1] < path[len-1]
                    if path[1] < path[len - 1] {
                        *total += 1;
                        let mut mono = 0usize;
                        let mut dir_changes = 0usize;
                        for i in 0..len {
                            let a = path[i];
                            let b = path[(i + 1) % len];
                            let c = path[(i + 2) % len];
                            if colors[a] == colors[b] {
                                mono += 1;
                            }
                            let d1 = orient(a, b);
                            let d2 = orient(b, c);
                            if d1 != d2 {
                                dir_changes += 1;
                            }
                        }
                        if mono != 1 {
                            *bad_mono += 1;
                        }
                        // An odd cycle of length len is alternating iff it has len - 1 direction changes
                        // (i.e. exactly one vertex has indeg=1, outdeg=1, all others are sources or sinks)
                        if dir_changes != len - 1 {
                            *bad_alt += 1;
                        }
                    }
                }
                return;
            }
            let rem = len - depth;
            for &nxt in &adj[cur] {
                if nxt <= start || visited[nxt] {
                    continue;
                }
                if dist[nxt][start] > rem {
                    continue;
                }
                visited[nxt] = true;
                path.push(nxt);
                dfs(
                    adj, dist, colors, orient, start, len, path, visited, total, bad_mono, bad_alt,
                );
                path.pop();
                visited[nxt] = false;
            }
        }

        for s in 0..self.n {
            visited[s] = true;
            path.clear();
            path.push(s);
            dfs(
                adj,
                &dist,
                colors,
                &orient,
                s,
                len,
                &mut path,
                &mut visited,
                &mut total_cycles,
                &mut bad_mono,
                &mut bad_alt,
            );
            visited[s] = false;
        }
        (total_cycles, bad_mono, bad_alt)
    }
}

fn pow4(e: usize) -> usize {
    1usize << (2 * e)
}

fn expected_cycle_count(r: usize, k: usize) -> usize {
    if r > k {
        pow4(k)
    } else if r < k {
        (2 * k + 1) * pow4(r - 1)
    } else {
        pow4(k) + (2 * k + 1) * (pow4(k - 1) - 1)
    }
}

fn main() {
    println!("=== Zero-Float Rust Verifier for M_r(C_{{2k+1}}) Universal Wedge 2-Coloring ===");
    println!("Mode: #![forbid(unsafe_code)], zero floating-point arithmetic, exact integer certification\n");

    // Part 1: Exhaustive shortest-odd-cycle certification across 42 (r, k) pairs
    // Covers r=1..7, k=1..6 (42 pairs, including boundary (1,1)=K4, (2,2)=Grotzsch, r=k+1 wedge tip)
    let mut pairs_checked = 0usize;
    let mut total_cycles_certified = 0usize;
    let mut exact_count_matches = 0usize;

    println!("--- Part 1: Exhaustive Shortest Odd Cycle Certification (42 pairs) ---");
    for r in 1..=7 {
        for k in 1..=6 {
            let g = Graph::new(r, k);
            let adj = g.adj_list();
            let colors: Vec<bool> = (0..g.n).map(|id| g.wedge_color(id)).collect();
            let og = g.compute_odd_girth(&adj);
            let expected_og = std::cmp::min(2 * k + 1, 2 * r + 1);
            assert_eq!(og, expected_og, "Odd girth mismatch for r={r}, k={k}");
            let mono_edges = g.verify_mono_classification(&adj, &colors);

            // Exhaustive DFS for all pairs with expected count <= 50,000
            let exp_cnt = expected_cycle_count(r, k);
            let (cnt, bad_mono, bad_alt) =
                g.audit_all_cycles(&adj, &colors, og, |u, v| g.oriented_edge(&colors, u, v));
            assert_eq!(bad_mono, 0, "Bad mono cycle on r={r}, k={k}");
            assert_eq!(bad_alt, 0, "Bad alt cycle on r={r}, k={k}");
            assert_eq!(
                cnt, exp_cnt,
                "Exact shortest odd cycle count mismatch on r={r}, k={k}: got {cnt}, expected {exp_cnt}"
            );

            pairs_checked += 1;
            total_cycles_certified += cnt;
            exact_count_matches += 1;

            if (r <= 4 && k <= 4) || (r == k) || (r == k + 1) || (r == 7 && k == 6) {
                println!(
                    "  [PASS] M_{r}(C_{:>2}): |V|={:>3}, odd_girth={:>2}, |E_M|={:>2}, shortest_odd_cycles={:>6} (formula={:>6}), bad_mono=0, bad_alt=0",
                    2 * k + 1,
                    g.n,
                    og,
                    mono_edges,
                    cnt,
                    exp_cnt
                );
            }
        }
    }
    println!(
        "\nPart 1 Summary: {pairs_checked} pairs certified, {total_cycles_certified} shortest odd cycles exhaustively checked, {exact_count_matches}/{pairs_checked} exact count formula matches, 0 bad_mono, 0 bad_alt.\n"
    );

    // Part 2: Larger-parameter odd-girth & exact E_M classification check (up to r=15, k=15)
    let mut large_pairs = 0usize;
    for r in 8..=15 {
        for k in 7..=15 {
            let g = Graph::new(r, k);
            let adj = g.adj_list();
            let colors: Vec<bool> = (0..g.n).map(|id| g.wedge_color(id)).collect();
            let og = g.compute_odd_girth(&adj);
            assert_eq!(og, std::cmp::min(2 * k + 1, 2 * r + 1));
            let _ = g.verify_mono_classification(&adj, &colors);
            large_pairs += 1;
        }
    }
    println!(
        "--- Part 2: Large-Parameter Odd Girth & E_M Classification ---\n  [PASS] {large_pairs} additional pairs (r=8..15, k=7..15) verified for exact odd girth and E_M.\n"
    );

    // Part 3: 6 Negative Tamper Tests
    println!("--- Part 3: 6 Negative Tamper Tests (Must All Be Caught) ---");
    let mut tampers_caught = 0usize;

    // Tamper 1: Flip color of wedge-interior vertex (1, 0) on M_2(C_5)
    {
        let g = Graph::new(2, 2);
        let adj = g.adj_list();
        let mut colors: Vec<bool> = (0..g.n).map(|id| g.wedge_color(id)).collect();
        let target = g.v_id(1, 0);
        colors[target] = !colors[target];
        let (cnt, bm, ba) = g.audit_all_cycles(&adj, &colors, 5, |u, v| g.oriented_edge(&colors, u, v));
        assert!(bm > 0 && ba > 0, "Tamper 1 was not caught!");
        tampers_caught += 1;
        println!("  [CAUGHT 1/6] Flip (1,0) on M_2(C_5): {bm}/{cnt} bad_mono, {ba}/{cnt} bad_alt");
    }

    // Tamper 2: Flip color of apex on M_2(C_5)
    {
        let g = Graph::new(2, 2);
        let adj = g.adj_list();
        let mut colors: Vec<bool> = (0..g.n).map(|id| g.wedge_color(id)).collect();
        let ap = g.apex();
        colors[ap] = !colors[ap];
        let (cnt, bm, ba) = g.audit_all_cycles(&adj, &colors, 5, |u, v| g.oriented_edge(&colors, u, v));
        assert!(bm > 0 && ba > 0, "Tamper 2 was not caught!");
        tampers_caught += 1;
        println!("  [CAUGHT 2/6] Flip apex on M_2(C_5): {bm}/{cnt} bad_mono, {ba}/{cnt} bad_alt");
    }

    // Tamper 3: Flip wedge-boundary vertex (1, 1) on M_3(C_7)
    {
        let g = Graph::new(3, 3);
        let adj = g.adj_list();
        let mut colors: Vec<bool> = (0..g.n).map(|id| g.wedge_color(id)).collect();
        let target = g.v_id(1, 1);
        colors[target] = !colors[target];
        let (cnt, bm, ba) = g.audit_all_cycles(&adj, &colors, 7, |u, v| g.oriented_edge(&colors, u, v));
        assert!(bm > 0 && ba > 0, "Tamper 3 was not caught!");
        tampers_caught += 1;
        println!("  [CAUGHT 3/6] Flip boundary (1,1) on M_3(C_7): {bm}/{cnt} bad_mono, {ba}/{cnt} bad_alt");
    }

    // Tamper 4: Reverse orientation of a single bichromatic edge (0,0)-(1,0) on M_2(C_5)
    {
        let g = Graph::new(2, 2);
        let adj = g.adj_list();
        let colors: Vec<bool> = (0..g.n).map(|id| g.wedge_color(id)).collect();
        let e_a = g.v_id(0, 0);
        let e_b = g.v_id(1, 0);
        let (cnt, bm, ba) = g.audit_all_cycles(&adj, &colors, 5, |u, v| {
            let base = g.oriented_edge(&colors, u, v);
            if (u == e_a && v == e_b) || (u == e_b && v == e_a) {
                !base
            } else {
                base
            }
        });
        assert!(bm == 0 && ba > 0, "Tamper 4 was not caught!");
        tampers_caught += 1;
        println!("  [CAUGHT 4/6] Reverse bichromatic edge (0,0)-(1,0) on M_2(C_5): {bm}/{cnt} bad_mono, {ba}/{cnt} bad_alt");
    }

    // Tamper 5: Naive parity coloring v % 2 (no wedge flip) on M_2(C_5)
    {
        let g = Graph::new(2, 2);
        let adj = g.adj_list();
        let colors: Vec<bool> = (0..g.n)
            .map(|id| match g.decode(id) {
                None => (g.r % 2) == 1,
                Some((v, _)) => (v % 2) == 1,
            })
            .collect();
        let (cnt, bm, ba) = g.audit_all_cycles(&adj, &colors, 5, |u, v| g.oriented_edge(&colors, u, v));
        assert!(bm > 0 && ba > 0, "Tamper 5 was not caught!");
        tampers_caught += 1;
        println!("  [CAUGHT 5/6] Naive v%2 coloring on M_2(C_5): {bm}/{cnt} bad_mono, {ba}/{cnt} bad_alt");
    }

    // Tamper 6: Asymmetric wedge boundary (i <= v <= 2k-i-2) on M_3(C_7)
    {
        let g = Graph::new(3, 3);
        let adj = g.adj_list();
        let colors: Vec<bool> = (0..g.n)
            .map(|id| match g.decode(id) {
                None => (g.r % 2) == 1,
                Some((v, i)) => {
                    if i <= v && v + i + 2 <= 2 * g.k {
                        (v % 2) == 1
                    } else {
                        (i % 2) == 1
                    }
                }
            })
            .collect();
        let (cnt, bm, ba) = g.audit_all_cycles(&adj, &colors, 7, |u, v| g.oriented_edge(&colors, u, v));
        assert!(bm > 0 && ba > 0, "Tamper 6 was not caught!");
        tampers_caught += 1;
        println!("  [CAUGHT 6/6] Asymmetric wedge boundary on M_3(C_7): {bm}/{cnt} bad_mono, {ba}/{cnt} bad_alt");
    }

    println!("\n=== ALL CHECKS PASSED: {pairs_checked} exhaustive pairs ({total_cycles_certified} cycles), {large_pairs} large pairs, {tampers_caught}/6 tampers caught ===");
}
