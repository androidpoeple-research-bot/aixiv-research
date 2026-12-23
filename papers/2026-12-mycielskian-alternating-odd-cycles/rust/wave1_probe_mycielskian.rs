#![forbid(unsafe_code)]
//! Wave 1 Zero-Float Exact Probe & Tamper-Checked Verifier for
//! Almasi-Simonyi Question 4 on Generalized Mycielskians M_r(C_{2k+1}).

use std::collections::VecDeque;

fn build_mycielskian(r: usize, m: usize) -> (usize, Vec<(usize, usize)>, Vec<Vec<(usize, usize)>>) {
    let n = r * m + 1;
    let z = r * m;
    let mut edges = Vec::new();
    let mut adj = vec![Vec::new(); n];
    let mut add_edge = |u: usize, v: usize| {
        let eid = edges.len();
        edges.push((u, v));
        adj[u].push((v, eid));
        adj[v].push((u, eid));
    };
    for v in 0..m {
        add_edge(v, (v + 1) % m);
    }
    for i in 0..(r - 1) {
        for v in 0..m {
            add_edge(i * m + v, (i + 1) * m + ((v + 1) % m));
            add_edge(i * m + v, (i + 1) * m + ((v + m - 1) % m));
        }
    }
    for v in 0..m {
        add_edge(z, (r - 1) * m + v);
    }
    (n, edges, adj)
}

fn find_odd_girth_and_cycles(n: usize, adj: &[Vec<(usize, usize)>]) -> (usize, Vec<Vec<(usize, usize)>>) {
    let mut best_odd = usize::MAX;
    for s in 0..n {
        let mut dist = vec![usize::MAX; n];
        let mut q = VecDeque::new();
        dist[s] = 0;
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            if 2 * dist[u] + 1 >= best_odd {
                continue;
            }
            for &(v, _) in &adj[u] {
                if dist[v] == usize::MAX {
                    dist[v] = dist[u] + 1;
                    q.push_back(v);
                } else if dist[v] == dist[u] {
                    let cand = 2 * dist[u] + 1;
                    if cand < best_odd {
                        best_odd = cand;
                    }
                }
            }
        }
    }

    let mut cycles = Vec::new();
    let mut visited = vec![false; n];
    let mut path_v = Vec::with_capacity(best_odd);
    let mut path_e = Vec::with_capacity(best_odd);

    fn dfs(
        start: usize,
        curr: usize,
        target_len: usize,
        adj: &[Vec<(usize, usize)>],
        visited: &mut [bool],
        path_v: &mut Vec<usize>,
        path_e: &mut Vec<usize>,
        cycles: &mut Vec<Vec<(usize, usize)>>,
    ) {
        if path_v.len() == target_len {
            for &(nxt, eid) in &adj[curr] {
                if nxt == start && path_v[1] < path_v[target_len - 1] {
                    let mut cyc = Vec::with_capacity(target_len);
                    for idx in 0..target_len {
                        let e = if idx + 1 < target_len { path_e[idx] } else { eid };
                        cyc.push((path_v[idx], e));
                    }
                    cycles.push(cyc);
                }
            }
            return;
        }
        for &(nxt, eid) in &adj[curr] {
            if nxt > start && !visited[nxt] {
                visited[nxt] = true;
                path_v.push(nxt);
                path_e.push(eid);
                dfs(start, nxt, target_len, adj, visited, path_v, path_e, cycles);
                path_e.pop();
                path_v.pop();
                visited[nxt] = false;
            }
        }
    }

    for s in 0..n {
        visited[s] = true;
        path_v.push(s);
        dfs(s, s, best_odd, adj, &mut visited, &mut path_v, &mut path_e, &mut cycles);
        path_v.pop();
        visited[s] = false;
    }
    (best_odd, cycles)
}

fn wedge_coloring(r: usize, k: usize) -> Vec<u8> {
    let m = 2 * k + 1;
    let mut col = vec![0u8; r * m + 1];
    for i in 0..r {
        for v in 0..m {
            col[i * m + v] = if i <= v && v <= 2 * k - i {
                (v % 2) as u8
            } else {
                (i % 2) as u8
            };
        }
    }
    col[r * m] = (r % 2) as u8;
    col
}

fn induced_orientation(edges: &[(usize, usize)], col: &[u8]) -> Vec<bool> {
    edges
        .iter()
        .map(|&(u, v)| if col[u] != col[v] { col[u] == 0 } else { u < v })
        .collect()
}

fn count_bad_orientation(edges: &[(usize, usize)], cycles: &[Vec<(usize, usize)>], dir: &[bool]) -> usize {
    let mut bad_alt = 0usize;
    for cyc in cycles {
        let len = cyc.len();
        let mut non_ext = 0usize;
        for i in 0..len {
            let v = cyc[i].0;
            let e_out = cyc[i].1;
            let e_in = cyc[(i + len - 1) % len].1;
            let out1 = if edges[e_out].0 == v { dir[e_out] } else { !dir[e_out] };
            let out2 = if edges[e_in].0 == v { dir[e_in] } else { !dir[e_in] };
            if out1 != out2 {
                non_ext += 1;
            }
        }
        if non_ext != 1 {
            bad_alt += 1;
        }
    }
    bad_alt
}

fn count_bad_mono(edges: &[(usize, usize)], cycles: &[Vec<(usize, usize)>], col: &[u8]) -> usize {
    cycles
        .iter()
        .filter(|cyc| {
            let mono = cyc
                .iter()
                .filter(|&&(_, eid)| {
                    let (u, v) = edges[eid];
                    col[u] == col[v]
                })
                .count();
            mono != 1
        })
        .count()
}

fn main() {
    println!("=== Wave 1 Exact Zero-Float Probe: Universal Wedge 2-Coloring on M_r(C_{{2k+1}}) ===");
    let mut total_pairs = 0usize;
    let mut total_cycles = 0usize;
    for k in 1..=6 {
        let m = 2 * k + 1;
        for r in 1..=(k + 2) {
            let (n, edges, adj) = build_mycielskian(r, m);
            let (girth, cycles) = find_odd_girth_and_cycles(n, &adj);
            assert_eq!(girth, m.min(2 * r + 1), "odd girth mismatch at M_{}(C_{})", r, m);
            let col = wedge_coloring(r, k);
            let dir = induced_orientation(&edges, &col);
            let bad_mono = count_bad_mono(&edges, &cycles, &col);
            let bad_alt = count_bad_orientation(&edges, &cycles, &dir);
            assert_eq!(bad_mono, 0, "mono != 1 at M_{}(C_{})", r, m);
            assert_eq!(bad_alt, 0, "non-alternating at M_{}(C_{})", r, m);
            total_pairs += 1;
            total_cycles += cycles.len();
            println!(
                "M_{}(C_{:2}) | |V|={:2} | |E|={:3} | odd_girth={:2} | #cycles={:5} | bad_mono={} | bad_alt={}",
                r, m, n, edges.len(), girth, cycles.len(), bad_mono, bad_alt
            );
        }
    }
    println!(
        "SUMMARY: {} pairs verified, {} shortest odd cycles certified, 0 failures.",
        total_pairs, total_cycles
    );

    // Negative tamper tests on critical diagonal M_3(C_7)
    let (n, edges, adj) = build_mycielskian(3, 7);
    let (_, cycles) = find_odd_girth_and_cycles(n, &adj);
    let base_col = wedge_coloring(3, 3);
    let base_dir = induced_orientation(&edges, &base_col);
    let mut tamper_caught = 0usize;

    for &(label, idx) in &[("flip apex z color", 3 * 7), ("flip seam (0,0) color", 0), ("flip interior (3,1) color", 7 + 3)] {
        let mut t = base_col.clone();
        t[idx] ^= 1;
        let bm = count_bad_mono(&edges, &cycles, &t);
        assert!(bm > 0, "color tamper '{}' not caught!", label);
        tamper_caught += 1;
        println!("TAMPER [{}]: caught bad_mono={}", label, bm);
    }

    let mut tdir = base_dir.clone();
    tdir[0] = !tdir[0]; // flip level-0 edge (0,0)-(1,0)
    let ba = count_bad_orientation(&edges, &cycles, &tdir);
    assert!(ba > 0, "orientation tamper not caught!");
    tamper_caught += 1;
    println!("TAMPER [flip edge (0,0)-(1,0) orientation]: caught bad_alt={}", ba);

    println!("TAMPER GATE: {}/4 negative tamper tests caught.", tamper_caught);
}
