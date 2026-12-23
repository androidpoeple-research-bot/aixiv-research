#![forbid(unsafe_code)]
//! Zero-float, zero-unsafe exact verifier and RUP UNSAT certificate generator for
//! "Iterated Generalized Mycielskians and the Triangle-Free Separation of
//!  Alternating Shortest Odd Cycles from 1-Monochromatic 2-Colorings".

use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::File;
use std::io::Write;

#[derive(Clone)]
struct Graph {
    n: usize,
    adj: Vec<Vec<usize>>,
    adj_mat: Vec<Vec<bool>>,
    edges: Vec<(usize, usize)>,
    edge_id: HashMap<(usize, usize), usize>,
}

impl Graph {
    fn new(n: usize) -> Self {
        Self {
            n,
            adj: vec![vec![]; n],
            adj_mat: vec![vec![false; n]; n],
            edges: vec![],
            edge_id: HashMap::new(),
        }
    }
    fn add_edge(&mut self, u: usize, v: usize) {
        if u == v {
            return;
        }
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        if !self.adj_mat[a][b] {
            let id = self.edges.len();
            self.edge_id.insert((a, b), id);
            self.adj_mat[a][b] = true;
            self.adj_mat[b][a] = true;
            self.adj[a].push(b);
            self.adj[b].push(a);
            self.edges.push((a, b));
        }
    }
    fn odd_cycle(len: usize) -> Self {
        let mut g = Self::new(len);
        for i in 0..len {
            g.add_edge(i, (i + 1) % len);
        }
        g
    }
    fn mycielskian(&self, r: usize) -> Self {
        assert!(r >= 1);
        let total = self.n * r + 1;
        let apex = self.n * r;
        let mut g = Self::new(total);
        for &(u, v) in &self.edges {
            g.add_edge(u, v);
            for i in 0..(r - 1) {
                g.add_edge(i * self.n + u, (i + 1) * self.n + v);
                g.add_edge((i + 1) * self.n + u, i * self.n + v);
            }
        }
        for v in 0..self.n {
            g.add_edge(apex, (r - 1) * self.n + v);
        }
        for lst in &mut g.adj {
            lst.sort();
        }
        g
    }
    fn odd_girth(&self) -> usize {
        let mut best = usize::MAX;
        for s in 0..self.n {
            let mut dist = vec![[usize::MAX; 2]; self.n];
            let mut q = VecDeque::new();
            dist[s][0] = 0;
            q.push_back((s, 0usize));
            while let Some((u, p)) = q.pop_front() {
                let d = dist[u][p];
                if d >= best {
                    continue;
                }
                for &v in &self.adj[u] {
                    if dist[v][1 - p] == usize::MAX {
                        dist[v][1 - p] = d + 1;
                        q.push_back((v, 1 - p));
                    }
                }
            }
            if dist[s][1] < best {
                best = dist[s][1];
            }
        }
        best
    }
    fn five_cycles(&self) -> Vec<[usize; 5]> {
        let mut cycles = vec![];
        let mut path = [0usize; 5];
        let mut vis = vec![false; self.n];
        fn dfs(
            gr: &Graph,
            s: usize,
            u: usize,
            d: usize,
            path: &mut [usize; 5],
            vis: &mut Vec<bool>,
            cycles: &mut Vec<[usize; 5]>,
        ) {
            if d == 4 {
                if gr.adj_mat[u][s] && path[1] < u {
                    cycles.push(*path);
                }
                return;
            }
            for &v in &gr.adj[u] {
                if v > s && !vis[v] {
                    vis[v] = true;
                    path[d + 1] = v;
                    dfs(gr, s, v, d + 1, path, vis, cycles);
                    vis[v] = false;
                }
            }
        }
        for s in 0..self.n {
            vis[s] = true;
            path[0] = s;
            dfs(self, s, s, 0, &mut path, &mut vis, &mut cycles);
            vis[s] = false;
        }
        cycles
    }
    fn verify_1mono(&self, cycles: &[[usize; 5]], col: &[u8]) -> usize {
        let mut bad = 0usize;
        for c in cycles {
            let mut mono = 0usize;
            for i in 0..5 {
                if col[c[i]] == col[c[(i + 1) % 5]] {
                    mono += 1;
                }
            }
            if mono != 1 {
                bad += 1;
            }
        }
        bad
    }
    fn verify_good_orient(&self, cycles: &[[usize; 5]], orient: &[u8]) -> usize {
        // orient[eid] == 1 means a -> b (for edge (a,b) with a < b); 0 means b -> a.
        let mut bad = 0usize;
        for c in cycles {
            let mut dirs = [0u8; 5];
            for i in 0..5 {
                let u = c[i];
                let v = c[(i + 1) % 5];
                let (a, b, rev) = if u < v { (u, v, 0u8) } else { (v, u, 1u8) };
                let eid = self.edge_id[&(a, b)];
                dirs[i] = orient[eid] ^ rev;
            }
            let mut trans = 0usize;
            for i in 0..5 {
                if dirs[i] == dirs[(i + 1) % 5] {
                    trans += 1;
                }
            }
            if trans != 1 {
                bad += 1;
            }
        }
        bad
    }
}

struct Cdcl {
    nvars: usize,
    clauses: Vec<Vec<i32>>,
    val: Vec<i8>,
    level: Vec<usize>,
    reason: Vec<Option<usize>>,
    trail: Vec<i32>,
    trail_lim: Vec<usize>,
    activity: Vec<u64>,
    learned: Vec<Vec<i32>>,
}

impl Cdcl {
    fn new(nvars: usize, clauses: Vec<Vec<i32>>) -> Self {
        Self {
            nvars,
            clauses,
            val: vec![0; nvars + 1],
            level: vec![0; nvars + 1],
            reason: vec![None; nvars + 1],
            trail: vec![],
            trail_lim: vec![],
            activity: vec![1; nvars + 1],
            learned: vec![],
        }
    }
    fn lit_val(&self, l: i32) -> i8 {
        let v = self.val[l.unsigned_abs() as usize];
        if l > 0 { v } else { -v }
    }
    fn assign(&mut self, l: i32, rsn: Option<usize>) {
        let v = l.unsigned_abs() as usize;
        self.val[v] = if l > 0 { 1 } else { -1 };
        self.level[v] = self.trail_lim.len();
        self.reason[v] = rsn;
        self.trail.push(l);
    }
    fn backtrack(&mut self, lvl: usize) {
        while self.trail_lim.len() > lvl {
            let lim = self.trail_lim.pop().unwrap();
            while self.trail.len() > lim {
                let l = self.trail.pop().unwrap();
                let v = l.unsigned_abs() as usize;
                self.val[v] = 0;
                self.reason[v] = None;
            }
        }
    }
    fn propagate(&mut self) -> Option<usize> {
        let mut changed = true;
        while changed {
            changed = false;
            for ci in 0..self.clauses.len() {
                let mut sat = false;
                let mut undef = 0usize;
                let mut last_undef = 0i32;
                for &l in &self.clauses[ci] {
                    let lv = self.lit_val(l);
                    if lv == 1 {
                        sat = true;
                        break;
                    }
                    if lv == 0 {
                        undef += 1;
                        last_undef = l;
                    }
                }
                if sat {
                    continue;
                }
                if undef == 0 {
                    return Some(ci);
                }
                if undef == 1 {
                    self.assign(last_undef, Some(ci));
                    changed = true;
                }
            }
        }
        None
    }
    fn analyze(&mut self, confl: usize) -> (Vec<i32>, usize) {
        let cur_lvl = self.trail_lim.len();
        let mut seen = vec![false; self.nvars + 1];
        let mut out = vec![];
        let mut counter = 0usize;
        let mut p = 0i32;
        let mut ci = confl;
        let mut idx = self.trail.len();

        loop {
            for &l in &self.clauses[ci] {
                let v = l.unsigned_abs() as usize;
                if l == p || seen[v] {
                    continue;
                }
                seen[v] = true;
                self.activity[v] += 1;
                if self.level[v] == cur_lvl {
                    counter += 1;
                } else if self.level[v] > 0 {
                    out.push(l);
                }
            }
            loop {
                idx -= 1;
                p = self.trail[idx];
                if seen[p.unsigned_abs() as usize] {
                    break;
                }
            }
            seen[p.unsigned_abs() as usize] = false;
            counter -= 1;
            if counter == 0 {
                out.push(-p);
                break;
            }
            ci = self.reason[p.unsigned_abs() as usize].unwrap();
        }
        let bt_lvl = out
            .iter()
            .filter(|&&l| l != -p)
            .map(|&l| self.level[l.unsigned_abs() as usize])
            .max()
            .unwrap_or(0);
        (out, bt_lvl)
    }
    fn solve(&mut self) -> Option<Vec<u8>> {
        loop {
            if let Some(confl) = self.propagate() {
                if self.trail_lim.is_empty() {
                    self.learned.push(vec![]);
                    return None;
                }
                let (cl, bt_lvl) = self.analyze(confl);
                self.backtrack(bt_lvl);
                let cid = self.clauses.len();
                self.clauses.push(cl.clone());
                self.learned.push(cl.clone());
                let uip = *cl.last().unwrap();
                self.assign(uip, Some(cid));
            } else {
                let mut best_v = 0usize;
                let mut best_a = 0u64;
                for v in 1..=self.nvars {
                    if self.val[v] == 0 && self.activity[v] >= best_a {
                        best_a = self.activity[v];
                        best_v = v;
                    }
                }
                if best_v == 0 {
                    let mut model = vec![0u8; self.nvars];
                    for v in 1..=self.nvars {
                        model[v - 1] = if self.val[v] == 1 { 1 } else { 0 };
                    }
                    return Some(model);
                }
                self.trail_lim.push(self.trail.len());
                self.assign(best_v as i32, None);
            }
        }
    }
}

fn verify_rup_proof(nvars: usize, orig: &[Vec<i32>], proof: &[Vec<i32>]) -> bool {
    if proof.is_empty() || !proof.last().unwrap().is_empty() {
        return false;
    }
    let mut db: Vec<Vec<i32>> = orig.to_vec();
    for target in proof {
        let mut val = vec![0i8; nvars + 1];
        let mut conflict = false;
        for &l in target {
            let v = l.unsigned_abs() as usize;
            if v == 0 || v > nvars {
                return false;
            }
            let neg = if l > 0 { -1 } else { 1 };
            if val[v] == -neg {
                conflict = true;
                break;
            }
            val[v] = neg;
        }
        if !conflict {
            let mut changed = true;
            while changed && !conflict {
                changed = false;
                for cl in &db {
                    let mut sat = false;
                    let mut undef = 0usize;
                    let mut last_u = 0i32;
                    for &l in cl {
                        let v = val[l.unsigned_abs() as usize];
                        let lv = if l > 0 { v } else { -v };
                        if lv == 1 {
                            sat = true;
                            break;
                        }
                        if lv == 0 {
                            undef += 1;
                            last_u = l;
                        }
                    }
                    if sat {
                        continue;
                    }
                    if undef == 0 {
                        conflict = true;
                        break;
                    }
                    if undef == 1 {
                        let v = last_u.unsigned_abs() as usize;
                        val[v] = if last_u > 0 { 1 } else { -1 };
                        changed = true;
                    }
                }
            }
        }
        if !conflict {
            return false;
        }
        db.push(target.clone());
    }
    true
}


fn compute_lrat_hints(nvars: usize, orig: &[Vec<i32>], proof: &[Vec<i32>]) -> Vec<(Vec<i32>, Vec<usize>)> {
    let mut db: Vec<Vec<i32>> = orig.to_vec();
    let mut out = vec![];
    for target in proof {
        let mut val = vec![0i8; nvars + 1];
        let mut hints = vec![];
        let mut confl = false;
        for &l in target {
            let v = l.unsigned_abs() as usize;
            let neg = if l > 0 { -1 } else { 1 };
            if val[v] == -neg { confl = true; break; }
            val[v] = neg;
        }
        if !confl {
            let mut changed = true;
            'outer: while changed {
                changed = false;
                for (ci, cl) in db.iter().enumerate() {
                    let mut sat = false;
                    let mut undef = 0usize;
                    let mut last_u = 0i32;
                    for &l in cl {
                        let v = val[l.unsigned_abs() as usize];
                        let lv = if l > 0 { v } else { -v };
                        if lv == 1 { sat = true; break; }
                        if lv == 0 { undef += 1; last_u = l; }
                    }
                    if sat { continue; }
                    if undef == 0 {
                        hints.push(ci);
                        confl = true;
                        break 'outer;
                    }
                    if undef == 1 {
                        hints.push(ci);
                        let v = last_u.unsigned_abs() as usize;
                        val[v] = if last_u > 0 { 1 } else { -1 };
                        changed = true;
                    }
                }
            }
        }
        assert!(confl, "LRAT hint generation failed");
        db.push(target.clone());
        out.push((target.clone(), hints));
    }
    out
}

fn trim_rup(nvars: usize, orig: &[Vec<i32>], proof: &[Vec<i32>]) -> (Vec<usize>, Vec<Vec<i32>>) {
    let mut all: Vec<Vec<i32>> = orig.to_vec();
    all.extend_from_slice(proof);
    let m = orig.len();
    let total = all.len();
    let mut deps: Vec<Vec<usize>> = vec![vec![]; total];
    for k in 0..proof.len() {
        let target = &proof[k];
        let mut val = vec![0i8; nvars + 1];
        let mut rsn: Vec<Option<usize>> = vec![None; nvars + 1];
        let mut confl_ci = None;
        for &l in target {
            let v = l.unsigned_abs() as usize;
            let neg = if l > 0 { -1 } else { 1 };
            if val[v] == -neg {
                confl_ci = Some(usize::MAX);
                break;
            }
            val[v] = neg;
        }
        if confl_ci.is_none() {
            let mut changed = true;
            'outer: while changed {
                changed = false;
                for ci in 0..(m + k) {
                    let mut sat = false;
                    let mut undef = 0usize;
                    let mut last_u = 0i32;
                    for &l in &all[ci] {
                        let v = val[l.unsigned_abs() as usize];
                        let lv = if l > 0 { v } else { -v };
                        if lv == 1 {
                            sat = true;
                            break;
                        }
                        if lv == 0 {
                            undef += 1;
                            last_u = l;
                        }
                    }
                    if sat {
                        continue;
                    }
                    if undef == 0 {
                        confl_ci = Some(ci);
                        break 'outer;
                    }
                    if undef == 1 {
                        let v = last_u.unsigned_abs() as usize;
                        val[v] = if last_u > 0 { 1 } else { -1 };
                        rsn[v] = Some(ci);
                        changed = true;
                    }
                }
            }
        }
        let cci = confl_ci.expect("RUP trim failed");
        if cci != usize::MAX {
            let mut q = VecDeque::new();
            let mut seen_c = HashSet::new();
            q.push_back(cci);
            seen_c.insert(cci);
            while let Some(ci) = q.pop_front() {
                deps[m + k].push(ci);
                for &l in &all[ci] {
                    let v = l.unsigned_abs() as usize;
                    if let Some(rc) = rsn[v] {
                        if seen_c.insert(rc) {
                            q.push_back(rc);
                        }
                    }
                }
            }
        }
    }
    let mut needed = vec![false; total];
    let mut q = VecDeque::new();
    needed[total - 1] = true;
    q.push_back(total - 1);
    while let Some(idx) = q.pop_front() {
        for &d in &deps[idx] {
            if !needed[d] {
                needed[d] = true;
                q.push_back(d);
            }
        }
    }
    let used_orig: Vec<usize> = (0..m).filter(|&i| needed[i]).collect();
    let used_proof: Vec<Vec<i32>> = (0..proof.len())
        .filter(|&k| needed[m + k])
        .map(|k| proof[k].clone())
        .collect();
    (used_orig, used_proof)
}

// Build 1-mono-2-col CNF (with witness 5-cycle for each clause)
fn build_1mono_cnf(_g: &Graph, cycles: &[[usize; 5]]) -> (Vec<Vec<i32>>, Vec<[usize; 5]>) {
    let mut p3_map: HashMap<(usize, usize, usize), [usize; 5]> = HashMap::new();
    for &c in cycles {
        for i in 0..5 {
            let a = c[i];
            let b = c[(i + 1) % 5];
            let d = c[(i + 2) % 5];
            let key = if a < d { (a, b, d) } else { (d, b, a) };
            p3_map.entry(key).or_insert(c);
        }
    }
    let mut keys: Vec<(usize, usize, usize)> = p3_map.keys().copied().collect();
    keys.sort();
    let mut cnf = vec![];
    let mut wits = vec![];
    for key in keys {
        let (a, b, d) = key;
        let cyc = p3_map[&key];
        cnf.push(vec![(a + 1) as i32, (b + 1) as i32, (d + 1) as i32]);
        wits.push(cyc);
        cnf.push(vec![-((a + 1) as i32), -((b + 1) as i32), -((d + 1) as i32)]);
        wits.push(cyc);
    }
    (cnf, wits)
}

// Build good-orientation CNF (with witness 5-cycle + starting index for each clause)
fn build_good_cnf(g: &Graph, cycles: &[[usize; 5]]) -> (Vec<Vec<i32>>, Vec<([usize; 5], usize)>) {
    let mut cl_map: HashMap<[i32; 3], ([usize; 5], usize)> = HashMap::new();
    for &c in cycles {
        for i in 0..5 {
            let mut lits = [0i32; 3];
            for step in 0..3 {
                let u = c[(i + step) % 5];
                let v = c[(i + step + 1) % 5];
                let (a, b, sgn) = if u < v { (u, v, 1i32) } else { (v, u, -1i32) };
                let eid = (g.edge_id[&(a, b)] + 1) as i32;
                lits[step] = eid * sgn;
            }
            let mut cpos = lits;
            cpos.sort();
            let mut cneg = [-lits[0], -lits[1], -lits[2]];
            cneg.sort();
            cl_map.entry(cpos).or_insert((c, i));
            cl_map.entry(cneg).or_insert((c, i));
        }
    }
    let mut keys: Vec<[i32; 3]> = cl_map.keys().copied().collect();
    keys.sort();
    let mut cnf = vec![];
    let mut wits = vec![];
    for k in keys {
        cnf.push(k.to_vec());
        wits.push(cl_map[&k]);
    }
    (cnf, wits)
}

fn fmt_clause_lean(cl: &[i32]) -> String {
    let parts: Vec<String> = cl.iter().map(|l| format!("{}", l)).collect();
    format!("[{}]", parts.join(", "))
}

fn main() {
    let emit_lean = env::args().any(|a| a == "--emit-lean-certs");
    println!("=== ITERATED GENERALIZED MYCIELSKIAN ZERO-FLOAT VERIFIER ===");

    let cases = [
        ("M_2(M_2(C_5))", 2usize, 2usize, 2usize),
        ("M_2(M_3(C_5))", 3usize, 2usize, 2usize),
        ("M_3(M_2(C_5))", 2usize, 3usize, 2usize),
        ("M_2(M_2(C_7))", 2usize, 2usize, 3usize),
        ("M_2(M_4(C_5))", 4usize, 2usize, 2usize),
    ];

    let mut m2_m3_c5_orient: Vec<u8> = vec![];
    let mut m2_m3_c5_1mono_orig: Vec<Vec<i32>> = vec![];
    let mut m2_m3_c5_1mono_wits: Vec<[usize; 5]> = vec![];
    let mut m2_m3_c5_1mono_proof: Vec<Vec<i32>> = vec![];

    let mut m2_m2_c5_good_orig: Vec<Vec<i32>> = vec![];
    let mut m2_m2_c5_good_wits: Vec<([usize; 5], usize)> = vec![];
    let mut m2_m2_c5_good_proof: Vec<Vec<i32>> = vec![];

    let mut m3_m2_c5_col: Vec<u8> = vec![];
    let mut m2_m2_c7_col: Vec<u8> = vec![];

    for &(name, r1, r2, k) in &cases {
        let g = Graph::odd_cycle(2 * k + 1).mycielskian(r1).mycielskian(r2);
        let godd = g.odd_girth();
        let cycs = g.five_cycles();

        // 1-mono-2-col check
        let (mut cnf1, wits1) = build_1mono_cnf(&g, &cycs);
        cnf1.push(vec![1]); // symmetry breaking: color(0) = true
        let mut s1 = Cdcl::new(g.n, cnf1.clone());
        let res1 = s1.solve();
        let one_mono = match &res1 {
            Some(col) => {
                assert_eq!(g.verify_1mono(&cycs, col), 0);
                if name == "M_3(M_2(C_5))" {
                    m3_m2_c5_col = col.clone();
                }
                if name == "M_2(M_2(C_7))" {
                    m2_m2_c7_col = col.clone();
                }
                true
            }
            None => {
                assert!(verify_rup_proof(g.n, &cnf1, &s1.learned));
                if name == "M_2(M_3(C_5))" {
                    let (uo, up) = trim_rup(g.n, &cnf1, &s1.learned);
                    for &idx in &uo {
                        m2_m3_c5_1mono_orig.push(cnf1[idx].clone());
                        if idx < wits1.len() {
                            m2_m3_c5_1mono_wits.push(wits1[idx]);
                        } else {
                            m2_m3_c5_1mono_wits.push([0, 0, 0, 0, 0]);
                        }
                    }
                    m2_m3_c5_1mono_proof = up;
                    assert!(verify_rup_proof(g.n, &m2_m3_c5_1mono_orig, &m2_m3_c5_1mono_proof));
                }
                false
            }
        };

        // Good orientation check
        let (mut cnf2, wits2) = build_good_cnf(&g, &cycs);
        cnf2.push(vec![1]); // symmetry breaking: edge 0 forward
        let mut s2 = Cdcl::new(g.edges.len(), cnf2.clone());
        let res2 = s2.solve();
        let is_good = match &res2 {
            Some(orient) => {
                assert_eq!(g.verify_good_orient(&cycs, orient), 0);
                if name == "M_2(M_3(C_5))" {
                    m2_m3_c5_orient = orient.clone();
                }
                true
            }
            None => {
                assert!(verify_rup_proof(g.edges.len(), &cnf2, &s2.learned));
                if name == "M_2(M_2(C_5))" {
                    let (uo, up) = trim_rup(g.edges.len(), &cnf2, &s2.learned);
                    for &idx in &uo {
                        m2_m2_c5_good_orig.push(cnf2[idx].clone());
                        if idx < wits2.len() {
                            m2_m2_c5_good_wits.push(wits2[idx]);
                        } else {
                            m2_m2_c5_good_wits.push(([0, 0, 0, 0, 0], 0));
                        }
                    }
                    m2_m2_c5_good_proof = up;
                    assert!(verify_rup_proof(
                        g.edges.len(),
                        &m2_m2_c5_good_orig,
                        &m2_m2_c5_good_proof
                    ));
                }
                false
            }
        };

        println!(
            "{:14} | n={:2} m={:3} g_odd={} #C5={:3} | 1-mono-2-col={:<5} | good={:<5}",
            name, g.n, g.edges.len(), godd, cycs.len(), one_mono, is_good
        );
    }

    println!("\n=== TRIMMED RUP UNSAT CERTIFICATES (SELF-VERIFIED) ===");
    println!(
        "M_2(M_3(C_5)) not 1-mono-2-col : trimmed_orig={} clauses, trimmed_rup={} steps -> PASS",
        m2_m3_c5_1mono_orig.len(),
        m2_m3_c5_1mono_proof.len()
    );
    println!(
        "M_2(M_2(C_5)) not good         : trimmed_orig={} clauses, trimmed_rup={} steps -> PASS",
        m2_m2_c5_good_orig.len(),
        m2_m2_c5_good_proof.len()
    );

    println!("\n=== NEGATIVE TAMPER TESTS (6/6 MUST BE CAUGHT) ===");
    let mut caught = 0usize;

    // Tamper 1: Flip edge 0 of M_2(M_3(C_5)) good orientation
    let g_sep = Graph::odd_cycle(5).mycielskian(3).mycielskian(2);
    let cycs_sep = g_sep.five_cycles();
    let mut t1_eid = 0usize;
    let mut t1_bad = 0usize;
    for e in 0..m2_m3_c5_orient.len() {
        let mut bo = m2_m3_c5_orient.clone();
        bo[e] ^= 1;
        let b = g_sep.verify_good_orient(&cycs_sep, &bo);
        if b > 0 { t1_eid = e; t1_bad = b; break; }
    }
    assert!(t1_bad > 0);
    caught += 1;
    println!("Tamper 1 (flip edge {} of M_2(M_3(C_5)) good orientation): caught (bad_alt={})", t1_eid, t1_bad);

    // Tamper 2: Corrupt step 0 of M_2(M_3(C_5)) 1-mono RUP proof
    let mut bad_p1 = m2_m3_c5_1mono_proof.clone();
    bad_p1[0] = vec![1, 2];
    let t2_ok = verify_rup_proof(g_sep.n, &m2_m3_c5_1mono_orig, &bad_p1);
    assert!(!t2_ok);
    caught += 1;
    println!("Tamper 2 (corrupt step 0 of M_2(M_3(C_5)) 1-mono RUP proof): caught (verified={})", t2_ok);

    // Tamper 3: Corrupt step 0 of M_2(M_2(C_5)) good-orient RUP proof
    let g_neg = Graph::odd_cycle(5).mycielskian(2).mycielskian(2);
    let mut bad_p2 = m2_m2_c5_good_proof.clone();
    bad_p2[0] = vec![1, 2];
    let t3_ok = verify_rup_proof(g_neg.edges.len(), &m2_m2_c5_good_orig, &bad_p2);
    assert!(!t3_ok);
    caught += 1;
    println!("Tamper 3 (corrupt step 0 of M_2(M_2(C_5)) good-orient RUP proof): caught (verified={})", t3_ok);

    // Tamper 4: Drop clause 0 from M_2(M_2(C_5)) trimmed CNF
    let bad_orig2 = m2_m2_c5_good_orig[1..].to_vec();
    let t4_ok = verify_rup_proof(g_neg.edges.len(), &bad_orig2, &m2_m2_c5_good_proof);
    assert!(!t4_ok);
    caught += 1;
    println!("Tamper 4 (drop clause 0 of M_2(M_2(C_5)) trimmed CNF): caught (verified={})", t4_ok);

    // Tamper 5: Flip vertex 0 of M_3(M_2(C_5)) 1-mono-2-coloring
    let g_sup = Graph::odd_cycle(5).mycielskian(2).mycielskian(3);
    let cycs_sup = g_sup.five_cycles();
    let mut bad_col5 = m3_m2_c5_col.clone();
    bad_col5[0] ^= 1;
    let t5_bad = g_sup.verify_1mono(&cycs_sup, &bad_col5);
    assert!(t5_bad > 0);
    caught += 1;
    println!("Tamper 5 (flip vertex 0 of M_3(M_2(C_5)) 1-mono-2-col): caught (bad_mono={})", t5_bad);

    // Tamper 6: Flip vertex 0 of M_2(M_2(C_7)) 1-mono-2-coloring
    let g_c7 = Graph::odd_cycle(7).mycielskian(2).mycielskian(2);
    let cycs_c7 = g_c7.five_cycles();
    let mut bad_col6 = m2_m2_c7_col.clone();
    bad_col6[0] ^= 1;
    let t6_bad = g_c7.verify_1mono(&cycs_c7, &bad_col6);
    assert!(t6_bad > 0);
    caught += 1;
    println!("Tamper 6 (flip vertex 0 of M_2(M_2(C_7)) 1-mono-2-col): caught (bad_mono={})", t6_bad);

    println!("SUMMARY: {}/6 negative tamper tests caught. ALL CHECKS PASSED.", caught);

    if emit_lean {
        let mut f = File::create("lean/CertData.lean").expect("create lean/CertData.lean");
        writeln!(f, "/-! Auto-generated exact certificates for M_2(M_2(C_5)) and M_2(M_3(C_5)). -/").unwrap();
        writeln!(f, "namespace IteratedMycielskian\n").unwrap();

        // Emit edges of M_2(M_2(C_5))
        writeln!(f, "def m2m2c5Edges : List (Nat × Nat) := [").unwrap();
        for (i, &(a, b)) in g_neg.edges.iter().enumerate() {
            let sep = if i + 1 < g_neg.edges.len() { "," } else { "" };
            writeln!(f, "  ({}, {}){}", a, b, sep).unwrap();
        }
        writeln!(f, "]\n").unwrap();

        // Emit edges of M_2(M_3(C_5))
        writeln!(f, "def m2m3c5Edges : List (Nat × Nat) := [").unwrap();
        for (i, &(a, b)) in g_sep.edges.iter().enumerate() {
            let sep = if i + 1 < g_sep.edges.len() { "," } else { "" };
            writeln!(f, "  ({}, {}){}", a, b, sep).unwrap();
        }
        writeln!(f, "]\n").unwrap();

        // Emit 106-bit orientation of M_2(M_3(C_5)) as a List Bool
        let bits: Vec<String> = m2_m3_c5_orient
            .iter()
            .map(|&b| if b == 1 { "true".to_string() } else { "false".to_string() })
            .collect();
        writeln!(f, "def m2m3c5GoodOrientBits : List Bool := [{}]\n", bits.join(", ")).unwrap();

        // Emit trimmed 1-mono UNSAT clauses (excluding unit [1]) + witness 5-cycles + RUP proof for M_2(M_3(C_5))
        writeln!(f, "def m2m3c5MonoClausesWithWit : List (List Int × (Nat × Nat × Nat × Nat × Nat)) := [").unwrap();
        let mono_3: Vec<usize> = (0..m2_m3_c5_1mono_orig.len())
            .filter(|&i| m2_m3_c5_1mono_orig[i].len() == 3)
            .collect();
        for (pos, &i) in mono_3.iter().enumerate() {
            let c = m2_m3_c5_1mono_wits[i];
            let sep = if pos + 1 < mono_3.len() { "," } else { "" };
            writeln!(
                f,
                "  ({}, ({}, {}, {}, {}, {})){}",
                fmt_clause_lean(&m2_m3_c5_1mono_orig[i]),
                c[0], c[1], c[2], c[3], c[4], sep
            )
            .unwrap();
        }
        writeln!(f, "]\n").unwrap();

        let mut mono_ordered: Vec<Vec<i32>> = mono_3.iter().map(|&i| m2_m3_c5_1mono_orig[i].clone()).collect();
        mono_ordered.push(vec![1]);
        let mono_lrat = compute_lrat_hints(g_sep.n, &mono_ordered, &m2_m3_c5_1mono_proof);
        writeln!(f, "def m2m3c5MonoLratProof : List (List Int × List Nat) := [").unwrap();
        for (i, (cl, hs)) in mono_lrat.iter().enumerate() {
            let sep = if i + 1 < mono_lrat.len() { "," } else { "" };
            let hstr: Vec<String> = hs.iter().map(|x| x.to_string()).collect();
            writeln!(f, "  ({}, [{}]){}", fmt_clause_lean(cl), hstr.join(", "), sep).unwrap();
        }
        writeln!(f, "]\n").unwrap();

        // Emit trimmed good-orient UNSAT clauses (excluding unit [1]) + witness 5-cycles + RUP proof for M_2(M_2(C_5))
        writeln!(f, "def m2m2c5GoodClausesWithWit : List (List Int × (Nat × Nat × Nat × Nat × Nat)) := [").unwrap();
        let good_3: Vec<usize> = (0..m2_m2_c5_good_orig.len())
            .filter(|&i| m2_m2_c5_good_orig[i].len() == 3)
            .collect();
        for (pos, &i) in good_3.iter().enumerate() {
            let (c, _) = m2_m2_c5_good_wits[i];
            let sep = if pos + 1 < good_3.len() { "," } else { "" };
            writeln!(
                f,
                "  ({}, ({}, {}, {}, {}, {})){}",
                fmt_clause_lean(&m2_m2_c5_good_orig[i]),
                c[0], c[1], c[2], c[3], c[4], sep
            )
            .unwrap();
        }
        writeln!(f, "]\n").unwrap();

        let mut good_ordered: Vec<Vec<i32>> = good_3.iter().map(|&i| m2_m2_c5_good_orig[i].clone()).collect();
        good_ordered.push(vec![1]);
        let good_lrat = compute_lrat_hints(g_neg.edges.len(), &good_ordered, &m2_m2_c5_good_proof);
        writeln!(f, "def m2m2c5GoodLratProof : List (List Int × List Nat) := [").unwrap();
        for (i, (cl, hs)) in good_lrat.iter().enumerate() {
            let sep = if i + 1 < good_lrat.len() { "," } else { "" };
            let hstr: Vec<String> = hs.iter().map(|x| x.to_string()).collect();
            writeln!(f, "  ({}, [{}]){}", fmt_clause_lean(cl), hstr.join(", "), sep).unwrap();
        }
        writeln!(f, "]\n").unwrap();

        writeln!(f, "end IteratedMycielskian").unwrap();
        println!("Wrote lean/CertData.lean");
    }
}
