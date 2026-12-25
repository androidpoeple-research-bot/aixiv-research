#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::time::Instant;

const MAX_HEAPS: usize = 48;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct State {
    len: u8,
    heaps: [u8; MAX_HEAPS],
}

impl State {
    fn from_slice(slice: &[u8]) -> Self {
        assert!(slice.len() <= MAX_HEAPS, "too many heaps");
        let mut heaps = [0u8; MAX_HEAPS];
        let mut tmp = slice.to_vec();
        tmp.sort_unstable();
        for (i, &v) in tmp.iter().enumerate() {
            heaps[i] = v;
        }
        Self {
            len: tmp.len() as u8,
            heaps,
        }
    }

    fn as_slice(&self) -> &[u8] {
        &self.heaps[..self.len as usize]
    }

    /// Return a new sorted state with index `skip_idx` removed and `extras` inserted.
    fn replace_one(&self, skip_idx: usize, extras: &[u8]) -> Self {
        let old = self.as_slice();
        let new_len = old.len() - 1 + extras.len();
        assert!(new_len <= MAX_HEAPS, "exceeded MAX_HEAPS");
        let mut out = [0u8; MAX_HEAPS];
        // Insert extras (0, 1, or 2 sorted elements) while copying old minus skip_idx
        let mut oi = 0usize;
        let mut ei = 0usize;
        for (i, &v) in old.iter().enumerate() {
            if i == skip_idx {
                continue;
            }
            while ei < extras.len() && extras[ei] <= v {
                out[oi] = extras[ei];
                oi += 1;
                ei += 1;
            }
            out[oi] = v;
            oi += 1;
        }
        while ei < extras.len() {
            out[oi] = extras[ei];
            oi += 1;
            ei += 1;
        }
        Self {
            len: new_len as u8,
            heaps: out,
        }
    }

    fn format(&self) -> String {
        let s = self.as_slice();
        if s.is_empty() {
            return "[]".to_string();
        }
        let mut out = String::from("[");
        for (i, &v) in s.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&v.to_string());
        }
        out.push(']');
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct OctalRule {
    name: &'static str,
    d1: u8,
    d2: u8,
}

#[derive(Clone, Copy, Debug)]
struct Game {
    name: &'static str,
    left: OctalRule,
    right: OctalRule,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Outcome {
    L,
    R,
    N,
    P,
}

impl Outcome {
    fn from_flags(l_win: bool, r_win: bool) -> Self {
        match (l_win, r_win) {
            (true, false) => Outcome::L,
            (false, true) => Outcome::R,
            (true, true) => Outcome::N,
            (false, false) => Outcome::P,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Outcome::L => "L",
            Outcome::R => "R",
            Outcome::N => "N",
            Outcome::P => "P",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SpaFormula {
    FamilyI,          // Unshifted slope-1/2: H>=4, p=n2%2, q=n3, s=sum floor((h-4)/2)
    FamilyII,         // Shifted slope-1/2:   H>=3, p=n1%2, q=n2, s=sum floor((h-3)/2)
    FamilyIII,        // Shifted slope-1:     H>=3, p=n1%2, q=n2, s=sum (h-3)
    TamperFamIWeight, // Perturbed Family I:  s=sum floor((h-3)/2) for h>=4
    TamperDropParity, // Family I without -p: W = s - q
}

impl SpaFormula {
    fn name(self) -> &'static str {
        match self {
            SpaFormula::FamilyI => "Family I (unshifted slope-1/2)",
            SpaFormula::FamilyII => "Family II (shifted slope-1/2)",
            SpaFormula::FamilyIII => "Family III (shifted slope-1)",
            SpaFormula::TamperFamIWeight => "TAMPER Family I ((h-4)/2 -> (h-3)/2)",
            SpaFormula::TamperDropParity => "TAMPER Family I (drop -p)",
        }
    }

    fn evaluate(self, heaps: &[u8], p_env: u8) -> (bool, u8, i64, i64, i64, Outcome) {
        let mut big_h = false;
        let mut p_raw: u64 = p_env as u64;
        let mut q: i64 = 0;
        let mut s: i64 = 0;
        for &hv in heaps {
            let h = hv as i64;
            match self {
                SpaFormula::FamilyI | SpaFormula::TamperDropParity => {
                    if h >= 4 {
                        big_h = true;
                        s += (h - 4) / 2;
                    } else if h == 3 {
                        q += 1;
                    } else if h == 2 {
                        p_raw += 1;
                    }
                }
                SpaFormula::TamperFamIWeight => {
                    if h >= 4 {
                        big_h = true;
                        s += (h - 3) / 2;
                    } else if h == 3 {
                        q += 1;
                    } else if h == 2 {
                        p_raw += 1;
                    }
                }
                SpaFormula::FamilyII => {
                    if h >= 3 {
                        big_h = true;
                        s += (h - 3) / 2;
                    } else if h == 2 {
                        q += 1;
                    } else if h == 1 {
                        p_raw += 1;
                    }
                }
                SpaFormula::FamilyIII => {
                    if h >= 3 {
                        big_h = true;
                        s += h - 3;
                    } else if h == 2 {
                        q += 1;
                    } else if h == 1 {
                        p_raw += 1;
                    }
                }
            }
        }
        let p = (p_raw % 2) as u8;
        let w = match self {
            SpaFormula::TamperDropParity => s - q,
            _ => s - q - (p as i64),
        };
        let active = big_h || p == 1 || q > 0;
        let outcome = if !active {
            Outcome::P
        } else if w >= 0 {
            Outcome::L
        } else if w == -1 {
            Outcome::N
        } else {
            Outcome::R
        };
        (active, p, q, s, w, outcome)
    }

    fn outcome(self, heaps: &[u8]) -> Outcome {
        self.evaluate(heaps, 0).5
    }

    fn w(self, heaps: &[u8], p_env: u8) -> i64 {
        self.evaluate(heaps, p_env).4
    }
}

/// Generate all legal successor results (0, 1, or 2 heaps) for a single heap `h` under `rule`.
fn heap_moves(rule: OctalRule, h: u8, out: &mut Vec<[u8; 2]>, lens: &mut Vec<u8>) {
    out.clear();
    lens.clear();
    let digits = [(1u8, rule.d1), (2u8, rule.d2)];
    for (k, d) in digits {
        if d == 0 || h < k {
            continue;
        }
        let rem = h - k;
        if (d & 1) != 0 && rem == 0 {
            out.push([0, 0]);
            lens.push(0);
        }
        if (d & 2) != 0 && rem >= 1 {
            out.push([rem, 0]);
            lens.push(1);
        }
        if (d & 4) != 0 && rem >= 2 {
            let mut a = 1u8;
            while a <= rem / 2 {
                out.push([a, rem - a]);
                lens.push(2);
                a += 1;
            }
        }
    }
}

struct Solver {
    game: Game,
    // Packed bits: bit 0 = l_win, bit 1 = r_win
    memo: HashMap<State, u8>,
}

impl Solver {
    fn new(game: Game) -> Self {
        Self {
            game,
            memo: HashMap::with_capacity(65536),
        }
    }

    fn solve(&mut self, state: State) -> u8 {
        if let Some(&v) = self.memo.get(&state) {
            return v;
        }
        let s = state.as_slice();
        let mut l_win = false;
        let mut r_win = false;

        // Left moves
        let mut moves = Vec::with_capacity(16);
        let mut lens = Vec::with_capacity(16);
        let mut prev_h: u8 = 0;
        for i in 0..s.len() {
            let h = s[i];
            if i > 0 && h == prev_h {
                continue;
            }
            prev_h = h;
            heap_moves(self.game.left, h, &mut moves, &mut lens);
            for m in 0..moves.len() {
                let next = state.replace_one(i, &moves[m][..lens[m] as usize]);
                let nv = self.solve(next);
                if (nv & 2) == 0 {
                    l_win = true;
                    break;
                }
            }
            if l_win {
                break;
            }
        }

        // Right moves
        prev_h = 0;
        for i in 0..s.len() {
            let h = s[i];
            if i > 0 && h == prev_h {
                continue;
            }
            prev_h = h;
            heap_moves(self.game.right, h, &mut moves, &mut lens);
            for m in 0..moves.len() {
                let next = state.replace_one(i, &moves[m][..lens[m] as usize]);
                let nv = self.solve(next);
                if (nv & 1) == 0 {
                    r_win = true;
                    break;
                }
            }
            if r_win {
                break;
            }
        }

        let res = (l_win as u8) | ((r_win as u8) << 1);
        self.memo.insert(state, res);
        res
    }

    fn outcome(&mut self, state: State) -> Outcome {
        let v = self.solve(state);
        Outcome::from_flags((v & 1) != 0, (v & 2) != 0)
    }
}

fn gen_partitions_n(remaining: u8, max_part: u8, cur: &mut Vec<u8>, out: &mut Vec<State>) {
    if remaining == 0 {
        out.push(State::from_slice(cur));
        return;
    }
    let hi = if remaining < max_part { remaining } else { max_part };
    let mut p = 1u8;
    while p <= hi {
        cur.push(p);
        gen_partitions_n(remaining - p, p, cur, out);
        cur.pop();
        p += 1;
    }
}

fn generate_all_partitions(max_n: u8) -> (Vec<State>, Vec<usize>) {
    let mut all = Vec::new();
    let mut per_n = Vec::with_capacity(max_n as usize + 1);
    let mut cur = Vec::new();
    for n in 0..=max_n {
        let before = all.len();
        gen_partitions_n(n, n, &mut cur, &mut all);
        per_n.push(all.len() - before);
    }
    (all, per_n)
}

#[derive(Default)]
struct Counts {
    l: usize,
    r: usize,
    n: usize,
    p: usize,
}

impl Counts {
    fn add(&mut self, o: Outcome) {
        match o {
            Outcome::L => self.l += 1,
            Outcome::R => self.r += 1,
            Outcome::N => self.n += 1,
            Outcome::P => self.p += 1,
        }
    }
}

fn check_dp_vs_formula(
    game: Game,
    formula: SpaFormula,
    partitions: &[State],
) -> (Counts, usize, Option<(State, Outcome, Outcome)>) {
    let mut solver = Solver::new(game);
    let mut counts = Counts::default();
    let mut mismatches = 0usize;
    let mut first_mm = None;
    for &st in partitions {
        let dp_o = solver.outcome(st);
        let sp_o = formula.outcome(st.as_slice());
        counts.add(dp_o);
        if dp_o != sp_o {
            mismatches += 1;
            if first_mm.is_none() {
                first_mm = Some((st, dp_o, sp_o));
            }
        }
    }
    (counts, mismatches, first_mm)
}

#[derive(Debug)]
struct DeltaReport {
    l_moves: usize,
    r_moves: usize,
    max_dw_l: i64,
    min_dw_r: i64,
    min_single_w: i64,
    single_r_count: usize,
    l_violations: usize,
    r_violations: usize,
    first_violation: Option<String>,
}

fn check_single_heap_deltas(game: Game, formula: SpaFormula, max_h: u8) -> DeltaReport {
    let mut l_moves = 0usize;
    let mut r_moves = 0usize;
    let mut max_dw_l = i64::MIN;
    let mut min_dw_r = i64::MAX;
    let mut min_single_w = i64::MAX;
    let mut single_r_count = 0usize;
    let mut l_violations = 0usize;
    let mut r_violations = 0usize;
    let mut first_violation = None;

    let mut moves = Vec::with_capacity(64);
    let mut lens = Vec::with_capacity(64);

    for h in 1..=max_h {
        let w_single = formula.w(&[h], 0);
        if w_single < min_single_w {
            min_single_w = w_single;
        }
        if w_single <= -2 {
            single_r_count += 1;
        }

        for p_env in [0u8, 1u8] {
            let w_before = formula.w(&[h], p_env);

            heap_moves(game.left, h, &mut moves, &mut lens);
            for m in 0..moves.len() {
                l_moves += 1;
                let after = &moves[m][..lens[m] as usize];
                let w_after = formula.w(after, p_env);
                let dw = w_after - w_before;
                if dw > max_dw_l {
                    max_dw_l = dw;
                }
                if dw > 1 {
                    l_violations += 1;
                    if first_violation.is_none() {
                        first_violation = Some(format!(
                            "L move h={} p_env={} -> {:?}: W {} -> {} (dW={:+})",
                            h, p_env, after, w_before, w_after, dw
                        ));
                    }
                }
            }

            heap_moves(game.right, h, &mut moves, &mut lens);
            for m in 0..moves.len() {
                r_moves += 1;
                let after = &moves[m][..lens[m] as usize];
                let w_after = formula.w(after, p_env);
                let dw = w_after - w_before;
                if dw < min_dw_r {
                    min_dw_r = dw;
                }
                if dw < -1 {
                    r_violations += 1;
                    if first_violation.is_none() {
                        first_violation = Some(format!(
                            "R move h={} p_env={} -> {:?}: W {} -> {} (dW={:+})",
                            h, p_env, after, w_before, w_after, dw
                        ));
                    }
                }
            }
        }
    }

    DeltaReport {
        l_moves,
        r_moves,
        max_dw_l,
        min_dw_r,
        min_single_w,
        single_r_count,
        l_violations,
        r_violations,
        first_violation,
    }
}

fn format_duration_ms(ms: u128) -> String {
    let secs = ms / 1000;
    let rem = ms % 1000;
    format!("{}.{:03}s", secs, rem)
}

fn main() {
    let t_start = Instant::now();

    let o45 = OctalRule { name: "0.45", d1: 4, d2: 5 };
    let o47 = OctalRule { name: "0.47", d1: 4, d2: 7 };
    let o22 = OctalRule { name: "0.22", d1: 2, d2: 2 };
    let o23 = OctalRule { name: "0.23", d1: 2, d2: 3 };
    let o57 = OctalRule { name: "0.57", d1: 5, d2: 7 };
    let o33 = OctalRule { name: "0.33", d1: 3, d2: 3 };
    let o31 = OctalRule { name: "0.31", d1: 3, d2: 1 };
    let o53 = OctalRule { name: "0.53", d1: 5, d2: 3 };
    let o55 = OctalRule { name: "0.55", d1: 5, d2: 5 };

    let main_games: [(Game, SpaFormula, u8, u8); 6] = [
        (Game { name: "0.45:0.22", left: o45, right: o22 }, SpaFormula::FamilyI, 6, 3),
        (Game { name: "0.45:0.23", left: o45, right: o23 }, SpaFormula::FamilyI, 6, 3),
        (Game { name: "0.47:0.22", left: o47, right: o22 }, SpaFormula::FamilyI, 6, 3),
        (Game { name: "0.47:0.23", left: o47, right: o23 }, SpaFormula::FamilyI, 6, 3),
        (Game { name: "0.57:0.33", left: o57, right: o33 }, SpaFormula::FamilyII, 5, 2),
        (Game { name: "0.57:0.31", left: o57, right: o31 }, SpaFormula::FamilyIII, 4, 2),
    ];

    println!("==================================================================");
    println!("PARTIZAN OCTAL SPA VERIFIER (Rust, zero-unsafe, zero-float)");
    println!("==================================================================");

    // =================================================================
    // BLOCK 1: Exhaustive Normal-Play DP vs. One-Counter SPA Rule
    // =================================================================
    println!("\n[BLOCK 1] Exhaustive Normal-Play DP vs. One-Counter SPA (0 <= N <= 24)");
    let t_b1 = Instant::now();
    let (parts_24, per_n_24) = generate_all_partitions(24);
    println!(
        "Total partitions sum_{{N=0..24}} p(N) = {} (p(24) = {})",
        parts_24.len(),
        per_n_24[24]
    );
    let mut b1_total_mm = 0usize;
    for &(game, formula, _, _) in &main_games {
        let tg = Instant::now();
        let (counts, mm, first_mm) = check_dp_vs_formula(game, formula, &parts_24);
        b1_total_mm += mm;
        println!(
            "  {} | {:<30} | L={} R={} N={} P={} | mismatches={} | time={}",
            game.name,
            formula.name(),
            counts.l,
            counts.r,
            counts.n,
            counts.p,
            mm,
            format_duration_ms(tg.elapsed().as_millis())
        );
        if let Some((st, dp_o, sp_o)) = first_mm {
            println!("    FAIL witness: {} DP={} SPA={}", st.format(), dp_o.as_str(), sp_o.as_str());
        }
        assert_eq!(mm, 0, "Block 1 mismatch on {}", game.name);
    }
    println!(
        "Block 1 (N<=24) total mismatches: {} | elapsed: {}",
        b1_total_mm,
        format_duration_ms(t_b1.elapsed().as_millis())
    );

    // Bonus check up to N=28 if N=24 was fast (< 5000 ms)
    if t_b1.elapsed().as_millis() < 5000 {
        println!("\n[BLOCK 1 BONUS] Extended Check (0 <= N <= 28)");
        let t_b1b = Instant::now();
        let (parts_28, per_n_28) = generate_all_partitions(28);
        println!(
            "Total partitions sum_{{N=0..28}} p(N) = {} (p(28) = {})",
            parts_28.len(),
            per_n_28[28]
        );
        for &(game, formula, _, _) in &main_games {
            let tg = Instant::now();
            let (counts, mm, _) = check_dp_vs_formula(game, formula, &parts_28);
            println!(
                "  {} | L={} R={} N={} P={} | mismatches={} | time={}",
                game.name,
                counts.l,
                counts.r,
                counts.n,
                counts.p,
                mm,
                format_duration_ms(tg.elapsed().as_millis())
            );
            assert_eq!(mm, 0, "Block 1 bonus mismatch on {}", game.name);
        }
        println!(
            "Block 1 Bonus (N<=28) PASS | elapsed: {}",
            format_duration_ms(t_b1b.elapsed().as_millis())
        );
    }

    // =================================================================
    // BLOCK 2: Exhaustive Single-Heap Move-Delta Audit (1 <= h <= 100)
    // =================================================================
    println!("\n[BLOCK 2] Exhaustive Single-Heap Move-Delta Audit (1 <= h <= 100, p_env in {{0,1}})");
    let mut total_l_moves = 0usize;
    let mut total_r_moves = 0usize;
    for &(game, formula, _, _) in &main_games {
        let rep = check_single_heap_deltas(game, formula, 100);
        total_l_moves += rep.l_moves;
        total_r_moves += rep.r_moves;
        println!(
            "  {} | L_moves={} max_dW_L={:+} | R_moves={} min_dW_R={:+} | min_single_W={:+} single_R={} | viol=(L:{},R:{})",
            game.name,
            rep.l_moves,
            rep.max_dw_l,
            rep.r_moves,
            rep.min_dw_r,
            rep.min_single_w,
            rep.single_r_count,
            rep.l_violations,
            rep.r_violations
        );
        assert_eq!(rep.l_violations, 0);
        assert_eq!(rep.r_violations, 0);
        assert_eq!(rep.single_r_count, 0);
        assert_eq!(rep.max_dw_l, 1);
        assert_eq!(rep.min_dw_r, -1);
    }
    println!(
        "Block 2 PASS | total L_moves={} total R_moves={}",
        total_l_moves, total_r_moves
    );

    // =================================================================
    // BLOCK 3: Myhill-Nerode Separating Two-Heap Witnesses
    // =================================================================
    println!("\n[BLOCK 3] Myhill-Nerode Two-Heap Witnesses n*(h_+) + m*(h_-), 1 <= n,m <= 4");
    for &(game, formula, hp, hm) in &main_games {
        let mut solver = Solver::new(game);
        let mut checked = 0usize;
        let mut ok = 0usize;
        for n in 1..=4usize {
            for m in 1..=4usize {
                let mut v = Vec::with_capacity(n + m);
                for _ in 0..n {
                    v.push(hp);
                }
                for _ in 0..m {
                    v.push(hm);
                }
                let st = State::from_slice(&v);
                let dp_o = solver.outcome(st);
                let w = formula.w(st.as_slice(), 0);
                let expected_w = (n as i64) - (m as i64);
                let expected_l = n >= m;
                checked += 1;
                assert_eq!(w, expected_w, "witness W mismatch on {} ({},{})", game.name, n, m);
                assert_eq!(
                    dp_o == Outcome::L,
                    expected_l,
                    "witness L iff n>=m mismatch on {} ({},{})",
                    game.name,
                    n,
                    m
                );
                ok += 1;
            }
        }
        println!(
            "  {} | witness (h_+,h_-)=({},{}) | max_N={} | verified={}/{} (W=n-m, outcome=L <-> n>=m)",
            game.name,
            hp,
            hm,
            4 * hp as usize + 4 * hm as usize,
            ok,
            checked
        );
    }
    println!("Block 3 PASS");

    // =================================================================
    // BLOCK 4: Context Sweep of Sibling Block {0.53, 0.55, 0.57} x {0.31, 0.33}
    // =================================================================
    println!("\n[BLOCK 4] Sibling Block Context Sweep (0 <= N <= 18)");
    let (parts_18, _) = generate_all_partitions(18);
    let sibling_games = [
        Game { name: "0.53:0.31", left: o53, right: o31 },
        Game { name: "0.53:0.33", left: o53, right: o33 },
        Game { name: "0.55:0.31", left: o55, right: o31 },
        Game { name: "0.55:0.33", left: o55, right: o33 },
    ];
    let fams = [SpaFormula::FamilyI, SpaFormula::FamilyII, SpaFormula::FamilyIII];
    for &game in &sibling_games {
        let mut solver = Solver::new(game);
        let dp_outcomes: Vec<Outcome> = parts_18.iter().map(|&st| solver.outcome(st)).collect();
        println!("  {}:", game.name);
        for &fam in &fams {
            let mut mm = 0usize;
            let mut first = None;
            for (i, &st) in parts_18.iter().enumerate() {
                let dp_o = dp_outcomes[i];
                let sp_o = fam.outcome(st.as_slice());
                if dp_o != sp_o {
                    mm += 1;
                    if first.is_none() {
                        first = Some((st, dp_o, sp_o));
                    }
                }
            }
            let (st, dp_o, sp_o) = first.expect("sibling game unexpectedly matched family");
            let sum_n: u16 = st.as_slice().iter().map(|&x| x as u16).sum();
            println!(
                "    vs {:<30} | mismatches={} | first: N={} {} (DP={} vs SPA={})",
                fam.name(),
                mm,
                sum_n,
                st.format(),
                dp_o.as_str(),
                sp_o.as_str()
            );
        }
    }
    println!("Block 4 PASS (all 4 sibling games rejected by Families I, II, III)");

    // =================================================================
    // BLOCK 5: 6/6 Genuine Live Fault-Injection Negative Tamper Tests
    // =================================================================
    println!("\n[BLOCK 5] 6/6 Genuine Live Fault-Injection Negative Tamper Tests");
    let (parts_12, _) = generate_all_partitions(12);
    let mut tamper_caught = 0usize;

    // Tamper 1: Perturb Family I weight ((h-4)/2 -> (h-3)/2) on 0.45:0.23
    {
        let game = Game { name: "0.45:0.23", left: o45, right: o23 };
        let (_, mm, first) = check_dp_vs_formula(game, SpaFormula::TamperFamIWeight, &parts_12);
        assert!(mm > 0, "Tamper 1 was not caught!");
        let (st, dp_o, sp_o) = first.unwrap();
        println!(
            "  Tamper 1 [CAUGHT] 0.45:0.23 weight (h-4)/2 -> (h-3)/2 | DP mismatches(N<=12)={} | first={} DP={} SPA={}",
            mm, st.format(), dp_o.as_str(), sp_o.as_str()
        );
        tamper_caught += 1;
    }

    // Tamper 2: Drop parity term -p on 0.47:0.22
    {
        let game = Game { name: "0.47:0.22", left: o47, right: o22 };
        let (_, mm, first) = check_dp_vs_formula(game, SpaFormula::TamperDropParity, &parts_12);
        assert!(mm > 0, "Tamper 2 was not caught!");
        let (st, dp_o, sp_o) = first.unwrap();
        println!(
            "  Tamper 2 [CAUGHT] 0.47:0.22 drop parity (-p) | DP mismatches(N<=12)={} | first={} DP={} SPA={}",
            mm, st.format(), dp_o.as_str(), sp_o.as_str()
        );
        tamper_caught += 1;
    }

    // Tamper 3: Swap slope-1 vs slope-1/2 on 0.57:0.31
    {
        let game = Game { name: "0.57:0.31", left: o57, right: o31 };
        let (_, mm, first) = check_dp_vs_formula(game, SpaFormula::FamilyII, &parts_12);
        assert!(mm > 0, "Tamper 3 was not caught!");
        let (st, dp_o, sp_o) = first.unwrap();
        println!(
            "  Tamper 3 [CAUGHT] 0.57:0.31 slope-1 -> slope-1/2 | DP mismatches(N<=12)={} | first={} DP={} SPA={}",
            mm, st.format(), dp_o.as_str(), sp_o.as_str()
        );
        tamper_caught += 1;
    }

    // Tamper 4: Swap slope-1/2 vs slope-1 on 0.57:0.33
    {
        let game = Game { name: "0.57:0.33", left: o57, right: o33 };
        let (_, mm, first) = check_dp_vs_formula(game, SpaFormula::FamilyIII, &parts_12);
        assert!(mm > 0, "Tamper 4 was not caught!");
        let (st, dp_o, sp_o) = first.unwrap();
        println!(
            "  Tamper 4 [CAUGHT] 0.57:0.33 slope-1/2 -> slope-1 | DP mismatches(N<=12)={} | first={} DP={} SPA={}",
            mm, st.format(), dp_o.as_str(), sp_o.as_str()
        );
        tamper_caught += 1;
    }

    // Tamper 5: Corrupt 0.47:0.23 Left rule (0.47 -> 0.57, adding k=1,b0)
    {
        let game = Game { name: "0.57:0.23(tamper)", left: o57, right: o23 };
        let rep = check_single_heap_deltas(game, SpaFormula::FamilyI, 20);
        let (_, mm, first) = check_dp_vs_formula(game, SpaFormula::FamilyI, &parts_12);
        assert!(mm > 0, "Tamper 5 was not caught by DP!");
        let (st, dp_o, sp_o) = first.unwrap();
        println!(
            "  Tamper 5 [CAUGHT] 0.47:0.23 Left 0.47->0.57 | delta_L_viol={} | DP mismatches(N<=12)={} | first={} DP={} SPA={}",
            rep.l_violations, mm, st.format(), dp_o.as_str(), sp_o.as_str()
        );
        tamper_caught += 1;
    }

    // Tamper 6: Corrupt 0.57:0.31 Right rule (0.31 -> 0.33, adding k=2,b1)
    {
        let game = Game { name: "0.57:0.33(tamper)", left: o57, right: o33 };
        let rep = check_single_heap_deltas(game, SpaFormula::FamilyIII, 20);
        let (_, mm, first) = check_dp_vs_formula(game, SpaFormula::FamilyIII, &parts_12);
        assert!(rep.r_violations > 0 && mm > 0, "Tamper 6 was not caught!");
        let (st, dp_o, sp_o) = first.unwrap();
        println!(
            "  Tamper 6 [CAUGHT] 0.57:0.31 Right 0.31->0.33 | delta_R_viol={} ({}) | DP mismatches(N<=12)={} | first={} DP={} SPA={}",
            rep.r_violations,
            rep.first_violation.as_deref().unwrap_or(""),
            mm,
            st.format(),
            dp_o.as_str(),
            sp_o.as_str()
        );
        tamper_caught += 1;
    }

    println!("Block 5 PASS | tamper_caught={}/6", tamper_caught);
    assert_eq!(tamper_caught, 6);

    println!("\n==================================================================");
    println!(
        "ALL CHECKS PASSED | total elapsed: {}",
        format_duration_ms(t_start.elapsed().as_millis())
    );
    println!("==================================================================");
}
