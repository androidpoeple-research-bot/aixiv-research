#![forbid(unsafe_code)]

//! Deterministic zero-unsafe, integer-only verifier for the partizan octal games
//! 0.55:0.33 and 0.53:0.33 (SEED-18, closing the {0.53, 0.55, 0.57} x {0.31, 0.33}
//! block of Liang arXiv:2612.33204v1 Problem 8.1).

use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Outcome {
    L,
    R,
    N,
    P,
}

impl Outcome {
    fn as_char(self) -> char {
        match self {
            Outcome::L => 'L',
            Outcome::R => 'R',
            Outcome::N => 'N',
            Outcome::P => 'P',
        }
    }
}

#[derive(Clone, Copy)]
struct OctalRules {
    d1: u8,
    d2: u8,
}

impl OctalRules {
    fn single_heap_moves(self, h: usize) -> Vec<Vec<usize>> {
        let mut res = Vec::new();
        if (self.d1 & 1) != 0 && h == 1 {
            res.push(vec![]);
        }
        if (self.d1 & 2) != 0 && h >= 2 {
            res.push(vec![h - 1]);
        }
        if (self.d1 & 4) != 0 && h >= 3 {
            let rem = h - 1;
            for a in 1..=(rem / 2) {
                res.push(vec![a, rem - a]);
            }
        }
        if (self.d2 & 1) != 0 && h == 2 {
            res.push(vec![]);
        }
        if (self.d2 & 2) != 0 && h >= 3 {
            res.push(vec![h - 2]);
        }
        if (self.d2 & 4) != 0 && h >= 4 {
            let rem = h - 2;
            for a in 1..=(rem / 2) {
                res.push(vec![a, rem - a]);
            }
        }
        res
    }
}

#[derive(Clone, Copy)]
struct PartizanGame {
    left: OctalRules,
    right: OctalRules,
}

fn solve_dp(game: PartizanGame, max_n: usize) -> HashMap<Vec<usize>, Outcome> {
    let mut memo: HashMap<Vec<usize>, Outcome> = HashMap::new();
    memo.insert(vec![], Outcome::P);

    fn gen_partitions(rem: usize, min_h: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        for h in min_h..=rem {
            cur.push(h);
            gen_partitions(rem - h, h, cur, out);
            cur.pop();
        }
    }

    for n in 1..=max_n {
        let mut parts = Vec::new();
        let mut cur = Vec::new();
        gen_partitions(n, 1, &mut cur, &mut parts);
        for p in parts {
            let mut l_wins = false;
            'l_loop: for i in 0..p.len() {
                if i > 0 && p[i] == p[i - 1] {
                    continue;
                }
                for repl in game.left.single_heap_moves(p[i]) {
                    let mut next = Vec::with_capacity(p.len() + repl.len() - 1);
                    for (j, &v) in p.iter().enumerate() {
                        if j != i {
                            next.push(v);
                        }
                    }
                    next.extend_from_slice(&repl);
                    next.sort_unstable();
                    let o = memo[&next];
                    if o == Outcome::L || o == Outcome::P {
                        l_wins = true;
                        break 'l_loop;
                    }
                }
            }

            let mut r_wins = false;
            'r_loop: for i in 0..p.len() {
                if i > 0 && p[i] == p[i - 1] {
                    continue;
                }
                for repl in game.right.single_heap_moves(p[i]) {
                    let mut next = Vec::with_capacity(p.len() + repl.len() - 1);
                    for (j, &v) in p.iter().enumerate() {
                        if j != i {
                            next.push(v);
                        }
                    }
                    next.extend_from_slice(&repl);
                    next.sort_unstable();
                    let o = memo[&next];
                    if o == Outcome::R || o == Outcome::P {
                        r_wins = true;
                        break 'r_loop;
                    }
                }
            }

            let out = match (l_wins, r_wins) {
                (true, false) => Outcome::L,
                (false, true) => Outcome::R,
                (true, true) => Outcome::N,
                (false, false) => Outcome::P,
            };
            memo.insert(p, out);
        }
    }
    memo
}

// =========================================================================
// Theorem 1: 0.55:0.33 SPA Classifier
// =========================================================================

fn w_055_033(h: usize) -> i64 {
    match h {
        1 => 0,
        2 => -1,
        3 | 4 | 5 => 0,
        6 => -1,
        _ => ((h - 7) / 2) as i64,
    }
}

fn p_055_033(h: usize) -> u8 {
    match h {
        1 | 6 => 1,
        2 | 3 | 4 | 5 => 0,
        _ => 1,
    }
}

fn c_055_033(h: usize) -> bool {
    h == 3 || h == 4 || h >= 7
}

fn classify_055_033(pos: &[usize]) -> Outcome {
    let mut w: i64 = 0;
    let mut p: u8 = 0;
    let mut c: bool = false;
    for &h in pos {
        w += w_055_033(h);
        p ^= p_055_033(h);
        c |= c_055_033(h);
    }
    if w >= 1 {
        Outcome::L
    } else if w == 0 {
        if p == 1 {
            Outcome::N
        } else if c {
            Outcome::L
        } else {
            Outcome::P
        }
    } else if w == -1 {
        if p == 0 {
            Outcome::N
        } else {
            Outcome::R
        }
    } else {
        Outcome::R
    }
}

// =========================================================================
// Theorem 2: 0.53:0.33 SPA Classifier
// =========================================================================

fn w_053_033(h: usize) -> i64 {
    match h {
        1 => 0,
        2 => -1,
        3 | 4 => 0,
        5 | 6 => 1,
        _ => ((h - 3) / 2) as i64,
    }
}

fn p_053_033(h: usize) -> u8 {
    if h == 1 { 1 } else { 0 }
}

fn classify_053_033(pos: &[usize]) -> Outcome {
    let mut w: i64 = 0;
    let mut p: u8 = 0;
    let mut n3: u8 = 0;
    let mut has6: bool = false;
    for &h in pos {
        w += w_053_033(h);
        p ^= p_053_033(h);
        if h == 3 && n3 < 2 {
            n3 += 1;
        }
        if h >= 6 {
            has6 = true;
        }
    }
    if has6 {
        if w >= 2 {
            Outcome::L
        } else if w == 1 {
            if p == 1 { Outcome::L } else { Outcome::N }
        } else if w == 0 {
            if p == 1 { Outcome::N } else { Outcome::R }
        } else {
            Outcome::R
        }
    } else if w >= 2 {
        Outcome::L
    } else if w == 1 {
        if p == 1 || n3 >= 2 {
            Outcome::L
        } else {
            Outcome::N
        }
    } else if w == 0 {
        if p == 1 {
            Outcome::N
        } else if n3 >= 1 {
            Outcome::L
        } else {
            Outcome::P
        }
    } else if w == -1 {
        if p == 0 { Outcome::N } else { Outcome::R }
    } else {
        Outcome::R
    }
}

fn count_mismatches<F>(dp: &HashMap<Vec<usize>, Outcome>, f: F) -> usize
where
    F: Fn(&[usize]) -> Outcome,
{
    dp.iter().filter(|(pos, o)| f(pos) != **o).count()
}

fn main() {
    let g_055_033 = PartizanGame {
        left: OctalRules { d1: 5, d2: 5 },
        right: OctalRules { d1: 3, d2: 3 },
    };
    let g_053_033 = PartizanGame {
        left: OctalRules { d1: 5, d2: 3 },
        right: OctalRules { d1: 3, d2: 3 },
    };

    let max_n = 28;
    let dp_055 = solve_dp(g_055_033, max_n);
    let dp_053 = solve_dp(g_053_033, max_n);
    assert_eq!(dp_055.len(), 18460);
    assert_eq!(dp_053.len(), 18460);

    let mis_055 = count_mismatches(&dp_055, classify_055_033);
    let mis_053 = count_mismatches(&dp_053, classify_053_033);
    assert_eq!(mis_055, 0, "0.55:0.33 mismatch!");
    assert_eq!(mis_053, 0, "0.53:0.33 mismatch!");

    println!("=== Exhaustive Partition DP Audit (0 <= N <= {max_n}) ===");
    println!("Total partitions verified per game: {}", dp_055.len());
    let count_classes = |dp: &HashMap<Vec<usize>, Outcome>| -> (usize, usize, usize, usize) {
        let (mut l, mut r, mut n, mut p) = (0, 0, 0, 0);
        for &o in dp.values() {
            match o {
                Outcome::L => l += 1,
                Outcome::R => r += 1,
                Outcome::N => n += 1,
                Outcome::P => p += 1,
            }
        }
        (l, r, n, p)
    };
    let (l55, r55, n55, p55) = count_classes(&dp_055);
    let (l53, r53, n53, p53) = count_classes(&dp_053);
    println!("0.55:0.33 SPA mismatches: {mis_055} (L={l55}, R={r55}, N={n55}, P={p55})");
    println!("0.53:0.33 SPA mismatches: {mis_053} (L={l53}, R={r53}, N={n53}, P={p53})");

    // Single-heap outcome sequences 1..=16
    let seq_055: String = (1..=16)
        .map(|h| dp_055[&vec![h]].as_char())
        .collect();
    let seq_053: String = (1..=16)
        .map(|h| dp_053[&vec![h]].as_char())
        .collect();
    println!("0.55:0.33 single-heap outcomes (h=1..16): {seq_055}");
    println!("0.53:0.33 single-heap outcomes (h=1..16): {seq_053}");

    // Verify single-heap R-anomaly in 0.55:0.33 and no single-heap R in 0.53:0.33
    assert_eq!(dp_055[&vec![6]], Outcome::R);
    for h in 1..=max_n {
        if h != 6 {
            assert_ne!(dp_055[&vec![h]], Outcome::R);
        }
        assert_ne!(dp_053[&vec![h]], Outcome::R);
    }
    // Verify exact inverse pair [2, 5] = P and [2, 2, 5, 5] = P in 0.53:0.33
    assert_eq!(dp_053[&vec![2, 5]], Outcome::P);
    assert_eq!(dp_053[&vec![2, 2, 5, 5]], Outcome::P);
    // Verify invisible P-heaps: [5] in 0.55:0.33, [4] in 0.53:0.33
    assert_eq!(dp_055[&vec![5]], Outcome::P);
    assert_eq!(dp_053[&vec![4]], Outcome::P);

    // Exhaustive single-heap move-delta audit for 1 <= h <= 100
    let mut min_dw_r_055 = i64::MAX;
    let mut min_dw_r_053 = i64::MAX;
    let mut max_dw_l_055 = i64::MIN;
    let mut max_dw_l_053 = i64::MIN;
    for h in 1..=100 {
        for repl in g_055_033.right.single_heap_moves(h) {
            let dw: i64 = repl.iter().map(|&x| w_055_033(x)).sum::<i64>() - w_055_033(h);
            min_dw_r_055 = min_dw_r_055.min(dw);
        }
        for repl in g_055_033.left.single_heap_moves(h) {
            let dw: i64 = repl.iter().map(|&x| w_055_033(x)).sum::<i64>() - w_055_033(h);
            max_dw_l_055 = max_dw_l_055.max(dw);
        }
        for repl in g_053_033.right.single_heap_moves(h) {
            let dw: i64 = repl.iter().map(|&x| w_053_033(x)).sum::<i64>() - w_053_033(h);
            min_dw_r_053 = min_dw_r_053.min(dw);
        }
        for repl in g_053_033.left.single_heap_moves(h) {
            let dw: i64 = repl.iter().map(|&x| w_053_033(x)).sum::<i64>() - w_053_033(h);
            max_dw_l_053 = max_dw_l_053.max(dw);
        }
    }
    assert_eq!(min_dw_r_055, -1);
    assert_eq!(min_dw_r_053, -1);
    assert_eq!(max_dw_l_055, 1);
    assert_eq!(max_dw_l_053, 1);
    println!("=== Single-Heap Move-Delta Audit (1 <= h <= 100) ===");
    println!("0.55:0.33: min Delta W_R = {min_dw_r_055}, max Delta W_L = {max_dw_l_055}");
    println!("0.53:0.33: min Delta W_R = {min_dw_r_053}, max Delta W_L = {max_dw_l_053}");

    // Myhill-Nerode explicit witness verification (0 <= m < n <= 12)
    let mut mn_pairs = 0usize;
    for m in 0..=12 {
        for n in (m + 1)..=12 {
            // For 0.55:0.33: 2m copies of [9] (w=+2m, p=0) vs 2n copies of [9], suffix = 2n copies of [2] (w=-2n, p=0) -> R vs L
            let mut p1 = vec![9; 2 * m];
            p1.extend(std::iter::repeat_n(2, 2 * n));
            let mut p2 = vec![9; 2 * n];
            p2.extend(std::iter::repeat_n(2, 2 * n));
            assert_ne!(classify_055_033(&p1), classify_055_033(&p2));

            // For 0.53:0.33: m copies of [5] (w=+1) vs n copies of [5], suffix = n copies of [2] (w=-1)
            let mut q1 = vec![5; m];
            q1.extend(std::iter::repeat_n(2, n));
            let mut q2 = vec![5; n];
            q2.extend(std::iter::repeat_n(2, n));
            assert_ne!(classify_053_033(&q1), classify_053_033(&q2));
            mn_pairs += 1;
        }
    }
    println!("=== Myhill-Nerode Separating Witness Audit ===");
    println!("Verified {mn_pairs} distinct (m, n) pairs (0 <= m < n <= 12) for both games.");

    // =========================================================================
    // 6 Genuine Live Fault-Injection Negative Tamper Tests
    // =========================================================================
    println!("=== Negative Tamper Tests (6/6 Fault Injections) ===");

    // Tamper 1: Drop c-flag in 0.55:0.33 (always false)
    let t1 = count_mismatches(&dp_055, |pos| {
        let mut w = 0i64;
        let mut p = 0u8;
        for &h in pos {
            w += w_055_033(h);
            p ^= p_055_033(h);
        }
        if w >= 1 { Outcome::L }
        else if w == 0 { if p == 1 { Outcome::N } else { Outcome::P } }
        else if w == -1 { if p == 0 { Outcome::N } else { Outcome::R } }
        else { Outcome::R }
    });
    assert!(t1 > 0);
    println!("[PASS] Tamper 1 (0.55:0.33 drop c-flag): caught {t1} mismatches");

    // Tamper 2: Suppress single-heap R-anomaly in 0.55:0.33 (set p(6)=0)
    let t2 = count_mismatches(&dp_055, |pos| {
        let mut w = 0i64;
        let mut p = 0u8;
        let mut c = false;
        for &h in pos {
            w += w_055_033(h);
            p ^= if h == 6 { 0 } else { p_055_033(h) };
            c |= c_055_033(h);
        }
        if w >= 1 { Outcome::L }
        else if w == 0 { if p == 1 { Outcome::N } else if c { Outcome::L } else { Outcome::P } }
        else if w == -1 { if p == 0 { Outcome::N } else { Outcome::R } }
        else { Outcome::R }
    });
    assert!(t2 > 0);
    println!("[PASS] Tamper 2 (0.55:0.33 corrupt p(6)=0): caught {t2} mismatches");

    // Tamper 3: Slope-1 weight in 0.55:0.33 (h - 7 instead of (h - 7)/2)
    let t3 = count_mismatches(&dp_055, |pos| {
        let mut w = 0i64;
        let mut p = 0u8;
        let mut c = false;
        for &h in pos {
            w += if h >= 7 { (h - 7) as i64 } else { w_055_033(h) };
            p ^= p_055_033(h);
            c |= c_055_033(h);
        }
        if w >= 1 { Outcome::L }
        else if w == 0 { if p == 1 { Outcome::N } else if c { Outcome::L } else { Outcome::P } }
        else if w == -1 { if p == 0 { Outcome::N } else { Outcome::R } }
        else { Outcome::R }
    });
    assert!(t3 > 0);
    println!("[PASS] Tamper 3 (0.55:0.33 slope-1 perturbation): caught {t3} mismatches");

    // Tamper 4: Drop absorbing has6 state in 0.53:0.33
    let t4 = count_mismatches(&dp_053, |pos| {
        let mut w = 0i64;
        let mut p = 0u8;
        let mut n3 = 0u8;
        for &h in pos {
            w += w_053_033(h);
            p ^= p_053_033(h);
            if h == 3 && n3 < 2 { n3 += 1; }
        }
        if w >= 2 { Outcome::L }
        else if w == 1 { if p == 1 || n3 >= 2 { Outcome::L } else { Outcome::N } }
        else if w == 0 { if p == 1 { Outcome::N } else if n3 >= 1 { Outcome::L } else { Outcome::P } }
        else if w == -1 { if p == 0 { Outcome::N } else { Outcome::R } }
        else { Outcome::R }
    });
    assert!(t4 > 0);
    println!("[PASS] Tamper 4 (0.53:0.33 drop absorbing q=infty): caught {t4} mismatches");

    // Tamper 5: Cap n3 at 1 instead of 2 in 0.53:0.33
    let t5 = count_mismatches(&dp_053, |pos| {
        let mut w = 0i64;
        let mut p = 0u8;
        let mut n3 = 0u8;
        let mut has6 = false;
        for &h in pos {
            w += w_053_033(h);
            p ^= p_053_033(h);
            if h == 3 && n3 < 1 { n3 += 1; }
            if h >= 6 { has6 = true; }
        }
        if has6 {
            if w >= 2 { Outcome::L }
            else if w == 1 { if p == 1 { Outcome::L } else { Outcome::N } }
            else if w == 0 { if p == 1 { Outcome::N } else { Outcome::R } }
            else { Outcome::R }
        } else if w >= 2 { Outcome::L }
        else if w == 1 { if p == 1 || n3 >= 2 { Outcome::L } else { Outcome::N } }
        else if w == 0 { if p == 1 { Outcome::N } else if n3 >= 1 { Outcome::L } else { Outcome::P } }
        else if w == -1 { if p == 0 { Outcome::N } else { Outcome::R } }
        else { Outcome::R }
    });
    assert!(t5 > 0);
    println!("[PASS] Tamper 5 (0.53:0.33 cap n3 at 1 instead of 2): caught {t5} mismatches");

    // Tamper 6: Literal W -> W-1 shift for q=infty in 0.53:0.33 (referee hazard check)
    let t6 = count_mismatches(&dp_053, |pos| {
        let mut w = 0i64;
        let mut p = 0u8;
        let mut n3 = 0u8;
        let mut has6 = false;
        for &h in pos {
            w += w_053_033(h);
            p ^= p_053_033(h);
            if h == 3 && n3 < 2 { n3 += 1; }
            if h >= 6 { has6 = true; }
        }
        if has6 {
            let ws = w - 1;
            if ws >= 2 { Outcome::L }
            else if ws == 1 { if p == 1 { Outcome::L } else { Outcome::N } }
            else if ws == 0 { if p == 1 { Outcome::N } else { Outcome::P } }
            else if ws == -1 { if p == 0 { Outcome::N } else { Outcome::R } }
            else { Outcome::R }
        } else {
            classify_053_033(pos)
        }
    });
    assert!(t6 > 0);
    println!("[PASS] Tamper 6 (0.53:0.33 naive uniform W-1 shift on q=infty): caught {t6} mismatches");

    println!("ALL VERIFICATION CHECKS AND 6/6 NEGATIVE TAMPER TESTS PASSED.");
}
