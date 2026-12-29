#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

const MAX_N_DEFAULT: usize = 28;
const MAX_HEAP_ARR: usize = 28;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Outcome {
    L,
    R,
    N,
    P,
}

impl Outcome {
    fn from_wins(l_win: bool, r_win: bool) -> Self {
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

#[derive(Clone, Copy)]
struct GameCode {
    // d[k] for k=1..=2: bit 0 = leave 0 heaps, bit 1 = leave 1 heap, bit 2 = split into 2 heaps
    left_d1: u8,
    left_d2: u8,
    right_e1: u8,
    right_e2: u8,
}

impl GameCode {
    fn rules_for_player(self, is_left: bool) -> (u8, u8) {
        if is_left {
            (self.left_d1, self.left_d2)
        } else {
            (self.right_e1, self.right_e2)
        }
    }
}

const G_053_031: GameCode = GameCode {
    left_d1: 5,
    left_d2: 3,
    right_e1: 3,
    right_e2: 1,
};

const G_055_031: GameCode = GameCode {
    left_d1: 5,
    left_d2: 5,
    right_e1: 3,
    right_e2: 1,
};

const G_053_033: GameCode = GameCode {
    left_d1: 5,
    left_d2: 3,
    right_e1: 3,
    right_e2: 3,
};

const G_055_033: GameCode = GameCode {
    left_d1: 5,
    left_d2: 5,
    right_e1: 3,
    right_e2: 3,
};

#[derive(Clone, Copy)]
enum SpecKind {
    Spec053031 {
        shift_offset: i32,
        drop_parity: bool,
        c_cap: u8,
    },
    Spec055031 {
        cwt4: u8,
        drop_parity: bool,
        c_cap: u8,
    },
}

impl SpecKind {
    fn w(self, h: usize) -> i32 {
        match self {
            SpecKind::Spec053031 { shift_offset, .. } => match h {
                0 => 0,
                1 => 0,
                2 => -1,
                3 => 0,
                _ => (h as i32) - shift_offset,
            },
            SpecKind::Spec055031 { .. } => match h {
                0 => 0,
                1 => 0,
                2 => -1,
                3 => 0,
                4 => 1,
                _ => (h as i32) - 5,
            },
        }
    }

    fn is_one(self, h: usize) -> u8 {
        if h == 1 {
            1
        } else {
            0
        }
    }

    fn cwt(self, h: usize) -> u8 {
        match self {
            SpecKind::Spec053031 { .. } => {
                if h == 3 {
                    1
                } else {
                    0
                }
            }
            SpecKind::Spec055031 { cwt4, .. } => match h {
                3 => 1,
                4 => cwt4,
                _ => 0,
            },
        }
    }

    fn state(self, heaps: &[u8]) -> (i32, u8, u8) {
        let mut w_sum: i32 = 0;
        let mut ones: i32 = 0;
        let mut c_sum: u32 = 0;
        let (drop_parity, c_cap) = match self {
            SpecKind::Spec053031 {
                drop_parity, c_cap, ..
            } => (drop_parity, c_cap),
            SpecKind::Spec055031 {
                drop_parity, c_cap, ..
            } => (drop_parity, c_cap),
        };
        for &h in heaps {
            if h == 0 {
                break;
            }
            let hu = h as usize;
            w_sum += self.w(hu);
            ones += self.is_one(hu) as i32;
            c_sum += self.cwt(hu) as u32;
        }
        let p = if drop_parity {
            0
        } else {
            (w_sum + ones).rem_euclid(2) as u8
        };
        let c = c_sum.min(c_cap as u32) as u8;
        (w_sum, p, c)
    }

    fn outcome(self, heaps: &[u8]) -> Outcome {
        let (w, p, c) = self.state(heaps);
        let l_win = w >= 1 || (w == 0 && (p == 1 || c >= 1)) || (w == -1 && p == 1);
        let r_win = w <= -1 || (w == 0 && p == 1) || (w == 1 && p == 1 && c <= 1);
        Outcome::from_wins(l_win, r_win)
    }
}

const SPEC_053_031: SpecKind = SpecKind::Spec053031 {
    shift_offset: 4,
    drop_parity: false,
    c_cap: 2,
};

const SPEC_055_031: SpecKind = SpecKind::Spec055031 {
    cwt4: 2,
    drop_parity: false,
    c_cap: 2,
};

type Part = [u8; MAX_HEAP_ARR];

fn format_part(p: &Part, len: usize) -> String {
    let mut s = String::from("[");
    for i in 0..len {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&p[i].to_string());
    }
    s.push(']');
    s
}

struct PartTable {
    parts: Vec<(Part, u8, u8)>, // (sorted desc padded with 0, len, sum)
    id_map: HashMap<Part, usize>,
    range_end: Vec<usize>, // exclusive end index for each N in 0..=max_n
}

fn gen_partitions_for_sum(
    rem: usize,
    max_val: usize,
    cur: &mut Part,
    len: usize,
    sum: u8,
    out: &mut Vec<(Part, u8, u8)>,
) {
    if rem == 0 {
        out.push((*cur, len as u8, sum));
        return;
    }
    let upper = rem.min(max_val);
    for v in (1..=upper).rev() {
        cur[len] = v as u8;
        gen_partitions_for_sum(rem - v, v, cur, len + 1, sum, out);
        cur[len] = 0;
    }
}

fn build_part_table(max_n: usize) -> PartTable {
    assert!(max_n <= MAX_HEAP_ARR);
    let mut parts = Vec::new();
    let mut range_end = Vec::with_capacity(max_n + 1);
    let mut cur = [0u8; MAX_HEAP_ARR];
    for n in 0..=max_n {
        gen_partitions_for_sum(n, n, &mut cur, 0, n as u8, &mut parts);
        range_end.push(parts.len());
    }
    let mut id_map = HashMap::with_capacity(parts.len() * 2);
    for (idx, (p, _, _)) in parts.iter().enumerate() {
        id_map.insert(*p, idx);
    }
    PartTable {
        parts,
        id_map,
        range_end,
    }
}

#[inline]
fn insert_sorted_desc(arr: &mut Part, len: &mut usize, val: u8) {
    let mut pos = *len;
    while pos > 0 && arr[pos - 1] < val {
        arr[pos] = arr[pos - 1];
        pos -= 1;
    }
    arr[pos] = val;
    *len += 1;
}

#[inline]
fn make_child_0(base: &Part, base_len: usize, skip_idx: usize) -> Part {
    let mut out = [0u8; MAX_HEAP_ARR];
    let mut o = 0usize;
    for i in 0..base_len {
        if i != skip_idx {
            out[o] = base[i];
            o += 1;
        }
    }
    out
}

#[inline]
fn make_child_1(base: &Part, base_len: usize, skip_idx: usize, r: u8) -> Part {
    let mut out = [0u8; MAX_HEAP_ARR];
    let mut o = 0usize;
    for i in 0..base_len {
        if i != skip_idx {
            out[o] = base[i];
            o += 1;
        }
    }
    insert_sorted_desc(&mut out, &mut o, r);
    out
}

#[inline]
fn make_child_2(base: &Part, base_len: usize, skip_idx: usize, a: u8, b: u8) -> Part {
    // Expects a >= b >= 1
    let mut out = [0u8; MAX_HEAP_ARR];
    let mut o = 0usize;
    for i in 0..base_len {
        if i != skip_idx {
            out[o] = base[i];
            o += 1;
        }
    }
    insert_sorted_desc(&mut out, &mut o, a);
    insert_sorted_desc(&mut out, &mut o, b);
    out
}

fn can_win_from(
    table: &PartTable,
    base: &Part,
    base_len: usize,
    game: GameCode,
    is_left: bool,
    opp_win: &[bool],
) -> bool {
    let (d1, d2) = game.rules_for_player(is_left);
    for i in 0..base_len {
        if i > 0 && base[i] == base[i - 1] {
            continue;
        }
        let h = base[i];
        for k in 1u8..=2u8 {
            if h < k {
                continue;
            }
            let code = if k == 1 { d1 } else { d2 };
            let r = h - k;
            if r == 0 {
                if (code & 1) != 0 {
                    let child = make_child_0(base, base_len, i);
                    let cid = table.id_map[&child];
                    if !opp_win[cid] {
                        return true;
                    }
                }
            } else {
                if (code & 2) != 0 {
                    let child = make_child_1(base, base_len, i, r);
                    let cid = table.id_map[&child];
                    if !opp_win[cid] {
                        return true;
                    }
                }
                if (code & 4) != 0 && r >= 2 {
                    for b in 1..=(r / 2) {
                        let a = r - b;
                        let child = make_child_2(base, base_len, i, a, b);
                        let cid = table.id_map[&child];
                        if !opp_win[cid] {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn solve_dp(table: &PartTable, game: GameCode, limit_n: usize) -> (Vec<bool>, Vec<bool>) {
    let total = table.range_end[limit_n];
    let mut l_win = vec![false; total];
    let mut r_win = vec![false; total];
    for id in 0..total {
        let (p, len, sum) = table.parts[id];
        if sum == 0 {
            l_win[id] = false;
            r_win[id] = false;
            continue;
        }
        let lu = len as usize;
        l_win[id] = can_win_from(table, &p, lu, game, true, &r_win);
        r_win[id] = can_win_from(table, &p, lu, game, false, &l_win);
    }
    (l_win, r_win)
}

#[derive(Default)]
struct OutcomeCounts {
    l: usize,
    r: usize,
    n: usize,
    p: usize,
    mismatches: usize,
    first_mismatch: Option<(String, Outcome, Outcome)>,
}

fn evaluate_against_spec(
    table: &PartTable,
    l_win: &[bool],
    r_win: &[bool],
    limit_n: usize,
    spec: SpecKind,
) -> OutcomeCounts {
    let total = table.range_end[limit_n];
    let mut counts = OutcomeCounts::default();
    for id in 0..total {
        let (p, len, _) = table.parts[id];
        let dp_out = Outcome::from_wins(l_win[id], r_win[id]);
        match dp_out {
            Outcome::L => counts.l += 1,
            Outcome::R => counts.r += 1,
            Outcome::N => counts.n += 1,
            Outcome::P => counts.p += 1,
        }
        let spa_out = spec.outcome(&p[..len as usize]);
        if dp_out != spa_out {
            counts.mismatches += 1;
            if counts.first_mismatch.is_none() {
                counts.first_mismatch = Some((format_part(&p, len as usize), dp_out, spa_out));
            }
        }
    }
    counts
}

fn sweep_single_heap_deltas(
    game: GameCode,
    spec: SpecKind,
    max_h: usize,
) -> (usize, usize, i32, i32, usize, usize) {
    let mut l_moves: usize = 0;
    let mut r_moves: usize = 0;
    let mut max_dw_l: i32 = i32::MIN;
    let mut min_dw_r: i32 = i32::MAX;
    let mut violations: usize = 0;
    let mut single_r: usize = 0;

    for h in 1..=max_h {
        let wh = spec.w(h);
        let h_u8 = h as u8;
        if spec.outcome(&[h_u8]) == Outcome::R {
            single_r += 1;
        }
        for is_left in [true, false] {
            let (d1, d2) = game.rules_for_player(is_left);
            for k in 1usize..=2usize {
                if h < k {
                    continue;
                }
                let code = if k == 1 { d1 } else { d2 };
                let r = h - k;
                if r == 0 {
                    if (code & 1) != 0 {
                        let dw = -wh;
                        if is_left {
                            l_moves += 1;
                            if dw > max_dw_l {
                                max_dw_l = dw;
                            }
                            if dw > 1 {
                                violations += 1;
                            }
                        } else {
                            r_moves += 1;
                            if dw < min_dw_r {
                                min_dw_r = dw;
                            }
                            if dw < -1 {
                                violations += 1;
                            }
                        }
                    }
                } else {
                    if (code & 2) != 0 {
                        let dw = spec.w(r) - wh;
                        if is_left {
                            l_moves += 1;
                            if dw > max_dw_l {
                                max_dw_l = dw;
                            }
                            if dw > 1 {
                                violations += 1;
                            }
                        } else {
                            r_moves += 1;
                            if dw < min_dw_r {
                                min_dw_r = dw;
                            }
                            if dw < -1 {
                                violations += 1;
                            }
                        }
                    }
                    if (code & 4) != 0 && r >= 2 {
                        for b in 1..=(r / 2) {
                            let a = r - b;
                            let dw = spec.w(a) + spec.w(b) - wh;
                            if is_left {
                                l_moves += 1;
                                if dw > max_dw_l {
                                    max_dw_l = dw;
                                }
                                if dw > 1 {
                                    violations += 1;
                                }
                            } else {
                                r_moves += 1;
                                if dw < min_dw_r {
                                    min_dw_r = dw;
                                }
                                if dw < -1 {
                                    violations += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    (l_moves, r_moves, max_dw_l, min_dw_r, violations, single_r)
}

fn check_invisible_p_heap(
    table: &PartTable,
    l_win: &[bool],
    r_win: &[bool],
    limit_n: usize,
    h0: u8,
) -> (usize, usize) {
    let mut pairs_checked: usize = 0;
    let mut discrepancies: usize = 0;
    let max_base = limit_n - (h0 as usize);
    let end_base = table.range_end[max_base];
    for id in 0..end_base {
        let (p, len, _) = table.parts[id];
        let mut p2 = p;
        let mut l2 = len as usize;
        insert_sorted_desc(&mut p2, &mut l2, h0);
        let id2 = table.id_map[&p2];
        pairs_checked += 1;
        let o1 = Outcome::from_wins(l_win[id], r_win[id]);
        let o2 = Outcome::from_wins(l_win[id2], r_win[id2]);
        if o1 != o2 {
            discrepancies += 1;
        }
    }
    (pairs_checked, discrepancies)
}

// Memoized normal-play DP for arbitrary small positions (used for 0.55:0.31 Myhill-Nerode up to N=32)
fn memo_wins(
    state: Vec<u8>,
    game: GameCode,
    is_left: bool,
    memo: &mut HashMap<(Vec<u8>, bool), bool>,
) -> bool {
    if let Some(&v) = memo.get(&(state.clone(), is_left)) {
        return v;
    }
    if state.is_empty() {
        memo.insert((state, is_left), false);
        return false;
    }
    let (d1, d2) = game.rules_for_player(is_left);
    let n = state.len();
    for i in 0..n {
        if i > 0 && state[i] == state[i - 1] {
            continue;
        }
        let h = state[i];
        for k in 1u8..=2u8 {
            if h < k {
                continue;
            }
            let code = if k == 1 { d1 } else { d2 };
            let r = h - k;
            let mut rest = Vec::with_capacity(n + 1);
            for (j, &val) in state.iter().enumerate() {
                if j != i {
                    rest.push(val);
                }
            }
            if r == 0 {
                if (code & 1) != 0 && !memo_wins(rest.clone(), game, !is_left, memo) {
                    memo.insert((state, is_left), true);
                    return true;
                }
            } else {
                if (code & 2) != 0 {
                    let mut nxt = rest.clone();
                    nxt.push(r);
                    nxt.sort_unstable_by(|a, b| b.cmp(a));
                    if !memo_wins(nxt, game, !is_left, memo) {
                        memo.insert((state, is_left), true);
                        return true;
                    }
                }
                if (code & 4) != 0 && r >= 2 {
                    for b in 1..=(r / 2) {
                        let a = r - b;
                        let mut nxt = rest.clone();
                        nxt.push(a);
                        nxt.push(b);
                        nxt.sort_unstable_by(|a, b| b.cmp(a));
                        if !memo_wins(nxt, game, !is_left, memo) {
                            memo.insert((state, is_left), true);
                            return true;
                        }
                    }
                }
            }
        }
    }
    memo.insert((state, is_left), false);
    false
}

fn check_myhill_nerode(game: GameCode, h_plus: u8) -> (usize, usize) {
    let mut memo: HashMap<(Vec<u8>, bool), bool> = HashMap::new();
    let mut ok: usize = 0;
    let mut total: usize = 0;
    for n in 1usize..=4usize {
        for m in 1usize..=4usize {
            let mut s = Vec::with_capacity(n + m);
            for _ in 0..n {
                s.push(h_plus);
            }
            for _ in 0..m {
                s.push(2);
            }
            s.sort_unstable_by(|a, b| b.cmp(a));
            let lw = memo_wins(s.clone(), game, true, &mut memo);
            let rw = memo_wins(s, game, false, &mut memo);
            let actual = Outcome::from_wins(lw, rw);
            let diff = (n as i32) - (m as i32);
            let expected = if diff >= 2 {
                Outcome::L
            } else if diff == 1 || diff == -1 {
                Outcome::N
            } else if diff == 0 {
                Outcome::P
            } else {
                Outcome::R
            };
            total += 1;
            if actual == expected {
                ok += 1;
            }
        }
    }
    (ok, total)
}

fn first_single_heap_r(table: &PartTable, l_win: &[bool], r_win: &[bool], limit_n: usize) -> Option<u8> {
    let total = table.range_end[limit_n];
    for id in 0..total {
        let (p, len, _) = table.parts[id];
        if len == 1 && !l_win[id] && r_win[id] {
            return Some(p[0]);
        }
    }
    None
}

fn main() {
    let start = Instant::now();
    let out_path = env::args()
        .nth(1)
        .unwrap_or_else(|| "verifier_results.txt".to_string());

    let table = build_part_table(MAX_N_DEFAULT);
    let mut out = String::new();
    out.push_str("=== upstar-octal-spa Zero-Unsafe Zero-Float Rust Verifier ===\n");
    out.push_str("mode: #![forbid(unsafe_code)], zero floating-point, rustc -O -D warnings\n\n");

    // 1. Exhaustive Normal-Play DP for 0.53:0.31 and 0.55:0.31
    out.push_str("## 1. Exhaustive Normal-Play DP vs Up-Star 3-State SPA (W, p, c)\n");
    let (l53, r53) = solve_dp(&table, G_053_031, 28);
    let (l55, r55) = solve_dp(&table, G_055_031, 28);

    let mut total_mismatches = 0usize;
    for &(label, lw, rw, spec) in &[
        ("0.53:0.31", &l53[..], &r53[..], SPEC_053_031),
        ("0.55:0.31", &l55[..], &r55[..], SPEC_055_031),
    ] {
        for &n in &[24usize, 28usize] {
            let c = evaluate_against_spec(&table, lw, rw, n, spec);
            let total = table.range_end[n];
            total_mismatches += c.mismatches;
            out.push_str(&format!(
                "- {} (0 <= N <= {}, {} partitions): L={}, R={}, N={}, P={}, mismatches={}\n",
                label, n, total, c.l, c.r, c.n, c.p, c.mismatches
            ));
        }
    }
    out.push('\n');

    // 2. Single-Heap Move-Delta & L-Loss/R-Loss Sweep (1 <= h <= 100)
    out.push_str("## 2. Exact Single-Heap Move-Delta Sweep (1 <= h <= 100)\n");
    for &(label, game, spec) in &[
        ("0.53:0.31", G_053_031, SPEC_053_031),
        ("0.55:0.31", G_055_031, SPEC_055_031),
    ] {
        let (lm, rm, max_dwl, min_dwr, viol, single_r) =
            sweep_single_heap_deltas(game, spec, 100);
        out.push_str(&format!(
            "- {}: L-moves={}, R-moves={}, max ΔW_L={:+}, min ΔW_R={:+}, violations={}, single-heap R={}\n",
            label, lm, rm, max_dwl, min_dwr, viol, single_r
        ));
        assert_eq!(max_dwl, 1);
        assert_eq!(min_dwr, -1);
        assert_eq!(viol, 0);
        assert_eq!(single_r, 0);
    }
    out.push('\n');

    // 3. Exact Invisible P-Heap Verification (N + h_0 <= 28)
    out.push_str("## 3. Exact Invisible P-Heap Verification (N + h_0 <= 28)\n");
    let (p53_cnt, p53_disc) = check_invisible_p_heap(&table, &l53, &r53, 28, 4);
    let (p55_cnt, p55_disc) = check_invisible_p_heap(&table, &l55, &r55, 28, 5);
    out.push_str(&format!(
        "- 0.53:0.31 (+[4]): pairs_checked={}, discrepancies={}\n",
        p53_cnt, p53_disc
    ));
    out.push_str(&format!(
        "- 0.55:0.31 (+[5]): pairs_checked={}, discrepancies={}\n",
        p55_cnt, p55_disc
    ));
    assert_eq!(p53_disc, 0);
    assert_eq!(p55_disc, 0);
    out.push('\n');

    // 4. Myhill-Nerode Witnesses (1 <= n, m <= 4)
    out.push_str("## 4. Myhill-Nerode Witnesses (1 <= n, m <= 4)\n");
    let (mn53_ok, mn53_tot) = check_myhill_nerode(G_053_031, 5);
    let (mn55_ok, mn55_tot) = check_myhill_nerode(G_055_031, 6);
    out.push_str(&format!(
        "- 0.53:0.31 n*(5)+m*(2): {}/{} matched\n",
        mn53_ok, mn53_tot
    ));
    out.push_str(&format!(
        "- 0.55:0.31 n*(6)+m*(2): {}/{} matched\n",
        mn55_ok, mn55_tot
    ));
    assert_eq!(mn53_ok, 16);
    assert_eq!(mn55_ok, 16);
    out.push('\n');

    // 5. Sibling :0.33 Contrast (0 <= N <= 18)
    out.push_str("## 5. Sibling :0.33 Contrast (0 <= N <= 18)\n");
    let (l5333, r5333) = solve_dp(&table, G_053_033, 18);
    let (l5533, r5533) = solve_dp(&table, G_055_033, 18);
    let c5333 = evaluate_against_spec(&table, &l5333, &r5333, 18, SPEC_053_031);
    let c5533 = evaluate_against_spec(&table, &l5533, &r5533, 18, SPEC_055_031);
    let sr5333 = first_single_heap_r(&table, &l5333, &r5333, 18);
    let sr5533 = first_single_heap_r(&table, &l5533, &r5533, 18);

    let (fm53_str, fm53_dp, fm53_spa) = c5333.first_mismatch.expect("0.53:0.33 must mismatch");
    let (fm55_str, fm55_dp, fm55_spa) = c5533.first_mismatch.expect("0.55:0.33 must mismatch");
    let mut p_6_2 = [0u8; MAX_HEAP_ARR];
    p_6_2[0] = 6;
    p_6_2[1] = 2;
    let id_6_2 = table.id_map[&p_6_2];
    let o5333_6_2 = Outcome::from_wins(l5333[id_6_2], r5333[id_6_2]);
    let mut p_6 = [0u8; MAX_HEAP_ARR];
    p_6[0] = 6;
    let id_6 = table.id_map[&p_6];
    let o5533_6 = Outcome::from_wins(l5533[id_6], r5533[id_6]);
    out.push_str(&format!(
        "- 0.53:0.33 (0 <= N <= 18, {} partitions): L={}, R={}, N={}, P={}, mismatches_vs_spec053031={}, first_counterexample={} (DP={}, SPA={}), witness_[6,2]={}, first_single_heap_R={:?}\n",
        table.range_end[18], c5333.l, c5333.r, c5333.n, c5333.p, c5333.mismatches, fm53_str, fm53_dp.as_str(), fm53_spa.as_str(), o5333_6_2.as_str(), sr5333
    ));
    out.push_str(&format!(
        "- 0.55:0.33 (0 <= N <= 18, {} partitions): L={}, R={}, N={}, P={}, mismatches_vs_spec055031={}, first_counterexample={} (DP={}, SPA={}), witness_[6]={}, first_single_heap_R={:?}\n",
        table.range_end[18], c5533.l, c5533.r, c5533.n, c5533.p, c5533.mismatches, fm55_str, fm55_dp.as_str(), fm55_spa.as_str(), o5533_6.as_str(), sr5533
    ));
    out.push('\n');

    // 6. 6/6 Genuine Live Fault-Injection Negative Tamper Tests
    out.push_str("## 6. Live Fault-Injection Negative Tamper Tests (6/6)\n");
    let t_specs: [(&str, GameCode, SpecKind, usize); 6] = [
        (
            "T1 shift h-4 -> h-3 on 0.53:0.31",
            G_053_031,
            SpecKind::Spec053031 {
                shift_offset: 3,
                drop_parity: false,
                c_cap: 2,
            },
            18,
        ),
        (
            "T2 drop parity p:=0 on 0.53:0.31",
            G_053_031,
            SpecKind::Spec053031 {
                shift_offset: 4,
                drop_parity: true,
                c_cap: 2,
            },
            18,
        ),
        (
            "T3 cap c<=1 on 0.53:0.31",
            G_053_031,
            SpecKind::Spec053031 {
                shift_offset: 4,
                drop_parity: false,
                c_cap: 1,
            },
            18,
        ),
        (
            "T4 omit cwt(4)=0 on 0.55:0.31",
            G_055_031,
            SpecKind::Spec055031 {
                cwt4: 0,
                drop_parity: false,
                c_cap: 2,
            },
            18,
        ),
        (
            "T5 corrupt 0.53:0.31 -> 0.55:0.31 under spec_053_031",
            G_055_031,
            SPEC_053_031,
            18,
        ),
        (
            "T6 corrupt 0.55:0.31 -> 0.55:0.33 under spec_055_031",
            G_055_033,
            SPEC_055_031,
            18,
        ),
    ];

    let mut caught = 0usize;
    for (name, game, spec, limit_n) in t_specs {
        let (lw, rw) = solve_dp(&table, game, limit_n);
        let c = evaluate_against_spec(&table, &lw, &rw, limit_n, spec);
        let (w_part, w_dp, w_spa) = c
            .first_mismatch
            .unwrap_or_else(|| panic!("Tamper test NOT caught: {}", name));
        if c.mismatches > 0 {
            caught += 1;
        }
        out.push_str(&format!(
            "- {} -> CAUGHT ({} mismatches on 0<=N<={}, first: {} DP={} vs SPA={})\n",
            name, c.mismatches, limit_n, w_part, w_dp.as_str(), w_spa.as_str()
        ));
    }
    assert_eq!(caught, 6);
    assert_eq!(total_mismatches, 0);

    let elapsed_ms = start.elapsed().as_millis();
    out.push_str(&format!(
        "\nALL CHECKS PASSED | tamper_caught={}/6 | runtime_ms={} | exit_code=0\n",
        caught, elapsed_ms
    ));

    fs::write(&out_path, &out).expect("failed to write verifier results");
    print!("{}", out);
}
