use std::fs::File;
use std::io::Write;
use std::time::Instant;

/// F_9 = F_3[w] / (w^2 + w + 2), represented as u8 in 0..9:
/// x = a + 3*b represents a + b*w with a, b in {0, 1, 2}.
#[derive(Clone, Copy)]
struct F9Tables {
    add: [[u8; 9]; 9],
    sub: [[u8; 9]; 9],
    mul: [[u8; 9]; 9],
    inv: [u8; 9],
    conj: [u8; 9],
    neg: [u8; 9],
}

impl F9Tables {
    fn new() -> Self {
        let mut add = [[0u8; 9]; 9];
        let mut sub = [[0u8; 9]; 9];
        let mut mul = [[0u8; 9]; 9];
        let mut inv = [0u8; 9];
        let mut conj = [0u8; 9];
        let mut neg = [0u8; 9];

        for x in 0..9u8 {
            let ax = x % 3;
            let bx = x / 3;
            neg[x as usize] = ((3 - ax) % 3) + 3 * ((3 - bx) % 3);
            let ac = (ax + 2 * bx) % 3;
            let bc = (2 * bx) % 3;
            conj[x as usize] = ac + 3 * bc;

            for y in 0..9u8 {
                let ay = y % 3;
                let by = y / 3;
                add[x as usize][y as usize] = ((ax + ay) % 3) + 3 * ((bx + by) % 3);
                sub[x as usize][y as usize] = ((ax + 3 - ay) % 3) + 3 * ((bx + 3 - by) % 3);
                let c0 = (ax * ay + bx * by) % 3;
                let c1 = (ax * by + bx * ay + 2 * bx * by) % 3;
                mul[x as usize][y as usize] = c0 + 3 * c1;
            }
        }

        for x in 1..9usize {
            for y in 1..9usize {
                if mul[x][y] == 1 {
                    inv[x] = y as u8;
                    break;
                }
            }
        }

        Self {
            add,
            sub,
            mul,
            inv,
            conj,
            neg,
        }
    }

    #[inline(always)]
    fn add(&self, a: u8, b: u8) -> u8 {
        self.add[a as usize][b as usize]
    }
    #[inline(always)]
    fn sub(&self, a: u8, b: u8) -> u8 {
        self.sub[a as usize][b as usize]
    }
    #[inline(always)]
    fn mul(&self, a: u8, b: u8) -> u8 {
        self.mul[a as usize][b as usize]
    }
    #[inline(always)]
    fn inv(&self, a: u8) -> u8 {
        debug_assert!(a != 0);
        self.inv[a as usize]
    }
    #[inline(always)]
    fn conj(&self, a: u8) -> u8 {
        self.conj[a as usize]
    }
    #[inline(always)]
    fn neg(&self, a: u8) -> u8 {
        self.neg[a as usize]
    }
    #[inline(always)]
    fn hermitian_dot(&self, u: &[u8], v: &[u8]) -> u8 {
        let mut acc = 0u8;
        for (&a, &b) in u.iter().zip(v.iter()) {
            if a != 0 && b != 0 {
                acc = self.add(acc, self.mul(a, self.conj(b)));
            }
        }
        acc
    }
}

struct Rng {
    s: [u64; 4],
}

impl Rng {
    fn new(seed: u64) -> Self {
        let mut x = seed;
        let mut s = [0u64; 4];
        for slot in &mut s {
            x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            *slot = z ^ (z >> 31);
        }
        Self { s }
    }

    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    #[inline(always)]
    fn gen_range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn rref_f9(f9: &F9Tables, mat: &[Vec<u8>]) -> (Vec<Vec<u8>>, Vec<usize>) {
    if mat.is_empty() {
        return (vec![], vec![]);
    }
    let m = mat.len();
    let n = mat[0].len();
    let mut a = mat.to_vec();
    let mut pivots = Vec::new();
    let mut row = 0;

    for col in 0..n {
        if row >= m {
            break;
        }
        let mut piv = None;
        for (r, rvec) in a.iter().enumerate().skip(row) {
            if rvec[col] != 0 {
                piv = Some(r);
                break;
            }
        }
        let Some(p) = piv else { continue };
        a.swap(row, p);
        let inv_p = f9.inv(a[row][col]);
        for c in col..n {
            a[row][c] = f9.mul(a[row][c], inv_p);
        }
        for r in 0..m {
            if r != row && a[r][col] != 0 {
                let factor = a[r][col];
                for c in col..n {
                    let prod = f9.mul(factor, a[row][c]);
                    a[r][c] = f9.sub(a[r][c], prod);
                }
            }
        }
        pivots.push(col);
        row += 1;
    }

    (a, pivots)
}

fn rank_f9(f9: &F9Tables, mat: &[Vec<u8>]) -> usize {
    rref_f9(f9, mat).1.len()
}

/// Fast stack-allocated rank for r x r matrix over F_9 (r <= 8).
fn rank_small_f9(f9: &F9Tables, r: usize, mat: &[[u8; 8]; 8]) -> usize {
    let mut a = *mat;
    let mut row = 0;
    for col in 0..r {
        if row >= r {
            break;
        }
        let mut piv = None;
        for (i, rvec) in a.iter().enumerate().take(r).skip(row) {
            if rvec[col] != 0 {
                piv = Some(i);
                break;
            }
        }
        let Some(p) = piv else { continue };
        a.swap(row, p);
        let inv_p = f9.inv(a[row][col]);
        for c in col..r {
            a[row][c] = f9.mul(a[row][c], inv_p);
        }
        for i in (row + 1)..r {
            if a[i][col] != 0 {
                let factor = a[i][col];
                for c in col..r {
                    a[i][c] = f9.sub(a[i][c], f9.mul(factor, a[row][c]));
                }
            }
        }
        row += 1;
    }
    row
}

fn hermitian_gram(f9: &F9Tables, mat: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let r = mat.len();
    let mut g = vec![vec![0u8; r]; r];
    for i in 0..r {
        for j in 0..r {
            g[i][j] = f9.hermitian_dot(&mat[i], &mat[j]);
        }
    }
    g
}

fn hermitian_dual_basis(f9: &F9Tables, mat: &[Vec<u8>], n: usize) -> Vec<Vec<u8>> {
    let conj_mat: Vec<Vec<u8>> = mat
        .iter()
        .map(|row| row.iter().map(|&x| f9.conj(x)).collect())
        .collect();
    let (rref, pivots) = rref_f9(f9, &conj_mat);
    let mut is_pivot = vec![false; n];
    for &p in &pivots {
        is_pivot[p] = true;
    }
    let mut basis = Vec::new();
    for free_col in 0..n {
        if !is_pivot[free_col] {
            let mut v = vec![0u8; n];
            v[free_col] = 1;
            for (r_idx, &p_col) in pivots.iter().enumerate() {
                v[p_col] = f9.neg(rref[r_idx][free_col]);
            }
            basis.push(v);
        }
    }
    basis
}

fn rref_f3(mat: &[Vec<u8>]) -> (Vec<Vec<u8>>, Vec<usize>) {
    if mat.is_empty() {
        return (vec![], vec![]);
    }
    let m = mat.len();
    let n = mat[0].len();
    let mut a = mat.to_vec();
    let mut pivots = Vec::new();
    let mut row = 0;

    for col in 0..n {
        if row >= m {
            break;
        }
        let mut piv = None;
        for (r, rvec) in a.iter().enumerate().skip(row) {
            if rvec[col] != 0 {
                piv = Some(r);
                break;
            }
        }
        let Some(p) = piv else { continue };
        a.swap(row, p);
        if a[row][col] == 2 {
            for c in col..n {
                a[row][c] = (a[row][c] * 2) % 3;
            }
        }
        for r in 0..m {
            if r != row && a[r][col] != 0 {
                let factor = a[r][col];
                for c in col..n {
                    a[r][c] = (a[r][c] + 3 - (factor * a[row][c]) % 3) % 3;
                }
            }
        }
        pivots.push(col);
        row += 1;
    }
    (a, pivots)
}

fn find_hermitian_scaling(f9: &F9Tables, g_d: &[Vec<u8>], rng: &mut Rng) -> Option<Vec<u8>> {
    let r = g_d.len();
    let n = g_d[0].len();
    let num_eqs = r * r;
    let mut m = vec![vec![0u8; n]; num_eqs];

    for j in 0..n {
        let mut eq = 0;
        for i in 0..r {
            m[eq][j] = f9.mul(g_d[i][j], f9.conj(g_d[i][j]));
            eq += 1;
        }
        for i in 0..r {
            for l in (i + 1)..r {
                let val = f9.mul(g_d[i][j], f9.conj(g_d[l][j]));
                m[eq][j] = val % 3;
                m[eq + 1][j] = val / 3;
                eq += 2;
            }
        }
    }

    let (rref, pivots) = rref_f3(&m);
    let mut is_pivot = vec![false; n];
    for &p in &pivots {
        is_pivot[p] = true;
    }
    let mut basis = Vec::new();
    for free_col in 0..n {
        if !is_pivot[free_col] {
            let mut v = vec![0u8; n];
            v[free_col] = 1;
            for (r_idx, &p_col) in pivots.iter().enumerate() {
                v[p_col] = (3 - rref[r_idx][free_col]) % 3;
            }
            basis.push(v);
        }
    }

    let d_null = basis.len();
    if d_null == 0 {
        return None;
    }

    if d_null <= 10 {
        let mut coeffs = vec![0u8; d_null];
        let mut vec_buf = vec![0u8; n];
        fn dfs(
            idx: usize,
            d_null: usize,
            basis: &[Vec<u8>],
            coeffs: &mut [u8],
            vec_buf: &mut [u8],
            n: usize,
            first_nz_set: bool,
        ) -> Option<Vec<u8>> {
            if idx == d_null {
                if !first_nz_set {
                    return None;
                }
                for item in vec_buf.iter_mut() {
                    *item = 0;
                }
                for (b_idx, &c) in coeffs.iter().enumerate() {
                    if c != 0 {
                        for j in 0..n {
                            vec_buf[j] = (vec_buf[j] + c * basis[b_idx][j]) % 3;
                        }
                    }
                }
                if vec_buf.iter().all(|&x| x != 0) {
                    return Some(vec_buf.to_vec());
                }
                return None;
            }
            let choices: &[u8] = if !first_nz_set { &[0, 1] } else { &[0, 1, 2] };
            for &c in choices {
                coeffs[idx] = c;
                if let Some(res) = dfs(
                    idx + 1,
                    d_null,
                    basis,
                    coeffs,
                    vec_buf,
                    n,
                    first_nz_set || c != 0,
                ) {
                    return Some(res);
                }
            }
            None
        }
        dfs(0, d_null, &basis, &mut coeffs, &mut vec_buf, n, false)
    } else {
        let mut vec_buf = vec![0u8; n];
        for _ in 0..2000 {
            for item in vec_buf.iter_mut() {
                *item = 0;
            }
            for b in &basis {
                let c = (rng.next_u64() % 3) as u8;
                if c != 0 {
                    for j in 0..n {
                        vec_buf[j] = (vec_buf[j] + c * b[j]) % 3;
                    }
                }
            }
            if vec_buf.iter().all(|&x| x != 0) {
                return Some(vec_buf);
            }
        }
        None
    }
}

/// Find a scaling sigma in {1, 2}^n such that rank(G_sigma G_sigma^\dagger) == target_kappa.
/// Uses Gray-code exhaustive scan for n <= 16 (2^{n-1} <= 32768), or randomized hill-climbing for n > 16.
fn find_target_kappa_scaling(
    f9: &F9Tables,
    g_d: &[Vec<u8>],
    target_kappa: usize,
    rng: &mut Rng,
) -> Option<Vec<u8>> {
    let r = g_d.len();
    let n = g_d[0].len();
    assert!(r <= 8);

    // Precompute rank-1 Hermitian matrices A[j] = g_j g_j^\dagger
    let mut a_col = [[[0u8; 8]; 8]; 32];
    let mut gram = [[0u8; 8]; 8];
    for j in 0..n {
        for i in 0..r {
            for l in 0..r {
                let v = f9.mul(g_d[i][j], f9.conj(g_d[l][j]));
                a_col[j][i][l] = v;
                gram[i][l] = f9.add(gram[i][l], v);
            }
        }
    }

    if n <= 16 {
        // Exhaustive Gray-code scan over bits 1..n (fixing sigma[0] = 1)
        let num_states = 1usize << (n - 1);
        let mut sigma = vec![1u8; n];
        let mut prev_gray = 0usize;
        if rank_small_f9(f9, r, &gram) == target_kappa {
            return Some(sigma);
        }
        for step in 1..num_states {
            let gray = step ^ (step >> 1);
            let diff = gray ^ prev_gray;
            let bit = diff.trailing_zeros() as usize;
            let col = bit + 1;
            prev_gray = gray;

            if sigma[col] == 1 {
                sigma[col] = 2;
                // sigma changes 1 -> 2: add A[col]
                for i in 0..r {
                    for l in 0..r {
                        gram[i][l] = f9.add(gram[i][l], a_col[col][i][l]);
                    }
                }
            } else {
                sigma[col] = 1;
                // sigma changes 2 -> 1: subtract A[col]
                for i in 0..r {
                    for l in 0..r {
                        gram[i][l] = f9.sub(gram[i][l], a_col[col][i][l]);
                    }
                }
            }
            if rank_small_f9(f9, r, &gram) == target_kappa {
                return Some(sigma);
            }
        }
        None
    } else {
        // Random sampling + local flip descent
        for _ in 0..4000 {
            let mut sigma = vec![1u8; n];
            let mut g_cur = [[0u8; 8]; 8];
            for j in 0..n {
                let s = if j == 0 {
                    1
                } else {
                    1 + (rng.next_u64() & 1) as u8
                };
                sigma[j] = s;
                for i in 0..r {
                    for l in 0..r {
                        let term = if s == 2 {
                            f9.add(a_col[j][i][l], a_col[j][i][l])
                        } else {
                            a_col[j][i][l]
                        };
                        g_cur[i][l] = f9.add(g_cur[i][l], term);
                    }
                }
            }
            if rank_small_f9(f9, r, &g_cur) == target_kappa {
                return Some(sigma);
            }
        }
        None
    }
}

fn apply_scaling(f9: &F9Tables, g_d: &[Vec<u8>], sigma: &[u8]) -> Vec<Vec<u8>> {
    g_d.iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .map(|(j, &x)| if sigma[j] == 2 { f9.mul(x, 3) } else { x })
                .collect()
        })
        .collect()
}

fn exact_min_dist_and_count(f9: &F9Tables, g_d: &[Vec<u8>]) -> (usize, usize) {
    let r = g_d.len();
    let n = g_d[0].len();
    let mut best_d = n + 1;
    let mut best_cnt = 0usize;
    let mut cur = vec![0u8; n];

    fn rec(
        f9: &F9Tables,
        g_d: &[Vec<u8>],
        row: usize,
        r: usize,
        n: usize,
        cur: &mut [u8],
        best_d: &mut usize,
        best_cnt: &mut usize,
    ) {
        if row == r {
            let mut wt = 0usize;
            for &x in cur.iter() {
                if x != 0 {
                    wt += 1;
                }
            }
            if wt < *best_d {
                *best_d = wt;
                *best_cnt = 1;
            } else if wt == *best_d {
                *best_cnt += 1;
            }
            return;
        }

        rec(f9, g_d, row + 1, r, n, cur, best_d, best_cnt);
        let mut saved = [0u8; 32];
        saved[..n].copy_from_slice(cur);
        for c in 1..9u8 {
            for j in 0..n {
                cur[j] = f9.add(saved[j], f9.mul(c, g_d[row][j]));
            }
            rec(f9, g_d, row + 1, r, n, cur, best_d, best_cnt);
        }
        cur.copy_from_slice(&saved[..n]);
    }

    for first in 0..r {
        cur.copy_from_slice(&g_d[first]);
        rec(f9, g_d, first + 1, r, n, &mut cur, &mut best_d, &mut best_cnt);
    }

    (best_d, best_cnt)
}

#[derive(Debug, Clone)]
struct VerifiedCode {
    n: usize,
    kappa: usize,
    delta: usize,
    c: usize,
    d_pure: usize,
    hull_dim: usize,
    is_pure: bool,
    g_d: Vec<Vec<u8>>,
    h_c: Vec<Vec<u8>>,
}

fn verify_eaqecc_from_dual(f9: &F9Tables, g_d: &[Vec<u8>]) -> VerifiedCode {
    let r = g_d.len();
    let n = g_d[0].len();
    assert_eq!(rank_f9(f9, g_d), r, "G_D must have full row rank");

    let h_c = hermitian_dual_basis(f9, g_d, n);
    let m = h_c.len();
    assert_eq!(m, n - r);
    assert_eq!(rank_f9(f9, &h_c), m, "H_C must have full row rank");

    for h_row in &h_c {
        for d_row in g_d {
            assert_eq!(f9.hermitian_dot(h_row, d_row), 0, "Orthogonality failed");
        }
    }

    let gram_c = hermitian_gram(f9, &h_c);
    let c = rank_f9(f9, &gram_c);
    let hull_dim = m - c;

    let gram_d = hermitian_gram(f9, g_d);
    let rank_gram_d = rank_f9(f9, &gram_d);
    assert_eq!(r - rank_gram_d, hull_dim, "Hull dimension mismatch");

    let kappa = n + c - 2 * m;
    assert_eq!(kappa, rank_gram_d, "Kappa mismatch");

    let mut d_pure = n + 1;
    let mut d_impure = n + 1;
    let mut cur = vec![0u8; n];

    #[allow(clippy::too_many_arguments)]
    fn rec_verify(
        f9: &F9Tables,
        g_d: &[Vec<u8>],
        row: usize,
        r: usize,
        n: usize,
        cur: &mut [u8],
        d_pure: &mut usize,
        d_impure: &mut usize,
        check_hull: bool,
    ) {
        if row == r {
            let mut wt = 0usize;
            for &x in cur.iter() {
                if x != 0 {
                    wt += 1;
                }
            }
            if wt < *d_pure {
                *d_pure = wt;
            }
            if check_hull && wt < *d_impure {
                let in_hull = g_d.iter().all(|g_row| f9.hermitian_dot(g_row, cur) == 0);
                if !in_hull {
                    *d_impure = wt;
                }
            }
            return;
        }
        rec_verify(f9, g_d, row + 1, r, n, cur, d_pure, d_impure, check_hull);
        let mut saved = [0u8; 32];
        saved[..n].copy_from_slice(cur);
        for c_val in 1..9u8 {
            for j in 0..n {
                cur[j] = f9.add(saved[j], f9.mul(c_val, g_d[row][j]));
            }
            rec_verify(f9, g_d, row + 1, r, n, cur, d_pure, d_impure, check_hull);
        }
        cur.copy_from_slice(&saved[..n]);
    }

    for first in 0..r {
        cur.copy_from_slice(&g_d[first]);
        rec_verify(
            f9,
            g_d,
            first + 1,
            r,
            n,
            &mut cur,
            &mut d_pure,
            &mut d_impure,
            kappa > 0,
        );
    }

    let delta = if kappa == 0 { d_pure } else { d_impure };
    let is_pure = delta == d_pure;

    VerifiedCode {
        n,
        kappa,
        delta,
        c,
        d_pure,
        hull_dim,
        is_pure,
        g_d: g_d.to_vec(),
        h_c,
    }
}

fn search_classical_and_scale(
    f9: &F9Tables,
    n: usize,
    r: usize,
    target_kappa: usize,
    target_d: usize,
    max_restarts: usize,
    steps_per_restart: usize,
    rng: &mut Rng,
) -> Option<VerifiedCode> {
    let mut best_classical_d = 0usize;
    let mut classical_hits = 0usize;

    for _restart in 0..max_restarts {
        let mut g = vec![vec![0u8; n]; r];
        for (i, row) in g.iter_mut().enumerate().take(r) {
            row[i] = 1;
        }
        for col in r..n {
            loop {
                let mut nonzero = false;
                for row in g.iter_mut().take(r) {
                    let v = (rng.next_u64() % 9) as u8;
                    row[col] = v;
                    if v != 0 {
                        nonzero = true;
                    }
                }
                if nonzero {
                    break;
                }
            }
        }

        let (mut cur_d, mut cur_cnt) = exact_min_dist_and_count(f9, &g);
        if cur_d > best_classical_d {
            best_classical_d = cur_d;
        }

        for _step in 0..steps_per_restart {
            if cur_d >= target_d {
                classical_hits += 1;
                let sigma_opt = if target_kappa == 0 {
                    find_hermitian_scaling(f9, &g, rng)
                } else {
                    find_target_kappa_scaling(f9, &g, target_kappa, rng)
                };
                if let Some(sigma) = sigma_opt {
                    let scaled = apply_scaling(f9, &g, &sigma);
                    let vc = verify_eaqecc_from_dual(f9, &scaled);
                    if vc.kappa == target_kappa && vc.delta >= target_d {
                        return Some(vc);
                    }
                }
            }

            let col = r + rng.gen_range(n - r);
            let mut old_col = [0u8; 8];
            for i in 0..r {
                old_col[i] = g[i][col];
            }

            if rng.gen_range(2) == 0 {
                let row = rng.gen_range(r);
                g[row][col] = (rng.next_u64() % 9) as u8;
            } else {
                for row in g.iter_mut().take(r) {
                    row[col] = (rng.next_u64() % 9) as u8;
                }
            }

            let (new_d, new_cnt) = exact_min_dist_and_count(f9, &g);
            if new_d > cur_d || (new_d == cur_d && new_cnt <= cur_cnt) {
                cur_d = new_d;
                cur_cnt = new_cnt;
                if cur_d > best_classical_d {
                    best_classical_d = cur_d;
                }
            } else {
                for i in 0..r {
                    g[i][col] = old_col[i];
                }
            }
        }
    }
    eprintln!(
        "  [n={n}, r={r}, k={target_kappa}] target_d={target_d} not reached; best_classical_d={best_classical_d}, classical_hits={classical_hits}"
    );
    None
}

fn format_matrix_json(mat: &[Vec<u8>]) -> String {
    let rows: Vec<String> = mat
        .iter()
        .map(|row| {
            let elems: Vec<String> = row.iter().map(|&x| x.to_string()).collect();
            format!("[{}]", elems.join(", "))
        })
        .collect();
    format!("[{}]", rows.join(", "))
}

fn main() {
    let f9 = F9Tables::new();
    let mut rng = Rng::new(2026_1210_9999);
    let t0 = Instant::now();

    // Phase A targets: (label, n, r, target_kappa, prev_lo, prev_hi, target_d, restarts, steps)
    let targets: Vec<(&str, usize, usize, usize, usize, usize, usize, usize, usize)> = vec![
        // r = 4, n in {17, 19, 21, 22} (note n=20 is already d=15 = classical max)
        ("[[17,0,12;9]]_3", 17, 4, 0, 10, 13, 12, 200, 1800),
        ("[[17,0,11;9]]_3", 17, 4, 0, 10, 13, 11, 50, 500),
        ("[[19,0,14;11]]_3", 19, 4, 0, 12, 16, 14, 250, 2000),
        ("[[19,0,13;11]]_3", 19, 4, 0, 12, 16, 13, 50, 500),
        ("[[21,0,16;13]]_3", 21, 4, 0, 12, 16, 16, 300, 2500),
        ("[[21,0,15;13]]_3", 21, 4, 0, 12, 16, 15, 100, 1000),
        ("[[22,0,17;14]]_3", 22, 4, 0, 12, 16, 17, 300, 2500),
        ("[[22,0,16;14]]_3", 22, 4, 0, 12, 16, 16, 100, 1000),
        // Positive-rate (kappa >= 1) open cells
        ("[[15,2,10;7]]_3", 15, 5, 2, 9, 12, 10, 35, 300),
        ("[[17,2,12;9]]_3", 17, 5, 2, 11, 15, 12, 35, 300),
        ("[[14,3,8;5]]_3", 14, 6, 3, 7, 10, 8, 12, 100),
    ];

    let mut found_json: Vec<String> = Vec::new();
    let mut solved_cells: Vec<(usize, usize, usize)> = Vec::new();

    for (label, n, r, target_kappa, prev_lo, prev_hi, target_d, restarts, steps) in targets {
        let target_h = r - target_kappa;
        let c_expected = n - r - target_h;
        if solved_cells.contains(&(n, target_kappa, c_expected)) {
            continue;
        }
        let ts = Instant::now();
        eprintln!(
            "Searching {label} (live {prev_lo}-{prev_hi}, n={n}, r={r}, k={target_kappa}, h={target_h}, target_d={target_d})..."
        );

        if let Some(vc) = search_classical_and_scale(
            &f9,
            n,
            r,
            target_kappa,
            target_d,
            restarts,
            steps,
            &mut rng,
        ) {
            eprintln!(
                "  FOUND! [[{},{},{};{}]]_3 (pure={}, d_pure={}, hull={}) beats {}-{} in {:.2}s",
                vc.n,
                vc.kappa,
                vc.delta,
                vc.c,
                vc.is_pure,
                vc.d_pure,
                vc.hull_dim,
                prev_lo,
                prev_hi,
                ts.elapsed().as_secs_f64()
            );
            solved_cells.push((vc.n, vc.kappa, vc.c));
            let entry = format!(
                "  {{\n    \"label\": \"{}\",\n    \"n\": {},\n    \"kappa\": {},\n    \"delta\": {},\n    \"c\": {},\n    \"d_pure\": {},\n    \"hull_dim\": {},\n    \"is_pure\": {},\n    \"prev_lo\": {},\n    \"prev_hi\": {},\n    \"g_d\": {},\n    \"h_c\": {}\n  }}",
                label,
                vc.n,
                vc.kappa,
                vc.delta,
                vc.c,
                vc.d_pure,
                vc.hull_dim,
                vc.is_pure,
                prev_lo,
                prev_hi,
                format_matrix_json(&vc.g_d),
                format_matrix_json(&vc.h_c),
            );
            found_json.push(entry);
        } else {
            eprintln!(
                "  Not found for {label} in {:.2}s",
                ts.elapsed().as_secs_f64()
            );
        }
    }

    let out_path = "/working_dir/c_49a6ae31781e0c1f/found_codes_phase_a.json";
    let mut f = File::create(out_path).expect("failed to create output JSON");
    writeln!(f, "[\n{}\n]", found_json.join(",\n")).expect("failed to write JSON");
    println!(
        "Phase A done in {:.2}s. Found {} new record codes. Saved to {out_path}.",
        t0.elapsed().as_secs_f64(),
        found_json.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gray_code_kappa_scaling() {
        let f9 = F9Tables::new();
        let mut rng = Rng::new(777);
        // Find a [7, 3, 5]_9 code with kappa=1 (so h=2, c=7-3-2=2 -> [[7,1,5;2]]_3)
        let vc = search_classical_and_scale(&f9, 7, 3, 1, 5, 20, 100, &mut rng)
            .expect("should find [[7,1,5;2]]_3");
        assert_eq!((vc.n, vc.kappa, vc.c), (7, 1, 2));
        assert!(vc.delta >= 5);
    }

    #[test]
    fn test_rank_small_matches_rank_f9() {
        let f9 = F9Tables::new();
        let mut rng = Rng::new(888);
        for r in 1..=6 {
            let mut mat_v = vec![vec![0u8; r]; r];
            let mut mat_s = [[0u8; 8]; 8];
            for i in 0..r {
                for j in 0..r {
                    let v = (rng.next_u64() % 9) as u8;
                    mat_v[i][j] = v;
                    mat_s[i][j] = v;
                }
            }
            assert_eq!(rank_small_f9(&f9, r, &mat_s), rank_f9(&f9, &mat_v));
        }
    }
}
