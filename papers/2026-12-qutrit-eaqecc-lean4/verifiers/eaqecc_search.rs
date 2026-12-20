use std::fs::File;
use std::io::Write;
use std::time::Instant;

/// F_9 = F_3[w] / (w^2 + w + 2), represented as u8 in 0..9:
/// x = a + 3*b represents a + b*w with a, b in {0, 1, 2}.
/// Primitive element w = 3 (0 + 1*w), w^2 = 1 + 2*w = 7, w^4 = 2 = -1.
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
            // Frobenius: (a + b*w)^3 = a + b*w^3 = a + b*(2 + 2*w) = (a + 2b) + (2b)*w mod 3
            let ac = (ax + 2 * bx) % 3;
            let bc = (2 * bx) % 3;
            conj[x as usize] = ac + 3 * bc;

            for y in 0..9u8 {
                let ay = y % 3;
                let by = y / 3;
                add[x as usize][y as usize] = ((ax + ay) % 3) + 3 * ((bx + by) % 3);
                sub[x as usize][y as usize] = ((ax + 3 - ay) % 3) + 3 * ((bx + 3 - by) % 3);

                // (ax + bx*w)(ay + by*w) = ax*ay + (ax*by + bx*ay)*w + bx*by*(1 + 2*w)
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

/// Fast deterministic PRNG (xoshiro256**)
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

/// Compute RREF of an m x n matrix over F_9. Returns (rref, pivot_cols).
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

/// Compute Hermitian Gram matrix M * M^\dagger over F_9.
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

/// Compute a basis for the Hermitian dual { v in F_9^n : mat * v^\dagger = 0 }.
/// Equivalently: (conj(mat)) * v^T = 0, so compute ordinary right nullspace of conj(mat).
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

/// Compute RREF of an m x n matrix over F_3. Returns (rref, pivot_cols).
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

/// Find a nowhere-zero vector sigma in {1, 2}^n such that sum_j sigma_j (g_j g_j^\dagger) = 0.
/// Returns Some(sigma) if found.
fn find_hermitian_scaling(f9: &F9Tables, g_d: &[Vec<u8>], rng: &mut Rng) -> Option<Vec<u8>> {
    let r = g_d.len();
    let n = g_d[0].len();
    let num_eqs = r * r;
    let mut m = vec![vec![0u8; n]; num_eqs];

    for j in 0..n {
        let mut eq = 0;
        // Diagonal entries (in F_3)
        for i in 0..r {
            let val = f9.mul(g_d[i][j], f9.conj(g_d[i][j]));
            debug_assert!(val < 3);
            m[eq][j] = val;
            eq += 1;
        }
        // Upper triangular entries (2 coords in F_3 each)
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

    // If d_null <= 10, exhaustive search over all non-zero linear combinations (up to sign: first non-zero coeff = 1)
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
        // Random sampling in the nullspace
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

/// Apply monomial scaling sigma in {1, 2}^n to columns of g_d:
/// sigma_j == 1 -> multiply column j by 1; sigma_j == 2 -> multiply column j by w (3).
fn apply_scaling(f9: &F9Tables, g_d: &[Vec<u8>], sigma: &[u8]) -> Vec<Vec<u8>> {
    g_d.iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .map(|(j, &x)| {
                    if sigma[j] == 2 {
                        f9.mul(x, 3)
                    } else {
                        x
                    }
                })
                .collect()
        })
        .collect()
}

/// Fast exact minimum distance and multiplicity of min-weight codewords of D = rowspace(g_d).
/// Enumerates all projective codewords (first nonzero coefficient = 1), total (9^r - 1)/8.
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

        // c = 0
        rec(f9, g_d, row + 1, r, n, cur, best_d, best_cnt);

        // c = 1..9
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

    // Iterate over index `first` of the first non-zero coefficient (set to 1)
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

/// 100% exact exhaustive verification of EAQECC parameters from G_D (generator of D = C^{\perp_H}).
fn verify_eaqecc_from_dual(f9: &F9Tables, g_d: &[Vec<u8>]) -> VerifiedCode {
    let r = g_d.len();
    let n = g_d[0].len();
    assert_eq!(rank_f9(f9, g_d), r, "G_D must have full row rank");

    // Compute H_C = basis of C = D^{\perp_H}
    let h_c = hermitian_dual_basis(f9, g_d, n);
    let m = h_c.len();
    assert_eq!(m, n - r);
    assert_eq!(rank_f9(f9, &h_c), m, "H_C must have full row rank");

    // Verify H_C * G_D^\dagger = 0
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

    // Exhaustive enumeration of all projective codewords in D = C^{\perp_H}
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
                // Check if cur is in Hull_H(C) = C \cap D.
                // Since cur in D, cur in C iff cur in D^{\perp_H} iff g_d * cur^\dagger == 0.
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

/// Strategy 1: Find a classical [n, r, >= target_d]_9 code via hill-climbing on columns,
/// then solve for Hermitian self-orthogonal monomial scaling sigma in {1, 2}^n.
fn search_via_scaling(
    f9: &F9Tables,
    n: usize,
    r: usize,
    target_d: usize,
    max_restarts: usize,
    steps_per_restart: usize,
    rng: &mut Rng,
) -> Option<VerifiedCode> {
    for _restart in 0..max_restarts {
        // Initialize [I_r | random]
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

        for _step in 0..steps_per_restart {
            if cur_d >= target_d {
                if let Some(sigma) = find_hermitian_scaling(f9, &g, rng) {
                    let scaled = apply_scaling(f9, &g, &sigma);
                    let vc = verify_eaqecc_from_dual(f9, &scaled);
                    if vc.kappa == 0 && vc.delta >= target_d {
                        return Some(vc);
                    }
                }
            }

            // Mutate one column in r..n (or one entry in r..n)
            let col = r + rng.gen_range(n - r);
            let mut old_col = [0u8; 8];
            for i in 0..r {
                old_col[i] = g[i][col];
            }

            if rng.gen_range(2) == 0 {
                // Single entry mutation
                let row = rng.gen_range(r);
                g[row][col] = (rng.next_u64() % 9) as u8;
            } else {
                // Full column mutation
                for row in g.iter_mut().take(r) {
                    row[col] = (rng.next_u64() % 9) as u8;
                }
            }

            let (new_d, new_cnt) = exact_min_dist_and_count(f9, &g);
            if new_d > cur_d || (new_d == cur_d && new_cnt <= cur_cnt) {
                cur_d = new_d;
                cur_cnt = new_cnt;
            } else {
                for i in 0..r {
                    g[i][col] = old_col[i];
                }
            }
        }
    }
    None
}

/// Sample a random non-zero isotropic vector (Hermitian norm 0) from the span of `basis`,
/// not in the span of `forbidden` (if any).
fn sample_isotropic_in_span(
    f9: &F9Tables,
    basis: &[Vec<u8>],
    forbidden: &[Vec<u8>],
    n: usize,
    rng: &mut Rng,
) -> Option<Vec<u8>> {
    let dim = basis.len();
    if dim == 0 {
        return None;
    }
    let forb_rank = forbidden.len();
    let mut v = vec![0u8; n];
    for _ in 0..500 {
        for x in v.iter_mut() {
            *x = 0;
        }
        let mut any = false;
        for b in basis {
            let c = (rng.next_u64() % 9) as u8;
            if c != 0 {
                any = true;
                for j in 0..n {
                    v[j] = f9.add(v[j], f9.mul(c, b[j]));
                }
            }
        }
        if !any {
            continue;
        }
        if f9.hermitian_dot(&v, &v) != 0 {
            continue;
        }
        if forb_rank > 0 {
            let mut test_mat = forbidden.to_vec();
            test_mat.push(v.clone());
            if rank_f9(f9, &test_mat) == forb_rank {
                continue;
            }
        }
        return Some(v);
    }
    None
}

/// Strategy 2: Direct Hermitian self-orthogonal (isotropic) subspace hill-climbing.
/// Works for ANY 2*r <= n, including n <= r^2 (e.g. r=4, n=12,13,15,16)!
fn search_isotropic_hillclimb(
    f9: &F9Tables,
    n: usize,
    r: usize,
    target_d: usize,
    max_restarts: usize,
    steps_per_restart: usize,
    rng: &mut Rng,
) -> Option<VerifiedCode> {
    let mut global_best_d = 0usize;

    for _restart in 0..max_restarts {
        // Construct initial r mutually Hermitian-orthogonal isotropic rows
        let mut g: Vec<Vec<u8>> = Vec::with_capacity(r);
        let mut ok = true;
        for _ in 0..r {
            let orth = if g.is_empty() {
                // Standard basis of F_9^n
                (0..n)
                    .map(|i| {
                        let mut e = vec![0u8; n];
                        e[i] = 1;
                        e
                    })
                    .collect()
            } else {
                hermitian_dual_basis(f9, &g, n)
            };
            if let Some(v) = sample_isotropic_in_span(f9, &orth, &g, n, rng) {
                g.push(v);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }

        let (mut cur_d, mut cur_cnt) = exact_min_dist_and_count(f9, &g);
        if cur_d > global_best_d {
            global_best_d = cur_d;
        }
        if cur_d >= target_d {
            return Some(verify_eaqecc_from_dual(f9, &g));
        }

        for _step in 0..steps_per_restart {
            let row_idx = rng.gen_range(r);
            let mut others = Vec::with_capacity(r - 1);
            for (i, row) in g.iter().enumerate() {
                if i != row_idx {
                    others.push(row.clone());
                }
            }
            let orth = hermitian_dual_basis(f9, &others, n);
            let Some(cand_row) = sample_isotropic_in_span(f9, &orth, &others, n, rng) else {
                continue;
            };

            let old_row = std::mem::replace(&mut g[row_idx], cand_row);
            let (new_d, new_cnt) = exact_min_dist_and_count(f9, &g);

            if new_d > cur_d || (new_d == cur_d && new_cnt <= cur_cnt) {
                cur_d = new_d;
                cur_cnt = new_cnt;
                if cur_d > global_best_d {
                    global_best_d = cur_d;
                }
                if cur_d >= target_d {
                    return Some(verify_eaqecc_from_dual(f9, &g));
                }
            } else {
                g[row_idx] = old_row;
            }
        }
    }
    eprintln!(
        "  [isotropic n={n}, r={r}] target d={target_d} not reached; best_d={global_best_d}"
    );
    None
}

/// Strategy 3: Target-hull search for kappa > 0 (e.g., [[14, 3, 8; 5]]_3: n=14, r=6, h=3).
/// First finds a good classical [n, r, d]_9 code, then checks scalings, OR directly builds
/// h isotropic hull rows + (r - h) orthogonal-complement rows with full-rank Gram matrix.
fn search_kappa_pos_direct(
    f9: &F9Tables,
    n: usize,
    r: usize,
    target_h: usize,
    target_d: usize,
    max_restarts: usize,
    steps_per_restart: usize,
    rng: &mut Rng,
) -> Option<VerifiedCode> {
    let mut global_best_d = 0usize;

    for _restart in 0..max_restarts {
        // 1. Build target_h mutually Hermitian-orthogonal isotropic rows (the hull W)
        let mut hull: Vec<Vec<u8>> = Vec::with_capacity(target_h);
        let mut ok = true;
        for _ in 0..target_h {
            let orth = if hull.is_empty() {
                (0..n)
                    .map(|i| {
                        let mut e = vec![0u8; n];
                        e[i] = 1;
                        e
                    })
                    .collect()
            } else {
                hermitian_dual_basis(f9, &hull, n)
            };
            if let Some(v) = sample_isotropic_in_span(f9, &orth, &hull, n, rng) {
                hull.push(v);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }

        // 2. Build (r - target_h) additional rows inside W^{\perp_H}
        let w_perp = hermitian_dual_basis(f9, &hull, n);
        let mut g = hull.clone();
        for _ in target_h..r {
            let mut found = false;
            for _ in 0..100 {
                let mut v = vec![0u8; n];
                for b in &w_perp {
                    let c = (rng.next_u64() % 9) as u8;
                    if c != 0 {
                        for j in 0..n {
                            v[j] = f9.add(v[j], f9.mul(c, b[j]));
                        }
                    }
                }
                g.push(v);
                if rank_f9(f9, &g) == g.len() {
                    found = true;
                    break;
                }
                g.pop();
            }
            if !found {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        if rank_f9(f9, &hermitian_gram(f9, &g)) != r - target_h {
            continue;
        }

        let (mut cur_d, mut cur_cnt) = exact_min_dist_and_count(f9, &g);
        if cur_d > global_best_d {
            global_best_d = cur_d;
        }
        if cur_d >= target_d {
            let vc = verify_eaqecc_from_dual(f9, &g);
            if vc.kappa == r - target_h && vc.delta >= target_d {
                return Some(vc);
            }
        }

        // Hill-climb on the non-hull rows (target_h..r) inside W^{\perp_H}
        for _step in 0..steps_per_restart {
            let row_idx = target_h + rng.gen_range(r - target_h);
            let mut cand = vec![0u8; n];
            for b in &w_perp {
                let c = (rng.next_u64() % 9) as u8;
                if c != 0 {
                    for j in 0..n {
                        cand[j] = f9.add(cand[j], f9.mul(c, b[j]));
                    }
                }
            }
            let old_row = std::mem::replace(&mut g[row_idx], cand);
            if rank_f9(f9, &g) != r || rank_f9(f9, &hermitian_gram(f9, &g)) != r - target_h {
                g[row_idx] = old_row;
                continue;
            }
            let (new_d, new_cnt) = exact_min_dist_and_count(f9, &g);
            if new_d > cur_d || (new_d == cur_d && new_cnt <= cur_cnt) {
                cur_d = new_d;
                cur_cnt = new_cnt;
                if cur_d > global_best_d {
                    global_best_d = cur_d;
                }
                if cur_d >= target_d {
                    let vc = verify_eaqecc_from_dual(f9, &g);
                    if vc.kappa == r - target_h && vc.delta >= target_d {
                        return Some(vc);
                    }
                }
            } else {
                g[row_idx] = old_row;
            }
        }
    }
    eprintln!(
        "  [kappa>0 n={n}, r={r}, h={target_h}] target d={target_d} not reached; best_d={global_best_d}"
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
    let mut rng = Rng::new(2026_1209_4242);
    let t0 = Instant::now();

    // Targets: (label, n, r, target_h, current_lo, current_hi, target_d, method)
    // method: 0 = scaling, 1 = isotropic hillclimb, 2 = kappa>0 direct
    let targets: Vec<(&str, usize, usize, usize, usize, usize, usize, u8)> = vec![
        ("[[11,0,9;7]]_3", 11, 2, 2, 8, 10, 9, 0),
        ("[[13,0,11;9]]_3", 13, 2, 2, 10, 12, 11, 0),
        ("[[11,0,8;5]]_3", 11, 3, 3, 7, 9, 8, 0),
        ("[[12,0,9;6]]_3", 12, 3, 3, 8, 10, 9, 0),
        ("[[14,0,11;8]]_3", 14, 3, 3, 9, 12, 11, 0),
        ("[[18,0,15;12]]_3", 18, 3, 3, 13, 16, 15, 0),
        ("[[18,0,14;12]]_3", 18, 3, 3, 13, 16, 14, 0),
        ("[[18,0,13;10]]_3", 18, 4, 4, 11, 15, 13, 0),
        ("[[18,0,12;10]]_3", 18, 4, 4, 11, 15, 12, 0),
        ("[[12,0,8;4]]_3", 12, 4, 4, 7, 9, 8, 1),
        ("[[13,0,9;5]]_3", 13, 4, 4, 8, 10, 9, 1),
        ("[[15,0,11;7]]_3", 15, 4, 4, 9, 12, 11, 1),
        ("[[15,0,10;7]]_3", 15, 4, 4, 9, 12, 10, 1),
        ("[[16,0,12;8]]_3", 16, 4, 4, 10, 13, 12, 1),
        ("[[16,0,11;8]]_3", 16, 4, 4, 10, 13, 11, 1),
        ("[[14,3,8;5]]_3", 14, 6, 3, 7, 10, 8, 2),
    ];

    let mut found_json: Vec<String> = Vec::new();
    let mut solved_cells: Vec<(usize, usize, usize)> = Vec::new();

    for (label, n, r, target_h, cur_lo, cur_hi, target_d, method) in targets {
        let c_expected = n - r - target_h;
        let k_expected = r - target_h;
        // Skip lower target_d if we already solved this (n, k, c) cell at a higher d
        if solved_cells.contains(&(n, k_expected, c_expected)) {
            continue;
        }
        let ts = Instant::now();
        eprintln!(
            "Searching {label} (current {cur_lo}-{cur_hi}, n={n}, r={r}, h={target_h}, target_d={target_d}, method={method})..."
        );

        let res = match method {
            0 => {
                let (restarts, steps) = if r <= 2 {
                    (50, 200)
                } else if r == 3 {
                    (200, 1500)
                } else {
                    (150, 2000)
                };
                search_via_scaling(&f9, n, r, target_d, restarts, steps, &mut rng)
            }
            1 => {
                let (restarts, steps) = if target_d >= 12 {
                    (120, 600)
                } else {
                    (80, 500)
                };
                search_isotropic_hillclimb(&f9, n, r, target_d, restarts, steps, &mut rng)
            }
            2 => search_kappa_pos_direct(&f9, n, r, target_h, target_d, 25, 120, &mut rng),
            _ => None,
        };

        if let Some(vc) = res {
            eprintln!(
                "  FOUND! [[{},{},{};{}]]_3 (pure={}, d_pure={}, hull={}) beats {}-{} in {:.2}s",
                vc.n,
                vc.kappa,
                vc.delta,
                vc.c,
                vc.is_pure,
                vc.d_pure,
                vc.hull_dim,
                cur_lo,
                cur_hi,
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
                cur_lo,
                cur_hi,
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

    let out_path = "/working_dir/c_49a6ae31781e0c1f/found_codes.json";
    let mut f = File::create(out_path).expect("failed to create output JSON");
    writeln!(f, "[\n{}\n]", found_json.join(",\n")).expect("failed to write JSON");
    println!(
        "Done in {:.2}s. Found {} record codes. Saved to {out_path}.",
        t0.elapsed().as_secs_f64(),
        found_json.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_f9_field_axioms_and_frobenius() {
        let f9 = F9Tables::new();
        for a in 0..9u8 {
            assert_eq!(f9.add(a, 0), a);
            assert_eq!(f9.add(a, f9.neg(a)), 0);
            assert_eq!(f9.mul(a, 1), a);
            assert_eq!(f9.mul(a, 0), 0);
            // Frobenius is an involution: conj(conj(a)) == a
            assert_eq!(f9.conj(f9.conj(a)), a);
            // conj(a) == a^3
            let a3 = f9.mul(f9.mul(a, a), a);
            assert_eq!(f9.conj(a), a3);
            if a != 0 {
                assert_eq!(f9.mul(a, f9.inv(a)), 1);
                // Hermitian norm a * conj(a) = a^4 in {1, 2}
                let norm = f9.mul(a, f9.conj(a));
                assert!(norm == 1 || norm == 2);
            }
            for b in 0..9u8 {
                assert_eq!(f9.add(a, b), f9.add(b, a));
                assert_eq!(f9.mul(a, b), f9.mul(b, a));
                assert_eq!(f9.conj(f9.add(a, b)), f9.add(f9.conj(a), f9.conj(b)));
                assert_eq!(f9.conj(f9.mul(a, b)), f9.mul(f9.conj(a), f9.conj(b)));
                for c in 0..9u8 {
                    assert_eq!(
                        f9.mul(a, f9.add(b, c)),
                        f9.add(f9.mul(a, b), f9.mul(a, c))
                    );
                }
            }
        }
        // Primitive element w = 3 has order 8 and w^4 = 2
        let mut p = 1u8;
        for k in 1..=8 {
            p = f9.mul(p, 3);
            if k == 4 {
                assert_eq!(p, 2);
            } else if k < 8 {
                assert_ne!(p, 1);
            } else {
                assert_eq!(p, 1);
            }
        }
    }

    #[test]
    fn test_known_qutrit_eaqecc_and_qecc() {
        let f9 = F9Tables::new();
        // 1) Standard [[5, 1, 3]]_3 perfect qutrit code (c=0, kappa=1, d=3):
        // C is [5, 2]_9 Hermitian self-orthogonal, so D = C^{\perp_H} is [5, 3, 3]_9 with h=2, kappa=1, c=0.
        // Cyclic generator for [5, 2]_9 Hermitian self-orthogonal:
        // Wait: test with known [[5, 1, 3; 0]]_3 via C = <(1,1,1,1,1), (0,1,w,w^2,w^3)>? Let's check:
        // Actually, for [[5, 0, 4; 1]]_3: D = [5, 2, 4]_9 Hermitian self-orthogonal!
        // Take D = [[1, 0, 1, 1, 1], [0, 1, 1, 2, w]] -> scale columns to be Hermitian self-orthogonal.
        let mut rng = Rng::new(12345);
        let vc = search_via_scaling(&f9, 5, 2, 4, 30, 50, &mut rng)
            .expect("should find [[5,0,4;1]]_3");
        assert_eq!((vc.n, vc.kappa, vc.delta, vc.c), (5, 0, 4, 1));
        assert!(vc.is_pure);
    }

    #[test]
    fn test_impure_vs_pure_distinction() {
        let f9 = F9Tables::new();
        // Construct D = [6, 3]_9 where row 0 is weight 2 and in Hull_H(C), while rows 1,2 are not in Hull_H(C).
        // Row 0: (1, w, 0, 0, 0, 0) -> norm = 1 + 2 = 0 (mod 3), weight 2!
        // Row 1: (0, 0, 1, 1, 1, 0) -> orth to row 0, norm = 1+1+1 = 0
        // Row 2: (0, 0, 0, 1, 2, 1) -> orth to row 0, dot(r1,r2) = 1+2 = 0, norm(r2) = 1+1+1 = 0
        // Wait: to make kappa > 0, make norm(r2) = 1: (0, 0, 0, 1, 2, 0) -> dot(r1,r2)=0, norm(r2)=2 != 0!
        // Better: r0=(1,3,0,0,0,0), r1=(0,0,1,0,0,0) -> dot(r0,r1)=0, norm(r0)=0, norm(r1)=1.
        // Then Hull_H(C) = span(r0) has weight 2, while r1 has weight 1 (so pure).
        // Now make r1 = (0,0,1,1,1,1) (weight 4, norm = 4 = 1 != 0):
        // All vectors in D \ Hull_H(C) have weight >= 4 (since r1 + c*r0 has weight 4 or 6),
        // while Hull_H(C) has vector r0 of weight 2!
        // So d_pure = 2, delta = 4 (IMPURE!), kappa = 1, c = 6 - 2 - 1 = 3.
        let g_d = vec![
            vec![1, 3, 0, 0, 0, 0],
            vec![0, 0, 1, 1, 1, 1],
        ];
        let vc = verify_eaqecc_from_dual(&f9, &g_d);
        assert_eq!(vc.n, 6);
        assert_eq!(vc.hull_dim, 1);
        assert_eq!(vc.kappa, 1);
        assert_eq!(vc.c, 3);
        assert_eq!(vc.d_pure, 2);
        assert_eq!(vc.delta, 4);
        assert!(!vc.is_pure);
    }
}
