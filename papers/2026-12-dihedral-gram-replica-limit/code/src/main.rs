#![forbid(unsafe_code)]

use std::f64::consts::LN_2;

#[derive(Clone, Copy, Debug, Default)]
struct C {
    re: f64,
    im: f64,
}

impl C {
    fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    fn conj(self) -> Self {
        Self { re: self.re, im: -self.im }
    }
    fn add(self, o: Self) -> Self {
        Self { re: self.re + o.re, im: self.im + o.im }
    }
    fn sub(self, o: Self) -> Self {
        Self { re: self.re - o.re, im: self.im - o.im }
    }
    fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }
    fn scale(self, s: f64) -> Self {
        Self { re: self.re * s, im: self.im * s }
    }
    fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
    fn abs(self) -> f64 {
        self.norm_sq().sqrt()
    }
}

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn uniform(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }
    fn gauss(&mut self) -> f64 {
        let u1 = self.uniform().max(1e-15);
        let u2 = self.uniform();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

// Hermitian Jacobi eigenvalue algorithm: converts n x n complex Hermitian H
// into 2n x 2n real symmetric [[Re H, -Im H], [Im H, Re H]] whose eigenvalues
// are each eigenvalue of H duplicated twice.
fn hermitian_eigenvalues(h: &[Vec<C>]) -> Vec<f64> {
    let n = h.len();
    let m = 2 * n;
    let mut a = vec![vec![0.0f64; m]; m];
    for i in 0..n {
        for j in 0..n {
            a[i][j] = h[i][j].re;
            a[i][n + j] = -h[i][j].im;
            a[n + i][j] = h[i][j].im;
            a[n + i][n + j] = h[i][j].re;
        }
    }
    // Symmetrize strictly
    for i in 0..m {
        for j in (i + 1)..m {
            let v = 0.5 * (a[i][j] + a[j][i]);
            a[i][j] = v;
            a[j][i] = v;
        }
    }
    for _sweep in 0..80 {
        let mut max_off = 0.0f64;
        for p in 0..m {
            for q in (p + 1)..m {
                let apq = a[p][q];
                let abs_apq = apq.abs();
                if abs_apq > max_off {
                    max_off = abs_apq;
                }
                if abs_apq > 1e-15 {
                    let app = a[p][p];
                    let aqq = a[q][q];
                    let tau = (aqq - app) / (2.0 * apq);
                    let t = if tau >= 0.0 {
                        1.0 / (tau + (1.0 + tau * tau).sqrt())
                    } else {
                        -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                    };
                    let c = 1.0 / (1.0 + t * t).sqrt();
                    let s = t * c;
                    a[p][p] = app - t * apq;
                    a[q][q] = aqq + t * apq;
                    a[p][q] = 0.0;
                    a[q][p] = 0.0;
                    for r in 0..m {
                        if r != p && r != q {
                            let arp = a[r][p];
                            let arq = a[r][q];
                            a[r][p] = c * arp - s * arq;
                            a[p][r] = a[r][p];
                            a[r][q] = s * arp + c * arq;
                            a[q][r] = a[r][q];
                        }
                    }
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    let mut vals: Vec<f64> = (0..m).map(|i| a[i][i]).collect();
    vals.sort_by(|x, y| y.partial_cmp(x).unwrap());
    // Take every pair average
    let mut eigs = Vec::with_capacity(n);
    for i in 0..n {
        eigs.push(0.5 * (vals[2 * i] + vals[2 * i + 1]));
    }
    eigs
}

fn vn_entropy_from_eigs(eigs: &[f64]) -> f64 {
    let mut s = 0.0;
    for &l in eigs {
        if l > 1e-14 {
            s -= l * l.ln();
        }
    }
    s
}

fn vn_entropy(rho: &[Vec<C>]) -> f64 {
    let eigs = hermitian_eigenvalues(rho);
    vn_entropy_from_eigs(&eigs)
}

// Pure 4-qubit state |psi> of length 16, index = a1*8 + a2*4 + a3*2 + a4
fn normalize_ket(psi: &mut [C]) {
    let n2: f64 = psi.iter().map(|c| c.norm_sq()).sum();
    let inv = 1.0 / n2.sqrt();
    for c in psi.iter_mut() {
        *c = c.scale(inv);
    }
}

// Reduced density matrix on A1 A2 A3 (8x8) by tracing out A4
fn rho_123_from_ket(psi: &[C]) -> Vec<Vec<C>> {
    let mut rho = vec![vec![C::default(); 8]; 8];
    for r in 0..8 {
        for c in 0..8 {
            let mut s = C::default();
            for a4 in 0..2 {
                s = s.add(psi[r * 2 + a4].mul(psi[c * 2 + a4].conj()));
            }
            rho[r][c] = s;
        }
    }
    rho
}

// Permute 4-qubit ket according to perm[new_pos] = old_pos (0..4)
fn permute_ket4(psi: &[C], perm: [usize; 4]) -> Vec<C> {
    let mut out = vec![C::default(); 16];
    for idx in 0..16 {
        let bits = [(idx >> 3) & 1, (idx >> 2) & 1, (idx >> 1) & 1, idx & 1];
        let mut old_bits = [0usize; 4];
        for new_p in 0..4 {
            old_bits[perm[new_p]] = bits[new_p];
        }
        let old_idx = (old_bits[0] << 3) | (old_bits[1] << 2) | (old_bits[2] << 1) | old_bits[3];
        out[idx] = psi[old_idx];
    }
    out
}

// q=4 slice matrix M (16 x 16) for rho on A1 A2 A3 (8 x 8)
// Row x = (a3_0, a3_1, a3p_0, a3p_1) in 0..16
// Col y = (a1_0, a1_1, a1p_0, a1p_1) in 0..16
// M[x][y] = sum_{a2_0, a2_1} <a1_0, a2_0, a3_0 | rho | a1p_0, a2_1, a3p_0>
//                          * <a1_1, a2_1, a3_1 | rho | a1p_1, a2_0, a3p_1>
fn slice_m_q4(rho: &[Vec<C>]) -> Vec<Vec<C>> {
    let mut m = vec![vec![C::default(); 16]; 16];
    for x in 0..16 {
        let a3_0 = (x >> 3) & 1;
        let a3_1 = (x >> 2) & 1;
        let a3p_0 = (x >> 1) & 1;
        let a3p_1 = x & 1;
        for y in 0..16 {
            let a1_0 = (y >> 3) & 1;
            let a1_1 = (y >> 2) & 1;
            let a1p_0 = (y >> 1) & 1;
            let a1p_1 = y & 1;
            let mut sum = C::default();
            for a2_0 in 0..2 {
                for a2_1 in 0..2 {
                    let r0 = (a1_0 << 2) | (a2_0 << 1) | a3_0;
                    let c0 = (a1p_0 << 2) | (a2_1 << 1) | a3p_0;
                    let r1 = (a1_1 << 2) | (a2_1 << 1) | a3_1;
                    let c1 = (a1p_1 << 2) | (a2_0 << 1) | a3p_1;
                    sum = sum.add(rho[r0][c0].mul(rho[r1][c1]));
                }
            }
            m[x][y] = sum;
        }
    }
    m
}

fn gram_k(m: &[Vec<C>]) -> Vec<Vec<C>> {
    let nr = m.len();
    let nc = m[0].len();
    let mut k = vec![vec![C::default(); nr]; nr];
    for i in 0..nr {
        for j in 0..nr {
            let mut s = C::default();
            for l in 0..nc {
                s = s.add(m[i][l].mul(m[j][l].conj()));
            }
            k[i][j] = s;
        }
    }
    k
}

// Returns (Tr(K), S^DG = -(1/4) Tr(K_hat ln K_hat), rank)
fn s_dg_q4(rho: &[Vec<C>]) -> (f64, f64, usize) {
    let m = slice_m_q4(rho);
    let k = gram_k(&m);
    let tr: f64 = (0..16).map(|i| k[i][i].re).sum();
    if tr <= 1e-18 {
        return (tr, 0.0, 0);
    }
    let mut khat = vec![vec![C::default(); 16]; 16];
    for i in 0..16 {
        for j in 0..16 {
            khat[i][j] = k[i][j].scale(1.0 / tr);
        }
    }
    let eigs = hermitian_eigenvalues(&khat);
    let rank = eigs.iter().filter(|&&e| e > 1e-11).count();
    let h = vn_entropy_from_eigs(&eigs);
    (tr, 0.25 * h, rank)
}

// q=3 S^DG(X : Y : Z) for pure state |psi> on X(dX) x Y(dY) x Z(dZ)
// rho_XY = Tr_Z(|psi><psi|), realignment matrix M3[(y,y'),(x,x')] = <x,y|rho_XY|x',y'>
// S^DG_3 = -(1/2) Tr(K_hat ln K_hat)
fn s_dg_q3_from_rho_xy(rho_xy: &[Vec<C>], dx: usize, dy: usize) -> (f64, f64) {
    let nr = dy * dy;
    let nc = dx * dx;
    let mut m = vec![vec![C::default(); nc]; nr];
    for y in 0..dy {
        for yp in 0..dy {
            let r = y * dy + yp;
            for x in 0..dx {
                for xp in 0..dx {
                    let c = x * dx + xp;
                    m[r][c] = rho_xy[x * dy + y][xp * dy + yp];
                }
            }
        }
    }
    let k = gram_k(&m);
    let tr: f64 = (0..nr).map(|i| k[i][i].re).sum();
    if tr <= 1e-18 {
        return (tr, 0.0);
    }
    let mut khat = vec![vec![C::default(); nr]; nr];
    for i in 0..nr {
        for j in 0..nr {
            khat[i][j] = k[i][j].scale(1.0 / tr);
        }
    }
    let eigs = hermitian_eigenvalues(&khat);
    let h = vn_entropy_from_eigs(&eigs);
    (tr, 0.5 * h)
}

// Compute all 6 party-merged q=3 values S^DG(X:Y:Z) for a 4-qubit pure state
// Note: q=3 S^DG(X:Y:Z) = (1/2) S_R(X:Y) depends on which party is Z (the traced party),
// so for each of the 6 merges of 2 parties into 1, there are 3 choices of Z (3 ways to place merged party).
fn max_merged_s_dg_q3(psi: &[C]) -> (f64, String) {
    // Partition 4 qubits into (X, Y, Z) with sizes (2,1,1), (1,2,1), or (1,1,2)
    let mut best = -1.0f64;
    let mut best_label = String::new();
    let pairs = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
    for &(i, j) in &pairs {
        let rest: Vec<usize> = (0..4).filter(|&p| p != i && p != j).collect();
        let a = rest[0];
        let b = rest[1];
        // 3 assignments of Z: Z=a (X=(i,j), Y=b), Z=b (X=(i,j), Y=a), Z=(i,j) (X=a, Y=b)
        // Case 1: X=(i,j) [d=4], Y=b [d=2], Z=a [d=2]
        let cases = [
            (vec![i,j], vec![b], vec![a], format!("A{}A{}:A{}:A{}", i+1, j+1, b+1, a+1)),
            (vec![i,j], vec![a], vec![b], format!("A{}A{}:A{}:A{}", i+1, j+1, a+1, b+1)),
            (vec![a], vec![b], vec![i,j], format!("A{}:A{}:A{}A{}", a+1, b+1, i+1, j+1)),
        ];
        for (xs, ys, zs, label) in cases {
            let dx = 1usize << xs.len();
            let dy = 1usize << ys.len();
            let dz = 1usize << zs.len();
            let mut rho_xy = vec![vec![C::default(); dx * dy]; dx * dy];
            for idx1 in 0..16 {
                let b1 = [(idx1>>3)&1, (idx1>>2)&1, (idx1>>1)&1, idx1&1];
                let x1 = xs.iter().fold(0, |acc, &p| (acc << 1) | b1[p]);
                let y1 = ys.iter().fold(0, |acc, &p| (acc << 1) | b1[p]);
                let z1 = zs.iter().fold(0, |acc, &p| (acc << 1) | b1[p]);
                for idx2 in 0..16 {
                    let b2 = [(idx2>>3)&1, (idx2>>2)&1, (idx2>>1)&1, idx2&1];
                    let z2 = zs.iter().fold(0, |acc, &p| (acc << 1) | b2[p]);
                    if z1 != z2 {
                        continue;
                    }
                    let x2 = xs.iter().fold(0, |acc, &p| (acc << 1) | b2[p]);
                    let y2 = ys.iter().fold(0, |acc, &p| (acc << 1) | b2[p]);
                    let r = x1 * dy + y1;
                    let c = x2 * dy + y2;
                    rho_xy[r][c] = rho_xy[r][c].add(psi[idx1].mul(psi[idx2].conj()));
                }
            }
            let _ = dz;
            let (_, val) = s_dg_q3_from_rho_xy(&rho_xy, dx, dy);
            if val > best {
                best = val;
                best_label = label;
            }
        }
    }
    (best, best_label)
}

fn single_qubit_entropy(psi: &[C], party: usize) -> f64 {
    let mut rho = vec![vec![C::default(); 2]; 2];
    for i in 0..16 {
        let bi = (i >> (3 - party)) & 1;
        let mask_i = i & !(1 << (3 - party));
        for j in 0..16 {
            let bj = (j >> (3 - party)) & 1;
            let mask_j = j & !(1 << (3 - party));
            if mask_i == mask_j {
                rho[bi][bj] = rho[bi][bj].add(psi[i].mul(psi[j].conj()));
            }
        }
    }
    vn_entropy(&rho)
}

// Apply 2x2 operator op on party p (0..4) of 4-qubit ket
fn apply_single_qubit_ket(psi: &[C], party: usize, op: [[C; 2]; 2]) -> Vec<C> {
    let mut out = vec![C::default(); 16];
    let shift = 3 - party;
    for idx in 0..16 {
        let bit = (idx >> shift) & 1;
        let idx0 = idx & !(1 << shift);
        let idx1 = idx0 | (1 << shift);
        out[idx] = op[bit][0].mul(psi[idx0]).add(op[bit][1].mul(psi[idx1]));
    }
    out
}

// Apply local 2-outcome Kraus channel on party p of 3-qubit rho (p in 0..3)
fn apply_local_channel_rho3(rho: &[Vec<C>], party: usize, kraus: &[[[C; 2]; 2]]) -> Vec<Vec<C>> {
    let mut out = vec![vec![C::default(); 8]; 8];
    let shift = 2 - party;
    for k in kraus {
        // tmp = K_p * rho
        let mut tmp = vec![vec![C::default(); 8]; 8];
        for r in 0..8 {
            let br = (r >> shift) & 1;
            let r0 = r & !(1 << shift);
            let r1 = r0 | (1 << shift);
            for c in 0..8 {
                tmp[r][c] = k[br][0].mul(rho[r0][c]).add(k[br][1].mul(rho[r1][c]));
            }
        }
        // out += tmp * K_p^\dagger
        for r in 0..8 {
            for c in 0..8 {
                let bc = (c >> shift) & 1;
                let c0 = c & !(1 << shift);
                let c1 = c0 | (1 << shift);
                let v = tmp[r][c0].mul(k[bc][0].conj()).add(tmp[r][c1].mul(k[bc][1].conj()));
                out[r][c] = out[r][c].add(v);
            }
        }
    }
    out
}

fn rand_kraus_pair(rng: &mut Rng) -> [[[C; 2]; 2]; 2] {
    // Random 2x2 unitary U, then K0 = diag(cos a, cos b) U, K1 = diag(sin a, sin b) U
    // Wait: use non-trivial V * diag * U
    let a = rng.uniform() * std::f64::consts::FRAC_PI_2;
    let b = rng.uniform() * std::f64::consts::FRAC_PI_2;
    let th = rng.uniform() * std::f64::consts::PI;
    let ph = rng.uniform() * 2.0 * std::f64::consts::PI;
    let u = [
        [C::new(th.cos(), 0.0), C::new(-th.sin() * ph.cos(), -th.sin() * ph.sin())],
        [C::new(th.sin() * ph.cos(), -th.sin() * ph.sin()), C::new(th.cos(), 0.0)],
    ];
    let k0 = [
        [u[0][0].scale(a.cos()), u[0][1].scale(a.cos())],
        [u[1][0].scale(b.cos()), u[1][1].scale(b.cos())],
    ];
    let k1 = [
        [u[0][0].scale(a.sin()), u[0][1].scale(a.sin())],
        [u[1][0].scale(b.sin()), u[1][1].scale(b.sin())],
    ];
    [k0, k1]
}

fn main() {
    println!("=== SEED-08 N1 PROBE: q=4 Dihedral-Gram Replica Limit S^DG ===");
    println!("(All entropies in nats; ln 2 = {:.6})\n", LN_2);

    // 1. Canonical 4-qubit states
    let mut canonical: Vec<(&str, Vec<C>)> = Vec::new();
    {
        let mut p = vec![C::default(); 16];
        p[0] = C::new(1.0, 0.0);
        canonical.push(("Product |0000>", p));
    }
    {
        // Bell (12)(34): (|00>+|11>)_12 (|00>+|11>)_34 / 2
        let mut p = vec![C::default(); 16];
        for a in 0..2 { for b in 0..2 {
            p[(a<<3)|(a<<2)|(b<<1)|b] = C::new(0.5, 0.0);
        }}
        canonical.push(("Bell (12)(34)", p));
    }
    {
        // Bell (13)(24): (|00>+|11>)_13 (|00>+|11>)_24 / 2
        let mut p = vec![C::default(); 16];
        for a in 0..2 { for b in 0..2 {
            p[(a<<3)|(b<<2)|(a<<1)|b] = C::new(0.5, 0.0);
        }}
        canonical.push(("Bell (13)(24)", p));
    }
    {
        // Bell (14)(23): (|00>+|11>)_14 (|00>+|11>)_23 / 2
        let mut p = vec![C::default(); 16];
        for a in 0..2 { for b in 0..2 {
            p[(a<<3)|(b<<2)|(b<<1)|a] = C::new(0.5, 0.0);
        }}
        canonical.push(("Bell (14)(23)", p));
    }
    {
        let mut p = vec![C::default(); 16];
        p[0] = C::new(1.0 / 2.0f64.sqrt(), 0.0);
        p[15] = C::new(1.0 / 2.0f64.sqrt(), 0.0);
        canonical.push(("GHZ_4", p));
    }
    {
        let mut p = vec![C::default(); 16];
        p[8] = C::new(0.5, 0.0);
        p[4] = C::new(0.5, 0.0);
        p[2] = C::new(0.5, 0.0);
        p[1] = C::new(0.5, 0.0);
        canonical.push(("W_4", p));
    }
    {
        // Linear cluster state |C4> = CZ_12 CZ_23 CZ_34 |++++>
        let mut p = vec![C::new(0.25, 0.0); 16];
        for idx in 0..16 {
            let b0 = (idx>>3)&1; let b1 = (idx>>2)&1; let b2 = (idx>>1)&1; let b3 = idx&1;
            let phase = (b0 & b1) ^ (b1 & b2) ^ (b2 & b3);
            if phase == 1 { p[idx] = C::new(-0.25, 0.0); }
        }
        canonical.push(("Cluster_4", p));
    }
    {
        // Jansma state s=1, u=1
        let mut p = vec![C::default(); 16];
        // (2|00> + |11>)_12 |00>_34 + (|01>-|10>)_12 |10>_34 + (|01>+|10>)_12 |01>_34
        p[0b0000] = C::new(2.0, 0.0);
        p[0b1100] = C::new(1.0, 0.0);
        p[0b0110] = C::new(1.0, 0.0);
        p[0b1010] = C::new(-1.0, 0.0);
        p[0b0101] = C::new(1.0, 0.0);
        p[0b1001] = C::new(1.0, 0.0);
        normalize_ket(&mut p);
        canonical.push(("Jansma(1,1)", p));
    }

    println!("--- 1. Canonical 4-qubit states ---");
    for (name, psi) in &canonical {
        let rho = rho_123_from_ket(psi);
        let (tr, sdg, rank) = s_dg_q4(&rho);
        let (max_m, m_lbl) = max_merged_s_dg_q3(psi);
        let s1 = single_qubit_entropy(psi, 0);
        let s2 = single_qubit_entropy(psi, 1);
        let s3 = single_qubit_entropy(psi, 2);
        let s4 = single_qubit_entropy(psi, 3);
        println!(
            "{:14} | TrK={:.6} | S^DG={:.6} ({:.3} ln2) | rk={:2} | max_merged={:.6} ({}) | S1..4=({:.3},{:.3},{:.3},{:.3})",
            name, tr, sdg, sdg / LN_2, rank, max_m, m_lbl, s1/LN_2, s2/LN_2, s3/LN_2, s4/LN_2
        );
    }

    // 2. Random 4-qubit pure states: test party-merging, subadditivity, LOCC, min TrK
    let mut rng = Rng(0x2026_1228_0008_CAFE);
    let mut min_trk = 1e9f64;
    let mut merging_violations = 0usize;
    let mut max_merging_excess = -1e9f64;
    let mut subadd_s13_violations = 0usize;
    let mut max_sdg_over_sum_s = 0.0f64;
    let mut locc_proj_violations = [0usize; 4];
    let mut locc_max_excess = [-1e9f64; 4];
    let mut cptp_violations = [0usize; 3];
    let mut cptp_max_excess = [-1e9f64; 3];

    let n_pure = 200;
    for _ in 0..n_pure {
        let mut psi: Vec<C> = (0..16).map(|_| C::new(rng.gauss(), rng.gauss())).collect();
        normalize_ket(&mut psi);
        let rho = rho_123_from_ket(&psi);
        let (tr, sdg, _) = s_dg_q4(&rho);
        if tr < min_trk { min_trk = tr; }

        let (max_m, _) = max_merged_s_dg_q3(&psi);
        let excess = max_m - sdg;
        if excess > max_merging_excess { max_merging_excess = excess; }
        if excess > 1e-9 { merging_violations += 1; }

        let s1 = single_qubit_entropy(&psi, 0);
        let s2 = single_qubit_entropy(&psi, 1);
        let s3 = single_qubit_entropy(&psi, 2);
        let s4 = single_qubit_entropy(&psi, 3);
        if sdg > 0.5 * (s1 + s3) + 1e-9 { subadd_s13_violations += 1; }
        let ratio = sdg / (s1 + s2 + s3 + s4).max(1e-12);
        if ratio > max_sdg_over_sum_s { max_sdg_over_sum_s = ratio; }

        // Test local projective measurement (strong LOCC) on each party 0..4
        for p in 0..4 {
            let [k0, k1] = rand_kraus_pair(&mut rng);
            let mut psi0 = apply_single_qubit_ket(&psi, p, k0);
            let mut psi1 = apply_single_qubit_ket(&psi, p, k1);
            let p0: f64 = psi0.iter().map(|c| c.norm_sq()).sum();
            let p1: f64 = psi1.iter().map(|c| c.norm_sq()).sum();
            if p0 > 1e-9 && p1 > 1e-9 {
                normalize_ket(&mut psi0);
                normalize_ket(&mut psi1);
                let (_, s0, _) = s_dg_q4(&rho_123_from_ket(&psi0));
                let (_, s1v, _) = s_dg_q4(&rho_123_from_ket(&psi1));
                let avg = p0 * s0 + p1 * s1v;
                let ex = avg - sdg;
                if ex > locc_max_excess[p] { locc_max_excess[p] = ex; }
                if ex > 1e-8 { locc_proj_violations[p] += 1; }
            }
        }
        // Test local CPTP channel on parties 0,1,2 of rho_123
        for p in 0..3 {
            let ks = rand_kraus_pair(&mut rng);
            let rho_out = apply_local_channel_rho3(&rho, p, &ks);
            let (_, s_out, _) = s_dg_q4(&rho_out);
            let ex = s_out - sdg;
            if ex > cptp_max_excess[p] { cptp_max_excess[p] = ex; }
            if ex > 1e-8 { cptp_violations[p] += 1; }
        }
    }

    println!("\n--- 2. Random 4-qubit pure states (N={}) ---", n_pure);
    println!("min Tr(K) = {:.6e}", min_trk);
    println!("Party-merging violations (merged S^DG_3 > S^DG_4): {}/{} (max excess = {:.6})", merging_violations, n_pure, max_merging_excess);
    println!("S^DG > (S(A1)+S(A3))/2 violations: {}/{}", subadd_s13_violations, n_pure);
    println!("max S^DG / (S1+S2+S3+S4) = {:.6}", max_sdg_over_sum_s);
    for p in 0..4 {
        println!("Strong LOCC (local Kraus avg > S^DG) on A{}: {}/{} (max excess = {:.6})", p+1, locc_proj_violations[p], n_pure, locc_max_excess[p]);
    }
    for p in 0..3 {
        println!("Local CPTP on A{} (S^DG(E(rho)) > S^DG(rho)): {}/{} (max excess = {:.6})", p+1, cptp_violations[p], n_pure, cptp_max_excess[p]);
    }

    // 3. Test permutation symmetry of S^DG_4 across A1,A2,A3,A4 on Jansma(1,1)
    let (_, j_psi) = &canonical[7];
    let s_orig = s_dg_q4(&rho_123_from_ket(j_psi)).1;
    let s_swap13 = s_dg_q4(&rho_123_from_ket(&permute_ket4(j_psi, [2,1,0,3]))).1;
    let s_swap24 = s_dg_q4(&rho_123_from_ket(&permute_ket4(j_psi, [0,3,2,1]))).1;
    let s_swap12 = s_dg_q4(&rho_123_from_ket(&permute_ket4(j_psi, [1,0,2,3]))).1;
    println!("\n--- 3. Party-symmetry check on Jansma(1,1) ---");
    println!("orig={:.6}, swap(1,3)={:.6}, swap(2,4)={:.6}, swap(1,2)={:.6}", s_orig, s_swap13, s_swap24, s_swap12);

    // 4. Test concavity / convexity on mixtures of 2 random mixed states
    let mut concave_viol = 0usize;
    let mut convex_viol = 0usize;
    let mut min_trk_mixed = 1e9f64;
    for _ in 0..100 {
        let mut p1: Vec<C> = (0..16).map(|_| C::new(rng.gauss(), rng.gauss())).collect();
        let mut p2: Vec<C> = (0..16).map(|_| C::new(rng.gauss(), rng.gauss())).collect();
        normalize_ket(&mut p1);
        normalize_ket(&mut p2);
        let r1 = rho_123_from_ket(&p1);
        let r2 = rho_123_from_ket(&p2);
        let mut rm = vec![vec![C::default(); 8]; 8];
        for i in 0..8 { for j in 0..8 {
            rm[i][j] = r1[i][j].scale(0.5).add(r2[i][j].scale(0.5));
        }}
        let (t1, s1, _) = s_dg_q4(&r1);
        let (t2, s2, _) = s_dg_q4(&r2);
        let (tm, sm, _) = s_dg_q4(&rm);
        min_trk_mixed = min_trk_mixed.min(t1).min(t2).min(tm);
        if sm < 0.5*(s1+s2) - 1e-8 { concave_viol += 1; }
        if sm > 0.5*(s1+s2) + 1e-8 { convex_viol += 1; }
    }
    println!("\n--- 4. Mixed-state convexity/concavity (N=100) ---");
    println!("min Tr(K) mixed = {:.6e} | concavity viol = {}/100 | convexity viol = {}/100", min_trk_mixed, concave_viol, convex_viol);
}
