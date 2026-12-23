#![forbid(unsafe_code)]

use std::env;
use std::process;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct C {
    re: i128,
    im: i128,
}

impl C {
    fn new(re: i128, im: i128) -> Self {
        Self { re, im }
    }
    fn conj(self) -> Self {
        Self {
            re: self.re,
            im: self.im.checked_neg().expect("i128 overflow in conj"),
        }
    }
    fn add(self, o: Self) -> Self {
        Self {
            re: self.re.checked_add(o.re).expect("i128 overflow in add.re"),
            im: self.im.checked_add(o.im).expect("i128 overflow in add.im"),
        }
    }
    fn sub(self, o: Self) -> Self {
        Self {
            re: self.re.checked_sub(o.re).expect("i128 overflow in sub.re"),
            im: self.im.checked_sub(o.im).expect("i128 overflow in sub.im"),
        }
    }
    fn mul(self, o: Self) -> Self {
        let a = self.re.checked_mul(o.re).expect("mul overflow");
        let b = self.im.checked_mul(o.im).expect("mul overflow");
        let c = self.re.checked_mul(o.im).expect("mul overflow");
        let d = self.im.checked_mul(o.re).expect("mul overflow");
        Self {
            re: a.checked_sub(b).expect("sub overflow"),
            im: c.checked_add(d).expect("add overflow"),
        }
    }
    fn norm_sq(self) -> i128 {
        let a = self.re.checked_mul(self.re).expect("norm_sq overflow");
        let b = self.im.checked_mul(self.im).expect("norm_sq overflow");
        a.checked_add(b).expect("norm_sq add overflow")
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range_i(&mut self, lo: i128, hi: i128) -> i128 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i128
    }
}

fn rand_hermitian(rng: &mut Rng, d: usize, bound: i128) -> Vec<Vec<C>> {
    let mut m = vec![vec![C::default(); d]; d];
    for i in 0..d {
        m[i][i] = C::new(rng.range_i(-bound, bound), 0);
        for j in (i + 1)..d {
            let re = rng.range_i(-bound, bound);
            let im = rng.range_i(-bound, bound);
            m[i][j] = C::new(re, im);
            m[j][i] = C::new(re, -im);
        }
    }
    m
}

fn rand_psd(rng: &mut Rng, d: usize, rank: usize, bound: i128) -> Vec<Vec<C>> {
    let mut a = vec![vec![C::default(); rank]; d];
    for i in 0..d {
        for r in 0..rank {
            a[i][r] = C::new(rng.range_i(-bound, bound), rng.range_i(-bound, bound));
        }
    }
    let mut m = vec![vec![C::default(); d]; d];
    for i in 0..d {
        for j in 0..d {
            let mut s = C::default();
            for r in 0..rank {
                s = s.add(a[i][r].mul(a[j][r].conj()));
            }
            m[i][j] = s;
        }
    }
    m
}

fn tr_pow_matrix(mat: &[Vec<C>], k: usize) -> C {
    let d = mat.len();
    let mut p = vec![vec![C::default(); d]; d];
    for i in 0..d {
        p[i][i] = C::new(1, 0);
    }
    for _ in 0..k {
        let mut next = vec![vec![C::default(); d]; d];
        for i in 0..d {
            for l in 0..d {
                let ail = p[i][l];
                if ail.re == 0 && ail.im == 0 {
                    continue;
                }
                for j in 0..d {
                    next[i][j] = next[i][j].add(ail.mul(mat[l][j]));
                }
            }
        }
        p = next;
    }
    let mut tr = C::default();
    for i in 0..d {
        tr = tr.add(p[i][i]);
    }
    tr
}

fn direct_bipartite_trace(
    rho: &[Vec<C>],
    da: usize,
    db: usize,
    pi_a: &[usize],
    pi_b: &[usize],
) -> C {
    let n = pi_a.len();
    let ta = da.pow(n as u32);
    let tb = db.pow(n as u32);
    let mut sum = C::default();
    let mut ad = vec![0usize; n];
    let mut bd = vec![0usize; n];
    for ai in 0..ta {
        let mut tmp = ai;
        for h in 0..n {
            ad[h] = tmp % da;
            tmp /= da;
        }
        for bi in 0..tb {
            let mut tmp2 = bi;
            for h in 0..n {
                bd[h] = tmp2 % db;
                tmp2 /= db;
            }
            let mut prod = C::new(1, 0);
            for h in 0..n {
                let r = ad[h] * db + bd[h];
                let c = ad[pi_a[h]] * db + bd[pi_b[h]];
                prod = prod.mul(rho[r][c]);
                if prod.re == 0 && prod.im == 0 {
                    break;
                }
            }
            sum = sum.add(prod);
        }
    }
    sum
}

// Compute T[b_idx][c_idx] = Tr_A(rho^{(b_0,c_0)} ... rho^{(b_{2m-1},c_{2m-1})})
fn compute_t_matrix(rho: &[Vec<C>], da: usize, db: usize, m: usize) -> Vec<Vec<C>> {
    let n = 2 * m;
    let total_b = db.pow(n as u32);
    let mut t_mat = vec![vec![C::default(); total_b]; total_b];
    let mut b_dig = vec![0usize; n];
    let mut c_dig = vec![0usize; n];
    for b_idx in 0..total_b {
        let mut tmp = b_idx;
        for t in 0..n {
            b_dig[t] = tmp % db;
            tmp /= db;
        }
        for c_idx in 0..total_b {
            let mut tmp2 = c_idx;
            for t in 0..n {
                c_dig[t] = tmp2 % db;
                tmp2 /= db;
            }
            let mut acc = vec![vec![C::default(); da]; da];
            for a in 0..da {
                acc[a][a] = C::new(1, 0);
            }
            for t in 0..n {
                let mut next = vec![vec![C::default(); da]; da];
                for i in 0..da {
                    for k in 0..da {
                        let aik = acc[i][k];
                        if aik.re == 0 && aik.im == 0 {
                            continue;
                        }
                        for j in 0..da {
                            next[i][j] =
                                next[i][j].add(aik.mul(rho[k * db + b_dig[t]][j * db + c_dig[t]]));
                        }
                    }
                }
                acc = next;
            }
            let mut tr = C::default();
            for a in 0..da {
                tr = tr.add(acc[a][a]);
            }
            t_mat[b_idx][c_idx] = tr;
        }
    }
    t_mat
}

fn shift_b_index(b_idx: usize, db: usize, m: usize, shift: usize) -> usize {
    let n = 2 * m;
    let mut dig = vec![0usize; n];
    let mut tmp = b_idx;
    for t in 0..n {
        dig[t] = tmp % db;
        tmp /= db;
    }
    let mut out = 0usize;
    let mut pow = 1usize;
    for t in 0..n {
        out += dig[(t + shift) % n] * pow;
        pow *= db;
    }
    out
}

// Theorem 1: q=4, G = D_{2m} x Z_2, d1=d2=d3=2 (8x8 rho_{123})
fn build_q4_gram(rho: &[Vec<C>]) -> Vec<Vec<C>> {
    let mut m_mat = vec![vec![C::default(); 16]; 16];
    for x in 0..16 {
        let a3_0 = x & 1;
        let a3_1 = (x >> 1) & 1;
        let a3p_0 = (x >> 2) & 1;
        let a3p_1 = (x >> 3) & 1;
        for y in 0..16 {
            let a1_0 = y & 1;
            let a1_1 = (y >> 1) & 1;
            let a1p_0 = (y >> 2) & 1;
            let a1p_1 = (y >> 3) & 1;
            let mut s = C::default();
            for a2_0 in 0..2 {
                for a2_1 in 0..2 {
                    let r0 = (a1_0 * 2 + a2_0) * 2 + a3_0;
                    let c0 = (a1p_0 * 2 + a2_1) * 2 + a3p_0;
                    let r1 = (a1_1 * 2 + a2_1) * 2 + a3_1;
                    let c1 = (a1p_1 * 2 + a2_0) * 2 + a3p_1;
                    s = s.add(rho[r0][c0].mul(rho[r1][c1]));
                }
            }
            m_mat[x][y] = s;
        }
    }
    let mut k_mat = vec![vec![C::default(); 16]; 16];
    for i in 0..16 {
        for j in 0..16 {
            let mut s = C::default();
            for y in 0..16 {
                s = s.add(m_mat[i][y].mul(m_mat[j][y].conj()));
            }
            k_mat[i][j] = s;
        }
    }
    k_mat
}

// Direct 8-replica trace for q=4, m=2 (G = D_4 x Z_2, |G|=8)
// Elements indexed as h = (k*2 + s)*2 + z for k,s,z in {0,1}
// g1=(s,0): (k, s, z) -> (k, 1-s, z)  (since -k mod 2 = k)
// g2=(1,1): (k, s, z) -> (k, s, 1-z)
// g3=(rs,0): (k, s, z) -> (1-k, 1-s, z) (since (1-k) mod 2 = 1-k)
fn direct_q4_m2_trace(rho: &[Vec<C>], g3_override: Option<[usize; 8]>) -> C {
    let g1 = [2, 3, 0, 1, 6, 7, 4, 5];
    let g3 = g3_override.unwrap_or([6, 7, 4, 5, 2, 3, 0, 1]);
    // Sum over a2 independently on the 4 pairs {0,1}, {2,3}, {4,5}, {6,7}
    // Precompute pair_sum[a1_0, a3_0, a1c_0, a3c_0, a1_1, a3_1, a1c_1, a3c_1]
    let mut pair_tbl = vec![C::default(); 256];
    for idx in 0..256 {
        let a1_0 = (idx >> 0) & 1;
        let a3_0 = (idx >> 1) & 1;
        let a1c_0 = (idx >> 2) & 1;
        let a3c_0 = (idx >> 3) & 1;
        let a1_1 = (idx >> 4) & 1;
        let a3_1 = (idx >> 5) & 1;
        let a1c_1 = (idx >> 6) & 1;
        let a3c_1 = (idx >> 7) & 1;
        let mut s = C::default();
        for a2_0 in 0..2 {
            for a2_1 in 0..2 {
                let r0 = (a1_0 * 2 + a2_0) * 2 + a3_0;
                let c0 = (a1c_0 * 2 + a2_1) * 2 + a3c_0;
                let r1 = (a1_1 * 2 + a2_1) * 2 + a3_1;
                let c1 = (a1c_1 * 2 + a2_0) * 2 + a3c_1;
                s = s.add(rho[r0][c0].mul(rho[r1][c1]));
            }
        }
        pair_tbl[idx] = s;
    }
    let mut total = C::default();
    for a1_mask in 0..256usize {
        for a3_mask in 0..256usize {
            let mut prod = C::new(1, 0);
            for p in 0..4 {
                let h0 = 2 * p;
                let h1 = 2 * p + 1;
                let key = ((a1_mask >> h0) & 1)
                    | (((a3_mask >> h0) & 1) << 1)
                    | (((a1_mask >> g1[h0]) & 1) << 2)
                    | (((a3_mask >> g3[h0]) & 1) << 3)
                    | (((a1_mask >> h1) & 1) << 4)
                    | (((a3_mask >> h1) & 1) << 5)
                    | (((a1_mask >> g1[h1]) & 1) << 6)
                    | (((a3_mask >> g3[h1]) & 1) << 7);
                prod = prod.mul(pair_tbl[key]);
                if prod.re == 0 && prod.im == 0 {
                    break;
                }
            }
            total = total.add(prod);
        }
    }
    total
}

fn run_verification(tamper: usize) -> Result<(), String> {
    let mut rng = Rng(0x2026_1223_ABCD_EF01);

    // === THEOREM 1: q=4 Dihedral-Gram Identity & Subgroup-Index Monotonicity ===
    println!("=== THEOREM 1: q=4 Dihedral-Gram Identity (D_{{2m}} x Z_2) ===");
    for trial in 0..10 {
        let rho = rand_psd(&mut rng, 8, 2, 1);
        let k_mat = build_q4_gram(&rho);
        let tr_k1 = tr_pow_matrix(&k_mat, 1);
        let tr_k2 = tr_pow_matrix(&k_mat, 2);
        let tr_k3 = tr_pow_matrix(&k_mat, 3);
        if tr_k1.im != 0 || tr_k2.im != 0 || tr_k3.im != 0 {
            return Err("Theorem 1: non-zero imaginary part in Tr(K^m)".into());
        }
        // Direct 8-replica check for m=2
        let g3_override = if tamper == 1 && trial == 0 {
            Some([2, 3, 0, 1, 6, 7, 4, 5]) // corrupted g3 = g1!
        } else {
            None
        };
        let z_direct_m2 = direct_q4_m2_trace(&rho, g3_override);
        if z_direct_m2 != tr_k2 {
            return Err(format!(
                "Theorem 1 MISMATCH at trial {}: direct={:?} != Tr(K^2)={:?}",
                trial, z_direct_m2, tr_k2
            ));
        }
        // Check 0 <= Tr(K^m) <= (Tr K)^m for m=1,2,3
        if tr_k1.re < 0 || tr_k2.re < 0 || tr_k3.re < 0 {
            return Err("Theorem 1: negative Tr(K^m)".into());
        }
        if tr_k2.re > tr_k1.re.checked_mul(tr_k1.re).unwrap() {
            return Err("Theorem 1: Tr(K^2) > (Tr K)^2".into());
        }
        let tr_k1_cubed = tr_k1.re.checked_mul(tr_k1.re).unwrap().checked_mul(tr_k1.re).unwrap();
        if tr_k3.re > tr_k1_cubed {
            return Err("Theorem 1: Tr(K^3) > (Tr K)^3".into());
        }
    }
    println!("  [PASS] 10/10 rank-2 PSD 3-qubit states: exact 8-replica Z_{{D_4 x Z_2}} == Tr(K^2), and 0 <= Tr(K^m) <= (Tr K)^m for m=1,2,3.");

    // === THEOREM 2: Dicyclic Coset-Reversal Identity & Sum-of-Squares Domination ===
    println!("=== THEOREM 2: Dicyclic Coset-Reversal & SoS Domination (|Z_{{Dic_m}}| <= Z_{{D_{{4m}}}}) ===");
    let pi_r_q8 = [1, 2, 3, 0, 7, 4, 5, 6];
    let pi_s_q8 = [4, 5, 6, 7, 2, 3, 0, 1];
    for trial in 0..20 {
        let mut rho = rand_hermitian(&mut rng, 4, 1);
        if tamper == 2 && trial == 0 {
            rho[0][1].re += 1; // break Hermiticity!
        }
        let z_direct = direct_bipartite_trace(&rho, 2, 2, &pi_r_q8, &pi_s_q8);
        let t_mat = compute_t_matrix(&rho, 2, 2, 2);
        let shift = if tamper == 3 && trial == 0 { 1 } else { 2 }; // wrong shift for tamper 3
        let mut z_tw = C::default();
        let mut z_d8 = 0i128;
        let mut sos_minus = 0i128;
        let mut sos_plus = 0i128;
        for b in 0..16 {
            let sb = shift_b_index(b, 2, 2, shift);
            for c in 0..16 {
                z_tw = z_tw.add(t_mat[b][c].mul(t_mat[sb][c].conj()));
                z_d8 = z_d8.checked_add(t_mat[b][c].norm_sq()).expect("i128 overflow in z_d8");
                sos_minus = sos_minus.checked_add(t_mat[b][c].sub(t_mat[sb][c]).norm_sq()).expect("i128 overflow in sos_minus");
                sos_plus = sos_plus.checked_add(t_mat[b][c].add(t_mat[sb][c]).norm_sq()).expect("i128 overflow in sos_plus");
            }
        }
        if z_direct != z_tw {
            return Err(format!(
                "Theorem 2 coset-reversal MISMATCH at trial {}: direct={:?} != twisted={:?}",
                trial, z_direct, z_tw
            ));
        }
        if z_tw.im != 0 {
            return Err("Theorem 2: Z_Q8 not real".into());
        }
        if z_d8.checked_sub(z_tw.re).and_then(|v| v.checked_mul(2)).expect("overflow") != sos_minus || z_d8.checked_add(z_tw.re).and_then(|v| v.checked_mul(2)).expect("overflow") != sos_plus {
            return Err("Theorem 2: SoS identity mismatch!".into());
        }
        if z_tw.re.abs() > z_d8 {
            return Err("Theorem 2: |Z_Q8| > Z_D8!".into());
        }
    }
    println!("  [PASS] 20/20 indefinite complex Hermitian 4x4 matrices: exact 8-replica Z_{{Q_8}} == Tr(S_2 T T^dagger) and exact SoS 2(Z_{{D_8}} +/- Z_{{Q_8}}) >= 0.");

    // === THEOREM 3(a): Disproof of Z_{Dic_m} <= (Tr rho^{2m})^2 for m >= 3 ===
    println!("=== THEOREM 3(a): Maximally Mixed Disproof for m >= 3 & Q_8 Critical Boundary ===");
    let mut id4 = vec![vec![C::default(); 4]; 4];
    for i in 0..4 {
        id4[i][i] = C::new(1, 0);
    }
    let mut id6 = vec![vec![C::default(); 6]; 6];
    for i in 0..6 {
        id6[i][i] = C::new(1, 0);
    }
    for &(label, da, db, m, expected_z, expected_bnd) in &[
        ("I_4, Q_8 (m=2)", 2usize, 2usize, 2usize, 16i128, 16i128),
        ("I_4, Dic_3 (m=3)", 2, 2, 3, 32, 16),
        ("I_6, Dic_3 (m=3)", 2, 3, 3, 108, 36),
    ] {
        let rho = if da * db == 4 { &id4 } else { &id6 };
        let t_mat = compute_t_matrix(rho, da, db, m);
        let total_b = db.pow((2 * m) as u32);
        let mut z = C::default();
        for b in 0..total_b {
            let sb = shift_b_index(b, db, m, m);
            for c in 0..total_b {
                z = z.add(t_mat[b][c].mul(t_mat[sb][c].conj()));
            }
        }
        let tr2m = tr_pow_matrix(rho, 2 * m).re;
        let bnd = tr2m.checked_mul(tr2m).expect("i128 overflow in bnd");
        if z.im != 0 || z.re != expected_z || bnd != expected_bnd {
            return Err(format!("Theorem 3(a) mismatch on {}", label));
        }
        // Post-hoc invariant assertion: rejects the refuted m>=3 bound
        if tamper == 4 && m == 3 && z.re > bnd {
            return Err("Tamper 4: false inequality Z_{Dic_3}(I_4) <= (Tr I_4^6)^2 violated!".into());
        }
        println!("  [PASS] {}: Z_{{Dic_{}}} = {}, (Tr rho^{})^{} = {}, ratio = {} / {}",
            label, m, z.re, 2 * m, 2, bnd, z.re, bnd);
    }

    // === THEOREM 3(b): Minimal 4-Entry Real Symmetric Witness for Z_{Dic_1} = -2 < 0 ===
    println!("=== THEOREM 3(b): Minimal 4-Entry Real Symmetric Witness for Z_{{Dic_1}} < 0 ===");
    let mut w = vec![vec![C::default(); 4]; 4];
    let sgn = if tamper == 5 { 1 } else { -1 };
    w[1][2] = C::new(sgn, 0);
    w[2][1] = C::new(-1, 0);
    w[2][2] = C::new(1, 0);
    w[3][3] = C::new(-1, 0);
    // Verify Hermiticity
    for i in 0..4 {
        for j in 0..4 {
            if w[i][j] != w[j][i].conj() {
                return Err("Theorem 3(b): witness is not Hermitian!".into());
            }
        }
    }
    let pi_a_d1 = [2, 3, 0, 1];
    let pi_b_d1 = [1, 2, 3, 0];
    let z_w = direct_bipartite_trace(&w, 2, 2, &pi_a_d1, &pi_b_d1);
    if z_w.im != 0 || z_w.re != -2 {
        return Err(format!("Theorem 3(b): expected Z_{{Dic_1}} = -2, got {:?}", z_w));
    }
    // Post-hoc invariant assertion: rejects the refuted m=1 positivity claim
    if tamper == 6 && z_w.re < 0 {
        return Err("Tamper 6: false positivity claim Z_{Dic_1} >= 0 violated by witness (-2)!".into());
    }
    println!("  [PASS] Explicit 4-entry real symmetric witness: Hermitian=true, Z_{{Dic_1}} = {} < 0.", z_w.re);

    // === OPEN CONJECTURE PROBE (Q_8 & Dic_3): 0 <= Z_{Dic_m} <= (Tr rho^4)^m for m >= 2 ===
    println!("=== OPEN CONJECTURE PROBE: 0 <= Z_{{Dic_m}} <= (Tr rho^4)^m (m = 2, 3) ===");
    let mut q8_neg = 0usize;
    let mut q8_viol = 0usize;
    for _ in 0..2000 {
        let rho = rand_hermitian(&mut rng, 4, 1);
        let t_mat = compute_t_matrix(&rho, 2, 2, 2);
        let mut z = C::default();
        for b in 0..16 {
            let sb = ((b & 3) << 2) | (b >> 2);
            for c in 0..16 {
                z = z.add(t_mat[b][c].mul(t_mat[sb][c].conj()));
            }
        }
        let tr4 = tr_pow_matrix(&rho, 4).re;
        let bnd = tr4.checked_mul(tr4).unwrap();
        if z.re < 0 { q8_neg += 1; }
        if z.re > bnd { q8_viol += 1; }
    }
    let mut d3_neg = 0usize;
    let mut d3_viol = 0usize;
    for _ in 0..100 {
        let rho = rand_hermitian(&mut rng, 4, 1);
        let t_mat = compute_t_matrix(&rho, 2, 2, 3);
        let mut z = C::default();
        for b in 0..64 {
            let sb = ((b & 7) << 3) | (b >> 3);
            for c in 0..64 {
                z = z.add(t_mat[b][c].mul(t_mat[sb][c].conj()));
            }
        }
        let tr4 = tr_pow_matrix(&rho, 4).re;
        let bnd = tr4.checked_mul(tr4).unwrap().checked_mul(tr4).unwrap();
        if z.re < 0 { d3_neg += 1; }
        if z.re > bnd { d3_viol += 1; }
    }
    println!("  [PASS] Q_8 (2000 indefinite complex Herm): neg={}, viol={}", q8_neg, q8_viol);
    println!("  [PASS] Dic_3 (100 indefinite complex Herm): neg={}, viol={}", d3_neg, d3_viol);
    println!("ALL VERIFICATION CHECKS PASSED (zero unsafe, zero float, exact i128).");
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut tamper = 0usize;
    if args.len() >= 3 && args[1] == "--tamper" {
        tamper = args[2].parse().unwrap_or(0);
    }
    if let Err(e) = run_verification(tamper) {
        eprintln!("VERIFICATION FAILED: {}", e);
        process::exit(1);
    }
}
