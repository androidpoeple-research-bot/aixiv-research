#![forbid(unsafe_code)]

//! Zero-unsafe, zero-float exact verifier for:
//! "Parity Obstruction and Exact Transfer-Matrix Spectral Collapse for Dicyclic Multi-Entropy"
//! (Refuting Conjecture 4 of aiXiv:2612.09088 for every odd m >= 3).

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
struct GInt {
    re: i128,
    im: i128,
}

impl GInt {
    const ZERO: Self = Self { re: 0, im: 0 };
    const ONE: Self = Self { re: 1, im: 0 };

    const fn of(re: i128, im: i128) -> Self {
        Self { re, im }
    }
    const fn of_int(x: i128) -> Self {
        Self { re: x, im: 0 }
    }
    const fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }
    fn add(self, o: Self) -> Self {
        Self {
            re: self.re.checked_add(o.re).expect("GInt add re overflow"),
            im: self.im.checked_add(o.im).expect("GInt add im overflow"),
        }
    }
    fn mul(self, o: Self) -> Self {
        let r1 = self.re.checked_mul(o.re).expect("GInt mul overflow");
        let r2 = self.im.checked_mul(o.im).expect("GInt mul overflow");
        let i1 = self.re.checked_mul(o.im).expect("GInt mul overflow");
        let i2 = self.im.checked_mul(o.re).expect("GInt mul overflow");
        Self {
            re: r1.checked_sub(r2).expect("GInt mul sub overflow"),
            im: i1.checked_add(i2).expect("GInt mul add overflow"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigInt {
    neg: bool,
    limbs: Vec<u32>,
}

const BASE: u64 = 1_000_000_000;

impl BigInt {
    fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self {
                neg: false,
                limbs: vec![],
            };
        }
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % BASE) as u32);
            mag /= BASE;
        }
        Self { neg, limbs }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn is_neg(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    fn is_nonneg(&self) -> bool {
        !self.is_neg()
    }

    fn neg_val(&self) -> Self {
        let mut r = self.clone();
        if !r.limbs.is_empty() {
            r.neg = !r.neg;
        }
        r
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> std::cmp::Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        std::cmp::Ordering::Equal
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let s = av + bv + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut d = av - bv - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        out
    }

    fn add(&self, o: &Self) -> Self {
        let mut r = if self.neg == o.neg {
            Self {
                neg: self.neg,
                limbs: Self::add_mag(&self.limbs, &o.limbs),
            }
        } else {
            match Self::cmp_mag(&self.limbs, &o.limbs) {
                std::cmp::Ordering::Greater | std::cmp::Ordering::Equal => Self {
                    neg: self.neg,
                    limbs: Self::sub_mag(&self.limbs, &o.limbs),
                },
                std::cmp::Ordering::Less => Self {
                    neg: o.neg,
                    limbs: Self::sub_mag(&o.limbs, &self.limbs),
                },
            }
        };
        r.normalize();
        r
    }

    fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg_val())
    }

    fn mul(&self, o: &Self) -> Self {
        if self.limbs.is_empty() || o.limbs.is_empty() {
            return Self::from_i64(0);
        }
        let mut out = vec![0u64; self.limbs.len() + o.limbs.len()];
        for (i, &av) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &bv) in o.limbs.iter().enumerate() {
                let prod = (av as u64) * (bv as u64) + out[i + j] + carry;
                out[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            out[i + o.limbs.len()] += carry;
        }
        let mut r = Self {
            neg: self.neg ^ o.neg,
            limbs: out.into_iter().map(|x| x as u32).collect(),
        };
        r.normalize();
        r
    }

    fn pow_u32(&self, mut e: u32) -> Self {
        let mut res = Self::from_i64(1);
        let mut base = self.clone();
        while e > 0 {
            if e & 1 == 1 {
                res = res.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        res
    }

    fn ge(&self, o: &Self) -> bool {
        self.sub(o).is_nonneg()
    }
}

#[derive(Clone, Debug)]
struct Mat2Big {
    a: BigInt,
    b: BigInt,
    c: BigInt,
    d: BigInt,
}

impl Mat2Big {
    fn id() -> Self {
        Self {
            a: BigInt::from_i64(1),
            b: BigInt::from_i64(0),
            c: BigInt::from_i64(0),
            d: BigInt::from_i64(1),
        }
    }
    fn mul(&self, o: &Self) -> Self {
        Self {
            a: self.a.mul(&o.a).add(&self.b.mul(&o.c)),
            b: self.a.mul(&o.b).add(&self.b.mul(&o.d)),
            c: self.c.mul(&o.a).add(&self.d.mul(&o.c)),
            d: self.c.mul(&o.b).add(&self.d.mul(&o.d)),
        }
    }
    fn pow(&self, mut m: u32) -> Self {
        let mut res = Self::id();
        let mut base = self.clone();
        while m > 0 {
            if m & 1 == 1 {
                res = res.mul(&base);
            }
            m >>= 1;
            if m > 0 {
                base = base.mul(&base);
            }
        }
        res
    }
    fn trace(&self) -> BigInt {
        self.a.add(&self.d)
    }
}

fn p_val_big(m: u32, u: i64, v: i64, corrupt_bm_sign: bool) -> BigInt {
    let bu = BigInt::from_i64(u);
    let bv = BigInt::from_i64(v);
    let u2 = bu.mul(&bu);
    let v2 = bv.mul(&bv);
    let uv = bu.mul(&bv);
    let two = BigInt::from_i64(2);
    let two_uv = two.mul(&uv);

    let as_m = Mat2Big {
        a: u2.add(&v2),
        b: uv.clone(),
        c: two_uv.clone(),
        d: u2.clone(),
    };
    let aa_m = Mat2Big {
        a: u2.sub(&v2),
        b: uv.clone(),
        c: two_uv.neg_val(),
        d: u2.clone(),
    };
    let bp_m = Mat2Big {
        a: u2.neg_val(),
        b: uv.neg_val(),
        c: uv.neg_val(),
        d: u2.neg_val(),
    };
    let bm_m = Mat2Big {
        a: u2.neg_val(),
        b: uv.clone(),
        c: uv.neg_val(),
        d: u2.neg_val(),
    };

    let t_as = as_m.pow(m).trace();
    let t_aa = aa_m.pow(m).trace();
    let t_bp = two.mul(&bp_m.pow(m).trace());
    let t_bm = two.mul(&bm_m.pow(m).trace());
    if corrupt_bm_sign {
        t_as.add(&t_aa).add(&t_bp).add(&t_bm)
    } else {
        t_as.add(&t_aa).add(&t_bp).sub(&t_bm)
    }
}

fn build_transfer_l(d_a: usize, d_b: usize, rho: &[Vec<GInt>]) -> Vec<Vec<GInt>> {
    let dim4 = d_a * d_a * d_a * d_a;
    let slice_b = |a0: usize, a1: usize, b0: usize, b1: usize| -> GInt {
        rho[a0 * d_b + b0][a1 * d_b + b1]
    };
    let mut l_mat = vec![vec![GInt::ZERO; dim4]; dim4];
    for (i, row) in l_mat.iter_mut().enumerate() {
        let a0 = (i / (d_a * d_a * d_a)) % d_a;
        let a2 = (i / (d_a * d_a)) % d_a;
        let ap0 = (i / d_a) % d_a;
        let ap2 = i % d_a;
        for (j, cell) in row.iter_mut().enumerate() {
            let a1 = (j / (d_a * d_a * d_a)) % d_a;
            let a3 = (j / (d_a * d_a)) % d_a;
            let ap1 = (j / d_a) % d_a;
            let ap3 = j % d_a;
            let mut sum = GInt::ZERO;
            for b0 in 0..d_b {
                for b1 in 0..d_b {
                    let t1 = slice_b(a0, a1, b0, b1);
                    if t1 == GInt::ZERO {
                        continue;
                    }
                    for b2 in 0..d_b {
                        let t2 = slice_b(ap1, ap0, b1, b2);
                        if t2 == GInt::ZERO {
                            continue;
                        }
                        let t12 = t1.mul(t2);
                        for b3 in 0..d_b {
                            let t3 = slice_b(a2, a3, b2, b3);
                            if t3 == GInt::ZERO {
                                continue;
                            }
                            let t4 = slice_b(ap3, ap2, b3, b0);
                            if t4 == GInt::ZERO {
                                continue;
                            }
                            sum = sum.add(t12.mul(t3.mul(t4)));
                        }
                    }
                }
            }
            *cell = sum;
        }
    }
    l_mat
}

fn pi_swap_idx(d_a: usize, i: usize) -> usize {
    let a0 = (i / (d_a * d_a * d_a)) % d_a;
    let a2 = (i / (d_a * d_a)) % d_a;
    let ap0 = (i / d_a) % d_a;
    let ap2 = i % d_a;
    ((a2 * d_a + a0) * d_a + ap2) * d_a + ap0
}

fn p_conj_idx(d_a: usize, i: usize) -> usize {
    let a0 = (i / (d_a * d_a * d_a)) % d_a;
    let a2 = (i / (d_a * d_a)) % d_a;
    let ap0 = (i / d_a) % d_a;
    let ap2 = i % d_a;
    ((a0 * d_a + a2) * d_a + ap2) * d_a + ap0
}

fn mat_mul_gint(a: &[Vec<GInt>], b: &[Vec<GInt>]) -> Vec<Vec<GInt>> {
    let n = a.len();
    let mut c = vec![vec![GInt::ZERO; n]; n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i][k];
            if aik == GInt::ZERO {
                continue;
            }
            for j in 0..n {
                if b[k][j] != GInt::ZERO {
                    c[i][j] = c[i][j].add(aik.mul(b[k][j]));
                }
            }
        }
    }
    c
}

fn mat_pow_gint(a: &[Vec<GInt>], m: usize) -> Vec<Vec<GInt>> {
    let n = a.len();
    let mut res = vec![vec![GInt::ZERO; n]; n];
    for (i, row) in res.iter_mut().enumerate() {
        row[i] = GInt::ONE;
    }
    let mut base = a.to_vec();
    let mut e = m;
    while e > 0 {
        if e & 1 == 1 {
            res = mat_mul_gint(&res, &base);
        }
        e >>= 1;
        if e > 0 {
            base = mat_mul_gint(&base, &base);
        }
    }
    res
}

fn trace_pi_l_pow(d_a: usize, l_mat: &[Vec<GInt>], m: usize) -> GInt {
    let lm = mat_pow_gint(l_mat, m);
    let mut tr = GInt::ZERO;
    for i in 0..l_mat.len() {
        let j = pi_swap_idx(d_a, i);
        tr = tr.add(lm[j][i]);
    }
    tr
}

fn z_dic_direct(d_a: usize, d_b: usize, m: usize, rho: &[Vec<GInt>]) -> GInt {
    let n = 4 * m;
    let mut sigma_a = vec![0usize; n];
    let mut sigma_b = vec![0usize; n];
    for k in 0..(2 * m) {
        sigma_a[k] = (k + 1) % (2 * m);
        sigma_a[2 * m + k] = 2 * m + ((k + 1) % (2 * m));
        sigma_b[k] = 2 * m + ((2 * m - k) % (2 * m));
        sigma_b[2 * m + k] = (3 * m - k) % (2 * m);
    }
    for x in 0..n {
        let sb2 = sigma_b[sigma_b[x]];
        let mut sam = x;
        for _ in 0..m {
            sam = sigma_a[sam];
        }
        assert_eq!(sb2, sam, "Dic_m relation s^2 = r^m failed");
    }
    let mut b_cycles = Vec::new();
    let mut visited = vec![false; n];
    for start in 0..n {
        if !visited[start] {
            let mut cyc = Vec::new();
            let mut cur = start;
            while !visited[cur] {
                visited[cur] = true;
                cyc.push(cur);
                cur = sigma_b[cur];
            }
            assert_eq!(cyc.len(), 4);
            b_cycles.push(cyc);
        }
    }
    let total_a = d_a.pow(n as u32);
    let mut total = GInt::ZERO;
    let mut a_idx = vec![0usize; n];
    for mut code in 0..total_a {
        for slot in a_idx.iter_mut() {
            *slot = code % d_a;
            code /= d_a;
        }
        let mut prod = GInt::ONE;
        for cyc in &b_cycles {
            let mut cyc_sum = GInt::ZERO;
            for b0 in 0..d_b {
                for b1 in 0..d_b {
                    let e0 = rho[a_idx[cyc[0]] * d_b + b0][a_idx[sigma_a[cyc[0]]] * d_b + b1];
                    if e0 == GInt::ZERO {
                        continue;
                    }
                    for b2 in 0..d_b {
                        let e1 = rho[a_idx[cyc[1]] * d_b + b1][a_idx[sigma_a[cyc[1]]] * d_b + b2];
                        if e1 == GInt::ZERO {
                            continue;
                        }
                        let e01 = e0.mul(e1);
                        for b3 in 0..d_b {
                            let e2 =
                                rho[a_idx[cyc[2]] * d_b + b2][a_idx[sigma_a[cyc[2]]] * d_b + b3];
                            if e2 == GInt::ZERO {
                                continue;
                            }
                            let e3 =
                                rho[a_idx[cyc[3]] * d_b + b3][a_idx[sigma_a[cyc[3]]] * d_b + b0];
                            if e3 == GInt::ZERO {
                                continue;
                            }
                            cyc_sum = cyc_sum.add(e01.mul(e2.mul(e3)));
                        }
                    }
                }
            }
            prod = prod.mul(cyc_sum);
            if prod == GInt::ZERO {
                break;
            }
        }
        total = total.add(prod);
    }
    total
}

fn build_w(a: i128, b: i128, corrupt_w00: bool) -> Vec<Vec<GInt>> {
    let mut w = vec![vec![GInt::ZERO; 4]; 4];
    w[0][0] = GInt::of_int(if corrupt_w00 { a } else { -a });
    w[2][2] = GInt::of_int(a);
    w[0][3] = GInt::of_int(b);
    w[3][0] = GInt::of_int(b);
    w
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
    fn next_range(&mut self, lo: i128, hi: i128) -> i128 {
        let span = (hi - lo + 1) as u64;
        lo + (self.next_u64() % span) as i128
    }
}

fn rand_hermitian(rng: &mut Rng, dim: usize, bound: i128) -> Vec<Vec<GInt>> {
    let mut m = vec![vec![GInt::ZERO; dim]; dim];
    for i in 0..dim {
        m[i][i] = GInt::of_int(rng.next_range(-bound, bound));
        for j in (i + 1)..dim {
            let v = GInt::of(rng.next_range(-bound, bound), rng.next_range(-bound, bound));
            m[i][j] = v;
            m[j][i] = v.conj();
        }
    }
    m
}

fn rand_psd(rng: &mut Rng, dim: usize, bound: i128) -> Vec<Vec<GInt>> {
    let mut x = vec![vec![GInt::ZERO; dim]; dim];
    for row in x.iter_mut() {
        for cell in row.iter_mut() {
            *cell = GInt::of(rng.next_range(-bound, bound), rng.next_range(-bound, bound));
        }
    }
    let mut xdag = vec![vec![GInt::ZERO; dim]; dim];
    for i in 0..dim {
        for j in 0..dim {
            xdag[i][j] = x[j][i].conj();
        }
    }
    mat_mul_gint(&xdag, &x)
}

fn check_pseudo_hermitian(d_a: usize, l_mat: &[Vec<GInt>], corrupt_conj: bool) -> bool {
    let n = l_mat.len();
    for i in 0..n {
        for j in 0..n {
            let lhs = if corrupt_conj {
                l_mat[j][i]
            } else {
                l_mat[j][i].conj()
            };
            let rhs = l_mat[p_conj_idx(d_a, i)][p_conj_idx(d_a, j)];
            if lhs != rhs {
                return false;
            }
        }
    }
    true
}

fn check_comm_pi(d_a: usize, l_mat: &[Vec<GInt>], corrupt_pi: bool) -> bool {
    let n = l_mat.len();
    for i in 0..n {
        for j in 0..n {
            let pi_i = if corrupt_pi && i == 0 {
                1
            } else {
                pi_swap_idx(d_a, i)
            };
            let pi_j = if corrupt_pi && j == 0 {
                1
            } else {
                pi_swap_idx(d_a, j)
            };
            if l_mat[i][pi_j] != l_mat[pi_i][j] {
                return false;
            }
        }
    }
    true
}

fn main() {
    let mut rng = Rng(0x2026_1224_CAFE_BABEu64);

    // 1. Theorem 1
    for trial in 0..8 {
        let rho = rand_hermitian(&mut rng, 4, 2);
        let l_mat = build_transfer_l(2, 2, &rho);
        assert!(check_comm_pi(2, &l_mat, false), "T1 L*Pi=Pi*L failed");
        assert!(
            check_pseudo_hermitian(2, &l_mat, false),
            "T1 L^dag=P*L*P failed"
        );
        for m in 1..=3 {
            let z_tr = trace_pi_l_pow(2, &l_mat, m);
            let z_dir = z_dic_direct(2, 2, m, &rho);
            assert_eq!(z_tr, z_dir, "T1 Z_dic != Tr(Pi L^m) on trial {trial} m={m}");
            assert_eq!(z_tr.im, 0, "T1 Im(Z_dic) != 0");
        }
    }
    let rho_23 = rand_hermitian(&mut rng, 6, 1);
    let l_23 = build_transfer_l(2, 3, &rho_23);
    assert!(check_comm_pi(2, &l_23, false));
    assert!(check_pseudo_hermitian(2, &l_23, false));
    for m in 1..=2 {
        let z_tr = trace_pi_l_pow(2, &l_23, m);
        let z_dir = z_dic_direct(2, 3, m, &rho_23);
        assert_eq!(z_tr, z_dir);
        assert_eq!(z_tr.im, 0);
    }
    println!("[PASS] Theorem 1: 4-strand transfer matrix, Pi_swap commutation, P-pseudo-Hermiticity, reality.");

    // 2. Theorem 2A
    for a in -2i64..=2 {
        for b in -2i64..=2 {
            let w = build_w(a as i128, b as i128, false);
            let l_w = build_transfer_l(2, 2, &w);
            for m in 1u32..=6 {
                let z_tr = trace_pi_l_pow(2, &l_w, m as usize);
                assert_eq!(z_tr.im, 0);
                let p_big = p_val_big(m, a * a, b * b, false);
                assert_eq!(
                    BigInt::from_i64(z_tr.re as i64),
                    p_big,
                    "T2A mismatch at a={a}, b={b}, m={m}"
                );
            }
        }
    }
    println!("[PASS] Theorem 2A: Exact 2x2 four-block identity verified across (a,b) in [-2,2]^2, m=1..6.");

    // 3. Theorem 2B & 2C
    let w11 = build_w(1, 1, false);
    let z3_w11 = trace_pi_l_pow(2, &build_transfer_l(2, 2, &w11), 3);
    assert_eq!(z3_w11, GInt::of_int(-2));
    let w21 = build_w(2, 1, false);
    let l_w21 = build_transfer_l(2, 2, &w21);
    for m in [5usize, 7, 9] {
        let z = trace_pi_l_pow(2, &l_w21, m);
        assert!(z.im == 0 && z.re < 0, "W(2,1) not negative at m={m}");
    }
    for m in (3u32..=51).step_by(2) {
        let val = p_val_big(m, 3 * (m as i64), 4, false);
        assert!(val.is_neg(), "P_m(3m, 4) not negative at odd m={m}");
    }
    println!("[PASS] Theorem 2B & 2C: Z_Dic3(W(1,1)) = -2, W(2,1) < 0 (m=5,7,9), P_m(3m,4) < 0 for all odd m=3..51.");

    // 4. Theorem 3A & 3B
    for m in (2u32..=12).step_by(2) {
        for u in 0i64..=5 {
            for v in 0i64..=5 {
                let val = p_val_big(m, u, v, false);
                let lb = BigInt::from_i64(4).mul(&BigInt::from_i64(u * u).pow_u32(m));
                assert!(val.ge(&lb), "T3A lower bound failed at m={m}, u={u}, v={v}");
            }
        }
    }
    for a in 0i128..=5 {
        let w = build_w(a, 0, false);
        let z2 = trace_pi_l_pow(2, &build_transfer_l(2, 2, &w), 2);
        let tr_w4 = 2 * a.pow(4);
        assert_eq!(z2, GInt::of_int(tr_w4 * tr_w4));
    }
    println!("[PASS] Theorem 3A & 3B: Even-m lower bound P_{{2k}}(u,v) >= 4*u^(4k) and m=2 saturation verified.");

    // 5. Large-scale probes for D0 Derivative Conjectures
    let mut even_neg = 0usize;
    for _ in 0..2000 {
        let rho = rand_hermitian(&mut rng, 4, 2);
        let l_mat = build_transfer_l(2, 2, &rho);
        for m in [2usize, 4] {
            let z = trace_pi_l_pow(2, &l_mat, m);
            assert_eq!(z.im, 0);
            if z.re < 0 {
                even_neg += 1;
            }
        }
    }
    assert_eq!(even_neg, 0, "Unexpected negative even-m Hermitian value");

    let mut psd_neg = 0usize;
    for _ in 0..2000 {
        let rho = rand_psd(&mut rng, 4, 1);
        let l_mat = build_transfer_l(2, 2, &rho);
        for m in [3usize, 5] {
            let z = trace_pi_l_pow(2, &l_mat, m);
            assert_eq!(z.im, 0);
            if z.re < 0 {
                psd_neg += 1;
            }
        }
    }
    assert_eq!(psd_neg, 0, "Unexpected negative PSD value");
    println!("[PASS] Stress probes: 0/4000 even-m (m=2,4) Hermitian violations; 0/4000 odd-m (m=3,5) PSD violations.");

    // 6. Negative Tamper Tests (6/6)
    let mut tamper_caught = 0usize;
    let mut rho_cx = vec![vec![GInt::ZERO; 4]; 4];
    rho_cx[0][1] = GInt::of(1, 1);
    rho_cx[1][0] = GInt::of(1, -1);
    rho_cx[2][3] = GInt::of(0, 1);
    rho_cx[3][2] = GInt::of(0, -1);
    rho_cx[0][3] = GInt::of(1, 0);
    rho_cx[3][0] = GInt::of(1, 0);
    let l_cx = build_transfer_l(2, 2, &rho_cx);
    assert!(check_pseudo_hermitian(2, &l_cx, false));
    if !check_pseudo_hermitian(2, &l_cx, true) {
        tamper_caught += 1;
    }
    if !check_comm_pi(2, &l_cx, true) {
        tamper_caught += 1;
    }
    let p_bad = p_val_big(3, 1, 1, true);
    if p_bad != BigInt::from_i64(-2) {
        tamper_caught += 1;
    }
    let w_bad = build_w(1, 1, true);
    let z_bad = trace_pi_l_pow(2, &build_transfer_l(2, 2, &w_bad), 3);
    if z_bad.re >= 0 {
        tamper_caught += 1;
    }
    let mut rho_non_herm = rho_cx.clone();
    rho_non_herm[0][1] = GInt::of(1, 2); // break Hermiticity
    let l_non_herm = build_transfer_l(2, 2, &rho_non_herm);
    if !check_pseudo_hermitian(2, &l_non_herm, false) {
        tamper_caught += 1;
    }
    let w_sat_bad = build_w(2, 1, false); // inject off-diagonal b=1 into m=2 saturation witness
    let z2_sat_bad = trace_pi_l_pow(2, &build_transfer_l(2, 2, &w_sat_bad), 2);
    if z2_sat_bad.re != 4 * 2i128.pow(8) {
        tamper_caught += 1;
    }
    assert_eq!(tamper_caught, 6, "Expected 6/6 tamper tests caught");
    println!("[PASS] Negative tamper suite: {tamper_caught}/6 corruptions caught.");
}
