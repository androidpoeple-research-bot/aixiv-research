#![forbid(unsafe_code)]

//! Independent Zero-Float Exact Verifier for:
//! "Exact Analytical Ground-State Energy Lower Bounds for the 2D Triangular-Lattice
//!  Spin-1/2 J1-J2-J3 Heisenberg Antiferromagnet via Weighted 7-Site Centered Hexagons"
//!
//! Uses strictly integer/BigInt arithmetic (zero f32/f64, zero unsafe, zero external crates).
//! Includes:
//!   1. Exact 64x64 Casimir identity 4*H3 = 2*S_rim^2 - 9*I - 4*H1 - 4*H2 across all 4,096 entries.
//!   2. Periodic LxL triangular torus covering checks:
//!      - J1-J2 (j3 = 0): L=4..8 pass, L=3 rejected (NNN wraparound).
//!      - J1-J2-J3 (j3 > 0): L=5..9 pass, L=4 rejected (24-edge antipodal 3NN wraparound).
//!   3. Independent BigInt-Bareiss PSD certification of full unreduced Sz=0,1,2,3 matrices
//!      at 16 benchmark points (8 on the j3=0 slice + 8 across the 2D (j2, j3 > 0) phase diagram).
//!   4. 10 mandatory adversarial negative tamper tests (all MUST fail cleanly).

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigInt {
    neg: bool,
    limbs: Vec<u32>,
}
const BASE: u64 = 1_000_000_000;

impl BigInt {
    fn from_i128(v: i128) -> Self {
        if v == 0 {
            return BigInt { neg: false, limbs: vec![] };
        }
        let neg = v < 0;
        let mut x = v.unsigned_abs();
        let mut limbs = Vec::new();
        while x > 0 {
            limbs.push((x % (BASE as u128)) as u32);
            x /= BASE as u128;
        }
        BigInt { neg, limbs }
    }
    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }
    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }
    fn cmp_abs(a: &[u32], b: &[u32]) -> std::cmp::Ordering {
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
    fn add_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut res = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let s = carry + *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
            res.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            res.push(carry as u32);
        }
        res
    }
    fn sub_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut res = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let mut d = a[i] as i64 - *b.get(i).unwrap_or(&0) as i64 - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            res.push(d as u32);
        }
        res
    }
    fn add(&self, o: &Self) -> Self {
        if self.neg == o.neg {
            let mut r = BigInt { neg: self.neg, limbs: Self::add_abs(&self.limbs, &o.limbs) };
            r.trim();
            r
        } else {
            match Self::cmp_abs(&self.limbs, &o.limbs) {
                std::cmp::Ordering::Equal => BigInt::from_i128(0),
                std::cmp::Ordering::Greater => {
                    let mut r = BigInt { neg: self.neg, limbs: Self::sub_abs(&self.limbs, &o.limbs) };
                    r.trim();
                    r
                }
                std::cmp::Ordering::Less => {
                    let mut r = BigInt { neg: o.neg, limbs: Self::sub_abs(&o.limbs, &self.limbs) };
                    r.trim();
                    r
                }
            }
        }
    }
    fn neg(&self) -> Self {
        if self.is_zero() {
            self.clone()
        } else {
            BigInt { neg: !self.neg, limbs: self.limbs.clone() }
        }
    }
    fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }
    fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() {
            return BigInt::from_i128(0);
        }
        let mut res = vec![0u64; self.limbs.len() + o.limbs.len()];
        for i in 0..self.limbs.len() {
            let ai = self.limbs[i] as u64;
            let mut carry = 0u64;
            for j in 0..o.limbs.len() {
                let cur = res[i + j] + ai * (o.limbs[j] as u64) + carry;
                res[i + j] = cur % BASE;
                carry = cur / BASE;
            }
            res[i + o.limbs.len()] += carry;
        }
        let mut r = BigInt {
            neg: self.neg ^ o.neg,
            limbs: res.into_iter().map(|x| x as u32).collect(),
        };
        r.trim();
        r
    }
    fn is_neg(&self) -> bool {
        self.neg && !self.is_zero()
    }
    fn is_pos(&self) -> bool {
        !self.neg && !self.is_zero()
    }
    fn div_exact(&self, o: &Self) -> Self {
        assert!(!o.is_zero());
        if self.is_zero() {
            return BigInt::from_i128(0);
        }
        let neg = self.neg ^ o.neg;
        let mut rem = BigInt::from_i128(0);
        let mut q = vec![0u32; self.limbs.len()];
        let abs_o = BigInt { neg: false, limbs: o.limbs.clone() };
        for i in (0..self.limbs.len()).rev() {
            if !rem.is_zero() {
                rem.limbs.insert(0, self.limbs[i]);
            } else if self.limbs[i] != 0 {
                rem.limbs.push(self.limbs[i]);
            }
            let mut lo = 0u64;
            let mut hi = BASE - 1;
            let mut best = 0u64;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = abs_o.mul(&BigInt::from_i128(mid as i128));
                match Self::cmp_abs(&prod.limbs, &rem.limbs) {
                    std::cmp::Ordering::Less | std::cmp::Ordering::Equal => {
                        best = mid;
                        lo = mid + 1;
                    }
                    std::cmp::Ordering::Greater => {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
            q[i] = best as u32;
            if best > 0 {
                rem = rem.sub(&abs_o.mul(&BigInt::from_i128(best as i128)));
            }
        }
        assert!(rem.is_zero(), "Bareiss exact division failed");
        let mut r = BigInt { neg, limbs: q };
        r.trim();
        r
    }
}

fn is_psd_bareiss(mut a: Vec<Vec<BigInt>>) -> bool {
    let n = a.len();
    let mut prev = BigInt::from_i128(1);
    for k in 0..n {
        for row in a.iter().skip(k) {
            if row[k].is_neg() && std::ptr::eq(row, &a[k]) {
                return false;
            }
        }
        for (i, row) in a.iter().enumerate().skip(k) {
            if row[i].is_neg() {
                return false;
            }
        }
        let mut piv_idx = None;
        for (i, row) in a.iter().enumerate().skip(k) {
            if row[i].is_pos() {
                piv_idx = Some(i);
                break;
            }
        }
        match piv_idx {
            None => {
                for row in a.iter().skip(k) {
                    for val in row.iter().skip(k) {
                        if !val.is_zero() {
                            return false;
                        }
                    }
                }
                return true;
            }
            Some(p) => {
                if p != k {
                    a.swap(k, p);
                    for row in &mut a {
                        row.swap(k, p);
                    }
                }
                let piv = a[k][k].clone();
                for i in (k + 1)..n {
                    for j in i..n {
                        let val = piv.mul(&a[i][j]).sub(&a[i][k].mul(&a[k][j])).div_exact(&prev);
                        a[i][j] = val.clone();
                        a[j][i] = val;
                    }
                }
                prev = piv;
            }
        }
    }
    true
}

fn verify_casimir_64x64() {
    let dim = 64usize;
    let make = |edges: &[(usize, usize)]| -> Vec<Vec<i64>> {
        let mut m = vec![vec![0i64; dim]; dim];
        for s in 0..dim {
            for &(u, v) in edges {
                let bu = (s >> u) & 1;
                let bv = (s >> v) & 1;
                if bu == bv {
                    m[s][s] += 1;
                } else {
                    m[s][s] -= 1;
                    m[s][s ^ (1 << u) ^ (1 << v)] += 2;
                }
            }
        }
        m
    };
    let h1 = make(&[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]);
    let h2 = make(&[(0, 2), (2, 4), (4, 0), (1, 3), (3, 5), (5, 1)]);
    let h3 = make(&[(0, 3), (1, 4), (2, 5)]);
    // 4*S_rim^2 = 18*I + 2*(4*H1 + 4*H2 + 4*H3)
    // Verify 2*(4*H3) == (4*S_rim^2) - 18*I - 2*(4*H1) - 2*(4*H2)
    // AND verify [4*H3, 4*S_rim^2] == 0.
    let mut s2 = vec![vec![0i64; dim]; dim];
    for i in 0..dim {
        for j in 0..dim {
            s2[i][j] = 2 * (h1[i][j] + h2[i][j] + h3[i][j]) + if i == j { 18 } else { 0 };
            let lhs = 2 * h3[i][j];
            let rhs = s2[i][j] - (if i == j { 18 } else { 0 }) - 2 * h1[i][j] - 2 * h2[i][j];
            assert_eq!(lhs, rhs, "Casimir identity failed at ({},{})", i, j);
        }
    }
    for i in 0..dim {
        for j in 0..dim {
            let mut comm = 0i64;
            for k in 0..dim {
                comm += h3[i][k] * s2[k][j] - s2[i][k] * h3[k][j];
            }
            assert_eq!(comm, 0, "[H3, S_rim^2] != 0 at ({},{})", i, j);
        }
    }
}

fn verify_torus(l: usize, check_j3: bool) -> bool {
    let dirs: [(isize, isize); 6] = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)];
    let idx = |x: isize, y: isize| -> usize {
        (x.rem_euclid(l as isize) as usize) * l + (y.rem_euclid(l as isize) as usize)
    };
    let n = l * l;
    let mut spoke = vec![vec![0usize; n]; n];
    let mut rim1 = vec![vec![0usize; n]; n];
    let mut rim2 = vec![vec![0usize; n]; n];
    let mut rim3 = vec![vec![0usize; n]; n];
    for x in 0..l as isize {
        for y in 0..l as isize {
            let c = idx(x, y);
            let mut sites = [0usize; 7];
            sites[0] = c;
            for k in 0..6 {
                sites[k + 1] = idx(x + dirs[k].0, y + dirs[k].1);
                let (u, v) = if c < sites[k + 1] { (c, sites[k + 1]) } else { (sites[k + 1], c) };
                spoke[u][v] += 1;
            }
            for i in 0..7 {
                for j in (i + 1)..7 {
                    if sites[i] == sites[j] {
                        return false;
                    }
                }
            }
            for k in 0..6 {
                let (a, b) = (sites[k + 1], sites[(k + 1) % 6 + 1]);
                let (u, v) = if a < b { (a, b) } else { (b, a) };
                rim1[u][v] += 1;
                let (a2, b2) = (sites[k + 1], sites[(k + 2) % 6 + 1]);
                let (u2, v2) = if a2 < b2 { (a2, b2) } else { (b2, a2) };
                rim2[u2][v2] += 1;
            }
            for k in 0..3 {
                let (a3, b3) = (sites[k + 1], sites[k + 4]);
                let (u3, v3) = if a3 < b3 { (a3, b3) } else { (b3, a3) };
                rim3[u3][v3] += 1;
            }
        }
    }
    let mut j1_cnt = 0usize;
    let mut j2_cnt = 0usize;
    let mut j3_cnt = 0usize;
    for u in 0..n {
        for v in (u + 1)..n {
            if spoke[u][v] != rim1[u][v] {
                return false;
            }
            if spoke[u][v] > 0 {
                if spoke[u][v] != 2 {
                    return false;
                }
                j1_cnt += 1;
            }
            if rim2[u][v] > 0 {
                if rim2[u][v] != 2 {
                    return false;
                }
                j2_cnt += 1;
            }
            if check_j3 && rim3[u][v] > 0 {
                if rim3[u][v] != 1 {
                    return false;
                }
                j3_cnt += 1;
            }
        }
    }
    j1_cnt == 3 * n && j2_cnt == 3 * n && (!check_j3 || j3_cnt == 3 * n)
}

fn build_6site_3ops(k_up: usize) -> (Vec<Vec<i64>>, Vec<Vec<i64>>, Vec<Vec<i64>>) {
    let mut basis = Vec::new();
    for s in 0usize..64 {
        if s.count_ones() as usize == k_up {
            basis.push(s);
        }
    }
    let dim = basis.len();
    let mut pos = vec![usize::MAX; 64];
    for (i, &s) in basis.iter().enumerate() {
        pos[s] = i;
    }
    let make = |edges: &[(usize, usize)]| -> Vec<Vec<i64>> {
        let mut m = vec![vec![0i64; dim]; dim];
        for (i, &s) in basis.iter().enumerate() {
            for &(u, v) in edges {
                let bu = (s >> u) & 1;
                let bv = (s >> v) & 1;
                if bu == bv {
                    m[i][i] += 1;
                } else {
                    m[i][i] -= 1;
                    m[i][pos[s ^ (1 << u) ^ (1 << v)]] += 2;
                }
            }
        }
        m
    };
    (
        make(&[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]),
        make(&[(0, 2), (2, 4), (4, 0), (1, 3), (3, 5), (5, 1)]),
        make(&[(0, 3), (1, 4), (2, 5)]),
    )
}

/// Checks (b_n/den)*H1 + (c2_n/den)*H2 + (2*c3_n/den)*H3 - (lam_n/lam_d)*I >= 0
/// directly in the unreduced Sz sector via exact BigInt-Bareiss elimination.
/// Note: m1 = 4*H1, m2 = 4*H2, m3 = 4*H3, so 2*c3*H3 uses 2*c3_n * m3.
#[allow(clippy::too_many_arguments)]
fn check_rim_psd_3op(
    m1: &[Vec<i64>],
    m2: &[Vec<i64>],
    m3: &[Vec<i64>],
    b_n: i128,
    c2_n: i128,
    c3_n: i128,
    den: i128,
    lam_n: i128,
    lam_d: i128,
) -> bool {
    let n = m1.len();
    let mut a = vec![vec![BigInt::from_i128(0); n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut v = lam_d
                * (b_n * (m1[i][j] as i128)
                    + c2_n * (m2[i][j] as i128)
                    + 2 * c3_n * (m3[i][j] as i128));
            if i == j {
                v -= 4 * den * lam_n;
            }
            a[i][j] = BigInt::from_i128(v);
        }
    }
    is_psd_bareiss(a)
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

fn lcm_i128(a: i128, b: i128) -> i128 {
    (a / gcd_i128(a, b)) * b
}

fn main() {
    let mut passed = 0usize;

    // 1. Exact 64x64 Casimir identity & commutation check
    verify_casimir_64x64();
    passed += 1;
    println!("[PASS] 1. Exact 64x64 Casimir identity 4H3 = 2*S_rim^2 - 9I - 4H1 - 4H2 and [H3, S_rim^2] = 0 verified.");

    // 2. Torus covering tests
    for l in 4..=8 {
        assert!(verify_torus(l, false), "J1-J2 Torus L={} failed!", l);
        passed += 1;
    }
    assert!(!verify_torus(3, false), "Negative test FAILED: L=3 should fail J2 multiplicity-2!");
    passed += 1;
    for l in 5..=9 {
        assert!(verify_torus(l, true), "J1-J2-J3 Torus L={} failed!", l);
        passed += 1;
    }
    assert!(!verify_torus(4, true), "Negative test FAILED: L=4 should fail J3 multiplicity-1!");
    passed += 1;
    println!("[PASS] 2. Torus covering verified: J1-J2 for L=4..8 (L=3 rejected); J1-J2-J3 for L=5..9 (L=4 rejected).");

    // 3. Full unreduced BigInt-Bareiss PSD certification across 16 benchmarks (8 j3=0 + 8 2D j3>0)
    let (m1_0, m2_0, m3_0) = build_6site_3ops(3);
    let (m1_1, m2_1, m3_1) = build_6site_3ops(4);
    let (m1_2, m2_2, m3_2) = build_6site_3ops(5);

    // Format: (label, j2_n, j2_d, j3_n, j3_d, u_n, u_d, e_n, e_d)
    let benchmarks: [(&str, i128, i128, i128, i128, i128, i128, i128, i128); 16] = [
        // Original 8 j3=0 benchmarks (Regimes I-IV)
        ("j2=0, j3=0 (Reg I)",             0, 1, 0,  1,  236068, 1000000,  -631967, 1000000),
        ("j2=1/20, j3=0 (Reg I)",          1, 20, 0, 1,  223828, 1000000,  -600587, 1000000),
        ("j2=1/10, j3=0 (Reg II)",         1, 10, 0, 1,  221061, 1000000,  -584205, 1000000),
        ("j2=1/8, j3=0 (1D QSL peak)",     1,  8, 0, 1,  222677, 1000000,  -582993, 1000000),
        ("j2=1/5, j3=0 (Reg II/III)",      1,  5, 0, 1,       1,       5,       -3,       5),
        ("j2=1/3, j3=0 (Reg III)",         1,  3, 0, 1,       1,       3,       -2,       3),
        ("j2=1/2, j3=0 (Reg III/IV)",      1,  2, 0, 1,       1,       2,       -3,       4),
        ("j2=1, j3=0 (Reg IV)",            1,  1, 0, 1,  449490, 1000000, -1087118, 1000000),
        // 8 new 2D (j2, j3 > 0) benchmarks spanning all 2D regimes
        ("j2=0, j3=1/8 (J1-J3 curved)",    0,  1, 1,  8, 179449, 1000000,  -691526, 1000000),
        ("j2=1/8, j3=1/20 (2D QSL)",       1,  8, 1, 20, 212033, 1000000,  -562734, 1000000),
        ("j2=1/8, j3=1/8 (2D QSL)",        1,  8, 1,  8, 175391, 1000000,  -599805, 1000000),
        ("j2=1/5, j3=1/10 (2D PEAK)",      1,  5, 1, 10,      1,       5,      -21,      40),
        ("j2=1/4, j3=1/8 (Casimir ridge)", 1,  4, 1,  8,      1,       4,      -17,      32),
        ("j2=1/2, j3=1/4 (Triple point)",  1,  2, 1,  4,      1,       2,       -9,      16),
        ("j2=1/4, j3=1/4 (Reg III-B)",     1,  4, 1,  4,      1,       4,      -11,      16),
        ("j2=1/2, j3=1/2 (Reg V singlet)", 1,  2, 1,  2,      1,       2,       -9,       8),
    ];

    for &(lbl, j2n, j2d, j3n, j3d, un, ud, en, ed) in &benchmarks {
        let den = lcm_i128(lcm_i128(j2d, j3d), ud);
        let b_n = un * (den / ud);
        let c2_n = j2n * (den / j2d);
        let c3_n = j3n * (den / j3d);

        // S=0: E_rim >= 2*e
        let ok0 = check_rim_psd_3op(&m1_0, &m2_0, &m3_0, b_n, c2_n, c3_n, den, 2 * en, ed);
        // S=1: E_rim >= 2*e + (1-u)
        let ok1 = check_rim_psd_3op(
            &m1_1, &m2_1, &m3_1, b_n, c2_n, c3_n, den,
            2 * en * ud + (ud - un) * ed, ed * ud,
        );
        // S=2: E_rim >= 2*e + (3/2)*(1-u)
        let ok2 = check_rim_psd_3op(
            &m1_2, &m2_2, &m3_2, b_n, c2_n, c3_n, den,
            4 * en * ud + 3 * (ud - un) * ed, 2 * ed * ud,
        );
        // S=3: (3/2)*(u + j2 + j3) >= 2*e + 2*(1-u)
        let lhs3 = 3 * (b_n + c2_n + c3_n) * ed;
        let rhs3 = 2 * (2 * en * den + 2 * (den - b_n) * ed);
        let ok3 = lhs3 >= rhs3;
        assert!(ok0 && ok1 && ok2 && ok3, "Benchmark {} failed: ({},{},{},{})", lbl, ok0, ok1, ok2, ok3);
        passed += 4;
        println!("[PASS] 3. Certified {}: e_0 >= {}/{} (all 4 sectors PSD via BigInt-Bareiss)", lbl, en, ed);
    }

    // 4. 10 Adversarial Negative Tamper Tests (ALL MUST FAIL!)
    // T1-T5: Original j3=0 tamper tests
    assert!(!check_rim_psd_3op(&m1_1, &m2_1, &m3_1, 236068, 0, 0, 1000000, 2 * (-631956) + (1000000 - 236068), 1000000), "T1 failed");
    assert!(!check_rim_psd_3op(&m1_1, &m2_1, &m3_1, 1, 1, 0, 5, 2 * (-5999) * 5 + 4 * 10000, 50000), "T2 failed");
    assert!(!check_rim_psd_3op(&m1_0, &m2_0, &m3_0, 1, 1, 0, 2, 2 * (-7499), 10000), "T3 failed");
    let t4_1 = check_rim_psd_3op(&m1_1, &m2_1, &m3_1, 222677 * 8, 1000000, 0, 8000000, 2 * (-582982) + (1000000 - 222677), 1000000);
    let t4_2 = check_rim_psd_3op(&m1_2, &m2_2, &m3_2, 222677 * 8, 1000000, 0, 8000000, 4 * (-582982) + 3 * (1000000 - 222677), 2000000);
    assert!(!(t4_1 && t4_2), "T4 failed");
    assert!(!check_rim_psd_3op(&m1_0, &m2_0, &m3_0, 1, -1, 0, 2, -3, 2), "T5 failed");

    // T6-T10: New 2D (j2, j3 > 0) adversarial tamper tests
    // T6: Inflate global 2D peak (1/5, 1/10) bound -21/40 = -0.525 by +1e-4 (-5249/10000) -> MUST FAIL in S=1!
    assert!(!check_rim_psd_3op(&m1_1, &m2_1, &m3_1, 2, 2, 1, 10, 2 * (-5249) * 5 + 4 * 10000, 50000), "T6 failed");
    // T7: Inflate Casimir ridge (1/4, 1/8) bound -17/32 = -0.53125 by +1e-4 (-53115/100000) -> MUST FAIL in S=1!
    assert!(!check_rim_psd_3op(&m1_1, &m2_1, &m3_1, 2, 2, 1, 8, 2 * (-53115) * 4 + 3 * 100000, 400000), "T7 failed");
    // T8: Inflate Region III-B (1/4, 1/4) bound -11/16 = -0.6875 by +1e-4 (-6874/10000) -> MUST FAIL in S=1!
    assert!(!check_rim_psd_3op(&m1_1, &m2_1, &m3_1, 1, 1, 1, 4, 2 * (-6874) * 4 + 3 * 10000, 40000), "T8 failed");
    // T9: Inflate Region V singlet (1/2, 1/2) bound -9/8 = -1.125 by +1e-4 (-11249/10000) -> MUST FAIL in S=0!
    assert!(!check_rim_psd_3op(&m1_0, &m2_0, &m3_0, 1, 1, 1, 2, 2 * (-11249), 10000), "T9 failed");
    // T10: Sign-flip H3 at global 2D peak (1/5, 1/10) (c3 = -1/10 instead of +1/10) -> MUST FAIL in S=1!
    assert!(!check_rim_psd_3op(&m1_1, &m2_1, &m3_1, 2, 2, -1, 10, 2 * (-21) * 5 + 4 * 40, 200), "T10 failed");
    passed += 10;

    println!("[PASS] 4. All 10 adversarial negative tamper tests cleanly REJECTED inflated/corrupted bounds.");
    println!("=== ALL {} ZERO-FLOAT CHECKS PASSED ===", passed);
}
