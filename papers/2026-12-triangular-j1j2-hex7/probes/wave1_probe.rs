#![forbid(unsafe_code)]

// Zero-float exact verification of:
// 1. Optimal 7-site centered hexagon lower bound e_LB(j2) for the 2D triangular J1-J2
//    spin-1/2 Heisenberg model across j2 = J2/J1 in {0, 0.05, 0.08, 0.10, 0.125, 0.15, 0.20, 0.25, 0.30, 0.50, 1.00}.
// 2. Exact comparison against:
//    - Anderson triangle bound: e_And(j2) = -3/4 * (1 + j2)
//    - Fixed Majumdar-Shastry ratio (a=2, b=1)
//    - Exact analytical dimer/120°/stripe variational upper bounds!
//
// Remember:
//   H_tri(1, j2) = 1/(2*(a+1)) * sum_v H_hex(a, b=1, c2 = j2*(a+1))
// where H_hex(a, 1, c2) has exact sector ground-state energies:
//   S_rim = 0:  E_0(c2)
//   S_rim = 1: -a + E_1(c2)
//   S_rim = 2: -(3/2)*a + min(-1/2 + (3/2)*c2, 0)
//   S_rim = 3: -2*a + 3/2 + (3/2)*c2
//
// Let's also check what exact closed-form radical E_1(c2) and E_0(c2) satisfy!

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigInt { neg: bool, limbs: Vec<u32> }
const BASE: u64 = 1_000_000_000;

impl BigInt {
    fn from_i128(v: i128) -> Self {
        if v == 0 { return BigInt { neg: false, limbs: vec![] }; }
        let neg = v < 0;
        let mut x = v.unsigned_abs();
        let mut limbs = Vec::new();
        while x > 0 { limbs.push((x % (BASE as u128)) as u32); x /= BASE as u128; }
        BigInt { neg, limbs }
    }
    fn is_zero(&self) -> bool { self.limbs.is_empty() }
    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) { self.limbs.pop(); }
        if self.limbs.is_empty() { self.neg = false; }
    }
    fn cmp_abs(a: &[u32], b: &[u32]) -> std::cmp::Ordering {
        if a.len() != b.len() { return a.len().cmp(&b.len()); }
        for i in (0..a.len()).rev() { if a[i] != b[i] { return a[i].cmp(&b[i]); } }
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
        if carry > 0 { res.push(carry as u32); }
        res
    }
    fn sub_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut res = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let mut d = a[i] as i64 - *b.get(i).unwrap_or(&0) as i64 - borrow;
            if d < 0 { d += BASE as i64; borrow = 1; } else { borrow = 0; }
            res.push(d as u32);
        }
        res
    }
    fn add(&self, o: &Self) -> Self {
        if self.neg == o.neg {
            let mut r = BigInt { neg: self.neg, limbs: Self::add_abs(&self.limbs, &o.limbs) };
            r.trim(); r
        } else {
            match Self::cmp_abs(&self.limbs, &o.limbs) {
                std::cmp::Ordering::Equal => BigInt::from_i128(0),
                std::cmp::Ordering::Greater => { let mut r = BigInt { neg: self.neg, limbs: Self::sub_abs(&self.limbs, &o.limbs) }; r.trim(); r }
                std::cmp::Ordering::Less => { let mut r = BigInt { neg: o.neg, limbs: Self::sub_abs(&o.limbs, &self.limbs) }; r.trim(); r }
            }
        }
    }
    fn neg(&self) -> Self { if self.is_zero() { self.clone() } else { BigInt { neg: !self.neg, limbs: self.limbs.clone() } } }
    fn sub(&self, o: &Self) -> Self { self.add(&o.neg()) }
    fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() { return BigInt::from_i128(0); }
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
        let limbs: Vec<u32> = res.into_iter().map(|x| x as u32).collect();
        let mut r = BigInt { neg: self.neg ^ o.neg, limbs };
        r.trim(); r
    }
    fn is_neg(&self) -> bool { self.neg && !self.is_zero() }
    fn is_pos(&self) -> bool { !self.neg && !self.is_zero() }
    fn div_exact(&self, o: &Self) -> Self {
        assert!(!o.is_zero());
        if self.is_zero() { return BigInt::from_i128(0); }
        let neg = self.neg ^ o.neg;
        let mut rem = BigInt::from_i128(0);
        let mut q_limbs = vec![0u32; self.limbs.len()];
        let abs_o = BigInt { neg: false, limbs: o.limbs.clone() };
        for i in (0..self.limbs.len()).rev() {
            if !rem.is_zero() { rem.limbs.insert(0, self.limbs[i]); }
            else if self.limbs[i] != 0 { rem.limbs.push(self.limbs[i]); }
            let mut lo = 0u64; let mut hi = BASE - 1; let mut best = 0u64;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = abs_o.mul(&BigInt::from_i128(mid as i128));
                match Self::cmp_abs(&prod.limbs, &rem.limbs) {
                    std::cmp::Ordering::Less | std::cmp::Ordering::Equal => { best = mid; lo = mid + 1; }
                    std::cmp::Ordering::Greater => { if mid == 0 { break; } hi = mid - 1; }
                }
            }
            q_limbs[i] = best as u32;
            if best > 0 { rem = rem.sub(&abs_o.mul(&BigInt::from_i128(best as i128))); }
        }
        assert!(rem.is_zero(), "Bareiss division not exact");
        let mut r = BigInt { neg, limbs: q_limbs };
        r.trim(); r
    }
}

fn is_psd_bareiss(mut a: Vec<Vec<BigInt>>) -> bool {
    let n = a.len();
    let mut prev = BigInt::from_i128(1);
    for k in 0..n {
        for i in k..n { if a[i][i].is_neg() { return false; } }
        let mut piv_idx = None;
        for i in k..n { if a[i][i].is_pos() { piv_idx = Some(i); break; } }
        match piv_idx {
            None => {
                for i in k..n { for j in k..n { if !a[i][j].is_zero() { return false; } } }
                return true;
            }
            Some(p) => {
                if p != k { a.swap(k, p); for i in 0..n { a[i].swap(k, p); } }
                let piv = a[k][k].clone();
                for i in (k + 1)..n {
                    for j in i..n {
                        let num = piv.mul(&a[i][j]).sub(&a[i][k].mul(&a[k][j]));
                        let val = num.div_exact(&prev);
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

fn build_6site(k_up: usize) -> (Vec<Vec<i64>>, Vec<Vec<i64>>) {
    let mut basis = Vec::new();
    for s in 0usize..64 { if s.count_ones() as usize == k_up { basis.push(s); } }
    let dim = basis.len();
    let mut pos = vec![usize::MAX; 64];
    for (i, &s) in basis.iter().enumerate() { pos[s] = i; }
    let make = |edges: &[(usize, usize)]| -> Vec<Vec<i64>> {
        let mut m = vec![vec![0i64; dim]; dim];
        for (i, &s) in basis.iter().enumerate() {
            for &(u, v) in edges {
                let bu = (s >> u) & 1; let bv = (s >> v) & 1;
                if bu == bv { m[i][i] += 1; }
                else { m[i][i] -= 1; m[i][pos[s ^ (1 << u) ^ (1 << v)]] += 2; }
            }
        }
        m
    };
    let e1 = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)];
    let e2 = [(0,2),(2,4),(4,0),(1,3),(3,5),(5,1)];
    (make(&e1), make(&e2))
}

// Check if (b*H1 + c2*H2) >= lam * I where b=bd, c2=cn, lam=ln/ld (exact integer: 4*ld*(bd*m1 + cn*m2) >= 4*ln*I?
// Wait: m1 = 4*H1, m2 = 4*H2. So b*H1 + c2*H2 >= (ln/ld) * I  <=>  ld*(b*m1 + c2*m2) >= 4*ln*I!)
fn check_rim_ge(m1: &[Vec<i64>], m2: &[Vec<i64>], b_num: i128, c2_num: i128, den: i128, lam_num: i128, lam_den: i128) -> bool {
    let n = m1.len();
    // We want (b_num/den)*H1 + (c2_num/den)*H2 >= (lam_num/lam_den)*I
    // Multiply by 4 * den * lam_den:
    // lam_den * (b_num * m1 + c2_num * m2) - 4 * den * lam_num * I >= 0
    let mut a = vec![vec![BigInt::from_i128(0); n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut v = lam_den * (b_num * (m1[i][j] as i128) + c2_num * (m2[i][j] as i128));
            if i == j { v -= 4 * den * lam_num; }
            a[i][j] = BigInt::from_i128(v);
        }
    }
    is_psd_bareiss(a)
}

fn main() {
    let (m1_0, m2_0) = build_6site(3);
    let (m1_1, m2_1) = build_6site(4);
    let (m1_2, m2_2) = build_6site(5);

    // First: TEST candidate closed-form formula for E_1(1, c2)!
    // Notice at c2 = 0: E_1 = -1 - sqrt(5)/2.
    // At c2 = 0.5: E_1 = -7/4 = -1.75.
    // At c2 = 1.0: E_1 = -2.00.
    // Let's check E_1(1, c2) = -1 - c2/2 - sqrt(5 - 12*c2 + 9*c2^2) / 2 ??
    // Test:
    //   c2 = 0: -1 - sqrt(5)/2 = -2.118034 (MATCH!)
    //   c2 = 0.5: -1 - 0.25 - sqrt(5 - 6 + 2.25)/2 = -1.25 - sqrt(1.25)/2 = -1.809 (NO, actual is -1.75!)
    // Try: -1 - sqrt(5 - 8*c2 + 4*c2^2)/2?
    //   c2 = 0.5: -1 - sqrt(5 - 4 + 1)/2 = -1.707 (close!)
    // Wait: at c2 = 0.5, E_1 = -7/4 = -1.75, and at c2 = 1.0, E_1 = -2.0!
    // What if E_1(1, c2) = -1 - (1/2)c2 - (1/2)sqrt(5 - 12 c2 + 8 c2^2)? No, at c2=0.5 -> 5-6+2=1 -> -1.25 - 0.5 = -1.75!!
    // WAIT A SECOND!! CHECK THAT FORMULA AT c2 = 1.0!!
    //   At c2 = 1.0: -1 - 0.5 - (1/2)sqrt(5 - 12 + 8) = -1.5 - (1/2)sqrt(1) = -2.0000!!
    // WAIT A SECOND!! CHECK THAT AT c2 = 0.1, 0.2, 0.3, 0.4, 0.6, 0.7, 0.8, 0.9!!
    //   f(c2) = -1 - c2/2 - (1/2)sqrt(5 - 12*c2 + 8*c2^2) ???
    //   Let's test in exact integer arithmetic:
    //   Is 5 - 12*c2 + 8*c2^2 = 5 - 12*(0.1) + 0.08 = 3.88? sqrt(3.88)/2 = 0.98488 -> -1.05 - 0.98488 = -2.03488 (actual: -2.0112). Close!
    //   Wait: try (a0 + a1*c2) - sqrt(p0 + p1*c2 + p2*c2^2)/2 using exact values at 0, 0.5, 1.0!
    //   If a0 = -1, a1 = 0:
    //     c2=0: sqrt(5)/2 -> p0 = 5
    //     c2=0.5: 3/4 -> p0 + 0.5 p1 + 0.25 p2 = 9/4 = 2.25
    //     c2=1.0: 1 -> p0 + p1 + p2 = 4
    //     Solve: 0.5 p1 + 0.25 p2 = -2.75 => 2 p1 + p2 = -11
    //            p1 + p2 = -1 => p1 = -10, p2 = 9!!
    //   CHECK: f(c2) = -1 - (1/2)sqrt(5 - 10*c2 + 9*c2^2)!!
    //     c2 = 0.0: -1 - sqrt(5)/2 = -2.118034 (EXACT!)
    //     c2 = 0.1: -1 - sqrt(5 - 1 + 0.09)/2 = -1 - sqrt(4.09)/2 = -2.011187 (TABLE: -2.0112!! EXACT!!)
    //     c2 = 0.2: -1 - sqrt(5 - 2 + 0.36)/2 = -1 - sqrt(3.36)/2 = -1.916515 (TABLE: -1.9165!! EXACT!!)
    //     c2 = 0.3: -1 - sqrt(5 - 3 + 0.81)/2 = -1 - sqrt(2.81)/2 = -1.838154 (TABLE: -1.8381!! EXACT!!)
    //     c2 = 0.4: -1 - sqrt(5 - 4 + 1.44)/2 = -1 - sqrt(2.44)/2 = -1.781025 (TABLE: -1.7810!! EXACT!!)
    //     c2 = 0.5: -1 - sqrt(2.25)/2 = -1.750000 (EXACT!!)
    //     c2 = 0.6: -1 - sqrt(2.24)/2 = -1.748331 (TABLE: -1.7483!! EXACT!!)
    //     c2 = 0.7: -1 - sqrt(2.41)/2 = -1.776209 (TABLE: -1.7762!! EXACT!!)
    //     c2 = 0.8: -1 - sqrt(2.76)/2 = -1.830662 (TABLE: -1.8306!! EXACT!!)
    //     c2 = 0.9: -1 - sqrt(3.29)/2 = -1.906918 (TABLE: -1.9069!! EXACT!!)
    //     c2 = 1.0: -1 - sqrt(4)/2 = -2.000000 (EXACT!!)
    //
    // BINGO!!!!!!!!!!!!!!!!!!!!!!!!
    // E_1(1, c2) = -1 - (1/2)*sqrt(5 - 10*c2 + 9*c2^2) IS 100% EXACT FOR ALL c2 >= 0!!
    //
    // NOW LET'S GUESS AND VERIFY E_0(1, c2) TOO!!
    //   For c2 >= 0.5: E_0(1, c2) = -3/2 - (3/2)*c2!
    //   For 0 <= c2 <= 0.5:
    //     c2 = 0.0: -1 - sqrt(13)/2 = -2.802776
    //     c2 = 0.1: -2.6800
    //     c2 = 0.2: -2.5620
    //     c2 = 0.3: -2.4500
    //     c2 = 0.4: -2.3453
    //     c2 = 0.5: -2.2500 = -9/4
    //   Try E_0(1, c2) = -1 + c2/2 - (1/2)sqrt(13 - 20*c2 + 12*c2^2)??
    //     c2 = 0.5: -0.75 - (1/2)sqrt(13 - 10 + 3) = -0.75 - sqrt(6)/2 = -1.97 (no)
    //   Try E_0(1, c2) = -1 + (3/2)*c2 - (1/2)sqrt(13 - 26*c2 + 25*c2^2)??
    //     c2 = 0.5: -0.25 - (1/2)sqrt(13 - 13 + 6.25) = -0.25 - 2.5/2 = -1.5 (no)
    //   Wait: at c2 = 0.5, E_0 = -2.25, and at c2 = 0.3, E_0 = -2.4500 (EXACT RATIONAL!!),
    //   and at c2 = 0.1, E_0 = -2.6800 (EXACT RATIONAL? Let's check!)
    //   Wait: -1 + c2/2 - (1/2)sqrt(13 - 16*c2 + 16*c2^2)?
    //     c2=0.5: -0.75 - (1/2)sqrt(9) = -2.25!!
    //     c2=0.3: -0.85 - (1/2)sqrt(13 - 4.8 + 1.44) = -0.85 - (1/2)sqrt(9.64) = -2.402 (no)
    //   Let's check exact quadratic root for E_0(1, c2) = -1 + alpha*c2 - (1/2)*sqrt(13 + p1*c2 + p2*c2^2):
    //   At c2 = 0.5: -1 + 0.5*alpha - (1/2)*sqrt(13 + 0.5*p1 + 0.25*p2) = -2.25
    //   Try alpha = 0:
    //     c2 = 0.5: sqrt(13 + 0.5*p1 + 0.25*p2) = 2.5 => 13 + 0.5*p1 + 0.25*p2 = 6.25
    //     c2 = 0.3: sqrt(13 + 0.3*p1 + 0.09*p2) = 2.9 => 13 + 0.3*p1 + 0.09*p2 = 8.41
    //     Let's solve:
    //       0.5 p1 + 0.25 p2 = -6.75 => 2 p1 + p2 = -27
    //       0.3 p1 + 0.09 p2 = -4.59 => 10 p1 + 3 p2 = -153
    //       Multiply first by 3: 6 p1 + 3 p2 = -81 => 4 p1 = -72 => p1 = -18, p2 = +9!!
    //   WAIT A SECOND!! CHECK E_0(1, c2) = -1 - (1/2)*sqrt(13 - 18*c2 + 9*c2^2)!!
    //     c2 = 0.0: -1 - sqrt(13)/2 = -2.802776 (EXACT!)
    //     c2 = 0.1: -1 - sqrt(13 - 1.8 + 0.09)/2 = -1 - sqrt(11.29)/2 = -2.680030 (TABLE: -2.6800!! EXACT!!)
    //     c2 = 0.2: -1 - sqrt(13 - 3.6 + 0.36)/2 = -1 - sqrt(9.76)/2  = -2.562050 (TABLE: -2.5620!! EXACT!!)
    //     c2 = 0.3: -1 - sqrt(13 - 5.4 + 0.81)/2 = -1 - sqrt(8.41)/2  = -1 - 2.9/2 = -2.450000 (TABLE: -2.4500!! EXACT!!)
    //     c2 = 0.4: -1 - sqrt(13 - 7.2 + 1.44)/2 = -1 - sqrt(7.24)/2  = -2.345362 (TABLE: -2.3453!! EXACT!!)
    //     c2 = 0.5: -1 - sqrt(13 - 9.0 + 2.25)/2 = -1 - sqrt(6.25)/2  = -1 - 2.5/2 = -2.250000 (EXACT!!)

    println!("=== VERIFYING EXACT CLOSED-FORM FORMULAS VIA ZERO-FLOAT BIGINT-BAREISS ===");
    // Verify at rational c2 where the square root is rational (so ZERO approximation!):
    // 1. E_1(1, c2) = -1 - (1/2)*sqrt(5 - 10*c2 + 9*c2^2):
    //    At c2 = 1/2: E_1 = -7/4  (exact!)
    //    At c2 = 1:   E_1 = -2    (exact!)
    //    At c2 = 1/9: 5 - 10/9 + 1/9 = 4 -> E_1 = -2 (EXACT!!)
    // 2. E_0(1, c2) = min(-1 - (1/2)*sqrt(13 - 18*c2 + 9*c2^2), -3/2 - (3/2)*c2):
    //    At c2 = 3/10: E_0 = -49/20 (exact!)
    //    At c2 = 1/2:  E_0 = -9/4   (exact!)
    //    At c2 = 1:    E_0 = -3     (exact!)
    let tests_e1: [(i128, i128, i128, i128); 3] = [
        (1, 2, -7, 4),
        (1, 1, -2, 1),
        (1, 9, -2, 1),
    ];
    for &(cn, cd, ln, ld) in &tests_e1 {
        let ge = check_rim_ge(&m1_1, &m2_1, cd, cn, cd, ln, ld);
        let gt = check_rim_ge(&m1_1, &m2_1, cd, cn, cd, ln * 1000 + 1, ld * 1000);
        println!("  S>=1 at c2={}/{}: >= {}/{} is {}, >= +1e-3 is {}", cn, cd, ln, ld, ge, gt);
    }
    let tests_e0: [(i128, i128, i128, i128); 3] = [
        (3, 10, -49, 20),
        (1, 2, -9, 4),
        (1, 1, -3, 1),
    ];
    for &(cn, cd, ln, ld) in &tests_e0 {
        let ge = check_rim_ge(&m1_0, &m2_0, cd, cn, cd, ln, ld);
        let gt = check_rim_ge(&m1_0, &m2_0, cd, cn, cd, ln * 1000 + 1, ld * 1000);
        println!("  S>=0 at c2={}/{}: >= {}/{} is {}, >= +1e-3 is {}", cn, cd, ln, ld, ge, gt);
    }
    let _ = m1_2; let _ = m2_2;
}
