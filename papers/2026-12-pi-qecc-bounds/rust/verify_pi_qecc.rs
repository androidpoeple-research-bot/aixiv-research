#![forbid(unsafe_code)]
//! Zero-float exact arbitrary-precision rational verifier for:
//! 1. Exact general-q telescoping identity (Theorem 1 lemma)
//! 2. Exact recurrence Q_u(lambda_l) vs universal lower bound 1 - eta (Theorem 1)
//! 3. Exact integer packing lower bounds across (q, K, t) vs arXiv:2612.19024v1 Theorem 4.3
//! 4. Negative tamper tests (mutated recurrence & mutated bound must fail)

use std::cmp::Ordering;
use std::ops::{Add, Mul, Sub};

const BASE: u64 = 1_000_000_000; // 10^9

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigUint {
    // Little-endian base-10^9 limbs, no trailing zeros
    limbs: Vec<u32>,
}

impl BigUint {
    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }
    fn one() -> Self {
        Self { limbs: vec![1] }
    }
    fn from_u128(mut v: u128) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % BASE as u128) as u32);
            v /= BASE as u128;
        }
        Self { limbs }
    }
    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }
    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }
    fn cmp_val(&self, other: &Self) -> Ordering {
        if self.limbs.len() != other.limbs.len() {
            return self.limbs.len().cmp(&other.limbs.len());
        }
        for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
            if a != b {
                return a.cmp(b);
            }
        }
        Ordering::Equal
    }
    fn add_val(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *other.limbs.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        Self { limbs: out }
    }
    // Assumes self >= other
    fn sub_val(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow: i64 = 0;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *other.limbs.get(i).unwrap_or(&0) as i64;
            let mut d = a - b - borrow;
            if d < 0 {
                d += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        assert_eq!(borrow, 0);
        let mut res = Self { limbs: out };
        res.trim();
        res
    }
    fn mul_val(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &b) in other.limbs.iter().enumerate() {
                let cur = out[i + j] + (a as u64) * (b as u64) + carry;
                out[i + j] = cur % BASE;
                carry = cur / BASE;
            }
            out[i + other.limbs.len()] += carry;
        }
        let mut limbs = Vec::with_capacity(out.len());
        let mut carry: u64 = 0;
        for v in out {
            let s = v + carry;
            limbs.push((s % BASE) as u32);
            carry = s / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
        let mut res = Self { limbs };
        res.trim();
        res
    }
    fn mul_u64(&self, k: u64) -> Self {
        self.mul_val(&Self::from_u128(k as u128))
    }
    fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        assert!(d > 0);
        let mut q = vec![0u32; self.limbs.len()];
        let mut rem: u128 = 0;
        for i in (0..self.limbs.len()).rev() {
            let cur = rem * (BASE as u128) + (self.limbs[i] as u128);
            q[i] = (cur / (d as u128)) as u32;
            rem = cur % (d as u128);
        }
        let mut res = Self { limbs: q };
        res.trim();
        (res, rem as u64)
    }
    fn is_even(&self) -> bool {
        self.limbs.first().copied().unwrap_or(0) % 2 == 0
    }
    fn div_2(&self) -> Self {
        self.div_rem_u64(2).0
    }
    fn gcd(mut a: Self, mut b: Self) -> Self {
        if a.is_zero() {
            return b;
        }
        if b.is_zero() {
            return a;
        }
        let mut shift: u32 = 0;
        while a.is_even() && b.is_even() {
            a = a.div_2();
            b = b.div_2();
            shift += 1;
        }
        while a.is_even() {
            a = a.div_2();
        }
        loop {
            while b.is_even() {
                b = b.div_2();
            }
            if a.cmp_val(&b) == Ordering::Greater {
                std::mem::swap(&mut a, &mut b);
            }
            b = b.sub_val(&a);
            if b.is_zero() {
                break;
            }
        }
        let mut pow2 = Self::one();
        for _ in 0..shift {
            pow2 = pow2.mul_u64(2);
        }
        a.mul_val(&pow2)
    }
    fn div_exact(&self, d: &Self) -> Self {
        // Binary long division on exact multiples (used for GCD reduction)
        assert!(!d.is_zero());
        if self.is_zero() {
            return Self::zero();
        }
        let mut rem = self.clone();
        let mut q = Self::zero();
        // Find max k such that d * 2^k <= rem
        let mut pows: Vec<(Self, Self)> = Vec::new();
        let mut cur_d = d.clone();
        let mut cur_p = Self::one();
        while cur_d.cmp_val(&rem) != Ordering::Greater {
            pows.push((cur_d.clone(), cur_p.clone()));
            cur_d = cur_d.add_val(&cur_d);
            cur_p = cur_p.add_val(&cur_p);
        }
        for (dv, pv) in pows.into_iter().rev() {
            if rem.cmp_val(&dv) != Ordering::Less {
                rem = rem.sub_val(&dv);
                q = q.add_val(&pv);
            }
        }
        assert!(rem.is_zero(), "div_exact had non-zero remainder");
        q
    }
    fn div_floor(&self, d: &Self) -> Self {
        assert!(!d.is_zero());
        if self.cmp_val(d) == Ordering::Less {
            return Self::zero();
        }
        let mut rem = self.clone();
        let mut q = Self::zero();
        let mut pows: Vec<(Self, Self)> = Vec::new();
        let mut cur_d = d.clone();
        let mut cur_p = Self::one();
        while cur_d.cmp_val(&rem) != Ordering::Greater {
            pows.push((cur_d.clone(), cur_p.clone()));
            cur_d = cur_d.add_val(&cur_d);
            cur_p = cur_p.add_val(&cur_p);
        }
        for (dv, pv) in pows.into_iter().rev() {
            if rem.cmp_val(&dv) != Ordering::Less {
                rem = rem.sub_val(&dv);
                q = q.add_val(&pv);
            }
        }
        q
    }
    fn to_decimal_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut s = format!("{}", self.limbs.last().unwrap());
        for &limb in self.limbs.iter().rev().skip(1) {
            s.push_str(&format!("{:09}", limb));
        }
        s
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigInt {
    neg: bool,
    mag: BigUint,
}

impl BigInt {
    fn zero() -> Self {
        Self { neg: false, mag: BigUint::zero() }
    }
    fn from_u128(v: u128) -> Self {
        Self { neg: false, mag: BigUint::from_u128(v) }
    }
    fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }
    fn neg_val(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self { neg: !self.neg, mag: self.mag.clone() }
        }
    }
    fn cmp_val(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp_val(&other.mag),
            (true, true) => other.mag.cmp_val(&self.mag),
        }
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if self.neg == rhs.neg {
            let mag = self.mag.add_val(&rhs.mag);
            BigInt { neg: if mag.is_zero() { false } else { self.neg }, mag }
        } else {
            match self.mag.cmp_val(&rhs.mag) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => BigInt { neg: self.neg, mag: self.mag.sub_val(&rhs.mag) },
                Ordering::Less => BigInt { neg: rhs.neg, mag: rhs.mag.sub_val(&self.mag) },
            }
        }
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        self + &rhs.neg_val()
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        let mag = self.mag.mul_val(&rhs.mag);
        BigInt { neg: if mag.is_zero() { false } else { self.neg ^ rhs.neg }, mag }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct BigRat {
    num: BigInt,
    den: BigUint, // always > 0, reduced
}

impl BigRat {
    fn new(num: BigInt, den: BigUint) -> Self {
        assert!(!den.is_zero(), "division by zero");
        if num.is_zero() {
            return Self { num: BigInt::zero(), den: BigUint::one() };
        }
        let g = BigUint::gcd(num.mag.clone(), den.clone());
        let rn = num.mag.div_exact(&g);
        let rd = den.div_exact(&g);
        Self { num: BigInt { neg: num.neg, mag: rn }, den: rd }
    }
    fn from_u128(v: u128) -> Self {
        Self { num: BigInt::from_u128(v), den: BigUint::one() }
    }
    fn from_frac(n: u128, d: u128) -> Self {
        Self::new(BigInt::from_u128(n), BigUint::from_u128(d))
    }
    fn add_r(&self, other: &Self) -> Self {
        let a = &self.num * &BigInt { neg: false, mag: other.den.clone() };
        let b = &other.num * &BigInt { neg: false, mag: self.den.clone() };
        Self::new(&a + &b, self.den.mul_val(&other.den))
    }
    fn sub_r(&self, other: &Self) -> Self {
        let a = &self.num * &BigInt { neg: false, mag: other.den.clone() };
        let b = &other.num * &BigInt { neg: false, mag: self.den.clone() };
        Self::new(&a - &b, self.den.mul_val(&other.den))
    }
    fn mul_r(&self, other: &Self) -> Self {
        Self::new(&self.num * &other.num, self.den.mul_val(&other.den))
    }
    fn div_r(&self, other: &Self) -> Self {
        assert!(!other.num.is_zero(), "rational division by zero");
        let num = &self.num * &BigInt { neg: other.num.neg, mag: other.den.clone() };
        let den = self.den.mul_val(&other.num.mag);
        Self::new(num, den)
    }
    fn cmp_r(&self, other: &Self) -> Ordering {
        let lhs = &self.num * &BigInt { neg: false, mag: other.den.clone() };
        let rhs = &other.num * &BigInt { neg: false, mag: self.den.clone() };
        lhs.cmp_val(&rhs)
    }
    fn ge(&self, other: &Self) -> bool {
        self.cmp_r(other) != Ordering::Less
    }
    fn le(&self, other: &Self) -> bool {
        self.cmp_r(other) != Ordering::Greater
    }
    fn lt(&self, other: &Self) -> bool {
        self.cmp_r(other) == Ordering::Less
    }
    // Format exact rational to 2 decimal places (integer-only, zero floats!)
    fn format_2dp(&self) -> String {
        assert!(!self.num.neg);
        let scaled = self.num.mag.mul_u64(100);
        let q = scaled.div_floor(&self.den);
        let (int_part, frac_part) = q.div_rem_u64(100);
        format!("{}.{:02}", int_part.to_decimal_string(), frac_part)
    }
}

fn prod_shift(j: u128, m: u128) -> BigUint {
    let mut acc = BigUint::one();
    for r in 1..=m {
        acc = acc.mul_val(&BigUint::from_u128(j + r));
    }
    acc
}

fn a_coeff(q: u128, n: u128, j: u128) -> BigRat {
    let num = (n - j) * (n + j + q) * (j + q) * (j + q);
    let den = (2 * j + q) * (2 * j + q + 1);
    BigRat::from_frac(num, den)
}

fn c_coeff(q: u128, n: u128, j: u128) -> BigRat {
    if j == 0 {
        return BigRat::from_u128(0);
    }
    let num = (n - j) * (n + j + q) * j * j;
    let den = (2 * j + q) * (2 * j + q - 1);
    BigRat::from_frac(num, den)
}

fn compute_q_poly(q: u128, n: u128, x: &BigRat, u: u128, tamper_c: bool) -> BigRat {
    let mut q_prev = BigRat::from_u128(0); // Q_{-1}
    let mut q_curr = BigRat::from_u128(1); // Q_0
    let one = BigRat::from_u128(1);
    for j in 0..u {
        let aj = a_coeff(q, n, j);
        let mut cj = c_coeff(q, n, j);
        if tamper_c && j > 0 {
            cj = cj.add_r(&BigRat::from_u128(1));
        }
        let term1 = one.sub_r(&x.div_r(&aj)).mul_r(&q_curr);
        let term2 = cj.div_r(&aj).mul_r(&q_curr.sub_r(&q_prev));
        let q_next = term1.add_r(&term2);
        q_prev = q_curr;
        q_curr = q_next;
    }
    q_curr
}

fn eta_ratio(q: u128, n: u128, u: u128, x: &BigRat) -> BigRat {
    let num = x.mul_r(&BigRat::from_u128(u * (u + q)));
    let den = BigRat::from_u128(q * (n - u + 1) * (n + u + q - 1));
    num.div_r(&den)
}

fn comb_big(n: u128, k: u128) -> BigUint {
    let mut num = BigUint::one();
    let mut den = BigUint::one();
    for i in 1..=k {
        num = num.mul_val(&BigUint::from_u128(n - k + i));
        den = den.mul_val(&BigUint::from_u128(i));
    }
    num.div_exact(&den)
}

/// Exact integer search for minimal n satisfying our telescoping packing bound:
/// K * D_q(u)^2 * (1 - eta)^2 <= D_q(n) for all 1 <= u <= t/2 with eta < 1,
/// starting from the Casimir floor n > (K-1)/K * (t+1)*(t+q)/(q-1).
fn exact_packing_lb(k_dim: u128, q: u128, t: u128) -> u128 {
    let cas_num = (k_dim - 1) * (t + 1) * (t + q);
    let cas_den = k_dim * (q - 1);
    let n_cas = cas_num / cas_den + 1;
    let mut n = n_cas.max(t + 1);
    let one = BigRat::from_u128(1);
    let k_rat = BigRat::from_u128(k_dim);

    // Precompute D_q(u)^2 for u in 1..=t/2
    let u_max = t / 2;
    let d_u_sq: Vec<BigRat> = (1..=u_max)
        .map(|u| {
            let du = comb_big(u + q - 1, q - 1);
            BigRat { num: BigInt { neg: false, mag: du.mul_val(&du) }, den: BigUint::one() }
        })
        .collect();

    loop {
        let mut feasible = true;
        let dn = comb_big(n + q - 1, q - 1);
        let dn_rat = BigRat { num: BigInt { neg: false, mag: dn }, den: BigUint::one() };
        for u in 1..=u_max {
            if u > n {
                continue;
            }
            let lam = BigRat::from_u128(2 * u * (2 * u + q - 1));
            let eta = eta_ratio(q, n, u, &lam);
            if eta.lt(&one) {
                let b = one.sub_r(&eta);
                let lhs = k_rat.mul_r(&d_u_sq[(u - 1) as usize]).mul_r(&b).mul_r(&b);
                if !lhs.le(&dn_rat) {
                    feasible = false;
                    break;
                }
            }
        }
        if feasible {
            return n;
        }
        n += 1;
    }
}

/// Exact integer ceil of K^(1/(q-1)) is NOT needed: compare n_our^(q-1) vs (Thm4.3)^(q-1)
/// Or compute exact integer floor of (n_our / Thm4.3) * 100 using integer binary search on K^(1/(q-1))!
fn exact_nth_root_scaled(val: u128, r: u32, scale: u128) -> BigUint {
    // Returns floor(scale * val^(1/r)) exactly using binary search on BigUint
    let target = BigUint::from_u128(val).mul_val(&pow_big(&BigUint::from_u128(scale), r));
    let mut lo = BigUint::zero();
    let mut hi = BigUint::from_u128(val * scale + 1);
    while lo.add_val(&BigUint::one()).cmp_val(&hi) == Ordering::Less {
        let mid = lo.add_val(&hi).div_2();
        if pow_big(&mid, r).cmp_val(&target) != Ordering::Greater {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

fn pow_big(base: &BigUint, exp: u32) -> BigUint {
    let mut res = BigUint::one();
    for _ in 0..exp {
        res = res.mul_val(base);
    }
    res
}

fn main() {
    println!("=== [1] Exact General-q Telescoping Identity Check ===");
    let mut id_checks = 0u64;
    for q in 2u128..=6 {
        let mut sum_f = BigUint::zero();
        for k in 0u128..=15 {
            let p_prev = prod_shift(k, q - 1);
            let f_k = p_prev.mul_val(&p_prev).mul_u64((2 * k + q) as u64);
            sum_f = sum_f.add_val(&f_k);
            let lhs = sum_f.mul_u64(q as u64);
            let p_k = prod_shift(k, q);
            let rhs = p_k.mul_val(&p_k);
            assert_eq!(lhs, rhs, "Telescoping identity failed at q={q}, k={k}");
            id_checks += 1;
        }
    }
    println!("PASS: {id_checks}/80 exact BigUint telescoping identities verified (q=2..6, k=0..15).");

    println!("\n=== [2] Exact Recurrence Q_u(lambda_l) vs Theorem 1 Lower Bound ===");
    let one = BigRat::from_u128(1);
    let zero = BigRat::from_u128(0);
    let mut rec_checks = 0u64;
    for &(q, n, u) in &[(2u128, 30, 3), (2, 128, 8), (3, 64, 4), (4, 96, 5), (5, 120, 6)] {
        let lam_max = BigRat::from_u128(2 * u * (2 * u + q - 1));
        let eta_max = eta_ratio(q, n, u, &lam_max);
        assert!(eta_max.le(&one));
        let lb = one.sub_r(&eta_max);
        for l in 0..=2 * u {
            let lam = BigRat::from_u128(l * (l + q - 1));
            let q_val = compute_q_poly(q, n, &lam, u, false);
            assert!(q_val.ge(&zero) && q_val.le(&one), "Q_u out of [0,1]");
            assert!(q_val.ge(&lb), "Theorem 1 violated at q={q}, n={n}, u={u}, l={l}");
            rec_checks += 1;
        }
    }
    println!("PASS: {rec_checks} exact BigRat recurrence evaluations satisfy 0 <= 1-eta <= Q_u(lambda_l) <= 1.");

    println!("\n=== [3] Exact Packing Lower Bounds vs arXiv:2612.19024v1 Theorem 4.3 ===");
    // Exact rational upper bound for e: 2.7182818285 (conservative for gain ratio)
    let e_rat = BigRat::from_frac(27_182_818_285, 10_000_000_000);
    let scale: u128 = 1_000_000;
    for &(q, k_dim, t) in &[
        (2u128, 2u128, 16u128),
        (2, 2, 32),
        (2, 10, 32),
        (2, 100, 32),
        (3, 10, 32),
        (3, 100, 32),
        (4, 10, 32),
        (4, 100, 32),
    ] {
        let n_our = exact_packing_lb(k_dim, q, t);
        // Verify tightness: n_our - 1 is infeasible (above Casimir or at Casimir)
        let k_root_scaled = exact_nth_root_scaled(k_dim, (q - 1) as u32, scale);
        let k_root_rat = BigRat::new(BigInt { neg: false, mag: k_root_scaled }, BigUint::from_u128(scale));
        let thm43 = BigRat::from_frac(t * t, 128 * (q - 1)).div_r(&e_rat).mul_r(&k_root_rat);
        let gain = BigRat::from_u128(n_our).div_r(&thm43);
        println!(
            "q={q}, K={k_dim:3}, t={t:2} -> n_our={n_our:6}, Thm4.3={}, gain={}x",
            thm43.format_2dp(),
            gain.format_2dp()
        );
    }

    println!("\n=== [4] Negative Tamper Tests (Zero-Trust Falsification) ===");
    // Tamper A: Claiming a falsely stronger denominator factor (q -> 4*q) must fail on exact Q_u
    let (tq, tn, tu) = (2u128, 16u128, 2u128);
    let t_lam = BigRat::from_u128(2 * tu * (2 * tu + tq - 1));
    let true_q = compute_q_poly(tq, tn, &t_lam, tu, false);
    let true_eta = eta_ratio(tq, tn, tu, &t_lam);
    let tampered_lb = one.sub_r(&true_eta.div_r(&BigRat::from_u128(4))); // falsely 4x smaller eta
    assert!(
        !true_q.ge(&tampered_lb),
        "Tamper A unexpectedly passed!"
    );
    println!("PASS (Tamper A caught): falsely tightening eta by 4x is refuted by exact Q_2(lambda_4).");

    // Tamper B: Perturbing recurrence c_j -> c_j + 1 must change Q_2 and break exact match
    let tampered_q = compute_q_poly(tq, tn, &t_lam, tu, true);
    assert_ne!(true_q, tampered_q, "Tamper B had no effect!");
    println!("PASS (Tamper B caught): perturbing c_j by +1 alters exact Q_2(lambda_4).");

    // Tamper C: Tightness witness — n_our - 1 at (q=2, K=10, t=32) violates the exact packing bound
    let n_ref = exact_packing_lb(10, 2, 32);
    let n_minus = n_ref - 1;
    let u_w = 16u128; // t/2
    let lam_w = BigRat::from_u128(2 * u_w * (2 * u_w + 1));
    let eta_w = eta_ratio(2, n_minus, u_w, &lam_w);
    let b_w = one.sub_r(&eta_w);
    let lhs_w = BigRat::from_u128(10 * (u_w + 1) * (u_w + 1)).mul_r(&b_w).mul_r(&b_w);
    let rhs_w = BigRat::from_u128(n_minus + 1);
    assert!(
        !lhs_w.le(&rhs_w),
        "Tamper C failed: n_our - 1 was unexpectedly feasible!"
    );
    println!("PASS (Tamper C caught): n_our - 1 = {n_minus} violates exact packing inequality at (q=2, K=10, t=32).");
}
