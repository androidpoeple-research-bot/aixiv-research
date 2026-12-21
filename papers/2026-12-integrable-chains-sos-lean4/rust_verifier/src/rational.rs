#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

const BASE: u64 = 1_000_000_000;

/// Exact arbitrary-precision signed integer (zero floats, zero unsafe).
#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BigInt {
    neg: bool,
    limbs: Vec<u32>, // little-endian base 10^9
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    pub fn one() -> Self {
        Self {
            neg: false,
            limbs: vec![1],
        }
    }

    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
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

    pub fn parse(s: &str) -> Self {
        let s = s.trim();
        let (neg, digits) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = s.strip_prefix('+') {
            (false, rest)
        } else {
            (false, s)
        };
        let mut acc = Self::zero();
        let ten = Self::from_i64(10);
        for b in digits.bytes() {
            assert!(b.is_ascii_digit(), "Invalid BigInt digit in {s}");
            acc = acc * ten.clone() + Self::from_i64(i64::from(b - b'0'));
        }
        if !acc.is_zero() {
            acc.neg = neg;
        }
        acc
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_neg(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    pub fn abs(&self) -> Self {
        Self {
            neg: false,
            limbs: self.limbs.clone(),
        }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
            if x != y {
                return x.cmp(&y);
            }
        }
        Ordering::Equal
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let av = u64::from(*a.get(i).unwrap_or(&0));
            let bv = u64::from(*b.get(i).unwrap_or(&0));
            let sum = av + bv + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        // Assumes |a| >= |b|
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let av = i64::from(a[i]);
            let bv = i64::from(*b.get(i).unwrap_or(&0));
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &bv) in b.iter().enumerate() {
                let prod = u64::from(av) * u64::from(bv) + out[i + j] + carry;
                out[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            if carry > 0 {
                out[i + b.len()] += carry;
            }
        }
        let mut res: Vec<u32> = out.into_iter().map(|x| x as u32).collect();
        while res.last() == Some(&0) {
            res.pop();
        }
        res
    }

    fn div_rem_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "Division by zero");
        if Self::cmp_mag(a, b) == Ordering::Less {
            return (Vec::new(), a.to_vec());
        }
        if b.len() == 1 {
            let d = u64::from(b[0]);
            let mut q = vec![0u32; a.len()];
            let mut rem: u64 = 0;
            for i in (0..a.len()).rev() {
                let cur = rem * BASE + u64::from(a[i]);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem == 0 {
                Vec::new()
            } else {
                vec![rem as u32]
            };
            return (q, r);
        }
        // Long division in base 10^9 using binary search per limb
        let mut q = vec![0u32; a.len()];
        let mut rem: Vec<u32> = Vec::new();
        for i in (0..a.len()).rev() {
            if !rem.is_empty() || a[i] != 0 {
                rem.insert(0, a[i]);
            }
            if Self::cmp_mag(&rem, b) == Ordering::Less {
                q[i] = 0;
                continue;
            }
            let mut lo: u64 = 1;
            let mut hi: u64 = BASE - 1;
            let mut best: u64 = 0;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = Self::mul_mag(b, &[mid as u32]);
                match Self::cmp_mag(&prod, &rem) {
                    Ordering::Greater => hi = mid - 1,
                    Ordering::Equal => {
                        best = mid;
                        break;
                    }
                    Ordering::Less => {
                        best = mid;
                        lo = mid + 1;
                    }
                }
            }
            q[i] = best as u32;
            let prod = Self::mul_mag(b, &[best as u32]);
            rem = Self::sub_mag(&rem, &prod);
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        (q, rem)
    }

    pub fn div_exact(&self, other: &Self) -> Self {
        let (q, r) = Self::div_rem_mag(&self.limbs, &other.limbs);
        assert!(r.is_empty(), "div_exact had non-zero remainder");
        let mut res = Self {
            neg: self.neg ^ other.neg,
            limbs: q,
        };
        res.normalize();
        res
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.limbs.clone();
        let mut y = b.limbs.clone();
        while !y.is_empty() {
            let (_, r) = Self::div_rem_mag(&x, &y);
            x = y;
            y = r;
        }
        Self { neg: false, limbs: x }
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for BigInt {
    type Output = Self;
    fn neg(mut self) -> Self {
        if !self.limbs.is_empty() {
            self.neg = !self.neg;
        }
        self
    }
}

impl Add for BigInt {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        if self.neg == rhs.neg {
            let mut res = Self {
                neg: self.neg,
                limbs: Self::add_mag(&self.limbs, &rhs.limbs),
            };
            res.normalize();
            res
        } else {
            match Self::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut res = Self {
                        neg: self.neg,
                        limbs: Self::sub_mag(&self.limbs, &rhs.limbs),
                    };
                    res.normalize();
                    res
                }
                Ordering::Less => {
                    let mut res = Self {
                        neg: rhs.neg,
                        limbs: Self::sub_mag(&rhs.limbs, &self.limbs),
                    };
                    res.normalize();
                    res
                }
            }
        }
    }
}

impl Sub for BigInt {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for BigInt {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let mut res = Self {
            neg: self.neg ^ rhs.neg,
            limbs: Self::mul_mag(&self.limbs, &rhs.limbs),
        };
        res.normalize();
        res
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.limbs.is_empty() {
            return write!(f, "0");
        }
        if self.neg {
            write!(f, "-")?;
        }
        let mut it = self.limbs.iter().rev();
        if let Some(first) = it.next() {
            write!(f, "{first}")?;
        }
        for limb in it {
            write!(f, "{limb:09}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}

/// Exact reduced rational number p/q with q > 0 and gcd(|p|, q) = 1.
#[derive(Clone, Eq, PartialEq, Hash)]
pub struct Rat {
    pub num: BigInt,
    pub den: BigInt,
}

impl Rat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_i64(n: i64) -> Self {
        Self {
            num: BigInt::from_i64(n),
            den: BigInt::one(),
        }
    }

    pub fn new(num: BigInt, den: BigInt) -> Self {
        assert!(!den.is_zero(), "Rational denominator cannot be zero");
        if num.is_zero() {
            return Self::zero();
        }
        let (n, d) = if den.is_neg() {
            (-num, -den)
        } else {
            (num, den)
        };
        let g = BigInt::gcd(&n, &d);
        Self {
            num: n.div_exact(&g),
            den: d.div_exact(&g),
        }
    }

    pub fn frac(p: i64, q: i64) -> Self {
        Self::new(BigInt::from_i64(p), BigInt::from_i64(q))
    }

    pub fn parse_frac(p: &str, q: &str) -> Self {
        Self::new(BigInt::parse(p), BigInt::parse(q))
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_nonneg(&self) -> bool {
        !self.num.is_neg()
    }

    pub fn is_neg(&self) -> bool {
        self.num.is_neg()
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.num.clone() * other.den.clone()).cmp(&(other.num.clone() * self.den.clone()))
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for Rat {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            num: -self.num,
            den: self.den,
        }
    }
}

impl Add for Rat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self::new(
            self.num * rhs.den.clone() + rhs.num * self.den.clone(),
            self.den * rhs.den,
        )
    }
}

impl Sub for Rat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self::new(
            self.num * rhs.den.clone() - rhs.num * self.den.clone(),
            self.den * rhs.den,
        )
    }
}

impl Mul for Rat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::new(self.num * rhs.num, self.den * rhs.den)
    }
}

impl Div for Rat {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        assert!(!rhs.is_zero(), "Division by zero rational");
        Self::new(self.num * rhs.den, self.den * rhs.num)
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == BigInt::one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}
