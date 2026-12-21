#![forbid(unsafe_code)]
#![deny(warnings)]

use std::cmp::Ordering;
use std::env;
use std::fmt;
use std::fs;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::process;

// ============================================================================
// 1. Exact Arbitrary-Precision Integer (BigInt) - Zero Floats, Zero Unsafe
// ============================================================================

const BASE: u64 = 1_000_000_000;

#[derive(Clone, Eq, PartialEq)]
struct BigInt {
    neg: bool,
    limbs: Vec<u32>, // little-endian base 10^9, canonical (no trailing zeros; 0 has neg=false, limbs=[])
}

impl BigInt {
    fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    fn one() -> Self {
        Self {
            neg: false,
            limbs: vec![1],
        }
    }

    fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag > 0 {
            limbs.push((mag % (BASE as u128)) as u32);
            mag /= BASE as u128;
        }
        Self { neg, limbs }
    }

    fn from_str_decimal(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if s.is_empty() {
            return Err("empty integer string".to_string());
        }
        let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
            (true, r)
        } else if let Some(r) = s.strip_prefix('+') {
            (false, r)
        } else {
            (false, s)
        };
        if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
            return Err(format!("invalid integer: {s}"));
        }
        let mut acc = Self::zero();
        let ten = Self::from_i128(10);
        for b in rest.bytes() {
            acc = &acc * &ten;
            let d = (b - b'0') as i128;
            if d != 0 {
                acc = &acc + &Self::from_i128(d);
            }
        }
        if !acc.is_zero() {
            acc.neg = neg;
        }
        Ok(acc)
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn is_neg(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    fn is_pos(&self) -> bool {
        !self.neg && !self.limbs.is_empty()
    }

    fn abs(&self) -> Self {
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

    fn cmp_abs(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    fn add_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut res = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let s = av + bv + carry;
            res.push((s % BASE) as u32);
            carry = s / BASE;
        }
        if carry > 0 {
            res.push(carry as u32);
        }
        res
    }

    // Assumes |a| >= |b|
    fn sub_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut res = Vec::with_capacity(a.len());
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
            res.push(d as u32);
        }
        while res.last() == Some(&0) {
            res.pop();
        }
        res
    }

    fn mul_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut res = vec![0u64; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let mut carry = 0u64;
            let av64 = av as u64;
            for (j, &bv) in b.iter().enumerate() {
                let prod = av64 * (bv as u64) + res[i + j] + carry;
                res[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            res[i + b.len()] += carry;
        }
        let mut out: Vec<u32> = Vec::with_capacity(res.len());
        let mut carry = 0u64;
        for v in res {
            let s = v + carry;
            out.push((s % BASE) as u32);
            carry = s / BASE;
        }
        while carry > 0 {
            out.push((carry % BASE) as u32);
            carry /= BASE;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_u32_abs(a: &[u32], k: u32) -> Vec<u32> {
        if a.is_empty() || k == 0 {
            return Vec::new();
        }
        let k64 = k as u64;
        let mut out = Vec::with_capacity(a.len() + 1);
        let mut carry = 0u64;
        for &av in a {
            let prod = (av as u64) * k64 + carry;
            out.push((prod % BASE) as u32);
            carry = prod / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    // Long division on non-negative magnitudes: returns (q, r) with a = q*b + r, 0 <= r < b
    fn div_rem_abs(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "division by zero");
        match Self::cmp_abs(a, b) {
            Ordering::Less => return (Vec::new(), a.to_vec()),
            Ordering::Equal => return (vec![1], Vec::new()),
            Ordering::Greater => {}
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem = 0u64;
            for i in (0..a.len()).rev() {
                let cur = rem * BASE + (a[i] as u64);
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
        let mut q = vec![0u32; a.len()];
        let mut rem: Vec<u32> = Vec::new();
        for i in (0..a.len()).rev() {
            if !rem.is_empty() || a[i] != 0 {
                rem.insert(0, a[i]);
            }
            if Self::cmp_abs(&rem, b) == Ordering::Less {
                q[i] = 0;
                continue;
            }
            // Binary search quotient digit in [1, BASE - 1]
            let mut lo = 1u32;
            let mut hi = (BASE - 1) as u32;
            let mut best = 1u32;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = Self::mul_u32_abs(b, mid);
                match Self::cmp_abs(&prod, &rem) {
                    Ordering::Less | Ordering::Equal => {
                        best = mid;
                        lo = mid + 1;
                    }
                    Ordering::Greater => {
                        hi = mid - 1;
                    }
                }
            }
            q[i] = best;
            let prod = Self::mul_u32_abs(b, best);
            rem = Self::sub_abs(&rem, &prod);
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        (q, rem)
    }

    fn div_rem(&self, other: &Self) -> (Self, Self) {
        let (ql, rl) = Self::div_rem_abs(&self.limbs, &other.limbs);
        let mut q = Self {
            neg: self.neg ^ other.neg,
            limbs: ql,
        };
        let mut r = Self {
            neg: self.neg,
            limbs: rl,
        };
        q.normalize();
        r.normalize();
        (q, r)
    }

    fn div_exact(&self, other: &Self) -> Self {
        let (q, r) = self.div_rem(other);
        assert!(r.is_zero(), "non-exact integer division");
        q
    }

    fn gcd(a: &Self, b: &Self) -> Self {
        let mut x = a.abs();
        let mut y = b.abs();
        while !y.is_zero() {
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r;
        }
        x
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_abs(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_abs(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        if self.is_zero() {
            BigInt::zero()
        } else {
            BigInt {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if self.neg == rhs.neg {
            let mut out = BigInt {
                neg: self.neg,
                limbs: BigInt::add_abs(&self.limbs, &rhs.limbs),
            };
            out.normalize();
            out
        } else {
            match BigInt::cmp_abs(&self.limbs, &rhs.limbs) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => {
                    let mut out = BigInt {
                        neg: self.neg,
                        limbs: BigInt::sub_abs(&self.limbs, &rhs.limbs),
                    };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = BigInt {
                        neg: rhs.neg,
                        limbs: BigInt::sub_abs(&rhs.limbs, &self.limbs),
                    };
                    out.normalize();
                    out
                }
            }
        }
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        self + &(-rhs)
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        if self.is_zero() || rhs.is_zero() {
            return BigInt::zero();
        }
        let mut out = BigInt {
            neg: self.neg ^ rhs.neg,
            limbs: BigInt::mul_abs(&self.limbs, &rhs.limbs),
        };
        out.normalize();
        out
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        if self.neg {
            write!(f, "-")?;
        }
        let top = self.limbs.len() - 1;
        write!(f, "{}", self.limbs[top])?;
        for i in (0..top).rev() {
            write!(f, "{:09}", self.limbs[i])?;
        }
        Ok(())
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

// ============================================================================
// 2. Exact Arbitrary-Precision Rational (BigRat)
// ============================================================================

#[derive(Clone, Eq, PartialEq)]
struct BigRat {
    num: BigInt,
    den: BigInt, // always strictly positive, gcd(|num|, den) == 1
}

impl BigRat {
    fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    fn from_i128(n: i128) -> Self {
        Self {
            num: BigInt::from_i128(n),
            den: BigInt::one(),
        }
    }

    fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "rational denominator cannot be zero");
        if num.is_zero() {
            return Self::zero();
        }
        if den.is_neg() {
            num = -&num;
            den = -&den;
        }
        let g = BigInt::gcd(&num, &den);
        if g > BigInt::one() {
            num = num.div_exact(&g);
            den = den.div_exact(&g);
        }
        Self { num, den }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_pos(&self) -> bool {
        self.num.is_pos()
    }

    fn is_nonneg(&self) -> bool {
        !self.num.is_neg()
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigRat {
    type Output = BigRat;
    fn neg(self) -> BigRat {
        BigRat {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Add for &BigRat {
    type Output = BigRat;
    fn add(self, rhs: &BigRat) -> BigRat {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        let num = &(&self.num * &rhs.den) + &(&rhs.num * &self.den);
        let den = &self.den * &rhs.den;
        BigRat::new(num, den)
    }
}

impl Sub for &BigRat {
    type Output = BigRat;
    fn sub(self, rhs: &BigRat) -> BigRat {
        self + &(-rhs)
    }
}

impl Mul for &BigRat {
    type Output = BigRat;
    fn mul(self, rhs: &BigRat) -> BigRat {
        if self.is_zero() || rhs.is_zero() {
            return BigRat::zero();
        }
        BigRat::new(&self.num * &rhs.num, &self.den * &rhs.den)
    }
}

impl Div for &BigRat {
    type Output = BigRat;
    fn div(self, rhs: &BigRat) -> BigRat {
        assert!(!rhs.is_zero(), "division by zero BigRat");
        BigRat::new(&self.num * &rhs.den, &self.den * &rhs.num)
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == BigInt::one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

// ============================================================================
// 3. Bareiss Fraction-Free Integer Determinant & Exact PSD Verification
// ============================================================================

/// Fraction-free Bareiss algorithm (Bareiss 1968) computing the exact integer determinant
/// of an n x n integer matrix using only exact integer arithmetic.
fn bareiss_det_int(mat: &[Vec<BigInt>]) -> BigInt {
    let n = mat.len();
    if n == 0 {
        return BigInt::one();
    }
    let mut a: Vec<Vec<BigInt>> = mat.to_vec();
    let mut sign_neg = false;
    let mut prev_pivot = BigInt::one();

    for k in 0..n {
        if a[k][k].is_zero() {
            let mut swap_row = None;
            for r in (k + 1)..n {
                if !a[r][k].is_zero() {
                    swap_row = Some(r);
                    break;
                }
            }
            match swap_row {
                Some(r) => {
                    a.swap(k, r);
                    sign_neg = !sign_neg;
                }
                None => return BigInt::zero(),
            }
        }
        let pivot = a[k][k].clone();
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = &(&pivot * &a[i][j]) - &(&a[i][k] * &a[k][j]);
                a[i][j] = num.div_exact(&prev_pivot);
            }
            a[i][k] = BigInt::zero();
        }
        prev_pivot = pivot;
    }

    let det = a[n - 1][n - 1].clone();
    if sign_neg { -&det } else { det }
}

/// Checks that a symmetric rational matrix W is positive semidefinite (W >= 0)
/// by clearing denominators to an exact integer matrix and verifying ALL
/// 2^n - 1 non-empty principal minors are >= 0 using the exact Bareiss determinant.
fn bareiss_verify_psd(w: &[Vec<BigRat>]) -> bool {
    let n = w.len();
    // Symmetry check
    for i in 0..n {
        for j in 0..n {
            if w[i][j] != w[j][i] {
                return false;
            }
        }
    }
    // Common positive denominator LCM
    let mut lcm = BigInt::one();
    for row in w {
        for entry in row {
            let g = BigInt::gcd(&lcm, &entry.den);
            lcm = &lcm.div_exact(&g) * &entry.den;
        }
    }
    let int_mat: Vec<Vec<BigInt>> = w
        .iter()
        .map(|row| {
            row.iter()
                .map(|entry| &entry.num * &lcm.div_exact(&entry.den))
                .collect()
        })
        .collect();

    // Check every non-empty principal minor (n <= 6 => at most 63 minors)
    for mask in 1usize..(1usize << n) {
        let idxs: Vec<usize> = (0..n).filter(|&i| (mask & (1 << i)) != 0).collect();
        let sub: Vec<Vec<BigInt>> = idxs
            .iter()
            .map(|&i| idxs.iter().map(|&j| int_mat[i][j].clone()).collect())
            .collect();
        let det = bareiss_det_int(&sub);
        if det.is_neg() {
            return false;
        }
    }
    true
}

// ============================================================================
// 4. Exact Polynomial & Bernstein Arithmetic
// ============================================================================

type Poly = Vec<BigRat>;

fn poly_add(a: &[BigRat], b: &[BigRat]) -> Poly {
    let n = a.len().max(b.len());
    (0..n)
        .map(|i| {
            let av = a.get(i).cloned().unwrap_or_else(BigRat::zero);
            let bv = b.get(i).cloned().unwrap_or_else(BigRat::zero);
            &av + &bv
        })
        .collect()
}

fn poly_scale(a: &[BigRat], s: &BigRat) -> Poly {
    a.iter().map(|c| c * s).collect()
}

fn poly_mul(a: &[BigRat], b: &[BigRat]) -> Poly {
    if a.is_empty() || b.is_empty() {
        return vec![BigRat::zero()];
    }
    let mut res = vec![BigRat::zero(); a.len() + b.len() - 1];
    for (i, av) in a.iter().enumerate() {
        if av.is_zero() {
            continue;
        }
        for (j, bv) in b.iter().enumerate() {
            if !bv.is_zero() {
                res[i + j] = &res[i + j] + &(av * bv);
            }
        }
    }
    res
}

fn poly_mul_x(a: &[BigRat]) -> Poly {
    let mut out = Vec::with_capacity(a.len() + 1);
    out.push(BigRat::zero());
    out.extend_from_slice(a);
    out
}

fn poly_deg(p: &[BigRat]) -> usize {
    let mut d = p.len().saturating_sub(1);
    while d > 0 && p[d].is_zero() {
        d -= 1;
    }
    d
}

/// Exact Bernstein expansion of (b - a)^d * P((a*v + b*u)/(b - a)) = sum_{j=0}^d c_j u^j v^{d-j}
fn bernstein_coeffs(p: &[BigRat], a: &BigRat, b: &BigRat) -> Vec<BigRat> {
    let d = poly_deg(p);
    let mut res = vec![BigRat::zero(); d + 1];
    for k in 0..=d {
        if p[k].is_zero() {
            continue;
        }
        let mut poly = vec![p[k].clone()];
        for _ in 0..k {
            let mut nxt = vec![BigRat::zero(); poly.len() + 1];
            for (idx, val) in poly.iter().enumerate() {
                nxt[idx] = &nxt[idx] + &(val * a);
                nxt[idx + 1] = &nxt[idx + 1] + &(val * b);
            }
            poly = nxt;
        }
        for _ in 0..(d - k) {
            let mut nxt = vec![BigRat::zero(); poly.len() + 1];
            for (idx, val) in poly.iter().enumerate() {
                nxt[idx] = &nxt[idx] + val;
                nxt[idx + 1] = &nxt[idx + 1] + val;
            }
            poly = nxt;
        }
        for j in 0..=d {
            res[j] = &res[j] + &poly[j];
        }
    }
    res
}

// ============================================================================
// 5. Minimal Zero-Float JSON Parser for certificates.json
// ============================================================================

#[derive(Clone, Debug)]
enum JsonVal {
    Str(String),
    Int(BigInt),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    fn get(&self, key: &str) -> Result<&JsonVal, String> {
        match self {
            JsonVal::Obj(entries) => entries
                .iter()
                .find(|(k, _)| k == key)
                .map(|(_, v)| v)
                .ok_or_else(|| format!("missing key '{key}'")),
            _ => Err(format!("expected object for key '{key}'")),
        }
    }

    fn as_str(&self) -> Result<&str, String> {
        match self {
            JsonVal::Str(s) => Ok(s),
            _ => Err("expected string".to_string()),
        }
    }

    fn as_usize(&self) -> Result<usize, String> {
        match self {
            JsonVal::Int(n) => n
                .to_string()
                .parse::<usize>()
                .map_err(|e| format!("invalid usize: {e}")),
            _ => Err("expected integer".to_string()),
        }
    }

    fn as_arr(&self) -> Result<&[JsonVal], String> {
        match self {
            JsonVal::Arr(v) => Ok(v),
            _ => Err("expected array".to_string()),
        }
    }

    fn as_rat(&self) -> Result<BigRat, String> {
        let arr = self.as_arr()?;
        if arr.len() != 2 {
            return Err("expected [num, den] rational pair".to_string());
        }
        let num = match &arr[0] {
            JsonVal::Int(n) => n.clone(),
            _ => return Err("rational numerator must be integer".to_string()),
        };
        let den = match &arr[1] {
            JsonVal::Int(d) => d.clone(),
            _ => return Err("rational denominator must be integer".to_string()),
        };
        if !den.is_pos() {
            return Err("rational denominator must be positive".to_string());
        }
        Ok(BigRat::new(num, den))
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self {
            bytes: s.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        if self.pos >= self.bytes.len() {
            return Err("unexpected EOF".to_string());
        }
        match self.bytes[self.pos] {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b'-' | b'0'..=b'9' => self.parse_int(),
            c => Err(format!("unexpected char '{}' at {}", c as char, self.pos)),
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("expected '\"'".to_string());
        }
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos] != b'"' {
            self.pos += 1;
        }
        if self.pos >= self.bytes.len() {
            return Err("unterminated string".to_string());
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| e.to_string())?
            .to_string();
        self.pos += 1;
        Ok(s)
    }

    fn parse_int(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.bytes[self.pos] == b'-' {
            self.pos += 1;
        }
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| e.to_string())?;
        Ok(JsonVal::Int(BigInt::from_str_decimal(s)?))
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        loop {
            self.skip_ws();
            if self.bytes.get(self.pos) == Some(&b']') {
                self.pos += 1;
                return Ok(JsonVal::Arr(items));
            }
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut entries = Vec::new();
        loop {
            self.skip_ws();
            if self.bytes.get(self.pos) == Some(&b'}') {
                self.pos += 1;
                return Ok(JsonVal::Obj(entries));
            }
            let key = self.parse_str()?;
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return Err(format!("expected ':' at {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_val()?;
            entries.push((key, val));
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
            }
        }
    }
}

// ============================================================================
// 6. Domain Models & Certificate Verification
// ============================================================================

#[derive(Clone)]
struct DualTerm {
    weight: BigRat,
    is_even: bool,
    vec: Vec<BigRat>,
}

#[derive(Clone)]
struct SubintervalCert {
    a: BigRat,
    b: BigRat,
    terms: Vec<DualTerm>,
}

#[derive(Clone)]
struct QmCert {
    name: String,
    mu: BigRat,
    g: BigRat,
    e_tail: BigRat,
    e_lb: BigRat,
    k_max: usize,
    subintervals: Vec<SubintervalCert>,
}

#[derive(Clone)]
struct MmCert {
    name: String,
    g: BigRat,
    t2_lb: BigRat,
    t2_ub: BigRat,
    k_max: usize,
    lower_subintervals: Vec<SubintervalCert>,
    upper_subintervals: Vec<SubintervalCert>,
}

fn parse_terms(val: &JsonVal) -> Result<Vec<DualTerm>, String> {
    let mut out = Vec::new();
    for item in val.as_arr()? {
        let weight = item.get("weight")?.as_rat()?;
        let blk = item.get("block")?.as_str()?;
        let is_even = match blk {
            "even" => true,
            "odd" => false,
            _ => return Err(format!("invalid block '{blk}'")),
        };
        let mut vec = Vec::new();
        for x in item.get("vec")?.as_arr()? {
            vec.push(x.as_rat()?);
        }
        out.push(DualTerm {
            weight,
            is_even,
            vec,
        });
    }
    Ok(out)
}

fn parse_subintervals(val: &JsonVal) -> Result<Vec<SubintervalCert>, String> {
    let mut out = Vec::new();
    for item in val.as_arr()? {
        out.push(SubintervalCert {
            a: item.get("a")?.as_rat()?,
            b: item.get("b")?.as_rat()?,
            terms: parse_terms(item.get("terms")?)?,
        });
    }
    Ok(out)
}

fn parse_certs(json_str: &str) -> Result<(Vec<QmCert>, Vec<MmCert>), String> {
    let mut parser = JsonParser::new(json_str);
    let root = parser.parse_val()?;
    let mut qm_list = Vec::new();
    for item in root.get("qm")?.as_arr()? {
        qm_list.push(QmCert {
            name: item.get("name")?.as_str()?.to_string(),
            mu: item.get("mu")?.as_rat()?,
            g: item.get("g")?.as_rat()?,
            e_tail: item.get("e_tail")?.as_rat()?,
            e_lb: item.get("e_lb")?.as_rat()?,
            k_max: item.get("k_max")?.as_usize()?,
            subintervals: parse_subintervals(item.get("subintervals")?)?,
        });
    }
    let mut mm_list = Vec::new();
    for item in root.get("matrix_model")?.as_arr()? {
        mm_list.push(MmCert {
            name: item.get("name")?.as_str()?.to_string(),
            g: item.get("g")?.as_rat()?,
            t2_lb: item.get("t2_lb")?.as_rat()?,
            t2_ub: item.get("t2_ub")?.as_rat()?,
            k_max: item.get("k_max")?.as_usize()?,
            lower_subintervals: parse_subintervals(item.get("lower_subintervals")?)?,
            upper_subintervals: parse_subintervals(item.get("upper_subintervals")?)?,
        });
    }
    Ok((qm_list, mm_list))
}

fn build_gram_and_verify_bareiss(terms: &[DualTerm], k_max: usize) -> Result<(), String> {
    let mut w_even = vec![vec![BigRat::zero(); k_max]; k_max];
    let mut w_odd = vec![vec![BigRat::zero(); k_max]; k_max];
    for t in terms {
        if !t.weight.is_pos() {
            return Err(format!("non-positive dual weight: {}", t.weight));
        }
        if t.vec.len() > k_max {
            return Err("dual vector length exceeds k_max".to_string());
        }
        let target = if t.is_even { &mut w_even } else { &mut w_odd };
        for i in 0..t.vec.len() {
            for j in 0..t.vec.len() {
                let prod = &(&t.weight * &t.vec[i]) * &t.vec[j];
                target[i][j] = &target[i][j] + &prod;
            }
        }
    }
    if !bareiss_verify_psd(&w_even) {
        return Err("Bareiss PSD check failed for even Gram matrix".to_string());
    }
    if !bareiss_verify_psd(&w_odd) {
        return Err("Bareiss PSD check failed for odd Gram matrix".to_string());
    }
    Ok(())
}

fn qm_moment_polys(mu: &BigRat, g: &BigRat, max_k: usize) -> (Vec<Poly>, Vec<Poly>) {
    let mut a_polys: Vec<Poly> = vec![vec![BigRat::one()], vec![BigRat::zero()]];
    let mut b_polys: Vec<Poly> = vec![vec![BigRat::zero()], vec![BigRat::one()]];
    for m in 1..max_k {
        let c_e = BigRat::from_i128((4 * (2 * m - 1)) as i128);
        let c_mu = &BigRat::from_i128(-((4 * 2 * m) as i128)) * mu;
        let mut num_a = poly_add(
            &poly_scale(&poly_mul_x(&a_polys[m - 1]), &c_e),
            &poly_scale(&a_polys[m], &c_mu),
        );
        let mut num_b = poly_add(
            &poly_scale(&poly_mul_x(&b_polys[m - 1]), &c_e),
            &poly_scale(&b_polys[m], &c_mu),
        );
        if m >= 2 {
            let c3 = BigRat::from_i128(((2 * m - 1) * (2 * m - 2) * (2 * m - 3)) as i128);
            num_a = poly_add(&num_a, &poly_scale(&a_polys[m - 2], &c3));
            num_b = poly_add(&num_b, &poly_scale(&b_polys[m - 2], &c3));
        }
        let inv_den = &BigRat::one() / &(&BigRat::from_i128((4 * (2 * m + 1)) as i128) * g);
        a_polys.push(poly_scale(&num_a, &inv_den));
        b_polys.push(poly_scale(&num_b, &inv_den));
    }
    (a_polys, b_polys)
}

fn verify_qm_cert(cert: &QmCert) -> Result<(), String> {
    if !cert.g.is_pos() {
        return Err(format!("{}: g must be > 0", cert.name));
    }
    // Verify analytical tail bound:
    // If mu >= 0, E >= 0 is proved from 4E = 8 mu t2 + 12 g t4 >= 0.
    // For general mu, E >= -mu^2 / (3 g) is proved from 4E + 4 mu^2/(3g) = 12 g (t4 - t2^2) + 12 g (t2 + mu/(3g))^2 >= 0.
    let analytic_tail = if cert.mu.is_nonneg() {
        BigRat::zero()
    } else {
        let neg_mu2 = -&(&cert.mu * &cert.mu);
        &neg_mu2 / &(&BigRat::from_i128(3) * &cert.g)
    };
    if cert.e_tail > analytic_tail {
        return Err(format!(
            "{}: e_tail {} exceeds analytical tail {}",
            cert.name, cert.e_tail, analytic_tail
        ));
    }
    if cert.subintervals.is_empty() {
        return Err(format!("{}: empty subintervals", cert.name));
    }
    if cert.subintervals[0].a != cert.e_tail {
        return Err(format!("{}: first subinterval does not start at e_tail", cert.name));
    }
    if cert.subintervals.last().unwrap().b != cert.e_lb {
        return Err(format!("{}: last subinterval does not end at e_lb", cert.name));
    }

    let (a_polys, b_polys) = qm_moment_polys(&cert.mu, &cert.g, 2 * cert.k_max + 2);
    for (idx, sub) in cert.subintervals.iter().enumerate() {
        if sub.a >= sub.b {
            return Err(format!("{}: subinterval {idx} has a >= b", cert.name));
        }
        if idx > 0 && sub.a != cert.subintervals[idx - 1].b {
            return Err(format!("{}: gap/overlap before subinterval {idx}", cert.name));
        }
        build_gram_and_verify_bareiss(&sub.terms, cert.k_max)?;

        let mut p0: Poly = vec![BigRat::zero()];
        let mut p1: Poly = vec![BigRat::zero()];
        for t in &sub.terms {
            let off = if t.is_even { 0 } else { 1 };
            let k = t.vec.len();
            for i in 0..k {
                for j in 0..k {
                    let c = -&(&(&t.weight * &t.vec[i]) * &t.vec[j]);
                    if !c.is_zero() {
                        p0 = poly_add(&p0, &poly_scale(&a_polys[i + j + off], &c));
                        p1 = poly_add(&p1, &poly_scale(&b_polys[i + j + off], &c));
                    }
                }
            }
        }
        let b0 = bernstein_coeffs(&p0, &sub.a, &sub.b);
        let b1 = bernstein_coeffs(&p1, &sub.a, &sub.b);
        if !b0.iter().all(BigRat::is_pos) {
            return Err(format!(
                "{}: subinterval {idx} failed strict Bernstein positivity for P0",
                cert.name
            ));
        }
        if !b1.iter().all(BigRat::is_nonneg) {
            return Err(format!(
                "{}: subinterval {idx} failed Bernstein non-negativity for P1",
                cert.name
            ));
        }
    }
    Ok(())
}

fn mm_moment_polys(g: &BigRat, max_k: usize) -> Vec<Poly> {
    let mut t: Vec<Poly> = vec![vec![BigRat::one()], vec![BigRat::zero(), BigRat::one()]];
    let inv_g = &BigRat::one() / g;
    let neg_one = BigRat::from_i128(-1);
    for m in 1..max_k {
        let mut rhs = vec![BigRat::zero()];
        for k in 0..m {
            rhs = poly_add(&rhs, &poly_mul(&t[k], &t[m - 1 - k]));
        }
        let num = poly_add(&rhs, &poly_scale(&t[m], &neg_one));
        t.push(poly_scale(&num, &inv_g));
    }
    t
}

fn verify_mm_side(
    name: &str,
    side: &str,
    start: &BigRat,
    end: &BigRat,
    subs: &[SubintervalCert],
    t_polys: &[Poly],
    k_max: usize,
) -> Result<(), String> {
    if subs.is_empty() {
        return Err(format!("{name} ({side}): empty subintervals"));
    }
    if &subs[0].a != start || &subs.last().unwrap().b != end {
        return Err(format!("{name} ({side}): endpoints do not cover [{start}, {end}]"));
    }
    for (idx, sub) in subs.iter().enumerate() {
        if sub.a >= sub.b {
            return Err(format!("{name} ({side}): subinterval {idx} has a >= b"));
        }
        if idx > 0 && sub.a != subs[idx - 1].b {
            return Err(format!("{name} ({side}): gap before subinterval {idx}"));
        }
        build_gram_and_verify_bareiss(&sub.terms, k_max)?;

        let mut p: Poly = vec![BigRat::zero()];
        for t in &sub.terms {
            let off = if t.is_even { 0 } else { 1 };
            let k = t.vec.len();
            for i in 0..k {
                for j in 0..k {
                    let c = -&(&(&t.weight * &t.vec[i]) * &t.vec[j]);
                    if !c.is_zero() {
                        p = poly_add(&p, &poly_scale(&t_polys[i + j + off], &c));
                    }
                }
            }
        }
        let bern = bernstein_coeffs(&p, &sub.a, &sub.b);
        if !bern.iter().all(BigRat::is_pos) {
            return Err(format!(
                "{name} ({side}): subinterval {idx} failed strict Bernstein positivity"
            ));
        }
    }
    Ok(())
}

fn verify_mm_cert(cert: &MmCert) -> Result<(), String> {
    if !cert.g.is_pos() {
        return Err(format!("{}: g must be > 0", cert.name));
    }
    if !(BigRat::zero() < cert.t2_lb && cert.t2_lb < cert.t2_ub && cert.t2_ub < BigRat::one()) {
        return Err(format!("{}: invalid bounds 0 < L < U < 1", cert.name));
    }
    let t_polys = mm_moment_polys(&cert.g, 2 * cert.k_max + 1);
    verify_mm_side(
        &cert.name,
        "lower",
        &BigRat::zero(),
        &cert.t2_lb,
        &cert.lower_subintervals,
        &t_polys,
        cert.k_max,
    )?;
    verify_mm_side(
        &cert.name,
        "upper",
        &cert.t2_ub,
        &BigRat::one(),
        &cert.upper_subintervals,
        &t_polys,
        cert.k_max,
    )?;
    Ok(())
}

fn run_negative_tamper_tests(qm_list: &[QmCert], mm_list: &[MmCert]) -> Result<(), String> {
    // 1. QM false bound (E_LB = 3/2 > E0 for AHO g=1)
    let mut bad_qm = qm_list[1].clone();
    bad_qm.e_lb = BigRat::new(BigInt::from_i128(3), BigInt::from_i128(2));
    bad_qm.subintervals.last_mut().unwrap().b = bad_qm.e_lb.clone();
    if verify_qm_cert(&bad_qm).is_ok() {
        return Err("Tamper test 1 failed: accepted false QM bound E_LB=3/2".to_string());
    }

    // 2. QM negative dual weight
    let mut bad_w = qm_list[0].clone();
    bad_w.subintervals[0].terms[0].weight = -&bad_w.subintervals[0].terms[0].weight;
    if verify_qm_cert(&bad_w).is_ok() {
        return Err("Tamper test 2 failed: accepted negative dual weight".to_string());
    }

    // 3. QM interval gap
    let mut bad_gap = qm_list[2].clone();
    bad_gap.subintervals[0].b = &bad_gap.subintervals[0].b
        - &BigRat::new(BigInt::from_i128(1), BigInt::from_i128(1_000_000));
    if verify_qm_cert(&bad_gap).is_ok() {
        return Err("Tamper test 3 failed: accepted gapped interval cover".to_string());
    }

    // 4. Matrix Model false lower bound above exact BIPZ t2
    let mut bad_mm = mm_list[5].clone();
    bad_mm.t2_lb = BigRat::new(BigInt::from_i128(52), BigInt::from_i128(100));
    bad_mm.lower_subintervals.last_mut().unwrap().b = bad_mm.t2_lb.clone();
    if verify_mm_cert(&bad_mm).is_ok() {
        return Err("Tamper test 4 failed: accepted false MM lower bound".to_string());
    }

    // 5. Matrix Model perturbed dual vector
    let mut bad_vec = mm_list[3].clone();
    bad_vec.lower_subintervals[0].terms[0].vec[0] = &bad_vec.lower_subintervals[0].terms[0].vec[0]
        + &BigRat::from_i128(10);
    if verify_mm_cert(&bad_vec).is_ok() {
        return Err("Tamper test 5 failed: accepted corrupted dual vector".to_string());
    }

    // 6. Bareiss PSD checker rejects indefinite matrix [[1, 2], [2, 1]] (det = -3 < 0)
    let indef = vec![
        vec![BigRat::from_i128(1), BigRat::from_i128(2)],
        vec![BigRat::from_i128(2), BigRat::from_i128(1)],
    ];
    if bareiss_verify_psd(&indef) {
        return Err("Tamper test 6 failed: Bareiss accepted indefinite matrix".to_string());
    }

    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let path = args
        .get(1)
        .map(String::as_str)
        .unwrap_or("../certificates.json");
    let content = fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("ERROR reading {path}: {e}");
        process::exit(1);
    });
    let (qm_list, mm_list) = parse_certs(&content).unwrap_or_else(|e| {
        eprintln!("ERROR parsing JSON: {e}");
        process::exit(1);
    });

    println!("=== ZERO-FLOAT EXACT RATIONAL BAREISS/BERNSTEIN VERIFIER ===");
    for cert in &qm_list {
        match verify_qm_cert(cert) {
            Ok(()) => println!(
                "  [PASS] QM {:14} | mu={:3}, g={:4} | E_0 > {:10} | {} subintervals",
                cert.name,
                cert.mu,
                cert.g,
                cert.e_lb,
                cert.subintervals.len()
            ),
            Err(e) => {
                eprintln!("  [FAIL] {e}");
                process::exit(1);
            }
        }
    }
    for cert in &mm_list {
        match verify_mm_cert(cert) {
            Ok(()) => println!(
                "  [PASS] MM {:12} | g={:4} | {:14} < t_2 < {:14} | {}+{} subintervals",
                cert.name,
                cert.g,
                cert.t2_lb,
                cert.t2_ub,
                cert.lower_subintervals.len(),
                cert.upper_subintervals.len()
            ),
            Err(e) => {
                eprintln!("  [FAIL] {e}");
                process::exit(1);
            }
        }
    }

    match run_negative_tamper_tests(&qm_list, &mm_list) {
        Ok(()) => println!("  [PASS] All 6 negative tamper tests rejected as expected."),
        Err(e) => {
            eprintln!("  [FAIL] {e}");
            process::exit(1);
        }
    }
    println!(
        "ALL {} CERTIFICATES + 6 NEGATIVE TAMPER TESTS VERIFIED WITH ZERO FLOATS AND ZERO UNSAFE.",
        qm_list.len() + mm_list.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bareiss_det_and_psd() {
        let psd = vec![
            vec![BigRat::from_i128(4), BigRat::from_i128(2)],
            vec![BigRat::from_i128(2), BigRat::from_i128(1)],
        ];
        assert!(bareiss_verify_psd(&psd));
        let indef = vec![
            vec![BigRat::from_i128(1), BigRat::from_i128(2)],
            vec![BigRat::from_i128(2), BigRat::from_i128(1)],
        ];
        assert!(!bareiss_verify_psd(&indef));
    }

    #[test]
    fn test_all_certificates_and_tamper_suite() {
        let content = fs::read_to_string("../certificates.json").expect("read certificates.json");
        let (qm_list, mm_list) = parse_certs(&content).expect("parse certificates.json");
        for c in &qm_list {
            verify_qm_cert(c).expect("QM cert must pass");
        }
        for c in &mm_list {
            verify_mm_cert(c).expect("MM cert must pass");
        }
        run_negative_tamper_tests(&qm_list, &mm_list).expect("all tamper tests must be rejected");
    }
}
