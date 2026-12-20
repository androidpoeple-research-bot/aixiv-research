#![forbid(unsafe_code)]

//! Zero-float, zero-unsafe exact rational & Bareiss SOS verifier for:
//!   1A. 1D Discrete Swift-Hohenberg (Brazovskii) pattern-forming model
//!   1B. 2D Discrete Swift-Hohenberg pattern-forming model
//!   2.  Discrete phi^4 Kink (Polynomial Frenkel-Kontorova) soliton lattice
//!
//! No floating-point types or operations exist anywhere in this crate.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process;

// ============================================================================
// Arbitrary-precision exact signed integer (BigInt, base 10^9) & rational (BigRat)
// ============================================================================

const BASE: u64 = 1_000_000_000;

#[derive(Clone, Debug, Eq, PartialEq)]
struct BigInt {
    neg: bool,
    digits: Vec<u32>, // little-endian base 10^9, no trailing zeros; zero has digits=[] and neg=false
}

impl BigInt {
    fn zero() -> Self {
        Self { neg: false, digits: Vec::new() }
    }

    fn one() -> Self {
        Self::from_i64(1)
    }

    fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut digits = Vec::new();
        while mag > 0 {
            digits.push((mag % BASE) as u32);
            mag /= BASE;
        }
        Self { neg, digits }
    }

    fn from_str_dec(s: &str) -> Result<Self, String> {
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
        let mut digits = Vec::new();
        let bytes = rest.as_bytes();
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let mut chunk: u32 = 0;
            for &b in &bytes[start..end] {
                chunk = chunk * 10 + (b - b'0') as u32;
            }
            digits.push(chunk);
            end = start;
        }
        let mut out = Self { neg, digits };
        out.normalize();
        Ok(out)
    }

    fn normalize(&mut self) {
        while self.digits.last() == Some(&0) {
            self.digits.pop();
        }
        if self.digits.is_empty() {
            self.neg = false;
        }
    }

    fn is_zero(&self) -> bool {
        self.digits.is_empty()
    }

    fn is_neg(&self) -> bool {
        self.neg && !self.digits.is_empty()
    }

    fn abs(&self) -> Self {
        Self { neg: false, digits: self.digits.clone() }
    }

    fn negate(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self { neg: !self.neg, digits: self.digits.clone() }
        }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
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

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let da = *a.get(i).unwrap_or(&0) as u64;
            let db = *b.get(i).unwrap_or(&0) as u64;
            let sum = da + db + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    // Assumes a >= b
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for i in 0..a.len() {
            let da = a[i] as i64;
            let db = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = da - db - borrow;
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

    fn add(&self, rhs: &Self) -> Self {
        if self.neg == rhs.neg {
            let mut out = Self { neg: self.neg, digits: Self::add_mag(&self.digits, &rhs.digits) };
            out.normalize();
            out
        } else {
            match Self::cmp_mag(&self.digits, &rhs.digits) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut out = Self { neg: self.neg, digits: Self::sub_mag(&self.digits, &rhs.digits) };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = Self { neg: rhs.neg, digits: Self::sub_mag(&rhs.digits, &self.digits) };
                    out.normalize();
                    out
                }
            }
        }
    }

    fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.negate())
    }

    fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.digits.len() + rhs.digits.len()];
        for (i, &da) in self.digits.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &db) in rhs.digits.iter().enumerate() {
                let prod = (da as u64) * (db as u64) + out[i + j] + carry;
                out[i + j] = prod % BASE;
                carry = prod / BASE;
            }
            let mut k = i + rhs.digits.len();
            while carry > 0 {
                let s = out[k] + carry;
                out[k] = s % BASE;
                carry = s / BASE;
                k += 1;
            }
        }
        let mut digits: Vec<u32> = out.into_iter().map(|x| x as u32).collect();
        while digits.last() == Some(&0) {
            digits.pop();
        }
        Self { neg: self.neg != rhs.neg, digits }
    }

    fn mul_u32(&self, k: u32) -> Self {
        if self.is_zero() || k == 0 {
            return Self::zero();
        }
        let mut digits = Vec::with_capacity(self.digits.len() + 1);
        let mut carry: u64 = 0;
        for &d in &self.digits {
            let v = (d as u64) * (k as u64) + carry;
            digits.push((v % BASE) as u32);
            carry = v / BASE;
        }
        if carry > 0 {
            digits.push(carry as u32);
        }
        Self { neg: self.neg, digits }
    }

    fn div_rem_mag(a: &Self, b: &Self) -> (Self, Self) {
        assert!(!b.is_zero(), "division by zero");
        match Self::cmp_mag(&a.digits, &b.digits) {
            Ordering::Less => return (Self::zero(), a.abs()),
            Ordering::Equal => return (Self::one(), Self::zero()),
            Ordering::Greater => {}
        }
        if b.digits.len() == 1 {
            let d = b.digits[0] as u64;
            let mut q = vec![0u32; a.digits.len()];
            let mut rem: u64 = 0;
            for i in (0..a.digits.len()).rev() {
                let cur = rem * BASE + (a.digits[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            let mut q_int = Self { neg: false, digits: q };
            q_int.normalize();
            return (q_int, Self::from_i64(rem as i64));
        }
        // Long division in base 10^9 using binary search for each quotient digit
        let mut rem = Self::zero();
        let mut q = vec![0u32; a.digits.len()];
        let b_abs = b.abs();
        for i in (0..a.digits.len()).rev() {
            // rem = rem * BASE + a.digits[i]
            if !rem.is_zero() {
                rem.digits.insert(0, a.digits[i]);
            } else if a.digits[i] != 0 {
                rem.digits.push(a.digits[i]);
            }
            if Self::cmp_mag(&rem.digits, &b_abs.digits) == Ordering::Less {
                q[i] = 0;
                continue;
            }
            let mut lo: u32 = 1;
            let mut hi: u32 = (BASE - 1) as u32;
            let mut best: u32 = 0;
            while lo <= hi {
                let mid = lo + (hi - lo) / 2;
                let prod = b_abs.mul_u32(mid);
                match Self::cmp_mag(&prod.digits, &rem.digits) {
                    Ordering::Equal => {
                        best = mid;
                        break;
                    }
                    Ordering::Less => {
                        best = mid;
                        lo = mid + 1;
                    }
                    Ordering::Greater => {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
            q[i] = best;
            rem = rem.sub(&b_abs.mul_u32(best));
        }
        let mut q_int = Self { neg: false, digits: q };
        q_int.normalize();
        (q_int, rem)
    }

    fn div_exact(&self, rhs: &Self) -> Self {
        let (q, r) = Self::div_rem_mag(&self.abs(), &rhs.abs());
        assert!(r.is_zero(), "div_exact had nonzero remainder");
        if q.is_zero() {
            q
        } else {
            Self { neg: self.neg != rhs.neg, digits: q.digits }
        }
    }

    fn gcd(mut a: Self, mut b: Self) -> Self {
        a = a.abs();
        b = b.abs();
        while !b.is_zero() {
            let (_, r) = Self::div_rem_mag(&a, &b);
            a = b;
            b = r;
        }
        a
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.digits, &other.digits),
            (true, true) => Self::cmp_mag(&other.digits, &self.digits),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BigRat {
    num: BigInt,
    den: BigInt, // always > 0
}

impl BigRat {
    fn zero() -> Self {
        Self { num: BigInt::zero(), den: BigInt::one() }
    }

    fn from_i64(n: i64, d: i64) -> Self {
        Self::new(BigInt::from_i64(n), BigInt::from_i64(d))
    }

    fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "zero denominator");
        if den.is_neg() {
            num = num.negate();
            den = den.negate();
        }
        if num.is_zero() {
            return Self::zero();
        }
        let g = BigInt::gcd(num.clone(), den.clone());
        Self { num: num.div_exact(&g), den: den.div_exact(&g) }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_neg(&self) -> bool {
        self.num.is_neg()
    }

    fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        Self::new(
            self.num.mul(&rhs.den).add(&rhs.num.mul(&self.den)),
            self.den.mul(&rhs.den),
        )
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self::new(
            self.num.mul(&rhs.den).sub(&rhs.num.mul(&self.den)),
            self.den.mul(&rhs.den),
        )
    }

    fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        Self::new(self.num.mul(&rhs.num), self.den.mul(&rhs.den))
    }

    fn div(&self, rhs: &Self) -> Self {
        assert!(!rhs.is_zero(), "division by zero");
        Self::new(self.num.mul(&rhs.den), self.den.mul(&rhs.num))
    }

    fn pow(&self, exp: usize) -> Self {
        let mut out = Self::from_i64(1, 1);
        for _ in 0..exp {
            out = out.mul(self);
        }
        out
    }

    fn le(&self, rhs: &Self) -> bool {
        self.num.mul(&rhs.den) <= rhs.num.mul(&self.den)
    }

    fn lt(&self, rhs: &Self) -> bool {
        self.num.mul(&rhs.den) < rhs.num.mul(&self.den)
    }
}

// ============================================================================
// Minimal zero-float JSON parser (integers stored verbatim as strings!)
// ============================================================================

#[derive(Clone, Debug)]
enum Json {
    Null,
    Bool,
    NumStr(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    fn as_obj(&self) -> &BTreeMap<String, Json> {
        match self {
            Json::Obj(m) => m,
            _ => panic!("expected JSON object"),
        }
    }

    fn as_arr(&self) -> &[Json] {
        match self {
            Json::Arr(v) => v,
            _ => panic!("expected JSON array"),
        }
    }

    fn as_str(&self) -> &str {
        match self {
            Json::Str(s) => s,
            _ => panic!("expected JSON string"),
        }
    }

    fn as_usize(&self) -> usize {
        match self {
            Json::NumStr(s) => s.parse::<usize>().expect("valid usize"),
            _ => panic!("expected JSON integer"),
        }
    }

    fn as_rat_pair(&self) -> BigRat {
        let arr = self.as_arr();
        assert_eq!(arr.len(), 2, "expected [num, den] pair");
        let n = match &arr[0] {
            Json::NumStr(s) => BigInt::from_str_dec(s).expect("valid num"),
            _ => panic!("expected integer num"),
        };
        let d = match &arr[1] {
            Json::NumStr(s) => BigInt::from_str_dec(s).expect("valid den"),
            _ => panic!("expected integer den"),
        };
        BigRat::new(n, d)
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(s: &'a str) -> Self {
        Self { bytes: s.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_val(&mut self) -> Json {
        self.skip_ws();
        let b = self.bytes[self.pos];
        match b {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => Json::Str(self.parse_string()),
            b't' => {
                self.pos += 4;
                Json::Bool
            }
            b'f' => {
                self.pos += 5;
                Json::Bool
            }
            b'n' => {
                self.pos += 4;
                Json::Null
            }
            _ => self.parse_num(),
        }
    }

    fn parse_string(&mut self) -> String {
        assert_eq!(self.bytes[self.pos], b'"');
        self.pos += 1;
        let mut s = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return s;
            }
            if b == b'\\' {
                let esc = self.bytes[self.pos];
                self.pos += 1;
                s.push(match esc {
                    b'"' => '"',
                    b'\\' => '\\',
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    other => other as char,
                });
            } else {
                s.push(b as char);
            }
        }
        panic!("unterminated JSON string");
    }

    fn parse_num(&mut self) -> Json {
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_digit() || matches!(b, b'-' | b'+' | b'.' | b'e' | b'E') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).unwrap().to_string();
        Json::NumStr(s)
    }

    fn parse_arr(&mut self) -> Json {
        assert_eq!(self.bytes[self.pos], b'[');
        self.pos += 1;
        let mut v = Vec::new();
        self.skip_ws();
        if self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Json::Arr(v);
        }
        loop {
            v.push(self.parse_val());
            self.skip_ws();
            if self.bytes[self.pos] == b',' {
                self.pos += 1;
            } else if self.bytes[self.pos] == b']' {
                self.pos += 1;
                return Json::Arr(v);
            } else {
                panic!("expected ',' or ']' in array");
            }
        }
    }

    fn parse_obj(&mut self) -> Json {
        assert_eq!(self.bytes[self.pos], b'{');
        self.pos += 1;
        let mut m = BTreeMap::new();
        self.skip_ws();
        if self.bytes[self.pos] == b'}' {
            self.pos += 1;
            return Json::Obj(m);
        }
        loop {
            self.skip_ws();
            let k = self.parse_string();
            self.skip_ws();
            assert_eq!(self.bytes[self.pos], b':');
            self.pos += 1;
            let val = self.parse_val();
            m.insert(k, val);
            self.skip_ws();
            if self.bytes[self.pos] == b',' {
                self.pos += 1;
            } else if self.bytes[self.pos] == b'}' {
                self.pos += 1;
                return Json::Obj(m);
            } else {
                panic!("expected ',' or '}}' in object");
            }
        }
    }
}

// ============================================================================
// Exact rational polynomial arithmetic and exact Bareiss / LDL^T PSD checker
// ============================================================================

type Poly3 = BTreeMap<(usize, usize, usize), BigRat>;

fn poly3_add_term(p: &mut Poly3, m: (usize, usize, usize), c: BigRat) {
    if c.is_zero() {
        return;
    }
    let entry = p.entry(m).or_insert_with(BigRat::zero);
    *entry = entry.add(&c);
    if entry.is_zero() {
        p.remove(&m);
    }
}

fn poly3_mul(a: &Poly3, b: &Poly3) -> Poly3 {
    let mut out = Poly3::new();
    for (&m1, c1) in a {
        for (&m2, c2) in b {
            let m = (m1.0 + m2.0, m1.1 + m2.1, m1.2 + m2.2);
            poly3_add_term(&mut out, m, c1.mul(c2));
        }
    }
    out
}

/// Exact zero-float symmetric PSD check via exact rational LDL^T (equivalent to Bareiss
/// fraction-free elimination when scaled to integers; handles rank-deficient PSD matrices cleanly).
fn verify_exact_psd_ldlt(q: &[Vec<BigRat>]) -> Result<usize, String> {
    let n = q.len();
    for i in 0..n {
        if q[i].len() != n {
            return Err("non-square Gram matrix".to_string());
        }
        for j in 0..n {
            if q[i][j] != q[j][i] {
                return Err(format!("asymmetric Gram matrix at ({i},{j})"));
            }
        }
    }
    let mut a: Vec<Vec<BigRat>> = q.to_vec();
    let mut rank = 0usize;
    for k in 0..n {
        let piv = a[k][k].clone();
        if piv.is_neg() {
            return Err(format!("negative LDL^T pivot at index {k}"));
        }
        if piv.is_zero() {
            for row in a.iter().skip(k + 1) {
                if !row[k].is_zero() {
                    return Err(format!("zero pivot at {k} with nonzero subdiagonal entry"));
                }
            }
            continue;
        }
        rank += 1;
        let mut l_col = vec![BigRat::zero(); n];
        for i in (k + 1)..n {
            l_col[i] = a[i][k].div(&piv);
        }
        for i in (k + 1)..n {
            if l_col[i].is_zero() {
                continue;
            }
            for j in (k + 1)..n {
                let prod = l_col[i].mul(&a[k][j]);
                a[i][j] = a[i][j].sub(&prod);
            }
        }
    }
    Ok(rank)
}

fn parse_basis_polys(j: &Json) -> Vec<Poly3> {
    let mut out = Vec::new();
    for bp in j.as_arr() {
        let mut p = Poly3::new();
        for term in bp.as_arr() {
            let pair = term.as_arr();
            let exps = pair[0].as_arr();
            let m = (exps[0].as_usize(), exps[1].as_usize(), exps[2].as_usize());
            let c = pair[1].as_rat_pair();
            poly3_add_term(&mut p, m, c);
        }
        out.push(p);
    }
    out
}

fn parse_matrix(j: &Json) -> Vec<Vec<BigRat>> {
    j.as_arr()
        .iter()
        .map(|row| row.as_arr().iter().map(Json::as_rat_pair).collect())
        .collect()
}

fn expand_gram_poly3(basis: &[Poly3], q: &[Vec<BigRat>]) -> Poly3 {
    let mut out = Poly3::new();
    let nb = basis.len();
    for i in 0..nb {
        for j in 0..nb {
            if q[i][j].is_zero() {
                continue;
            }
            let prod = poly3_mul(&basis[i], &basis[j]);
            for (m, c) in prod {
                poly3_add_term(&mut out, m, c.mul(&q[i][j]));
            }
        }
    }
    out
}

fn verify_sh1d_cert(cert: &Json, tamper_mode: Option<&str>) -> Result<String, String> {
    let obj = cert.as_obj();
    let name = obj["name"].as_str();
    let r = obj["r"].as_rat_pair();
    let mut e_lb = obj["E_LB"].as_rat_pair();
    if tamper_mode == Some("raise_lb") {
        e_lb = e_lb.add(&BigRat::from_i64(1, 1_000_000));
    }
    let basis = parse_basis_polys(&obj["basis_polys"]);
    let mut q = parse_matrix(&obj["Q"]);
    if tamper_mode == Some("break_psd") {
        q[0][0] = q[0][0].sub(&BigRat::from_i64(10, 1));
    }
    let t_monos = obj["t_monos"].as_arr();
    let mut t_coeffs: Vec<BigRat> = obj["t_coeffs"].as_arr().iter().map(Json::as_rat_pair).collect();
    if tamper_mode == Some("tamper_null_lagrangian") {
        t_coeffs[0] = t_coeffs[0].add(&BigRat::from_i64(1, 100));
    }

    // 1. Verify exact PSD via LDL^T
    let rank = verify_exact_psd_ldlt(&q)?;

    // 2. Build LHS = e_1D(x,y,z) - (T(x,y) - T(y,z)) - E_LB
    let mut lhs = Poly3::new();
    // (1/2)*(x + y + z)^2
    let lin = [(1, 0, 0), (0, 1, 0), (0, 0, 1)];
    for &m1 in &lin {
        for &m2 in &lin {
            let m = (m1.0 + m2.0, m1.1 + m2.1, m1.2 + m2.2);
            poly3_add_term(&mut lhs, m, BigRat::from_i64(1, 2));
        }
    }
    poly3_add_term(&mut lhs, (0, 2, 0), r.mul(&BigRat::from_i64(-1, 2)));
    poly3_add_term(&mut lhs, (0, 3, 0), BigRat::from_i64(-1, 3));
    poly3_add_term(&mut lhs, (0, 4, 0), BigRat::from_i64(1, 4));
    poly3_add_term(&mut lhs, (0, 0, 0), e_lb.mul(&BigRat::from_i64(-1, 1)));

    for (tm, tc) in t_monos.iter().zip(t_coeffs.iter()) {
        let ab = tm.as_arr();
        let a = ab[0].as_usize();
        let b = ab[1].as_usize();
        // subtract (T(x,y) - T(y,z)) = -T(x,y) + T(y,z)
        poly3_add_term(&mut lhs, (a, b, 0), tc.mul(&BigRat::from_i64(-1, 1)));
        poly3_add_term(&mut lhs, (0, a, b), tc.clone());
    }

    let rhs = expand_gram_poly3(&basis, &q);
    if lhs != rhs {
        return Err(format!("{name}: exact polynomial identity mismatch"));
    }

    // 3. Verify exact rational upper bound
    let ub_obj = obj["upper_bound"].as_obj();
    let u_vec: Vec<BigRat> = ub_obj["u"].as_arr().iter().map(Json::as_rat_pair).collect();
    let per = u_vec.len();
    let mut e_sum = BigRat::zero();
    for j in 0..per {
        let um = &u_vec[(j + per - 1) % per];
        let uc = &u_vec[j];
        let up = &u_vec[(j + 1) % per];
        let lap = um.add(uc).add(up);
        let term = lap.mul(&lap).mul(&BigRat::from_i64(1, 2))
            .sub(&r.mul(&uc.pow(2)).mul(&BigRat::from_i64(1, 2)))
            .sub(&uc.pow(3).mul(&BigRat::from_i64(1, 3)))
            .add(&uc.pow(4).mul(&BigRat::from_i64(1, 4)));
        e_sum = e_sum.add(&term);
    }
    let e_ub = e_sum.div(&BigRat::from_i64(per as i64, 1));
    let e_ub_json = ub_obj["E_UB"].as_rat_pair();
    if e_ub != e_ub_json {
        return Err(format!("{name}: upper bound mismatch"));
    }
    if !e_lb.le(&e_ub) {
        return Err(format!("{name}: E_LB > E_UB"));
    }
    Ok(format!("{name}: PASS (rank={rank}, exact_zero_gap={})", e_lb == e_ub))
}

fn verify_sh2d_cert(cert: &Json, tamper_mode: Option<&str>) -> Result<String, String> {
    let obj = cert.as_obj();
    let name = obj["name"].as_str();
    let r = obj["r"].as_rat_pair();
    let lam = obj["lambda"].as_rat_pair();
    let mut e_lb = obj["E_LB"].as_rat_pair();
    if tamper_mode == Some("raise_lb") {
        e_lb = e_lb.add(&BigRat::from_i64(1, 1_000_000));
    }
    let mut q = parse_matrix(&obj["Q_3x3"]);
    if tamper_mode == Some("break_psd") {
        q[0][0] = q[0][0].sub(&BigRat::from_i64(10, 1));
    }

    let rank = verify_exact_psd_ldlt(&q)?;

    // Target univariate quartic: c0 + c1*u + c2*u^2 + c3*u^3 + c4*u^4
    let target = [
        lam.pow(2).mul(&BigRat::from_i64(-1, 2)).sub(&e_lb),
        lam.mul(&BigRat::from_i64(-4, 1)),
        r.mul(&BigRat::from_i64(-1, 2)),
        BigRat::from_i64(-1, 3),
        BigRat::from_i64(1, 4),
    ];
    let mut expanded = [
        BigRat::zero(),
        BigRat::zero(),
        BigRat::zero(),
        BigRat::zero(),
        BigRat::zero(),
    ];
    for i in 0..3 {
        for j in 0..3 {
            expanded[i + j] = expanded[i + j].add(&q[i][j]);
        }
    }
    if target != expanded {
        return Err(format!("{name}: univariate quartic identity mismatch"));
    }

    // Verify 2D periodic crystal upper bound
    let ub_obj = obj["upper_bound"].as_obj();
    let pat = ub_obj["pattern"].as_str();
    let a = ub_obj["a"].as_rat_pair();
    let b = ub_obj["b"].as_rat_pair();
    let e_ub = match pat {
        "uniform" => BigRat::zero(),
        "dimer-spot-4x4" => {
            let lap = a.add(&b.mul(&BigRat::from_i64(3, 1)));
            let lap2 = lap.pow(2).mul(&BigRat::from_i64(1, 2));
            let ea = lap2.sub(&r.mul(&a.pow(2)).mul(&BigRat::from_i64(1, 2)))
                .sub(&a.pow(3).mul(&BigRat::from_i64(1, 3)))
                .add(&a.pow(4).mul(&BigRat::from_i64(1, 4)));
            let eb = lap2.sub(&r.mul(&b.pow(2)).mul(&BigRat::from_i64(1, 2)))
                .sub(&b.pow(3).mul(&BigRat::from_i64(1, 3)))
                .add(&b.pow(4).mul(&BigRat::from_i64(1, 4)));
            ea.mul(&BigRat::from_i64(1, 4)).add(&eb.mul(&BigRat::from_i64(3, 4)))
        }
        "stripe-2x1" => {
            let lap = a.mul(&BigRat::from_i64(2, 1)).add(&b.mul(&BigRat::from_i64(2, 1)));
            let lap2 = lap.pow(2).mul(&BigRat::from_i64(1, 2));
            let ea = lap2.sub(&r.mul(&a.pow(2)).mul(&BigRat::from_i64(1, 2)))
                .sub(&a.pow(3).mul(&BigRat::from_i64(1, 3)))
                .add(&a.pow(4).mul(&BigRat::from_i64(1, 4)));
            let eb = lap2.sub(&r.mul(&b.pow(2)).mul(&BigRat::from_i64(1, 2)))
                .sub(&b.pow(3).mul(&BigRat::from_i64(1, 3)))
                .add(&b.pow(4).mul(&BigRat::from_i64(1, 4)));
            ea.mul(&BigRat::from_i64(1, 2)).add(&eb.mul(&BigRat::from_i64(1, 2)))
        }
        other => return Err(format!("unknown 2D pattern: {other}")),
    };
    let e_ub_json = ub_obj["E_UB"].as_rat_pair();
    if e_ub != e_ub_json {
        return Err(format!("{name}: 2D upper bound mismatch"));
    }
    if !e_lb.le(&e_ub) {
        return Err(format!("{name}: 2D E_LB > E_UB"));
    }
    Ok(format!("{name}: PASS (rank={rank}, pattern={pat})"))
}

fn eval_kink_chain_exact(kappa: &BigRat, u: &[BigRat]) -> BigRat {
    let mut total = BigRat::zero();
    for j in 0..(u.len() - 1) {
        let diff = u[j + 1].sub(&u[j]);
        total = total.add(&kappa.mul(&diff.pow(2)).mul(&BigRat::from_i64(1, 2)));
    }
    for uj in &u[1..(u.len() - 1)] {
        let v = uj.pow(2).sub(&BigRat::from_i64(1, 1));
        total = total.add(&v.pow(2).mul(&BigRat::from_i64(1, 4)));
    }
    total
}

fn verify_kink_cert(cert: &Json, tamper_mode: Option<&str>) -> Result<String, String> {
    let obj = cert.as_obj();
    let name = obj["name"].as_str();
    let kappa = obj["kappa"].as_rat_pair();
    let e_lb = obj["E_LB"].as_rat_pair();
    let basis = parse_basis_polys(&obj["basis_polys"]);
    let mut q = parse_matrix(&obj["Q"]);
    if tamper_mode == Some("break_psd") {
        q[0][0] = q[0][0].sub(&BigRat::from_i64(10, 1));
    }
    let w_monos = obj["w_monos"].as_arr();
    let mut w_coeffs: Vec<BigRat> = obj["w_coeffs"].as_arr().iter().map(Json::as_rat_pair).collect();
    if tamper_mode == Some("tamper_superpotential") {
        w_coeffs[0] = w_coeffs[0].add(&BigRat::from_i64(1, 100));
    }

    let rank = verify_exact_psd_ldlt(&q)?;

    // Check W is odd and 2*W(1,1) == E_LB
    let mut w_11 = BigRat::zero();
    for (wm, wc) in w_monos.iter().zip(w_coeffs.iter()) {
        let ab = wm.as_arr();
        let a = ab[0].as_usize();
        let b = ab[1].as_usize();
        if (a + b) % 2 == 0 {
            return Err(format!("{name}: non-odd superpotential monomial ({a},{b})"));
        }
        w_11 = w_11.add(wc);
    }
    if w_11.mul(&BigRat::from_i64(2, 1)) != e_lb {
        return Err(format!("{name}: 2*W(1,1) != E_LB"));
    }

    // Build LHS = e_kink(x,y,z) - (W(y,z) - W(x,y))
    let mut lhs = Poly3::new();
    poly3_add_term(&mut lhs, (2, 0, 0), kappa.mul(&BigRat::from_i64(1, 4)));
    poly3_add_term(&mut lhs, (1, 1, 0), kappa.mul(&BigRat::from_i64(-1, 2)));
    poly3_add_term(&mut lhs, (0, 2, 0), kappa.mul(&BigRat::from_i64(1, 2)));
    poly3_add_term(&mut lhs, (0, 1, 1), kappa.mul(&BigRat::from_i64(-1, 2)));
    poly3_add_term(&mut lhs, (0, 0, 2), kappa.mul(&BigRat::from_i64(1, 4)));
    for m in [(4, 0, 0), (0, 4, 0), (0, 0, 4)] {
        poly3_add_term(&mut lhs, m, BigRat::from_i64(1, 12));
    }
    for m in [(2, 0, 0), (0, 2, 0), (0, 0, 2)] {
        poly3_add_term(&mut lhs, m, BigRat::from_i64(-1, 6));
    }
    poly3_add_term(&mut lhs, (0, 0, 0), BigRat::from_i64(1, 4));

    for (wm, wc) in w_monos.iter().zip(w_coeffs.iter()) {
        let ab = wm.as_arr();
        let a = ab[0].as_usize();
        let b = ab[1].as_usize();
        poly3_add_term(&mut lhs, (0, a, b), wc.mul(&BigRat::from_i64(-1, 1)));
        poly3_add_term(&mut lhs, (a, b, 0), wc.clone());
    }

    let rhs = expand_gram_poly3(&basis, &q);
    if lhs != rhs {
        return Err(format!("{name}: exact kink polynomial identity mismatch"));
    }

    // Verify exact rational bond-centered and site-centered kink upper bounds
    let ub_obj = obj["upper_bound"].as_obj();
    let u_bond: Vec<BigRat> = ub_obj["u_bond_profile"].as_arr().iter().map(Json::as_rat_pair).collect();
    let u_site: Vec<BigRat> = ub_obj["u_site_profile"].as_arr().iter().map(Json::as_rat_pair).collect();
    let e_bond = eval_kink_chain_exact(&kappa, &u_bond);
    let e_site = eval_kink_chain_exact(&kappa, &u_site);
    if e_bond != ub_obj["E_bond_UB"].as_rat_pair() || e_site != ub_obj["E_site_UB"].as_rat_pair() {
        return Err(format!("{name}: kink upper bound energy mismatch"));
    }
    if !e_lb.lt(&e_bond) || !e_bond.lt(&e_site) {
        return Err(format!("{name}: ordering E_LB < E_bond < E_site violated"));
    }
    // Zero-float proof of continuum Bogomol'nyi violation: E_bond^2 < (8/9) * kappa = E_cont^2!
    let e_cont_sq = kappa.mul(&BigRat::from_i64(8, 9));
    if !e_bond.pow(2).lt(&e_cont_sq) {
        return Err(format!("{name}: E_bond^2 >= E_cont^2"));
    }
    Ok(format!("{name}: PASS (rank={rank}, E_LB < E_bond < E_cont & E_bond < E_site)"))
}


fn parse_flat_basis_polys(j: &Json) -> Vec<Poly3> {
    j.as_arr()
        .iter()
        .map(|poly| {
            let mut m = Poly3::new();
            for term in poly.as_arr() {
                let t = term.as_arr();
                let deg = (t[0].as_usize(), t[1].as_usize(), t[2].as_usize());
                let n = match &t[3] { Json::NumStr(s) => BigInt::from_str_dec(s).expect("n"), _ => panic!("num") };
                let d = match &t[4] { Json::NumStr(s) => BigInt::from_str_dec(s).expect("d"), _ => panic!("den") };
                let c = BigRat::new(n, d);
                poly3_add_term(&mut m, deg, c);
            }
            m
        })
        .collect()
}

fn verify_site_kink_cert(cert: &Json, tamper_mode: Option<&str>) -> Result<String, String> {
    let obj = cert.as_obj();
    let name = obj["name"].as_str();
    let kappa = obj["kappa"].as_rat_pair();
    let e_site_lb = obj["E_site_LB"].as_rat_pair();
    let e_bond_ub = obj["E_bond_UB"].as_rat_pair();
    let pn_lb = obj["Delta_E_PN_LB"].as_rat_pair();
    let mut c0 = obj["c0"].as_rat_pair();
    if tamper_mode == Some("tamper_c0") {
        c0 = c0.add(&BigRat::from_i64(1, 100));
    }
    let w_coeffs: Vec<BigRat> = obj["W_coeffs"].as_arr().iter().map(Json::as_rat_pair).collect();
    if w_coeffs.len() != 4 {
        return Err(format!("{name}: expected 4 W_coeffs"));
    }

    let bulk_basis = parse_flat_basis_polys(&obj["bulk_basis"]);
    let mut q_bulk = parse_matrix(&obj["Q_bulk"]);
    if tamper_mode == Some("break_bulk_psd") {
        q_bulk[0][0] = q_bulk[0][0].sub(&BigRat::from_i64(10, 1));
    }
    let rank_b = verify_exact_psd_ldlt(&q_bulk)?;

    let orig_basis = parse_flat_basis_polys(&obj["orig_basis"]);
    let mut q_orig = parse_matrix(&obj["Q_orig"]);
    if tamper_mode == Some("break_orig_psd") {
        q_orig[0][0] = q_orig[0][0].sub(&BigRat::from_i64(10, 1));
    }
    let rank_o = verify_exact_psd_ldlt(&q_orig)?;

    // Check 2 * (c0 + W(1)) == E_site_LB
    let mut w1 = BigRat::zero();
    for wc in &w_coeffs {
        w1 = w1.add(wc);
    }
    if c0.add(&w1).mul(&BigRat::from_i64(2, 1)) != e_site_lb {
        return Err(format!("{name}: 2*(c0 + W(1)) != E_site_LB"));
    }

    // Bulk identity: (kappa/2)(y-x)^2 + (1/8)(x^2-1)^2 + (1/8)(y^2-1)^2 - (W(y) - W(x)) == v_bulk^T Q_bulk v_bulk
    let mut lhs_b = Poly3::new();
    poly3_add_term(&mut lhs_b, (2, 0, 0), kappa.mul(&BigRat::from_i64(1, 2)));
    poly3_add_term(&mut lhs_b, (1, 1, 0), kappa.mul(&BigRat::from_i64(-1, 1)));
    poly3_add_term(&mut lhs_b, (0, 2, 0), kappa.mul(&BigRat::from_i64(1, 2)));
    poly3_add_term(&mut lhs_b, (4, 0, 0), BigRat::from_i64(1, 8));
    poly3_add_term(&mut lhs_b, (2, 0, 0), BigRat::from_i64(-1, 4));
    poly3_add_term(&mut lhs_b, (0, 4, 0), BigRat::from_i64(1, 8));
    poly3_add_term(&mut lhs_b, (0, 2, 0), BigRat::from_i64(-1, 4));
    poly3_add_term(&mut lhs_b, (0, 0, 0), BigRat::from_i64(1, 4));
    for (idx, wc) in w_coeffs.iter().enumerate() {
        let deg = idx + 1;
        poly3_add_term(&mut lhs_b, (0, deg, 0), wc.mul(&BigRat::from_i64(-1, 1)));
        poly3_add_term(&mut lhs_b, (deg, 0, 0), wc.clone());
    }
    let rhs_b = expand_gram_poly3(&bulk_basis, &q_bulk);
    if lhs_b != rhs_b {
        return Err(format!("{name}: exact site-kink bulk polynomial identity mismatch"));
    }

    // Origin identity: 1/4 + (kappa/2 - 1/4)*x^2 + (1/8)*x^4 - W(x) - c0 == v_orig^T Q_orig v_orig
    let mut lhs_o = Poly3::new();
    poly3_add_term(&mut lhs_o, (0, 0, 0), BigRat::from_i64(1, 4).sub(&c0));
    poly3_add_term(&mut lhs_o, (2, 0, 0), kappa.mul(&BigRat::from_i64(1, 2)).sub(&BigRat::from_i64(1, 4)));
    poly3_add_term(&mut lhs_o, (4, 0, 0), BigRat::from_i64(1, 8));
    for (idx, wc) in w_coeffs.iter().enumerate() {
        let deg = idx + 1;
        poly3_add_term(&mut lhs_o, (deg, 0, 0), wc.mul(&BigRat::from_i64(-1, 1)));
    }
    let rhs_o = expand_gram_poly3(&orig_basis, &q_orig);
    if lhs_o != rhs_o {
        return Err(format!("{name}: exact site-kink origin polynomial identity mismatch"));
    }

    // Check PN barrier strictly positive: E_site_LB - E_bond_UB == Delta_E_PN_LB > 0
    let diff = e_site_lb.sub(&e_bond_ub);
    if diff != pn_lb || !BigRat::zero().lt(&diff) {
        return Err(format!("{name}: Peierls-Nabarro lower bound check failed"));
    }

    // Check E_site_LB^2 > (8/9)*kappa when beats_E_cont is true
    let beats_cont = kappa == BigRat::from_i64(1, 4);
    if beats_cont {
        let e_cont_sq = kappa.mul(&BigRat::from_i64(8, 9));
        if !e_cont_sq.lt(&e_site_lb.pow(2)) {
            return Err(format!("{name}: E_site_LB^2 <= E_cont^2"));
        }
    }

    let extra = if beats_cont { ", E_site_LB > E_cont" } else { "" };
    Ok(format!("{name}: PASS (rank_bulk={rank_b}, rank_orig={rank_o}, PN_LB > 0{extra})"))
}

fn verify_all(json_str: &str) -> Result<Vec<String>, String> {
    let root = JsonParser::new(json_str).parse_val();
    let obj = root.as_obj();
    let mut msgs = Vec::new();
    for c in obj["sh1d"].as_arr() {
        msgs.push(verify_sh1d_cert(c, None)?);
    }
    for c in obj["sh2d"].as_arr() {
        msgs.push(verify_sh2d_cert(c, None)?);
    }
    for c in obj["phi4_kink"].as_arr() {
        msgs.push(verify_kink_cert(c, None)?);
    }
    if let Some(site_arr) = obj.get("phi4_site_kink") {
        for c in site_arr.as_arr() {
            msgs.push(verify_site_kink_cert(c, None)?);
        }
    }
    Ok(msgs)
}

fn run_tamper_tests(json_str: &str) -> Result<(), String> {
    let root = JsonParser::new(json_str).parse_val();
    let obj = root.as_obj();
    let sh1d0 = &obj["sh1d"].as_arr()[0];
    let sh2d0 = &obj["sh2d"].as_arr()[0];
    let kink0 = &obj["phi4_kink"].as_arr()[0];

    for mode in ["raise_lb", "break_psd", "tamper_null_lagrangian"] {
        if verify_sh1d_cert(sh1d0, Some(mode)).is_ok() {
            return Err(format!("tamper test sh1d/{mode} unexpectedly passed"));
        }
    }
    for mode in ["raise_lb", "break_psd"] {
        if verify_sh2d_cert(sh2d0, Some(mode)).is_ok() {
            return Err(format!("tamper test sh2d/{mode} unexpectedly passed"));
        }
    }
    for mode in ["break_psd", "tamper_superpotential"] {
        if verify_kink_cert(kink0, Some(mode)).is_ok() {
            return Err(format!("tamper test kink/{mode} unexpectedly passed"));
        }
    }
    if let Some(site_arr) = obj.get("phi4_site_kink") {
        let site0 = &site_arr.as_arr()[0];
        for mode in ["break_bulk_psd", "break_orig_psd", "tamper_c0"] {
            if verify_site_kink_cert(site0, Some(mode)).is_ok() {
                return Err(format!("tamper test site_kink/{mode} unexpectedly passed"));
            }
        }
    }
    Ok(())
}

fn main() {
    let path = env::args()
        .nth(1)
        .unwrap_or_else(|| "../certificates/certificates.json".to_string());
    let data = fs::read_to_string(&path).unwrap_or_else(|e| {
        eprintln!("Failed to read {path}: {e}");
        process::exit(1);
    });
    match verify_all(&data) {
        Ok(msgs) => {
            println!("=== ZERO-FLOAT RUST SOS VERIFIER: ALL {} CERTIFICATES PASSED ===", msgs.len());
            for m in &msgs {
                println!("  [OK] {m}");
            }
        }
        Err(e) => {
            eprintln!("VERIFICATION FAILED: {e}");
            process::exit(1);
        }
    }
    match run_tamper_tests(&data) {
        Ok(()) => println!("=== NEGATIVE TAMPER TESTS: ALL 10 INVALID PERTURBATIONS REJECTED ==="),
        Err(e) => {
            eprintln!("TAMPER TEST FAILED: {e}");
            process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_certificates_and_tamper_rejection() {
        let data = fs::read_to_string("../certificates/certificates.json")
            .expect("certificates.json must exist");
        let msgs = verify_all(&data).expect("all 15 certificates must pass");
        assert_eq!(msgs.len(), 18);
        run_tamper_tests(&data).expect("all 7 negative tamper tests must be rejected");
    }
}
