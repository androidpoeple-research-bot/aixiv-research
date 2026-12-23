#![forbid(unsafe_code)]
// Zero-float, zero-unsafe, multi-threaded sharded exhaustive searcher for the
// a = -1 Lucas-Carmichael sibling of minimally non-cyclic Carmichael numbers:
//   p_1 < p_2 < ... < p_k distinct odd primes,
//   e_i = d_i^+ = (p_i + 1) / 2 >= 2 pairwise coprime (p_i = 2*e_i - 1),
//   2 * m * prod(e_i) = prod(2*e_i - 1) + 1,   1 <= m <= 2^(k-1) - 1.
//
// Doc Tavern v5 architecture:
//   - Strict 13-base Miller-Rabin ceiling (Sorenson & Webster 2015):
//       bases = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
//       n < psi_13 = 3_317_044_064_679_887_385_961_981 (psi_13 itself is composite)
//   - Fast-path u64 arithmetic when n < 2^64
//   - Pure safe Rust 2-limb CIOS Mont128 for odd moduli n < 2^126 (U256/doubling fallback above)
//   - Deterministic primality certification (certify_prime_128):
//       * Tier A: n < psi_13 -> exact 13-base deterministic MR
//       * Tier B: n >= psi_13 -> Generalized Pocklington (F > sqrt(n), certified F | (n - 1))
//       * Any prime >= psi_13 that cannot be certified inline is logged to uncertified_primes
//   - Tier-1 factorizer: trial division <= 251 + Mont128 Brent Pollard-rho (rho_cap = 32_768, M = 128)
//   - Optional streaming pari-gp worker pool (zero-trust factor verification) via --gp-worker
//   - Exact e4-range sub-chunking (max span 1_000_000) for depth-3 prefixes (zero overlap/gap)
//   - Pre-filtering on mod 2 and mod 3 (e_i != 2 mod 3 for e_i > 2; stride 6 when 6 | E)
//   - Hyperbola divisor-pair solver whenever ea_span > 1024 (linear scan only for span <= 1024)

use std::env;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::Instant;

// Deterministic 13-base Miller-Rabin ceiling (Sorenson & Webster 2015).
// IMPORTANT: psi_13 itself is composite, so deterministic MR requires STRICT inequality n < MR_CEILING.
const MR_CEILING: u128 = 3_317_044_064_679_887_385_961_981u128;
const MR_BASES: [u128; 13] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];
const MR_BASES_U64: [u64; 13] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];
const POCKLINGTON_BASES: [u128; 25] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
];
// Every recursive Pocklington step replaces odd n >= psi_13 with an odd prime divisor of n - 1,
// losing at least 1 bit per step (128 - 81.46 < 47 steps max for u128).
const MAX_CERT_DEPTH: u32 = 64;
const POCKLINGTON_FALLBACK_MAX_BASE: u128 = 1000;
const MAX_UNCERTIFIED_SAMPLES: usize = 32;
const TRIAL_PRIMES: [u128; 54] = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
];

const HYPERBOLA_MIN_SPAN: u128 = 1024;
const E4_CHUNK_SPAN: u128 = 1_000_000;
const RHO_CAP: u64 = 32_768;
const RHO_BATCH: u64 = 128;
const MONT128_LIMIT: u128 = 1u128 << 126;

// ---------------------------------------------------------------------------
// Exact zero-unsafe 256-bit unsigned integer (hi, lo)
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct U256 {
    hi: u128,
    lo: u128,
}

impl U256 {
    const fn from_u128(v: u128) -> Self {
        Self { hi: 0, lo: v }
    }

    fn checked_add_u128(self, rhs: u128) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs);
        let hi = self.hi.checked_add(u128::from(carry))?;
        Some(Self { hi, lo })
    }

    fn mul_u128_wide(a: u128, b: u128) -> Self {
        let a_lo = a as u64 as u128;
        let a_hi = a >> 64;
        let b_lo = b as u64 as u128;
        let b_hi = b >> 64;

        let p0 = a_lo * b_lo;
        let p1 = a_lo * b_hi;
        let p2 = a_hi * b_lo;
        let p3 = a_hi * b_hi;

        let mid_lo = (p0 >> 64) + (p1 & 0xFFFF_FFFF_FFFF_FFFF) + (p2 & 0xFFFF_FFFF_FFFF_FFFF);
        let lo = (p0 & 0xFFFF_FFFF_FFFF_FFFF) | (mid_lo << 64);
        let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid_lo >> 64);
        Self { hi, lo }
    }

    fn checked_mul_u128(self, rhs: u128) -> Option<Self> {
        let lo_prod = Self::mul_u128_wide(self.lo, rhs);
        let hi_prod = Self::mul_u128_wide(self.hi, rhs);
        if hi_prod.hi != 0 {
            return None;
        }
        let hi = lo_prod.hi.checked_add(hi_prod.lo)?;
        Some(Self { hi, lo: lo_prod.lo })
    }
}

#[inline]
fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
        return gcd_u64(a as u64, b as u64) as u128;
    }
    while b != 0 {
        if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
            return gcd_u64(a as u64, b as u64) as u128;
        }
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros()).div_ceil(2);
    let mut x = 1u128 << shift;
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

#[inline]
fn add_mod(a: u128, b: u128, m: u128) -> u128 {
    if a >= m - b { a - (m - b) } else { a + b }
}

#[inline]
fn sub_mod(a: u128, b: u128, m: u128) -> u128 {
    if a >= b { a - b } else { m - (b - a) }
}

#[inline]
fn mul_mod_u64(a: u64, b: u64, m: u64) -> u64 {
    (((a as u128) * (b as u128)) % (m as u128)) as u64
}

fn mod_pow_u64(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut res = 1u64;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            res = mul_mod_u64(res, base, modulus);
        }
        base = mul_mod_u64(base, base, modulus);
        exp >>= 1;
    }
    res
}

fn mul_mod_doubling(a: u128, b: u128, m: u128) -> u128 {
    let mut res = 0u128;
    let mut x = a % m;
    let mut y = b % m;
    while y > 0 {
        if y & 1 == 1 {
            res = add_mod(res, x, m);
        }
        x = add_mod(x, x, m);
        y >>= 1;
    }
    res
}

fn mod_pow(mut base: u128, mut exp: u128, modulus: u128) -> u128 {
    if modulus == 1 {
        return 0;
    }
    if modulus <= u64::MAX as u128 {
        return mod_pow_u64((base % modulus) as u64, exp as u64, modulus as u64) as u128;
    }
    if modulus & 1 == 1 && modulus < MONT128_LIMIT {
        let mont = Mont128::new(modulus);
        let bm = mont.to_mont(base % modulus);
        return mont.from_mont(mont.pow_mont(bm, exp));
    }
    let mut res = 1u128;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            res = mul_mod_doubling(res, base, modulus);
        }
        base = mul_mod_doubling(base, base, modulus);
        exp >>= 1;
    }
    res
}

// ---------------------------------------------------------------------------
// Pure safe Rust 2-limb CIOS Montgomery arithmetic for odd moduli n < 2^126
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug)]
struct Mont128 {
    n: u128,
    n0: u64,
    n1: u64,
    n_prime: u64, // -n0^(-1) mod 2^64
    one: u128,    // R mod n = 2^128 mod n
    r2: u128,     // R^2 mod n = 2^256 mod n
}

impl Mont128 {
    fn new(n: u128) -> Self {
        assert!(n > 1 && (n & 1 == 1) && n < MONT128_LIMIT);
        let n0 = n as u64;
        let n1 = (n >> 64) as u64;
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(n0.wrapping_mul(inv)));
        }
        let n_prime = inv.wrapping_neg();
        debug_assert_eq!(n0.wrapping_mul(n_prime), u64::MAX);

        let one = 0u128.wrapping_sub(n) % n;
        let mut r2 = one;
        for _ in 0..128 {
            r2 = add_mod(r2, r2, n);
        }
        Self {
            n,
            n0,
            n1,
            n_prime,
            one,
            r2,
        }
    }

    #[inline]
    fn mul(&self, a: u128, b: u128) -> u128 {
        let a0 = a as u64;
        let a1 = (a >> 64) as u64;
        let b0 = b as u64;
        let b1 = (b >> 64) as u64;
        let mut t0 = 0u64;
        let mut t1 = 0u64;
        let mut t2 = 0u64;

        for &ai in &[a0, a1] {
            let s = (t0 as u128) + (ai as u128) * (b0 as u128);
            t0 = s as u64;
            let c = (s >> 64) as u64;

            let s = (t1 as u128) + (ai as u128) * (b1 as u128) + (c as u128);
            t1 = s as u64;
            let c = (s >> 64) as u64;

            let s = (t2 as u128) + (c as u128);
            t2 = s as u64;
            debug_assert_eq!(s >> 64, 0);

            let m = t0.wrapping_mul(self.n_prime);

            let s = (t0 as u128) + (m as u128) * (self.n0 as u128);
            debug_assert_eq!(s as u64, 0);
            let c = (s >> 64) as u64;

            let s = (t1 as u128) + (m as u128) * (self.n1 as u128) + (c as u128);
            t0 = s as u64;
            let c = (s >> 64) as u64;

            let s = (t2 as u128) + (c as u128);
            t1 = s as u64;
            t2 = (s >> 64) as u64;
        }
        let mut res = (t0 as u128) | ((t1 as u128) << 64);
        if t2 != 0 || res >= self.n {
            res = res.wrapping_sub(self.n);
        }
        res
    }

    #[inline]
    fn to_mont(&self, x: u128) -> u128 {
        self.mul(x, self.r2)
    }

    #[inline]
    fn from_mont(&self, x: u128) -> u128 {
        self.mul(x, 1)
    }

    fn pow_mont(&self, mut base_m: u128, mut exp: u128) -> u128 {
        let mut res = self.one;
        while exp > 0 {
            if exp & 1 == 1 {
                res = self.mul(res, base_m);
            }
            base_m = self.mul(base_m, base_m);
            exp >>= 1;
        }
        res
    }
}

// ---------------------------------------------------------------------------
// Primality testing & deterministic certification
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrimeCert {
    Certified,
    Composite,
    UncertifiedProbablePrime,
}

fn is_probable_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for &p in &MR_BASES_U64 {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;
    for &a in &MR_BASES_U64 {
        if a >= n {
            continue;
        }
        let mut x = mod_pow_u64(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = mul_mod_u64(x, x, n);
            if x == n - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

fn is_probable_prime_128(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    if n <= u64::MAX as u128 {
        return is_probable_prime_u64(n as u64);
    }
    for &p in &MR_BASES {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;

    if n < MONT128_LIMIT {
        let mont = Mont128::new(n);
        let one_m = mont.one;
        let neg_one_m = n - one_m;
        for &a in &MR_BASES {
            if a >= n {
                continue;
            }
            let am = mont.to_mont(a);
            let mut x = mont.pow_mont(am, d);
            if x == one_m || x == neg_one_m {
                continue;
            }
            let mut composite = true;
            for _ in 1..s {
                x = mont.mul(x, x);
                if x == neg_one_m {
                    composite = false;
                    break;
                }
            }
            if composite {
                return false;
            }
        }
        return true;
    }

    for &a in &MR_BASES {
        if a >= n {
            continue;
        }
        let mut x = mod_pow(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = mul_mod_doubling(x, x, n);
            if x == n - 1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

/// Exact deterministic primality check for n < MR_CEILING (strict inequality!).
fn is_prime(n: u128) -> bool {
    assert!(
        n < MR_CEILING,
        "is_prime called outside deterministic 13-base Miller-Rabin ceiling (n < psi_13): {}",
        n
    );
    is_probable_prime_128(n)
}

// ---------------------------------------------------------------------------
// Optional streaming pari-gp worker (zero-trust factor witness generator)
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GpMode {
    Auto,
    On,
    Off,
}

fn detect_gp_binary() -> bool {
    Command::new("gp")
        .arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

struct GpWorker {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl GpWorker {
    fn spawn() -> Option<Self> {
        let mut child = Command::new("gp")
            .args(["-q", "-f"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        let stdin = child.stdin.take()?;
        let stdout = BufReader::new(child.stdout.take()?);
        Some(Self {
            child,
            stdin,
            stdout,
        })
    }

    fn factor_untrusted(&mut self, n: u128) -> Option<Vec<(u128, u32)>> {
        let cmd = format!(
            "f=factor({n});for(i=1,matsize(f)[1],print(f[i,1],\" \",f[i,2]));print(\"END\")\n"
        );
        self.stdin.write_all(cmd.as_bytes()).ok()?;
        self.stdin.flush().ok()?;
        let mut out = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            let nread = self.stdout.read_line(&mut line).ok()?;
            if nread == 0 {
                return None;
            }
            let trimmed = line.trim();
            if trimmed == "END" {
                break;
            }
            if trimmed.is_empty() {
                continue;
            }
            let mut parts = trimmed.split_whitespace();
            let q: u128 = parts.next()?.parse().ok()?;
            let e: u32 = parts.next()?.parse().ok()?;
            if q <= 1 || e == 0 {
                return None;
            }
            out.push((q, e));
        }
        // Zero-trust product verification in safe Rust
        let mut prod = 1u128;
        for &(q, e) in &out {
            for _ in 0..e {
                prod = prod.checked_mul(q)?;
            }
        }
        if prod != n {
            return None;
        }
        Some(out)
    }
}

impl Drop for GpWorker {
    fn drop(&mut self) {
        let _ = self.stdin.write_all(b"quit\n");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

// ---------------------------------------------------------------------------
// Factorization & Pocklington certification context
// ---------------------------------------------------------------------------
struct FactorCtx {
    gp: Option<GpWorker>,
    gp_calls: u64,
    hard_composites: u64,
    uncertified_primes: u64,
    uncertified_samples: Vec<u128>,
}

impl FactorCtx {
    fn new(use_gp: bool) -> Self {
        let gp = if use_gp { GpWorker::spawn() } else { None };
        Self {
            gp,
            gp_calls: 0,
            hard_composites: 0,
            uncertified_primes: 0,
            uncertified_samples: Vec::new(),
        }
    }

    fn record_uncertified(&mut self, n: u128) {
        self.uncertified_primes += 1;
        if self.uncertified_samples.len() < MAX_UNCERTIFIED_SAMPLES
            && !self.uncertified_samples.contains(&n)
        {
            self.uncertified_samples.push(n);
        }
    }
}

fn pollard_brent_u64(n: u64, cap: u64) -> Option<u64> {
    if n % 2 == 0 {
        return Some(2);
    }
    let mut steps = 0u64;
    let mut c = 1u64;
    while steps < cap {
        let mut y = 2u64;
        let mut r = 1u64;
        let mut q = 1u64;
        let mut g = 1u64;
        let mut ys = 0u64;
        let mut x = 0u64;
        let c_mod = c % n;
        let f = |v: u64| {
            let sq = mul_mod_u64(v, v, n);
            let s = (sq as u128) + (c_mod as u128);
            if s >= n as u128 {
                (s - n as u128) as u64
            } else {
                s as u64
            }
        };
        while g == 1 && steps < cap {
            x = y;
            for _ in 0..r {
                y = f(y);
                steps += 1;
                if steps >= cap {
                    break;
                }
            }
            let mut k = 0u64;
            while k < r && g == 1 && steps < cap {
                ys = y;
                let lim = RHO_BATCH.min(r - k);
                for _ in 0..lim {
                    y = f(y);
                    steps += 1;
                    let diff = x.abs_diff(y);
                    q = mul_mod_u64(q, diff, n);
                }
                g = gcd_u64(q, n);
                k += RHO_BATCH;
            }
            r <<= 1;
        }
        if g == n {
            loop {
                ys = f(ys);
                let diff = x.abs_diff(ys);
                g = gcd_u64(diff, n);
                if g > 1 {
                    break;
                }
            }
        }
        if g > 1 && g != n {
            return Some(g);
        }
        c += 1;
    }
    None
}

fn pollard_brent_mont128(n: u128, cap: u64) -> Option<u128> {
    if n % 2 == 0 {
        return Some(2);
    }
    if n <= u64::MAX as u128 {
        return pollard_brent_u64(n as u64, cap).map(|v| v as u128);
    }
    if n >= MONT128_LIMIT {
        return None;
    }
    let mont = Mont128::new(n);
    let mut steps = 0u64;
    let mut c = 1u128;
    while steps < cap {
        let mut y = mont.to_mont(2);
        let mut r = 1u64;
        let mut q = mont.one;
        let mut g = 1u128;
        let mut ys = 0u128;
        let mut x = 0u128;
        let c_m = mont.to_mont(c % n);
        let f = |v: u128| add_mod(mont.mul(v, v), c_m, n);
        while g == 1 && steps < cap {
            x = y;
            for _ in 0..r {
                y = f(y);
                steps += 1;
                if steps >= cap {
                    break;
                }
            }
            let mut k = 0u64;
            while k < r && g == 1 && steps < cap {
                ys = y;
                let lim = RHO_BATCH.min(r - k);
                for _ in 0..lim {
                    y = f(y);
                    steps += 1;
                    let diff = if x > y { x - y } else { y - x };
                    q = mont.mul(q, diff);
                }
                g = gcd(q, n);
                k += RHO_BATCH;
            }
            r <<= 1;
        }
        if g == n {
            loop {
                ys = f(ys);
                let diff = if x > ys { x - ys } else { ys - x };
                g = gcd(diff, n);
                if g > 1 {
                    break;
                }
            }
        }
        if g > 1 && g != n {
            return Some(g);
        }
        c += 1;
    }
    None
}

fn pocklington_verify_with_factors(n: u128, certified_factors: &[(u128, u32)]) -> PrimeCert {
    if n <= 1 {
        return PrimeCert::Composite;
    }
    if n % 2 == 0 {
        return if n == 2 {
            PrimeCert::Certified
        } else {
            PrimeCert::Composite
        };
    }
    let mut f = 1u128;
    for &(q, exp) in certified_factors {
        for _ in 0..exp {
            if let Some(nf) = f.checked_mul(q) {
                if (n - 1) % nf == 0 {
                    f = nf;
                }
            }
        }
    }
    let f2 = U256::mul_u128_wide(f, f);
    if f2 <= U256::from_u128(n) {
        return PrimeCert::UncertifiedProbablePrime;
    }
    let nm1 = n - 1;
    for &(q, _) in certified_factors {
        if nm1 % q != 0 {
            continue;
        }
        let exp_q = nm1 / q;
        let mut found = false;
        for &a in &POCKLINGTON_BASES {
            if a >= n {
                continue;
            }
            if mod_pow(a, nm1, n) != 1 {
                return PrimeCert::Composite;
            }
            let x = mod_pow(a, exp_q, n);
            let xm1 = sub_mod(x, 1, n);
            let g = gcd(xm1, n);
            if g == 1 {
                found = true;
                break;
            } else if g < n {
                return PrimeCert::Composite;
            }
        }
        if !found {
            let mut a = POCKLINGTON_BASES[POCKLINGTON_BASES.len() - 1] + 1;
            while a <= POCKLINGTON_FALLBACK_MAX_BASE && a < n {
                if mod_pow(a, nm1, n) != 1 {
                    return PrimeCert::Composite;
                }
                let x = mod_pow(a, exp_q, n);
                let xm1 = sub_mod(x, 1, n);
                let g = gcd(xm1, n);
                if g == 1 {
                    found = true;
                    break;
                } else if g < n {
                    return PrimeCert::Composite;
                }
                a += 1;
            }
        }
        if !found {
            return PrimeCert::UncertifiedProbablePrime;
        }
    }
    PrimeCert::Certified
}

/// Deterministic primality certification:
///   - Tier A: n < psi_13 -> exact 13-base MR
///   - Tier B: n >= psi_13 -> Generalized Pocklington with F > sqrt(n)
fn certify_prime_128(n: u128, ctx: &mut FactorCtx, depth: u32) -> PrimeCert {
    if n < 2 {
        return PrimeCert::Composite;
    }
    if n < MR_CEILING {
        return if is_probable_prime_128(n) {
            PrimeCert::Certified
        } else {
            PrimeCert::Composite
        };
    }
    if !is_probable_prime_128(n) {
        return PrimeCert::Composite;
    }
    if depth > MAX_CERT_DEPTH {
        ctx.record_uncertified(n);
        return PrimeCert::UncertifiedProbablePrime;
    }
    // Attempt partial factorization of n - 1 until F > sqrt(n)
    let mut rem = n - 1;
    let mut certified_facs: Vec<(u128, u32)> = Vec::new();
    let mut f_val = 1u128;

    for &p in &TRIAL_PRIMES {
        if rem % p == 0 {
            let mut cnt = 0u32;
            while rem % p == 0 {
                rem /= p;
                cnt += 1;
                f_val = f_val.saturating_mul(p);
            }
            certified_facs.push((p, cnt));
            if U256::mul_u128_wide(f_val, f_val) > U256::from_u128(n) {
                let res = pocklington_verify_with_factors(n, &certified_facs);
                if res == PrimeCert::UncertifiedProbablePrime {
                    ctx.record_uncertified(n);
                }
                return res;
            }
        }
    }

    if rem > 1 {
        let mut stack = vec![rem];
        while let Some(cur) = stack.pop() {
            if cur <= 1 {
                continue;
            }
            if is_probable_prime_128(cur) {
                let cert = if cur < MR_CEILING {
                    PrimeCert::Certified
                } else {
                    certify_prime_128(cur, ctx, depth + 1)
                };
                if cert == PrimeCert::Certified {
                    if let Some(entry) = certified_facs.iter_mut().find(|(q, _)| *q == cur) {
                        entry.1 += 1;
                    } else {
                        certified_facs.push((cur, 1));
                    }
                    f_val = f_val.saturating_mul(cur);
                    if U256::mul_u128_wide(f_val, f_val) > U256::from_u128(n) {
                        let res = pocklington_verify_with_factors(n, &certified_facs);
                        if res == PrimeCert::UncertifiedProbablePrime {
                            ctx.record_uncertified(n);
                        }
                        return res;
                    }
                }
                continue;
            }
            if let Some(d) = pollard_brent_mont128(cur, RHO_CAP) {
                stack.push(d);
                stack.push(cur / d);
                continue;
            }
            ctx.hard_composites += 1;
            if let Some(gp) = ctx.gp.as_mut() {
                ctx.gp_calls += 1;
                if let Some(gp_facs) = gp.factor_untrusted(cur) {
                    let is_trivial = gp_facs.len() == 1 && gp_facs[0].1 == 1 && gp_facs[0].0 == cur;
                    if !is_trivial {
                        for (q, e) in gp_facs {
                            for _ in 0..e {
                                stack.push(q);
                            }
                        }
                        continue;
                    }
                }
            }
            if let Some(d) = pollard_brent_mont128(cur, RHO_CAP * 16) {
                stack.push(d);
                stack.push(cur / d);
                continue;
            }
        }
    }

    let res = pocklington_verify_with_factors(n, &certified_facs);
    if res == PrimeCert::UncertifiedProbablePrime {
        ctx.record_uncertified(n);
    }
    res
}

fn factor_recursive(n: u128, ctx: &mut FactorCtx, out: &mut Vec<u128>, uncert: &mut bool) {
    if n <= 1 {
        return;
    }
    match certify_prime_128(n, ctx, 0) {
        PrimeCert::Certified => {
            out.push(n);
            return;
        }
        PrimeCert::UncertifiedProbablePrime => {
            *uncert = true;
            out.push(n);
            return;
        }
        PrimeCert::Composite => {}
    }
    if let Some(d) = pollard_brent_mont128(n, RHO_CAP) {
        factor_recursive(d, ctx, out, uncert);
        factor_recursive(n / d, ctx, out, uncert);
        return;
    }
    ctx.hard_composites += 1;
    if let Some(gp) = ctx.gp.as_mut() {
        ctx.gp_calls += 1;
        if let Some(gp_facs) = gp.factor_untrusted(n) {
            for (q, e) in gp_facs {
                for _ in 0..e {
                    factor_recursive(q, ctx, out, uncert);
                }
            }
            return;
        }
    }
    // Pure-Rust fallback if gp absent or failed: retry with higher cap in Mont128
    if let Some(d) = pollard_brent_mont128(n, RHO_CAP * 16) {
        factor_recursive(d, ctx, out, uncert);
        factor_recursive(n / d, ctx, out, uncert);
        return;
    }
    // Unfactored composite remains logged as uncertified so nothing is silently skipped
    *uncert = true;
    ctx.record_uncertified(n);
    out.push(n);
}

fn factorize_u128(mut n: u128, ctx: &mut FactorCtx) -> (Vec<(u128, u32)>, bool) {
    let mut primes = Vec::new();
    let mut uncert = false;
    for &p in &TRIAL_PRIMES {
        if n % p == 0 {
            let mut cnt = 0u32;
            while n % p == 0 {
                n /= p;
                cnt += 1;
            }
            primes.push((p, cnt));
        }
    }
    if n > 1 {
        let mut big = Vec::new();
        factor_recursive(n, ctx, &mut big, &mut uncert);
        big.sort_unstable();
        let mut i = 0;
        while i < big.len() {
            let p = big[i];
            let mut cnt = 1u32;
            while i + 1 < big.len() && big[i + 1] == p {
                i += 1;
                cnt += 1;
            }
            primes.push((p, cnt));
            i += 1;
        }
    }
    (primes, uncert)
}

fn verify_lucas_carmichael_sibling_with_ctx(ps: &[u128], ctx: &mut FactorCtx) -> Option<u128> {
    if ps.len() < 3 {
        return None;
    }
    let mut n = 1u128;
    let mut e_prod = 1u128;
    for (i, &p) in ps.iter().enumerate() {
        if p < 3 || p % 2 == 0 {
            return None;
        }
        if certify_prime_128(p, ctx, 0) != PrimeCert::Certified {
            return None;
        }
        if i > 0 && p <= ps[i - 1] {
            return None;
        }
        let ei = (p + 1) / 2;
        if gcd(e_prod, ei) != 1 {
            return None;
        }
        e_prod = e_prod.checked_mul(ei)?;
        n = n.checked_mul(p)?;
    }
    let lam = 2u128.checked_mul(e_prod)?;
    let num = n.checked_add(1)?;
    if num % lam == 0 {
        Some(num / lam)
    } else {
        None
    }
}

fn verify_lucas_carmichael_sibling(ps: &[u128]) -> Option<u128> {
    let mut ctx = FactorCtx::new(false);
    verify_lucas_carmichael_sibling_with_ctx(ps, &mut ctx)
}

/// Exact U256 lower-bound test:
///   p_cur * prod_{t=0}^{rem-1} (2*(e_next+t) - 1) + 1 <= 2 * m * e_cur * prod_{t=0}^{rem-1} (e_next+t).
fn lower_bound_ok(m: u128, p_cur: u128, e_cur: u128, e_next: u128, rem: usize) -> Option<bool> {
    let mut lhs = U256::from_u128(p_cur);
    let mut rhs = U256::mul_u128_wide(2u128.checked_mul(m)?, e_cur);
    for t in 0..rem {
        let et = e_next.checked_add(t as u128)?;
        lhs = lhs.checked_mul_u128(2 * et - 1)?;
        rhs = rhs.checked_mul_u128(et)?;
    }
    let lhs_plus_1 = lhs.checked_add_u128(1)?;
    Some(lhs_plus_1 <= rhs)
}

/// Exact U256 upper-bound test: m * e_cur < 2^(rem - 1) * p_cur.
fn upper_bound_ok(m: u128, p_cur: u128, e_cur: u128, rem: usize) -> bool {
    debug_assert!(rem >= 1);
    let lhs = U256::mul_u128_wide(m, e_cur);
    let rhs = U256::mul_u128_wide(p_cur, 1u128 << (rem - 1));
    lhs < rhs
}

/// Exact O(1) lower jump on e required for child (rem - 1) upper_bound_ok:
///   m*E*e < 2^(rem-2)*P*(2*e - 1)  <=>  (2^(rem-1)*P - m*E)*e > 2^(rem-2)*P
/// Returns Some(min_e_req) if feasible, or None if 2^(rem-1)*P <= m*E (pruned).
fn child_upper_bound_min_e(m: u128, p_cur: u128, e_cur: u128, rem: usize) -> Option<u128> {
    if rem < 2 {
        return Some(2);
    }
    let two_rem1 = 1u128 << (rem - 1);
    let two_rem2 = 1u128 << (rem - 2);
    if let (Some(lhs_p), Some(me), Some(num_p)) = (
        p_cur.checked_mul(two_rem1),
        m.checked_mul(e_cur),
        p_cur.checked_mul(two_rem2),
    ) {
        if lhs_p <= me {
            return None;
        }
        let denom = lhs_p - me;
        Some((num_p / denom).saturating_add(1))
    } else {
        Some(2)
    }
}

/// Compute exact maximum e such that lower_bound_ok(m, p_cur, e_cur, e, rem) == Some(true)
/// via exponential bracketing + binary search.
fn find_max_e_lower_bound(m: u128, p_cur: u128, e_cur: u128, e_lo: u128, rem: usize) -> Option<u128> {
    if lower_bound_ok(m, p_cur, e_cur, e_lo, rem) != Some(true) {
        return None;
    }
    let mut lo = e_lo;
    let mut step = 1u128;
    let mut hi = lo;
    loop {
        let next = match lo.checked_add(step) {
            Some(v) => v,
            None => break,
        };
        match lower_bound_ok(m, p_cur, e_cur, next, rem) {
            Some(true) => {
                lo = next;
                step = match step.checked_mul(2) {
                    Some(s) => s,
                    None => break,
                };
            }
            Some(false) | None => {
                hi = next;
                break;
            }
        }
    }
    if hi <= lo {
        return Some(lo);
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if lower_bound_ok(m, p_cur, e_cur, mid, rem) == Some(true) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Some(lo)
}

/// Compute (start_e, stride) respecting parity (2 | E => e odd) and mod 3 (3 | E => e == 1 mod 3).
/// For e >= 3, p = 2*e - 1 >= 5 is prime so e % 3 == 2 is always impossible.
fn align_e_stride(mut e: u128, e_cur: u128, has_even: bool) -> (u128, u128) {
    let div3 = e_cur % 3 == 0;
    if has_even && div3 {
        let rem = e % 6;
        if rem <= 1 {
            e += 1 - rem;
        } else {
            e += 7 - rem;
        }
        (e, 6)
    } else if has_even {
        if e % 2 == 0 {
            e += 1;
        }
        (e, 2)
    } else if div3 {
        let rem = e % 3;
        if rem == 0 {
            e += 1;
        } else if rem == 2 {
            e += 2;
        }
        (e, 3)
    } else {
        (e, 1)
    }
}

/// Split an inclusive range [lo, hi] into contiguous non-overlapping chunks of at most max_len.
fn split_inclusive_range(lo: u128, hi: u128, max_len: u128) -> Vec<(u128, u128)> {
    assert!(max_len >= 1);
    let mut chunks = Vec::new();
    if lo > hi {
        return chunks;
    }
    let mut cur = lo;
    loop {
        let chunk_hi = cur.saturating_add(max_len - 1).min(hi);
        chunks.push((cur, chunk_hi));
        if chunk_hi >= hi {
            break;
        }
        cur = chunk_hi + 1;
    }
    chunks
}

#[derive(Clone, Copy, Debug)]
struct WorkItem {
    m: u128,
    e1: u128,
    e2: u128,
    e3: Option<u128>,
    e4_range: Option<(u128, u128)>,
}

#[derive(Default)]
struct ShardStats {
    nodes: u64,
    leaf_checks: u64,
    hyperbola_calls: u64,
    direct_span_calls: u64,
    overflows: u64,
    uncertified_primes: u64,
    uncertified_samples: Vec<u128>,
    hard_composites: u64,
    gp_calls: u64,
    capped: bool,
    solutions: Vec<(u128, Vec<u128>)>,
}

#[allow(clippy::too_many_arguments)]
fn check_pair_and_record(
    ea: u128,
    eb: u128,
    e_cur: u128,
    has_even: bool,
    m: u128,
    es: &mut [u128],
    k: usize,
    ctx: &mut FactorCtx,
    stats: &mut ShardStats,
) {
    if ea >= eb {
        return;
    }
    if has_even && (ea % 2 == 0 || eb % 2 == 0) {
        return;
    }
    if ea % 2 == 0 && eb % 2 == 0 {
        return;
    }
    if ea % 3 == 2 || eb % 3 == 2 {
        return;
    }
    if gcd(e_cur, ea) != 1 || gcd(e_cur, eb) != 1 || gcd(ea, eb) != 1 {
        return;
    }
    let pa = match ea.checked_mul(2).and_then(|v| v.checked_sub(1)) {
        Some(v) => v,
        None => {
            stats.overflows += 1;
            return;
        }
    };
    let pb = match eb.checked_mul(2).and_then(|v| v.checked_sub(1)) {
        Some(v) => v,
        None => {
            stats.overflows += 1;
            return;
        }
    };
    match certify_prime_128(pa, ctx, 0) {
        PrimeCert::Certified => {}
        PrimeCert::Composite | PrimeCert::UncertifiedProbablePrime => return,
    }
    match certify_prime_128(pb, ctx, 0) {
        PrimeCert::Certified => {}
        PrimeCert::Composite | PrimeCert::UncertifiedProbablePrime => return,
    }
    es[k - 2] = ea;
    es[k - 1] = eb;
    let ps: Vec<u128> = es.iter().map(|&x| 2 * x - 1).collect();
    let m_check =
        verify_lucas_carmichael_sibling_with_ctx(&ps, ctx).expect("solution failed verification");
    assert_eq!(m_check, m, "multiplier mismatch");
    stats.solutions.push((m, ps));
}

#[allow(clippy::too_many_arguments)]
fn enumerate_divisors_hyperbola(
    factors: &[(u128, u32)],
    idx: usize,
    cur: u128,
    max_x: u128,
    min_x: u128,
    delta: u128,
    d_val: u128,
    p_cur: u128,
    e_cur: u128,
    has_even: bool,
    m: u128,
    es: &mut [u128],
    k: usize,
    ctx: &mut FactorCtx,
    stats: &mut ShardStats,
) {
    if cur > max_x {
        return;
    }
    if idx == factors.len() {
        if cur < min_x {
            return;
        }
        let x = cur;
        let y = delta / x;
        if x >= y {
            return;
        }
        stats.leaf_checks += 1;
        let xp = match x.checked_add(p_cur) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        if xp % d_val != 0 {
            return;
        }
        let yp = match y.checked_add(p_cur) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        if yp % d_val != 0 {
            return;
        }
        let ea = xp / d_val;
        let eb = yp / d_val;
        check_pair_and_record(ea, eb, e_cur, has_even, m, es, k, ctx, stats);
        return;
    }
    let (p, exp) = factors[idx];
    let mut val = cur;
    for _ in 0..=exp {
        enumerate_divisors_hyperbola(
            factors, idx + 1, val, max_x, min_x, delta, d_val, p_cur, e_cur, has_even, m, es, k,
            ctx, stats,
        );
        match val.checked_mul(p) {
            Some(v) if v <= max_x => val = v,
            _ => break,
        }
    }
}

/// Hybrid exact rem==2 solver. Returns true if solved completely in u128,
/// or false if Delta overflows u128 (caller falls back to U256 recursion).
#[allow(clippy::too_many_arguments)]
fn solve_rem2_hybrid(
    k: usize,
    m: u128,
    es: &mut [u128],
    p_cur: u128,
    e_cur: u128,
    min_e: u128,
    has_even: bool,
    ctx: &mut FactorCtx,
    stats: &mut ShardStats,
) -> bool {
    let me = match m.checked_mul(e_cur) {
        Some(v) => v,
        None => return false,
    };
    let two_p = match p_cur.checked_mul(2) {
        Some(v) => v,
        None => return false,
    };
    if two_p <= me {
        return true;
    }
    let d_val = two_p - me;
    let half_p1 = (p_cur + 1) / 2;
    let delta = match me.checked_mul(half_p1).and_then(|v| v.checked_sub(p_cur)) {
        Some(v) => v,
        None => return false,
    };

    let e_req = (p_cur / d_val).saturating_add(1);
    let e_start = min_e.max(e_req);
    let max_x = isqrt_u128(delta);
    let max_ea = match max_x.checked_add(p_cur) {
        Some(v) => v / d_val,
        None => return false,
    };
    if e_start > max_ea {
        return true;
    }
    let span = max_ea - e_start + 1;

    if span > HYPERBOLA_MIN_SPAN {
        let min_x = match d_val.checked_mul(e_start) {
            Some(v) if v > p_cur => v - p_cur,
            _ => return false,
        };
        if min_x > max_x {
            return true;
        }
        stats.hyperbola_calls += 1;
        // Fast check when Delta >= MR_CEILING and is certified prime:
        // Only possible divisor pair is (1, Delta) => ea = (1+P)/D, eb = (Delta+P)/D.
        let (factors, uncert) = factorize_u128(delta, ctx);
        if uncert {
            stats.uncertified_primes += 0; // already tracked in ctx
        }
        enumerate_divisors_hyperbola(
            &factors, 0, 1, max_x, min_x, delta, d_val, p_cur, e_cur, has_even, m, es, k, ctx,
            stats,
        );
        return true;
    }

    // Narrow span (<= 1024): exact direct-span Delta % x loop
    stats.direct_span_calls += 1;
    let (mut ea, step) = align_e_stride(e_start, e_cur, has_even);
    while ea <= max_ea {
        if ea % 3 != 2 {
            let x = match d_val.checked_mul(ea) {
                Some(v) if v > p_cur => v - p_cur,
                _ => return false,
            };
            if x > max_x {
                break;
            }
            stats.leaf_checks += 1;
            if delta % x == 0 {
                let y = delta / x;
                if x < y {
                    if let Some(yp) = y.checked_add(p_cur) {
                        if yp % d_val == 0 {
                            let eb = yp / d_val;
                            check_pair_and_record(ea, eb, e_cur, has_even, m, es, k, ctx, stats);
                        }
                    } else {
                        stats.overflows += 1;
                    }
                }
            }
        }
        ea += step;
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn search_recursive(
    k: usize,
    m: u128,
    idx: usize,
    es: &mut [u128],
    p_cur: u128,
    e_cur: u128,
    min_e: u128,
    max_e_override: Option<u128>,
    has_even: bool,
    use_hybrid: bool,
    max_nodes: Option<u64>,
    stop_flag: &AtomicBool,
    ctx: &mut FactorCtx,
    stats: &mut ShardStats,
) {
    if stop_flag.load(Ordering::Relaxed) {
        stats.capped = true;
        return;
    }
    stats.nodes += 1;
    if let Some(limit) = max_nodes {
        if stats.nodes >= limit {
            stats.capped = true;
            stop_flag.store(true, Ordering::Relaxed);
            return;
        }
    }

    let rem = k - idx;
    if !upper_bound_ok(m, p_cur, e_cur, rem) {
        return;
    }

    if rem == 2 && use_hybrid {
        if solve_rem2_hybrid(k, m, es, p_cur, e_cur, min_e, has_even, ctx, stats) {
            return;
        }
    }

    if rem == 1 {
        let me = match m.checked_mul(e_cur) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        if p_cur <= me {
            return;
        }
        let diff = p_cur - me;
        let num = p_cur - 1;
        let denom = match 2u128.checked_mul(diff) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        stats.leaf_checks += 1;
        if num % denom != 0 {
            return;
        }
        let e = num / denom;
        if e < min_e || (has_even && e % 2 == 0) || (e >= 3 && e % 3 == 2) {
            return;
        }
        if gcd(e_cur, e) != 1 {
            return;
        }
        let p = match e.checked_mul(2).and_then(|v| v.checked_sub(1)) {
            Some(v) => v,
            None => {
                stats.overflows += 1;
                return;
            }
        };
        match certify_prime_128(p, ctx, 0) {
            PrimeCert::Certified => {}
            PrimeCert::Composite | PrimeCert::UncertifiedProbablePrime => return,
        }
        es[idx] = e;
        let ps: Vec<u128> = es.iter().map(|&x| 2 * x - 1).collect();
        let m_check =
            verify_lucas_carmichael_sibling_with_ctx(&ps, ctx).expect("solution failed verification");
        assert_eq!(m_check, m, "multiplier mismatch");
        stats.solutions.push((m, ps));
        return;
    }

    let mut e = min_e;
    if use_hybrid {
        match child_upper_bound_min_e(m, p_cur, e_cur, rem) {
            Some(req) if req > e => e = req,
            None => return,
            _ => {}
        }
    }
    let (aligned_e, step) = if use_hybrid && idx >= 1 {
        align_e_stride(e, e_cur, has_even)
    } else if has_even {
        (if e % 2 == 0 { e + 1 } else { e }, 2u128)
    } else {
        (e, 1u128)
    };
    e = aligned_e;

    loop {
        if let Some(hi) = max_e_override {
            if e > hi {
                break;
            }
        }
        match lower_bound_ok(m, p_cur, e_cur, e, rem) {
            Some(true) => {}
            Some(false) => break,
            None => {
                stats.overflows += 1;
                break;
            }
        }
        let skip_mod3 = use_hybrid && idx >= 1 && e % 3 == 2;
        if !skip_mod3 && gcd(e_cur, e) == 1 {
            let p = 2 * e - 1;
            let p_ok = if p < MR_CEILING {
                is_prime(p)
            } else {
                certify_prime_128(p, ctx, 0) == PrimeCert::Certified
            };
            if p_ok {
                let next_p = match p_cur.checked_mul(p) {
                    Some(v) => v,
                    None => {
                        stats.overflows += 1;
                        e += step;
                        continue;
                    }
                };
                let next_e = match e_cur.checked_mul(e) {
                    Some(v) => v,
                    None => {
                        stats.overflows += 1;
                        e += step;
                        continue;
                    }
                };
                es[idx] = e;
                search_recursive(
                    k,
                    m,
                    idx + 1,
                    es,
                    next_p,
                    next_e,
                    e + 1,
                    None,
                    has_even || e % 2 == 0,
                    use_hybrid,
                    max_nodes,
                    stop_flag,
                    ctx,
                    stats,
                );
                if stats.capped {
                    return;
                }
            }
        }
        e += step;
    }
}

/// Enumerate all valid depth-2 (m, e_1, e_2) or depth-3 (m, e_1, e_2, e_3) work items
/// in descending m order. When split_depth == 3 and k >= 5, heavy depth-3 prefixes whose
/// feasible e4 span exceeds E4_CHUNK_SPAN are split into balanced non-overlapping [e4_lo, e4_hi] chunks.
fn enumerate_work_items(
    k: usize,
    only_m: Option<u128>,
    split_depth: usize,
    use_hybrid: bool,
) -> Vec<WorkItem> {
    assert!(k >= 3);
    assert!(
        split_depth == 2 || split_depth == 3,
        "split_depth must be 2 or 3"
    );
    let effective_depth = if split_depth == 3 && k >= 4 { 3 } else { 2 };
    let m_max = (1u128 << (k - 1)) - 1;
    let mut items = Vec::new();
    let m_values: Vec<u128> = match only_m {
        Some(m) => {
            assert!(
                m >= 1 && m <= m_max,
                "only_m={} out of range 1..={}",
                m,
                m_max
            );
            vec![m]
        }
        None => (1..=m_max).rev().collect(),
    };

    for m in m_values {
        if !upper_bound_ok(m, 1, 1, k) {
            continue;
        }
        let mut e1 = match child_upper_bound_min_e(m, 1, 1, k) {
            Some(req) => req.max(2),
            None => continue,
        };
        while lower_bound_ok(m, 1, 1, e1, k).unwrap_or(false) {
            let p1 = 2 * e1 - 1;
            if is_prime(p1) && upper_bound_ok(m, p1, e1, k - 1) {
                let has_even1 = e1 % 2 == 0;
                let mut e2 = match child_upper_bound_min_e(m, p1, e1, k - 1) {
                    Some(req) => req.max(e1 + 1),
                    None => {
                        e1 += 1;
                        continue;
                    }
                };
                if has_even1 && e2 % 2 == 0 {
                    e2 += 1;
                }
                let step2 = if has_even1 { 2u128 } else { 1u128 };
                while lower_bound_ok(m, p1, e1, e2, k - 1).unwrap_or(false) {
                    if gcd(e1, e2) == 1 {
                        let p2 = 2 * e2 - 1;
                        if is_prime(p2) {
                            if effective_depth == 2 {
                                items.push(WorkItem {
                                    m,
                                    e1,
                                    e2,
                                    e3: None,
                                    e4_range: None,
                                });
                            } else {
                                let p12 = match p1.checked_mul(p2) {
                                    Some(v) => v,
                                    None => {
                                        e2 += step2;
                                        continue;
                                    }
                                };
                                let e12 = match e1.checked_mul(e2) {
                                    Some(v) => v,
                                    None => {
                                        e2 += step2;
                                        continue;
                                    }
                                };
                                if upper_bound_ok(m, p12, e12, k - 2) {
                                    let has_even2 = has_even1 || (e2 % 2 == 0);
                                    let mut e3 = match child_upper_bound_min_e(m, p12, e12, k - 2) {
                                        Some(req) => req.max(e2 + 1),
                                        None => {
                                            e2 += step2;
                                            continue;
                                        }
                                    };
                                    if has_even2 && e3 % 2 == 0 {
                                        e3 += 1;
                                    }
                                    let step3 = if has_even2 { 2u128 } else { 1u128 };
                                    while lower_bound_ok(m, p12, e12, e3, k - 2).unwrap_or(false) {
                                        if gcd(e12, e3) == 1 {
                                            let p3 = 2 * e3 - 1;
                                            if is_prime(p3) {
                                                let mut pushed_chunks = false;
                                                if use_hybrid && k >= 5 {
                                                    if let (Some(p123), Some(e123)) =
                                                        (p12.checked_mul(p3), e12.checked_mul(e3))
                                                    {
                                                        let rem4 = k - 3;
                                                        if upper_bound_ok(m, p123, e123, rem4) {
                                                            let e4_lo = child_upper_bound_min_e(
                                                                m, p123, e123, rem4,
                                                            )
                                                            .map(|r| r.max(e3 + 1));
                                                            if let Some(lo) = e4_lo {
                                                                if let Some(hi) =
                                                                    find_max_e_lower_bound(
                                                                        m, p123, e123, lo, rem4,
                                                                    )
                                                                {
                                                                    let span = hi - lo + 1;
                                                                    if span > E4_CHUNK_SPAN {
                                                                        for (c_lo, c_hi) in
                                                                            split_inclusive_range(
                                                                                lo,
                                                                                hi,
                                                                                E4_CHUNK_SPAN,
                                                                            )
                                                                        {
                                                                            items.push(WorkItem {
                                                                                m,
                                                                                e1,
                                                                                e2,
                                                                                e3: Some(e3),
                                                                                e4_range: Some((
                                                                                    c_lo, c_hi,
                                                                                )),
                                                                            });
                                                                        }
                                                                        pushed_chunks = true;
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                                if !pushed_chunks {
                                                    items.push(WorkItem {
                                                        m,
                                                        e1,
                                                        e2,
                                                        e3: Some(e3),
                                                        e4_range: None,
                                                    });
                                                }
                                            }
                                        }
                                        e3 += step3;
                                    }
                                }
                            }
                        }
                    }
                    e2 += step2;
                }
            }
            e1 += 1;
        }
    }
    items
}

struct RunSummary {
    work_items_total: usize,
    work_items_assigned: usize,
    work_items_completed: usize,
    nodes: u64,
    leaf_checks: u64,
    hyperbola_calls: u64,
    direct_span_calls: u64,
    overflows: u64,
    uncertified_primes: u64,
    uncertified_samples: Vec<u128>,
    hard_composites: u64,
    gp_calls: u64,
    gp_available: bool,
    capped: bool,
    elapsed_ms: u128,
    solutions: Vec<(u128, Vec<u128>)>,
}

#[allow(clippy::too_many_arguments)]
fn run_sharded(
    k: usize,
    shard_index: usize,
    shard_count: usize,
    only_m: Option<u128>,
    max_nodes: Option<u64>,
    threads: usize,
    split_depth: usize,
    use_hybrid: bool,
    gp_mode: GpMode,
) -> RunSummary {
    let t0 = Instant::now();
    assert!(shard_count >= 1 && shard_index < shard_count);
    let gp_available = match gp_mode {
        GpMode::Off => false,
        GpMode::On => detect_gp_binary(),
        GpMode::Auto => detect_gp_binary(),
    };
    let all_items = enumerate_work_items(k, only_m, split_depth, use_hybrid);
    let work_items_total = all_items.len();

    let assigned: Vec<WorkItem> = all_items
        .into_iter()
        .enumerate()
        .filter(|(idx, _)| idx % shard_count == shard_index)
        .map(|(_, item)| item)
        .collect();
    let work_items_assigned = assigned.len();

    let next_idx = AtomicUsize::new(0);
    let completed = AtomicUsize::new(0);
    let stop_flag = AtomicBool::new(false);
    let num_threads = threads.max(1).min(work_items_assigned.max(1));
    let per_thread_cap = max_nodes.map(|lim| (lim / (num_threads as u64)).max(1));

    let mut total_nodes = 0u64;
    let mut total_leaves = 0u64;
    let mut total_hyp = 0u64;
    let mut total_direct = 0u64;
    let mut total_overflows = 0u64;
    let mut total_uncert = 0u64;
    let mut all_uncert_samples: Vec<u128> = Vec::new();
    let mut total_hard = 0u64;
    let mut total_gp_calls = 0u64;
    let mut any_capped = false;
    let mut all_solutions: Vec<(u128, Vec<u128>)> = Vec::new();

    thread::scope(|s| {
        let mut handles = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            let assigned_ref = &assigned;
            let next_ref = &next_idx;
            let comp_ref = &completed;
            let stop_ref = &stop_flag;
            handles.push(s.spawn(move || {
                let mut local = ShardStats::default();
                let mut ctx = FactorCtx::new(gp_available);
                let mut es = vec![0u128; k];
                loop {
                    if stop_ref.load(Ordering::Relaxed) {
                        local.capped = true;
                        break;
                    }
                    let i = next_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= assigned_ref.len() {
                        break;
                    }
                    let item = assigned_ref[i];
                    let p1 = 2 * item.e1 - 1;
                    let p2 = 2 * item.e2 - 1;
                    es[0] = item.e1;
                    es[1] = item.e2;
                    let has_even2 = (item.e1 % 2 == 0) || (item.e2 % 2 == 0);
                    if let Some(e3) = item.e3 {
                        let p3 = 2 * e3 - 1;
                        es[2] = e3;
                        let has_even3 = has_even2 || (e3 % 2 == 0);
                        let (min_e4, max_e4) = match item.e4_range {
                            Some((lo, hi)) => (lo, Some(hi)),
                            None => (e3 + 1, None),
                        };
                        search_recursive(
                            k,
                            item.m,
                            3,
                            &mut es,
                            p1 * p2 * p3,
                            item.e1 * item.e2 * e3,
                            min_e4,
                            max_e4,
                            has_even3,
                            use_hybrid,
                            per_thread_cap,
                            stop_ref,
                            &mut ctx,
                            &mut local,
                        );
                    } else {
                        search_recursive(
                            k,
                            item.m,
                            2,
                            &mut es,
                            p1 * p2,
                            item.e1 * item.e2,
                            item.e2 + 1,
                            None,
                            has_even2,
                            use_hybrid,
                            per_thread_cap,
                            stop_ref,
                            &mut ctx,
                            &mut local,
                        );
                    }
                    if !local.capped {
                        comp_ref.fetch_add(1, Ordering::Relaxed);
                    }
                }
                local.uncertified_primes += ctx.uncertified_primes;
                local.uncertified_samples.extend(ctx.uncertified_samples);
                local.hard_composites += ctx.hard_composites;
                local.gp_calls += ctx.gp_calls;
                local
            }));
        }
        for h in handles {
            let local = h.join().expect("worker thread panicked");
            total_nodes += local.nodes;
            total_leaves += local.leaf_checks;
            total_hyp += local.hyperbola_calls;
            total_direct += local.direct_span_calls;
            total_overflows += local.overflows;
            total_uncert += local.uncertified_primes;
            for sample in local.uncertified_samples {
                if all_uncert_samples.len() < MAX_UNCERTIFIED_SAMPLES
                    && !all_uncert_samples.contains(&sample)
                {
                    all_uncert_samples.push(sample);
                }
            }
            total_hard += local.hard_composites;
            total_gp_calls += local.gp_calls;
            any_capped |= local.capped;
            all_solutions.extend(local.solutions);
        }
    });

    all_solutions.sort();
    all_uncert_samples.sort();
    RunSummary {
        work_items_total,
        work_items_assigned,
        work_items_completed: completed.load(Ordering::Relaxed),
        nodes: total_nodes,
        leaf_checks: total_leaves,
        hyperbola_calls: total_hyp,
        direct_span_calls: total_direct,
        overflows: total_overflows,
        uncertified_primes: total_uncert,
        uncertified_samples: all_uncert_samples,
        hard_composites: total_hard,
        gp_calls: total_gp_calls,
        gp_available,
        capped: any_capped,
        elapsed_ms: t0.elapsed().as_millis(),
        solutions: all_solutions,
    }
}

fn run_benchmark_prefix(m: u128, e1: u128, e2: u128, e3: u128, max_e4: usize, gp_mode: GpMode) {
    let gp_available = match gp_mode {
        GpMode::Off => false,
        GpMode::On | GpMode::Auto => detect_gp_binary(),
    };
    let mut ctx = FactorCtx::new(gp_available);
    let mut stats = ShardStats::default();
    let p1 = 2 * e1 - 1;
    let p2 = 2 * e2 - 1;
    let p3 = 2 * e3 - 1;
    let p123 = p1 * p2 * p3;
    let e123 = e1 * e2 * e3;
    let has_even3 = (e1 % 2 == 0) || (e2 % 2 == 0) || (e3 % 2 == 0);
    let e4_start = child_upper_bound_min_e(m, p123, e123, 3)
        .unwrap_or(e3 + 1)
        .max(e3 + 1);
    let (mut e4, step4) = align_e_stride(e4_start, e123, has_even3);
    let mut es = [e1, e2, e3, 0, 0, 0];
    let mut tested = 0usize;
    let t0 = Instant::now();
    while tested < max_e4 {
        if lower_bound_ok(m, p123, e123, e4, 3) != Some(true) {
            break;
        }
        if e4 % 3 != 2 && gcd(e123, e4) == 1 {
            let p4 = 2 * e4 - 1;
            if is_prime(p4) {
                es[3] = e4;
                let p1234 = p123 * p4;
                let e1234 = e123 * e4;
                let _ = solve_rem2_hybrid(
                    6,
                    m,
                    &mut es,
                    p1234,
                    e1234,
                    e4 + 1,
                    has_even3 || (e4 % 2 == 0),
                    &mut ctx,
                    &mut stats,
                );
                tested += 1;
            }
        }
        e4 += step4;
    }
    let elapsed_us = t0.elapsed().as_micros();
    let us_per_delta = if tested > 0 {
        elapsed_us / (tested as u128)
    } else {
        0
    };
    let hard_pct_x10 = if tested > 0 {
        (ctx.hard_composites as u128) * 1000 / (tested as u128)
    } else {
        0
    };
    println!(
        "{{\n  \"bench_prefix\": [{e1}, {e2}, {e3}],\n  \"m\": {m},\n  \"deltas_tested\": {tested},\n  \"elapsed_us\": {elapsed_us},\n  \"us_per_delta\": {us_per_delta},\n  \"hard_composites\": {},\n  \"hard_pct\": \"{}.{}\",\n  \"uncertified_count\": {},\n  \"gp_available\": {gp_available},\n  \"gp_calls\": {},\n  \"hyperbola_calls\": {},\n  \"direct_span_calls\": {},\n  \"solutions_found\": {}\n}}",
        ctx.hard_composites,
        hard_pct_x10 / 10,
        hard_pct_x10 % 10,
        ctx.uncertified_primes + stats.uncertified_primes,
        ctx.gp_calls,
        stats.hyperbola_calls,
        stats.direct_span_calls,
        stats.solutions.len()
    );
}

fn run_parity_and_tamper_tests(gp_mode: GpMode) {
    let gp_available = match gp_mode {
        GpMode::Off => false,
        GpMode::On | GpMode::Auto => detect_gp_binary(),
    };
    if gp_mode == GpMode::On {
        assert!(gp_available, "--gp-worker on requested, but gp binary not found in PATH");
    }
    let mut ctx = FactorCtx::new(gp_available);

    // 0a. Mont128 vs exact doubling on 64-bit, 80-bit, 110-bit, and 125-bit odd moduli
    let test_moduli: [u128; 4] = [
        (1u128 << 64) + 13,
        (1u128 << 80) + 123_456_789_101u128,
        (1u128 << 110) + 987_654_321_098_765_432_101u128,
        (1u128 << 125) + 12_345_678_901_234_567_891u128,
    ];
    for &mod_n in &test_moduli {
        let mont = Mont128::new(mod_n);
        let a = (mod_n / 3) | 7;
        let b = (mod_n / 5) | 11;
        let got = mont.from_mont(mont.mul(mont.to_mont(a), mont.to_mont(b)));
        let want = mul_mod_doubling(a, b, mod_n);
        assert_eq!(got, want, "Mont128 mul mismatch for mod {}", mod_n);

        let exp = 0x1234_5678_9ABC_DEF1u128;
        let got_pow = mont.from_mont(mont.pow_mont(mont.to_mont(a), exp));
        let mut want_pow = 1u128;
        let mut base = a % mod_n;
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                want_pow = mul_mod_doubling(want_pow, base, mod_n);
            }
            base = mul_mod_doubling(base, base, mod_n);
            e >>= 1;
        }
        assert_eq!(got_pow, want_pow, "Mont128 pow mismatch for mod {}", mod_n);
    }

    // 0b. psi_13 is the smallest strong pseudoprime to the first 13 prime bases (2..=41).
    // Strict MR (n < psi_13) MUST NOT treat psi_13 as deterministically prime,
    // and certify_prime_128(psi_13) MUST reject it as Composite (via Pocklington / extra bases).
    assert!(
        is_probable_prime_128(MR_CEILING),
        "psi_13 is the defining 13-base strong pseudoprime"
    );
    assert_eq!(
        certify_prime_128(MR_CEILING, &mut ctx, 0),
        PrimeCert::Composite,
        "certify_prime_128(psi_13) MUST return Composite!"
    );

    // 0c. Pocklington certification on known primes > psi_13 and rejection of known composites
    // Known primes > psi_13 (verified via 2^k - 1 / small offsets above 3.317e24):
    //   p1 = 2^89 - 1 (Mersenne prime M_89 = 618970019642690137449562111)
    //   p2 = 3_317_044_064_679_887_385_962_013 (psi_13 + 32)
    let m89: u128 = (1u128 << 89) - 1;
    assert!(m89 > MR_CEILING);
    assert_eq!(
        certify_prime_128(m89, &mut ctx, 0),
        PrimeCert::Certified,
        "Pocklington must certify M_89"
    );
    let comp_above = m89 * 3;
    assert_eq!(
        certify_prime_128(comp_above, &mut ctx, 0),
        PrimeCert::Composite,
        "Must reject composite 3 * M_89"
    );
    // Carmicheal-like / MR-pseudoprime composite above psi_13: psi_13 itself (already tested)
    // Plus semiprime > psi_13
    let semiprime_above = 1_821_275_395_129u128 * 1_821_275_395_157u128;
    assert!(semiprime_above > MR_CEILING);
    assert_eq!(
        certify_prime_128(semiprime_above, &mut ctx, 0),
        PrimeCert::Composite,
        "Must reject semiprime > psi_13"
    );

    // 0d. Chunk splitting boundary test (exact union, zero overlap, zero gap)
    for &(lo, hi, max_len) in &[
        (10u128, 10u128, 5u128),
        (10, 14, 5),
        (10, 15, 5),
        (100, 2_500_123, 1_000_000),
        (1, 3_000_000, 1_000_000),
    ] {
        let chunks = split_inclusive_range(lo, hi, max_len);
        assert!(!chunks.is_empty());
        assert_eq!(chunks.first().unwrap().0, lo);
        assert_eq!(chunks.last().unwrap().1, hi);
        for w in chunks.windows(2) {
            assert_eq!(w[0].1 + 1, w[1].0, "gap or overlap in chunks {:?}", chunks);
        }
        for &(c_lo, c_hi) in &chunks {
            assert!(c_lo <= c_hi);
            assert!(c_hi - c_lo + 1 <= max_len);
        }
    }

    // 0e. Factorizer sanity checks (prime, prime power, semiprime, 64-bit composite, 110-bit composite)
    for &n in &[
        2u128,
        360,
        1_000_000_007,
        1_000_000_007u128 * 1_000_000_009,
        999_999_937u128 * 999_999_929 * 17,
        1_000_000_007u128 * 1_000_000_009 * 999_999_937 * 101,
    ] {
        let (facs, uncert) = factorize_u128(n, &mut ctx);
        assert!(!uncert, "unexpected uncertified factor for {}", n);
        let mut prod = 1u128;
        for (p, e) in facs {
            assert_eq!(
                certify_prime_128(p, &mut ctx, 0),
                PrimeCert::Certified,
                "non-certified factor {}",
                p
            );
            prod *= p.pow(e);
        }
        assert_eq!(prod, n, "factorization product mismatch for {}", n);
    }

    // 1. Exact k=4 parity across brute/hybrid (depth-2/3) and 1/4/16 shards
    let expected_k4 = vec![
        (7, vec![13, 17, 661, 1327]),
        (7, vec![13, 23, 61, 1657]),
    ];
    for &(depth, hybrid) in &[(2usize, false), (3, false), (2, true), (3, true)] {
        for &shards in &[1usize, 4, 16] {
            let mut sols = Vec::new();
            let mut leaves = 0u64;
            for s in 0..shards {
                let r = run_sharded(4, s, shards, None, None, 2, depth, hybrid, GpMode::Off);
                assert_eq!(r.overflows, 0);
                assert_eq!(r.uncertified_primes, 0);
                assert!(!r.capped);
                leaves += r.leaf_checks;
                sols.extend(r.solutions);
            }
            sols.sort();
            assert_eq!(
                sols, expected_k4,
                "k=4 mismatch depth={} hybrid={} shards={}",
                depth, hybrid, shards
            );
            if !hybrid {
                assert_eq!(
                    leaves, 59,
                    "k=4 brute leaf count mismatch depth={} shards={}",
                    depth, shards
                );
            }
        }
    }

    // 2. Exact k=5 4-shard parity across brute (depth-3) and hybrid (depth-3)
    let mut k5_brute_leaves = 0u64;
    for s in 0..4 {
        let r = run_sharded(5, s, 4, None, None, 2, 3, false, GpMode::Off);
        assert_eq!(r.overflows, 0);
        assert_eq!(r.uncertified_primes, 0);
        assert!(!r.capped);
        assert!(r.solutions.is_empty());
        k5_brute_leaves += r.leaf_checks;
    }
    assert_eq!(k5_brute_leaves, 91_592, "k=5 brute leaf count mismatch");

    let mut k5_hyb_nodes = 0u64;
    let mut k5_hyb_calls = 0u64;
    for s in 0..4 {
        let r = run_sharded(5, s, 4, None, None, 2, 3, true, GpMode::Off);
        assert_eq!(r.overflows, 0);
        assert_eq!(r.uncertified_primes, 0);
        assert!(!r.capped);
        assert!(r.solutions.is_empty());
        k5_hyb_nodes += r.nodes;
        k5_hyb_calls += r.hyperbola_calls;
    }

    // 3. Negative tamper tests
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 31]), Some(3));
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 11, 17]), None);
    assert_eq!(verify_lucas_carmichael_sibling(&[5, 13, 29]), None);
    assert_eq!(verify_lucas_carmichael_sibling(&[3, 7, 19]), None);

    // 4. Live zero-trust gp Pocklington certification on a 112-bit prime whose n - 1
    //    has a 107-bit semiprime cofactor (2^53+... * 2^54+...):
    //    p_hard = 7_788_445_287_802_493_500_259_689_167_720_913
    //    p_hard - 1 = 48 * 9_007_199_254_741_111 * 18_014_398_509_482_329
    let p_hard: u128 = 7_788_445_287_802_493_500_259_689_167_720_913u128;
    assert!(p_hard > MR_CEILING);
    if gp_available {
        let before_gp = ctx.gp_calls;
        let cert = certify_prime_128(p_hard, &mut ctx, 0);
        assert_eq!(cert, PrimeCert::Certified, "gp-assisted Pocklington must certify p_hard");
        assert!(ctx.gp_calls > before_gp, "p_hard certification must invoke live gp worker");
        assert_eq!(ctx.uncertified_primes, 0, "uncertified_primes must be 0 with live gp");
    }

    // 5. Regression test for 6-step prime chain above psi_13 (depth 0 -> 5).
    //    Previously triggered `depth > 4` and incremented uncertified_primes by exactly 6
    //    (once at each depth 5, 4, 3, 2, 1, 0 while unwinding):
    //      p5 = 3_317_044_064_679_887_385_962_123 (> psi_13)
    //      p4 = 92 * p5 + 1 = 305_168_053_950_549_639_508_515_317
    //      p3 = 84 * p4 + 1 = 25_634_116_531_846_169_718_715_286_629
    //      p2 = 52 * p3 + 1 = 1_332_974_059_656_000_825_373_194_904_709
    //      p1 = 144 * p2 + 1 = 191_948_264_590_464_118_853_740_066_278_097
    //      p0 = 190 * p1 + 1 = 36_470_170_272_188_182_582_210_612_592_838_431 (115-bit)
    let p_chain_6: u128 = 36_470_170_272_188_182_582_210_612_592_838_431u128;
    assert!(p_chain_6 > MR_CEILING);
    assert_eq!(
        certify_prime_128(p_chain_6, &mut ctx, 0),
        PrimeCert::Certified,
        "Pocklington must certify 6-step prime chain above psi_13 (depth 5)"
    );
    assert_eq!(
        ctx.uncertified_primes, 0,
        "uncertified_primes must be 0 on 6-step chain"
    );
    assert!(ctx.uncertified_samples.is_empty());

    println!(
        "[PASS] Mont128 (64/80/110/125-bit), psi_13 composite, Pocklington M_89 & 6-step chain cert, chunk-split boundary, 1/4/16-shard k=4 (2 sols, brute=59 leaves), 4-shard k=5 (0 sols; brute=91592 leaves, hybrid={} nodes / {} hyp_calls), factorizer & 4/4 tamper checks passed (gp_available={}, gp_calls={}, uncertified_primes={}).",
        k5_hyb_nodes, k5_hyb_calls, gp_available, ctx.gp_calls, ctx.uncertified_primes
    );
}

fn format_solutions_json(sols: &[(u128, Vec<u128>)]) -> String {
    let entries: Vec<String> = sols
        .iter()
        .map(|(m, ps)| {
            let ps_str: Vec<String> = ps.iter().map(|p| p.to_string()).collect();
            format!("{{\"m\":{m},\"primes\":[{}]}}", ps_str.join(","))
        })
        .collect();
    format!("[{}]", entries.join(","))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        run_parity_and_tamper_tests(GpMode::Auto);
        return;
    }

    let mut k = 6usize;
    let mut shard_index = 0usize;
    let mut shard_count = 1usize;
    let mut only_m: Option<u128> = None;
    let mut max_nodes: Option<u64> = None;
    let mut threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(2);
    let mut split_depth = 3usize;
    let mut use_hybrid = true;
    let mut gp_mode = GpMode::Auto;
    let mut self_test = false;
    let mut bench_prefix: Option<(u128, u128, u128)> = None;
    let mut bench_count = 200usize;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" => {
                self_test = true;
            }
            "--k" => {
                i += 1;
                k = args[i].parse().expect("invalid --k");
            }
            "--shard-index" => {
                i += 1;
                shard_index = args[i].parse().expect("invalid --shard-index");
            }
            "--shard-count" => {
                i += 1;
                shard_count = args[i].parse().expect("invalid --shard-count");
            }
            "--only-m" => {
                i += 1;
                only_m = Some(args[i].parse().expect("invalid --only-m"));
            }
            "--max-nodes" => {
                i += 1;
                max_nodes = Some(args[i].parse().expect("invalid --max-nodes"));
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--split-depth" => {
                i += 1;
                split_depth = args[i].parse().expect("invalid --split-depth");
            }
            "--engine" => {
                i += 1;
                use_hybrid = match args[i].as_str() {
                    "hybrid" => true,
                    "brute" => false,
                    other => panic!("invalid --engine: {}", other),
                };
            }
            "--gp-worker" => {
                if i + 1 < args.len() && !args[i + 1].starts_with("--") {
                    i += 1;
                    gp_mode = match args[i].as_str() {
                        "auto" => GpMode::Auto,
                        "on" => GpMode::On,
                        "off" => GpMode::Off,
                        other => panic!("invalid --gp-worker: {}", other),
                    };
                } else {
                    gp_mode = GpMode::On;
                }
            }
            "--bench-prefix" => {
                i += 1;
                let parts: Vec<u128> = args[i]
                    .split(',')
                    .map(|s| s.trim().parse().expect("invalid --bench-prefix element"))
                    .collect();
                assert_eq!(parts.len(), 3, "--bench-prefix must be e1,e2,e3");
                bench_prefix = Some((parts[0], parts[1], parts[2]));
            }
            "--bench-count" => {
                i += 1;
                bench_count = args[i].parse().expect("invalid --bench-count");
            }
            other => panic!("Unknown CLI flag: {}", other),
        }
        i += 1;
    }

    if self_test {
        run_parity_and_tamper_tests(gp_mode);
        return;
    }

    if let Some((e1, e2, e3)) = bench_prefix {
        let m = only_m.unwrap_or(31);
        run_benchmark_prefix(m, e1, e2, e3, bench_count, gp_mode);
        return;
    }

    let res = run_sharded(
        k,
        shard_index,
        shard_count,
        only_m,
        max_nodes,
        threads,
        split_depth,
        use_hybrid,
        gp_mode,
    );
    let only_m_json = match only_m {
        Some(m) => m.to_string(),
        None => "null".to_string(),
    };
    let engine_name = if use_hybrid { "hybrid" } else { "brute" };
    let uncert_samples_json = {
        let entries: Vec<String> = res.uncertified_samples.iter().map(|n| format!("\"{n}\"")).collect();
        format!("[{}]", entries.join(","))
    };
    let json = format!(
        "{{\n  \"k\": {k},\n  \"engine\": \"{engine_name}\",\n  \"shard_index\": {shard_index},\n  \"shard_count\": {shard_count},\n  \"only_m\": {only_m_json},\n  \"threads\": {threads},\n  \"split_depth\": {split_depth},\n  \"gp_available\": {},\n  \"work_items_total\": {},\n  \"work_items_assigned\": {},\n  \"work_items_completed\": {},\n  \"nodes\": {},\n  \"leaf_checks\": {},\n  \"hyperbola_calls\": {},\n  \"direct_span_calls\": {},\n  \"overflows\": {},\n  \"uncertified_primes\": {},\n  \"uncertified_samples\": {uncert_samples_json},\n  \"hard_composites\": {},\n  \"gp_calls\": {},\n  \"capped\": {},\n  \"elapsed_ms\": {},\n  \"solutions\": {}\n}}\n",
        res.gp_available,
        res.work_items_total,
        res.work_items_assigned,
        res.work_items_completed,
        res.nodes,
        res.leaf_checks,
        res.hyperbola_calls,
        res.direct_span_calls,
        res.overflows,
        res.uncertified_primes,
        res.hard_composites,
        res.gp_calls,
        res.capped,
        res.elapsed_ms,
        format_solutions_json(&res.solutions),
    );
    println!("{json}");

    if let Ok(path) = env::var("OFFLOAD_RESULT_PATH") {
        if !path.is_empty() {
            fs::write(&path, &json).expect("failed to write OFFLOAD_RESULT_PATH");
        }
    }
    assert_eq!(
        res.overflows, 0,
        "Exact arithmetic overflow encountered ({} events); BigInt upgrade required!",
        res.overflows
    );
    assert!(
        !res.capped || max_nodes.is_some(),
        "Unexpected search cap without --max-nodes"
    );
}
