#![forbid(unsafe_code)]

//! Zero-float, `#![forbid(unsafe_code)]` exact verifier for:
//! "Quadratic-Lift Obstructions and Group-Structure Separation for
//!  Bi-Distinct Directed Terraces in Finite Abelian Groups"
//!
//! Certifies:
//! 1. Independent exhaustive backtracking (no algebraic pruning) for cyclic groups Z_n (2 <= n <= 14)
//!    under a_0 = 0 normalization: exact counts (1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 60).
//! 2. Exhaustive non-existence on all non-cyclic abelian groups of order <= 12:
//!    Z_2^2 (4), Z_2^3 (8), Z_2 x Z_4 (8), Z_3^2 (9), Z_2^2 x Z_3 (12).
//! 3. Exact verification of explicit bi-distinct directed terraces for
//!    Z_2, Z_10, Z_14, Z_22, Z_26, and Z_2 x Z_3 x Z_3 (order 18, mixed-radix).
//! 4. 6/6 genuine live fault-injection negative tamper tests.
//! 7. Complete 167/167 coverage for Z_n with n <= 1000, n == 2 or 10 (mod 12).
//! 8. Complete 301/301 prime-half coverage for Z_{2p} with 5 <= p <= 2000 prime.
//! 9. 5/5 Gaussian & Eisenstein surgery witnesses.
//! 10. 3 additional genuine live fault-injection tamper tests (9/9 total rejected).

#[derive(Clone, Debug)]
struct FiniteAbelianGroup {
    name: &'static str,
    n: usize,
    add_table: Vec<Vec<usize>>,
    neg_table: Vec<usize>,
}

impl FiniteAbelianGroup {
    fn cyclic(name: &'static str, n: usize) -> Self {
        let mut add_table = vec![vec![0; n]; n];
        let mut neg_table = vec![0; n];
        for x in 0..n {
            neg_table[x] = (n - x) % n;
            for y in 0..n {
                add_table[x][y] = (x + y) % n;
            }
        }
        Self { name, n, add_table, neg_table }
    }

    /// Direct product Z_{m_0} x Z_{m_1} x ... via mixed-radix encoding:
    /// index = sum_k c_k * stride_k, where stride_k = prod_{j > k} m_j.
    fn direct_product(name: &'static str, moduli: &[usize]) -> Self {
        let n: usize = moduli.iter().product();
        let k = moduli.len();
        let mut strides = vec![1usize; k];
        for i in (0..k.saturating_sub(1)).rev() {
            strides[i] = strides[i + 1] * moduli[i + 1];
        }
        let decode = |mut idx: usize| -> Vec<usize> {
            let mut coords = vec![0usize; k];
            for i in 0..k {
                coords[i] = idx / strides[i];
                idx %= strides[i];
            }
            coords
        };
        let encode = |coords: &[usize]| -> usize {
            let mut idx = 0usize;
            for i in 0..k {
                idx += coords[i] * strides[i];
            }
            idx
        };

        let mut add_table = vec![vec![0; n]; n];
        let mut neg_table = vec![0; n];
        for x in 0..n {
            let cx = decode(x);
            let mut cneg = vec![0usize; k];
            for i in 0..k {
                cneg[i] = (moduli[i] - cx[i]) % moduli[i];
            }
            neg_table[x] = encode(&cneg);
            for y in 0..n {
                let cy = decode(y);
                let mut csum = vec![0usize; k];
                for i in 0..k {
                    csum[i] = (cx[i] + cy[i]) % moduli[i];
                }
                add_table[x][y] = encode(&csum);
            }
        }
        Self { name, n, add_table, neg_table }
    }

    #[inline]
    fn add(&self, x: usize, y: usize) -> usize {
        self.add_table[x][y]
    }

    #[inline]
    fn sub(&self, x: usize, y: usize) -> usize {
        self.add_table[x][self.neg_table[y]]
    }

    fn sum_all(&self) -> usize {
        let mut acc = 0usize;
        for x in 0..self.n {
            acc = self.add(acc, x);
        }
        acc
    }

    fn check_axioms(&self) -> bool {
        let n = self.n;
        for a in 0..n {
            if self.add(a, 0) != a || self.add(self.neg_table[a], a) != 0 {
                return false;
            }
            for b in 0..n {
                if self.add(a, b) != self.add(b, a) {
                    return false;
                }
                for c in 0..n {
                    if self.add(self.add(a, b), c) != self.add(a, self.add(b, c)) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[derive(Debug, PartialEq, Eq)]
enum VerifyError {
    WrongLength,
    OutOfRange,
    NotNormalizedZero,
    DuplicateVertex(usize),
    DuplicateDiff(usize),
    DuplicateSum(usize),
}

fn verify_terrace(g: &FiniteAbelianGroup, seq: &[usize], require_norm_zero: bool) -> Result<(), VerifyError> {
    let n = g.n;
    if seq.len() != n {
        return Err(VerifyError::WrongLength);
    }
    if require_norm_zero && seq[0] != 0 {
        return Err(VerifyError::NotNormalizedZero);
    }
    let mut seen_v = vec![false; n];
    for &v in seq {
        if v >= n {
            return Err(VerifyError::OutOfRange);
        }
        if seen_v[v] {
            return Err(VerifyError::DuplicateVertex(v));
        }
        seen_v[v] = true;
    }
    let mut seen_d = vec![false; n];
    let mut seen_s = vec![false; n];
    for i in 0..(n - 1) {
        let d = g.sub(seq[i + 1], seq[i]);
        if seen_d[d] {
            return Err(VerifyError::DuplicateDiff(d));
        }
        seen_d[d] = true;
        let s = g.add(seq[i + 1], seq[i]);
        if seen_s[s] {
            return Err(VerifyError::DuplicateSum(s));
        }
        seen_s[s] = true;
    }
    Ok(())
}

/// Independent exhaustive backtracking counter under `a_0 = 0` normalization.
/// Uses NO algebraic pruning (neither `a_{n-1} = sumAll` nor `s_i != 0`), so it
/// serves as an independent empirical confirmation of Theorems 1 and 2.
fn count_normalized_terraces(g: &FiniteAbelianGroup) -> u64 {
    assert!(g.n <= 30, "bitmask counter supports n <= 30");
    fn dfs(
        g: &FiniteAbelianGroup,
        depth: usize,
        prev: usize,
        used_v: u32,
        used_d: u32,
        used_s: u32,
    ) -> u64 {
        if depth == g.n {
            return 1;
        }
        let mut total = 0u64;
        for next in 1..g.n {
            let vm = 1u32 << next;
            if (used_v & vm) != 0 {
                continue;
            }
            let d = g.sub(next, prev);
            let dm = 1u32 << d;
            if (used_d & dm) != 0 {
                continue;
            }
            let s = g.add(next, prev);
            let sm = 1u32 << s;
            if (used_s & sm) != 0 {
                continue;
            }
            total += dfs(g, depth + 1, next, used_v | vm, used_d | dm, used_s | sm);
        }
        total
    }
    dfs(g, 1, 0, 1u32, 0u32, 0u32)
}

#[derive(Debug, PartialEq, Eq)]
enum PermVerifyError {
    WrongLength,
    OutOfRange,
    NotBijection(usize),
    WrongTerminalImage(usize),
    NotSingleCycle(usize),
    ZeroDiff(usize),
    DuplicateDiff(usize),
    ZeroSum(usize),
    DuplicateSum(usize),
    TNotSingleCycle(usize),
    FNotBijection(usize),
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d = 5usize;
    while d * d <= n {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    while exp > 0 {
        if (exp & 1) == 1 {
            result = (result * base) % modulus;
        }
        exp >>= 1;
        base = (base * base) % modulus;
    }
    result
}

fn legendre(x: usize, p: usize) -> i8 {
    let r = x % p;
    if r == 0 {
        0
    } else if mod_pow(r as u64, ((p - 1) / 2) as u64, p as u64) == 1 {
        1
    } else {
        -1
    }
}

/// Exact verifier for a successor-permutation representation `pi` of a normalized
/// bi-distinct directed terrace of Z_n (n even, k = n / 2):
/// a_0 = 0, a_{i+1} = pi[a_i] for 0 <= i <= n-2, a_{n-1} = k, pi[k] = 0.
fn verify_zn_perm(n: usize, pi: &[usize]) -> Result<(), PermVerifyError> {
    if pi.len() != n {
        return Err(PermVerifyError::WrongLength);
    }
    let k = n / 2;
    let mut seen_img = vec![false; n];
    for &v in pi {
        if v >= n {
            return Err(PermVerifyError::OutOfRange);
        }
        if seen_img[v] {
            return Err(PermVerifyError::NotBijection(v));
        }
        seen_img[v] = true;
    }
    if pi[k] != 0 {
        return Err(PermVerifyError::WrongTerminalImage(pi[k]));
    }
    let mut seen_cyc = vec![false; n];
    let mut cur = 0usize;
    let mut steps = 0usize;
    while !seen_cyc[cur] {
        seen_cyc[cur] = true;
        cur = pi[cur];
        steps += 1;
    }
    if steps != n || cur != 0 {
        return Err(PermVerifyError::NotSingleCycle(steps));
    }
    let mut seen_d = vec![false; n];
    let mut seen_s = vec![false; n];
    for y in 0..n {
        if y == k {
            continue;
        }
        let d = (pi[y] + n - y) % n;
        if d == 0 {
            return Err(PermVerifyError::ZeroDiff(y));
        }
        if seen_d[d] {
            return Err(PermVerifyError::DuplicateDiff(d));
        }
        seen_d[d] = true;
        let s = (pi[y] + y) % n;
        if s == 0 {
            return Err(PermVerifyError::ZeroSum(y));
        }
        if seen_s[s] {
            return Err(PermVerifyError::DuplicateSum(s));
        }
        seen_s[s] = true;
    }
    Ok(())
}

/// Direct multiplication-cycle permutation `pi_a = M_a o (0, 1, ..., k)` on Z_n (n = 2k).
fn make_pi_a(n: usize, a: usize) -> Vec<usize> {
    let k = n / 2;
    let mut pi = vec![0usize; n];
    for x in 0..n {
        let y = if x < k {
            x + 1
        } else if x == k {
            0
        } else {
            x
        };
        pi[x] = (a * y) % n;
    }
    pi
}

fn find_direct_pi_a(n: usize) -> Option<(usize, Vec<usize>)> {
    let mut a = 3usize;
    while a < n {
        if gcd(a, n) == 1 {
            let pi = make_pi_a(n, a);
            if verify_zn_perm(n, &pi).is_ok() {
                return Some((a, pi));
            }
        }
        a += 2;
    }
    None
}

/// Exact CRT lift of a pair of bijections (f, g) on Z_k (k odd) to Z_{2k}
/// with `q(x)` alternating along `T = f^{-1} o g` from `f^{-1}(0)` to `0`.
fn lift_fg(k: usize, f: &[usize], g: &[usize]) -> Result<Vec<usize>, PermVerifyError> {
    let n = 2 * k;
    let mut inv_f = vec![usize::MAX; k];
    for x in 0..k {
        if f[x] >= k {
            return Err(PermVerifyError::OutOfRange);
        }
        if inv_f[f[x]] != usize::MAX {
            return Err(PermVerifyError::FNotBijection(f[x]));
        }
        inv_f[f[x]] = x;
    }
    let mut t_map = vec![0usize; k];
    for x in 0..k {
        t_map[x] = inv_f[g[x]];
    }
    let start = inv_f[0];
    let mut q = vec![2u8; k];
    let mut cur = start;
    let mut idx = 0usize;
    while q[cur] == 2 {
        q[cur] = (idx % 2) as u8;
        cur = t_map[cur];
        idx += 1;
    }
    if idx != k {
        return Err(PermVerifyError::TNotSingleCycle(idx));
    }
    let from_crt = |x: usize, b: u8| -> usize {
        if (x % 2) == (b as usize) {
            x
        } else {
            x + k
        }
    };
    let mut pi = vec![0usize; n];
    for x in 0..k {
        let bf = q[x];
        let bg = 1 - bf;
        let df = 1 - bf;
        let dg = q[t_map[x]];
        pi[from_crt(x, bf)] = from_crt(f[x], df);
        pi[from_crt(x, bg)] = from_crt(g[x], dg);
    }
    verify_zn_perm(n, &pi)?;
    Ok(pi)
}

/// Composite Coset-Shift construction on Z_n (n = 2k, k odd composite):
/// `a = 2`, `f(x) = 2x + 1 (mod k)`, `g(x) = 2x + m*d (mod k)` for `x == r (mod d)` (`r != 0`),
/// and `g(x) = 2x (mod k)` otherwise.
fn find_composite_coset_shift(n: usize) -> Option<((usize, usize, usize), Vec<usize>)> {
    let k = n / 2;
    let a = 2usize;
    let f: Vec<usize> = (0..k).map(|x| (a * x + 1) % k).collect();
    let mut d = 3usize;
    while d < k {
        if k % d == 0 {
            for r in 1..d {
                for m in 1..(k / d) {
                    let g: Vec<usize> = (0..k)
                        .map(|x| {
                            if x % d == r {
                                (a * x + m * d) % k
                            } else {
                                (a * x) % k
                            }
                        })
                        .collect();
                    if let Ok(pi) = lift_fg(k, &f, &g) {
                        return Some(((d, r, m), pi));
                    }
                }
            }
        }
        d += 2;
    }
    None
}

/// Evans Index-2 Cyclotomic `Fam3(a, b)` on Z_{2p} (p odd prime):
/// `g(x) = Q_{a,b}(x)`, `f(x) = Q_{a,b}(x + 1)`.
fn make_evans_fam3(p: usize, a: usize, b: usize) -> Result<Vec<usize>, PermVerifyError> {
    let q_fn = |x: usize| -> usize {
        let r = x % p;
        if r == 0 {
            0
        } else if legendre(r, p) == 1 {
            (a * r) % p
        } else {
            (b * r) % p
        }
    };
    let g: Vec<usize> = (0..p).map(q_fn).collect();
    let f: Vec<usize> = (0..p).map(|x| q_fn((x + 1) % p)).collect();
    lift_fg(p, &f, &g)
}

/// Gaussian 2-step 4-swap surgery on `pi_a`.
fn apply_gaussian_2step_4swap(n: usize, a: usize, s1: [usize; 4], s2: [usize; 4]) -> Vec<usize> {
    let mut pi = make_pi_a(n, a);
    for s in [s1, s2] {
        pi.swap(s[0], s[1]);
        pi.swap(s[2], s[3]);
    }
    pi
}

/// Minimal m=6 `4L+2R` surgery on `pi_17` for `n = 58`.
fn apply_n58_m6_4l2r() -> Vec<usize> {
    let mut pi = make_pi_a(58, 17);
    for &(x, y) in &[(2, 9), (3, 51), (19, 10), (20, 50), (32, 21), (49, 22)] {
        pi[x] = y;
    }
    pi
}

/// Eisenstein double-3-cycle reflection 6-swap surgery on `pi_a` for `n = 2p`.
fn apply_eisenstein_double_3cycle(p: usize, a: usize, c1: [usize; 3], c2: [usize; 3]) -> Vec<usize> {
    let n = 2 * p;
    let base = make_pi_a(n, a);
    let mut pi = base.clone();
    // Forward 3-cycle on C1: pi[u0] = base[u1], pi[u1] = base[u2], pi[u2] = base[u0]
    pi[c1[0]] = base[c1[1]];
    pi[c1[1]] = base[c1[2]];
    pi[c1[2]] = base[c1[0]];
    // Reflected (reverse) 3-cycle on C2: pi[v0] = base[v2], pi[v1] = base[v0], pi[v2] = base[v1]
    pi[c2[0]] = base[c2[2]];
    pi[c2[1]] = base[c2[0]];
    pi[c2[2]] = base[c2[1]];
    pi
}

fn main() {
    println!("=== Bi-Distinct Directed Terraces: Exact Zero-Float Verifier ===");

    // 1. Exhaustive normalized (a_0 = 0) counts for Z_n, 2 <= n <= 14
    let expected_cyclic: &[(usize, u64)] = &[
        (2, 1),
        (3, 0),
        (4, 0),
        (5, 0),
        (6, 0),
        (7, 0),
        (8, 0),
        (9, 0),
        (10, 8),
        (11, 0),
        (12, 0),
        (13, 0),
        (14, 60),
    ];
    println!("\n[1] Exhaustive normalized (a_0 = 0) counts in Z_n (2 <= n <= 14):");
    for &(n, exp) in expected_cyclic {
        let g = FiniteAbelianGroup::cyclic("Z_n", n);
        assert!(g.check_axioms(), "Group axioms failed for Z_{n}");
        let got = count_normalized_terraces(&g);
        println!("  Z_{:<2} : count = {:<4} (expected {:<4}) [OK]", n, got, exp);
        assert_eq!(got, exp, "Count mismatch for Z_{n}");
    }

    // 2. Exhaustive non-existence on all non-cyclic abelian groups of order <= 12
    let noncyclic_small: &[(&str, &[usize])] = &[
        ("Z_2 x Z_2", &[2, 2]),
        ("Z_2 x Z_2 x Z_2", &[2, 2, 2]),
        ("Z_2 x Z_4", &[2, 4]),
        ("Z_3 x Z_3", &[3, 3]),
        ("Z_2 x Z_2 x Z_3", &[2, 2, 3]),
    ];
    println!("\n[2] Exhaustive non-existence on non-cyclic abelian groups of order <= 12:");
    for &(name, moduli) in noncyclic_small {
        let g = FiniteAbelianGroup::direct_product(name, moduli);
        assert!(g.check_axioms(), "Group axioms failed for {name}");
        let got = count_normalized_terraces(&g);
        println!("  {:<18} (order {:<2}) : count = {} [OK]", name, g.n, got);
        assert_eq!(got, 0, "Unexpected terrace in {name}");
    }

    // 3. Explicit witnesses for Z_2, Z_10, Z_14, Z_22, Z_26, and Z_2 x Z_3 x Z_3
    let w_z2 = vec![0, 1];
    let w_z10 = vec![0, 1, 4, 3, 9, 7, 2, 6, 8, 5];
    let w_z14 = vec![0, 1, 4, 3, 8, 2, 11, 9, 13, 10, 6, 12, 5, 7];
    let w_z22 = vec![0, 1, 3, 2, 6, 13, 7, 10, 5, 16, 8, 17, 14, 4, 9, 19, 15, 21, 12, 20, 18, 11];
    let w_z26 = vec![0, 1, 3, 2, 5, 9, 6, 14, 10, 19, 4, 17, 8, 20, 15, 7, 12, 22, 16, 23, 21, 11, 25, 18, 24, 13];
    let w_z2z3z3 = vec![0, 1, 3, 2, 6, 11, 5, 15, 10, 8, 14, 13, 16, 7, 17, 4, 12, 9];

    let z2 = FiniteAbelianGroup::cyclic("Z_2", 2);
    let z10 = FiniteAbelianGroup::cyclic("Z_10", 10);
    let z14 = FiniteAbelianGroup::cyclic("Z_14", 14);
    let z22 = FiniteAbelianGroup::cyclic("Z_22", 22);
    let z26 = FiniteAbelianGroup::cyclic("Z_26", 26);
    let z18 = FiniteAbelianGroup::cyclic("Z_18", 18);
    let z2z3z3 = FiniteAbelianGroup::direct_product("Z_2 x Z_3 x Z_3", &[2, 3, 3]);
    assert!(z2z3z3.check_axioms());

    let witnesses: &[(&FiniteAbelianGroup, &[usize])] = &[
        (&z2, &w_z2),
        (&z10, &w_z10),
        (&z14, &w_z14),
        (&z22, &w_z22),
        (&z26, &w_z26),
        (&z2z3z3, &w_z2z3z3),
    ];

    println!("\n[3] Explicit witness verification (including Theorem 1(a) endpoint & zero-missing-sum law):");
    for &(g, seq) in witnesses {
        verify_terrace(g, seq, true).expect("Valid witness rejected");
        let sum_all = g.sum_all();
        assert_eq!(seq[g.n - 1], sum_all, "Endpoint mismatch for {}", g.name);
        // Check Zero-Missing-Sum Law: 0 never occurs as a consecutive sum or difference
        for i in 0..(g.n - 1) {
            assert_ne!(g.sub(seq[i + 1], seq[i]), 0);
            assert_ne!(g.add(seq[i + 1], seq[i]), 0);
        }
        println!("  {:<16} (order {:<2}) : VALID, a_last = sum(G) = {} [OK]", g.name, g.n, sum_all);
    }

    // 4. Live fault-injection negative tamper tests (6/6 must fail with specific expected errors)
    println!("\n[4] Live fault-injection negative tamper tests (6/6):");

    // Tamper 1: Duplicate vertex in Z_10 witness
    let mut t1 = w_z10.clone();
    t1[5] = t1[2];
    let r1 = verify_terrace(&z10, &t1, true);
    assert!(matches!(r1, Err(VerifyError::DuplicateVertex(_))), "Tamper 1 escaped: {r1:?}");
    println!("  Tamper 1 (duplicate vertex in Z_10)              -> rejected ({r1:?}) [PASS]");

    // Tamper 2: Swap two elements in Z_14 witness causing duplicate diff or sum
    let mut t2 = w_z14.clone();
    t2.swap(3, 4);
    let r2 = verify_terrace(&z14, &t2, true);
    assert!(matches!(r2, Err(VerifyError::DuplicateDiff(_) | VerifyError::DuplicateSum(_))), "Tamper 2 escaped: {r2:?}");
    println!("  Tamper 2 (swap entries in Z_14)                  -> rejected ({r2:?}) [PASS]");

    // Tamper 3: Swap two elements in Z_22 witness
    let mut t3 = w_z22.clone();
    t3.swap(6, 9);
    let r3 = verify_terrace(&z22, &t3, true);
    assert!(matches!(r3, Err(VerifyError::DuplicateDiff(_) | VerifyError::DuplicateSum(_))), "Tamper 3 escaped: {r3:?}");
    println!("  Tamper 3 (swap entries in Z_22)                  -> rejected ({r3:?}) [PASS]");

    // Tamper 4: Evaluate the Z_2 x Z_3 x Z_3 witness under cyclic Z_18 arithmetic (group-structure separation!)
    let r4 = verify_terrace(&z18, &w_z2z3z3, true);
    assert!(matches!(r4, Err(VerifyError::DuplicateDiff(_) | VerifyError::DuplicateSum(_))), "Tamper 4 escaped: {r4:?}");
    println!("  Tamper 4 (Z_2xZ_3^2 witness evaluated in Z_18)   -> rejected ({r4:?}) [PASS]");

    // Tamper 5: Swap two elements in Z_2 x Z_3 x Z_3 witness
    let mut t5 = w_z2z3z3.clone();
    t5.swap(4, 10);
    let r5 = verify_terrace(&z2z3z3, &t5, true);
    assert!(matches!(r5, Err(VerifyError::DuplicateDiff(_) | VerifyError::DuplicateSum(_))), "Tamper 5 escaped: {r5:?}");
    println!("  Tamper 5 (swap entries in Z_2 x Z_3 x Z_3)       -> rejected ({r5:?}) [PASS]");

    // Tamper 6: Translate Z_26 witness by +1 (still valid unnormalized, rejected by a_0=0 check)
    let t6: Vec<usize> = w_z26.iter().map(|&x| (x + 1) % 26).collect();
    assert_eq!(verify_terrace(&z26, &t6, false), Ok(()), "Translated terrace should remain valid");
    let r6 = verify_terrace(&z26, &t6, true);
    assert_eq!(r6, Err(VerifyError::NotNormalizedZero), "Tamper 6 escaped: {r6:?}");
    println!("  Tamper 6 (+1 shift of Z_26: valid unnorm, fails a_0=0) -> rejected ({r6:?}) [PASS]");

    // 7. Complete n <= 1000 coverage for n == 2 or 10 (mod 12) (167/167)
    println!("\n[7] Complete coverage for Z_n, n <= 1000, n == 2 or 10 (mod 12) (167 orders):");
    let mut total_1000 = 0usize;
    let mut pass_1000 = 0usize;
    let mut direct_1000 = 0usize;
    let mut coset_1000 = 0usize;
    let mut pi_874_coset: Option<Vec<usize>> = None;
    let mut pi_58_fam3: Option<Vec<usize>> = None;

    for n in 2..=1000 {
        if n % 12 != 2 && n % 12 != 10 {
            continue;
        }
        total_1000 += 1;
        if n == 2 {
            verify_terrace(&z2, &w_z2, true).expect("Z_2 failed");
            pass_1000 += 1;
        } else if let Some((_a, _pi)) = find_direct_pi_a(n) {
            direct_1000 += 1;
            pass_1000 += 1;
        } else if n == 58 {
            let p_gauss = apply_gaussian_2step_4swap(58, 17, [0, 10, 7, 3], [1, 15, 5, 11]);
            verify_zn_perm(58, &p_gauss).expect("n=58 Gaussian 2-step 4-swap failed");
            let p_m6 = apply_n58_m6_4l2r();
            verify_zn_perm(58, &p_m6).expect("n=58 minimal m=6 4L+2R surgery failed");
            let p_fam3 = make_evans_fam3(29, 2, 14).expect("n=58 Evans Fam3(2,14) failed");
            verify_zn_perm(58, &p_fam3).expect("n=58 Evans Fam3(2,14) verify failed");
            println!("  n=58  (k=29, prime) : 3/3 independent constructions PASS (Gaussian 4-swap, m=6 4L+2R, Fam3(2,14)) [OK]");
            pi_58_fam3 = Some(p_fam3);
            pass_1000 += 1;
        } else if let Some(((d, r, m), pi)) = find_composite_coset_shift(n) {
            coset_1000 += 1;
            pass_1000 += 1;
            if n == 874 {
                pi_874_coset = Some(pi);
            }
            println!("  n={:<3} (k={:<3}, comp.) : coset-shift a=2, d={:<2}, r={:<2}, m={:<2} [OK]", n, n / 2, d, r, m);
        } else {
            panic!("Block 7 FAILED to verify n={n}");
        }
    }
    assert_eq!(total_1000, 167, "Expected 167 orders <= 1000 with n == 2 or 10 (mod 12)");
    assert_eq!(pass_1000, 167, "Block 7 did not pass 167/167");
    println!("  Summary: {pass_1000}/{total_1000} PASS (n=2: 1, direct pi_a: {direct_1000}, coset-shift: {coset_1000}, n=58: 1 w/ 3 constructions) [OK]");

    // 8. Complete 2p <= 4000 prime-half coverage (5 <= p <= 2000 prime, 301/301)
    println!("\n[8] Complete prime-half coverage for Z_{{2p}}, 5 <= p <= 2000 prime (301 primes, 2p <= 4000):");
    let fam3_table: &[(usize, usize, usize)] = &[
        (29, 2, 14),
        (509, 6, 17),
        (1103, 2, 192),
        (1151, 2, 696),
        (1231, 3, 439),
        (1249, 3, 806),
        (1367, 2, 717),
        (1373, 10, 732),
        (1429, 5, 1130),
        (1553, 2, 912),
        (1669, 3, 1113),
        (1777, 6, 59),
        (1949, 3, 323),
    ];
    let mut total_primes = 0usize;
    let mut pass_primes = 0usize;
    let mut direct_primes = 0usize;
    let mut fam3_primes = 0usize;
    let mut pi_2206_fam3: Option<Vec<usize>> = None;

    for p in 5..=2000 {
        if !is_prime(p) {
            continue;
        }
        total_primes += 1;
        let n = 2 * p;
        if let Some((_a, _pi)) = find_direct_pi_a(n) {
            direct_primes += 1;
            pass_primes += 1;
        } else if let Some(&(_, a, b)) = fam3_table.iter().find(|&&(tp, _, _)| tp == p) {
            let pi = make_evans_fam3(p, a, b).unwrap_or_else(|e| panic!("Fam3 failed for p={p}: {e:?}"));
            verify_zn_perm(n, &pi).unwrap_or_else(|e| panic!("Fam3 verify failed for p={p}: {e:?}"));
            fam3_primes += 1;
            pass_primes += 1;
            if p == 1103 {
                pi_2206_fam3 = Some(pi);
            }
            println!("  p={:<4} (2p={:<4}) : Evans Fam3({:<2}, {:<4}) [OK]", p, n, a, b);
        } else {
            panic!("Block 8 FAILED to verify prime p={p} (2p={n})");
        }
    }
    assert_eq!(total_primes, 301, "Expected 301 primes in 5..=2000");
    assert_eq!(pass_primes, 301, "Block 8 did not pass 301/301");
    println!("  Summary: {pass_primes}/{total_primes} PASS (direct pi_a: {direct_primes}, Evans Fam3: {fam3_primes}) [OK]");

    // 9. Gaussian & Eisenstein surgery witnesses (5/5)
    println!("\n[9] Gaussian & Eisenstein surgery witnesses (5/5):");
    let mut surgery_pass = 0usize;

    let g58 = apply_gaussian_2step_4swap(58, 17, [0, 10, 7, 3], [1, 15, 5, 11]);
    verify_zn_perm(58, &g58).expect("Gaussian n=58 failed");
    surgery_pass += 1;
    println!("  Gaussian 2-step 4-swap  n=58  (k=29,  a=17)  [OK]");

    let g494 = apply_gaussian_2step_4swap(494, 369, [4, 194, 118, 80], [32, 146, 51, 127]);
    verify_zn_perm(494, &g494).expect("Gaussian n=494 failed");
    surgery_pass += 1;
    println!("  Gaussian 2-step 4-swap  n=494 (k=247, a=369) [OK]");

    let e19 = apply_eisenstein_double_3cycle(19, 27, [0, 10, 6], [11, 7, 17]);
    verify_zn_perm(38, &e19).expect("Eisenstein p=19 failed");
    surgery_pass += 1;
    println!("  Eisenstein double-3-cyc p=19  (n=38,  a=27)  [OK]");

    let e31 = apply_eisenstein_double_3cycle(31, 37, [0, 10, 12], [13, 15, 25]);
    verify_zn_perm(62, &e31).expect("Eisenstein p=31 failed");
    surgery_pass += 1;
    println!("  Eisenstein double-3-cyc p=31  (n=62,  a=37)  [OK]");

    let e43 = apply_eisenstein_double_3cycle(43, 7, [0, 26, 16], [12, 2, 28]);
    verify_zn_perm(86, &e43).expect("Eisenstein p=43 failed");
    surgery_pass += 1;
    println!("  Eisenstein double-3-cyc p=43  (n=86,  a=7)   [OK]");

    assert_eq!(surgery_pass, 5, "Block 9 did not pass 5/5");

    // 10. Genuine live fault-injection tamper tests for new witnesses (3 new, 9/9 total)
    println!("\n[10] Live fault-injection negative tamper tests for new witnesses (3/3, 9/9 total):");

    let mut t7 = pi_58_fam3.expect("missing n=58 Fam3 witness");
    t7.swap(3, 17);
    let r7 = verify_zn_perm(58, &t7);
    assert!(r7.is_err(), "Tamper 7 escaped: {r7:?}");
    println!("  Tamper 7 (swap entries in n=58 Fam3(2,14))       -> rejected ({r7:?}) [PASS]");

    let mut t8 = pi_874_coset.expect("missing n=874 coset-shift witness");
    t8.swap(11, 29);
    let r8 = verify_zn_perm(874, &t8);
    assert!(r8.is_err(), "Tamper 8 escaped: {r8:?}");
    println!("  Tamper 8 (swap entries in n=874 coset-shift)     -> rejected ({r8:?}) [PASS]");

    let mut t9 = pi_2206_fam3.expect("missing n=2206 Fam3 witness");
    t9.swap(5, 19);
    let r9 = verify_zn_perm(2206, &t9);
    assert!(r9.is_err(), "Tamper 9 escaped: {r9:?}");
    println!("  Tamper 9 (swap entries in n=2206 Fam3(2,192))    -> rejected ({r9:?}) [PASS]");

    println!(
        "\nALL CHECKS PASSED (13/13 cyclic counts, 5/5 small non-cyclic, 6/6 witnesses, 167/167 n<=1000, 301/301 2p<=4000, 5/5 surgeries, 9/9 live tampers)."
    );
}
