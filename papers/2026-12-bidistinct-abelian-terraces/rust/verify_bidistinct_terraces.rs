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

    println!("\nALL CHECKS PASSED (13/13 cyclic counts, 5/5 small non-cyclic, 6/6 witnesses, 6/6 live tampers).");
}
