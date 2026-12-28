#![forbid(unsafe_code)]

use std::env;
use std::process;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct C {
    re: i128,
    im: i128,
}

impl C {
    fn new(re: i128, im: i128) -> Self {
        Self { re, im }
    }
    fn conj(self) -> Self {
        Self {
            re: self.re,
            im: self.im.checked_neg().expect("i128 overflow in conj"),
        }
    }
    fn add(self, o: Self) -> Self {
        Self {
            re: self.re.checked_add(o.re).expect("i128 overflow in add.re"),
            im: self.im.checked_add(o.im).expect("i128 overflow in add.im"),
        }
    }
    fn mul(self, o: Self) -> Self {
        let a = self.re.checked_mul(o.re).expect("mul overflow");
        let b = self.im.checked_mul(o.im).expect("mul overflow");
        let c = self.re.checked_mul(o.im).expect("mul overflow");
        let d = self.im.checked_mul(o.re).expect("mul overflow");
        Self {
            re: a.checked_sub(b).expect("sub overflow"),
            im: c.checked_add(d).expect("add overflow"),
        }
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn range_i(&mut self, lo: i128, hi: i128) -> i128 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i128
    }
}

fn rho_123_from_ket(psi: &[C; 16]) -> [[C; 8]; 8] {
    let mut rho = [[C::default(); 8]; 8];
    for r in 0..8 {
        for c in 0..8 {
            let mut s = C::default();
            for a4 in 0..2 {
                s = s.add(psi[r * 2 + a4].mul(psi[c * 2 + a4].conj()));
            }
            rho[r][c] = s;
        }
    }
    rho
}

fn slice_m_q4(rho: &[[C; 8]; 8], corrupt_a2_shift: bool) -> [[C; 16]; 16] {
    let mut m = [[C::default(); 16]; 16];
    for x in 0..16 {
        let a3_0 = (x >> 3) & 1;
        let a3_1 = (x >> 2) & 1;
        let a3p_0 = (x >> 1) & 1;
        let a3p_1 = x & 1;
        for y in 0..16 {
            let a1_0 = (y >> 3) & 1;
            let a1_1 = (y >> 2) & 1;
            let a1p_0 = (y >> 1) & 1;
            let a1p_1 = y & 1;
            let mut sum = C::default();
            for a2_0 in 0..2 {
                for a2_1 in 0..2 {
                    let c_a2_0 = if corrupt_a2_shift { a2_0 } else { a2_1 };
                    let c_a2_1 = if corrupt_a2_shift { a2_1 } else { a2_0 };
                    let r0 = (a1_0 << 2) | (a2_0 << 1) | a3_0;
                    let c0 = (a1p_0 << 2) | (c_a2_0 << 1) | a3p_0;
                    let r1 = (a1_1 << 2) | (a2_1 << 1) | a3_1;
                    let c1 = (a1p_1 << 2) | (c_a2_1 << 1) | a3p_1;
                    sum = sum.add(rho[r0][c0].mul(rho[r1][c1]));
                }
            }
            m[x][y] = sum;
        }
    }
    m
}

fn gram_k_16(m: &[[C; 16]; 16]) -> [[C; 16]; 16] {
    let mut k = [[C::default(); 16]; 16];
    for i in 0..16 {
        for j in 0..16 {
            let mut s = C::default();
            for l in 0..16 {
                s = s.add(m[i][l].mul(m[j][l].conj()));
            }
            k[i][j] = s;
        }
    }
    k
}

fn mat_mul_16(a: &[[C; 16]; 16], b: &[[C; 16]; 16]) -> [[C; 16]; 16] {
    let mut out = [[C::default(); 16]; 16];
    for i in 0..16 {
        for l in 0..16 {
            if a[i][l] == C::default() {
                continue;
            }
            for j in 0..16 {
                out[i][j] = out[i][j].add(a[i][l].mul(b[l][j]));
            }
        }
    }
    out
}

fn trace_16(k: &[[C; 16]; 16]) -> i128 {
    let mut tr = 0i128;
    for i in 0..16 {
        assert_eq!(k[i][i].im, 0, "Gram diagonal must be real");
        tr = tr.checked_add(k[i][i].re).expect("trace overflow");
    }
    tr
}

/// Certify that PSD Hermitian matrix K has exact flat spectrum (c, ..., c, 0, ..., 0)
/// with multiplicity `expected_rank` by verifying K^2 == c * K and Tr(K) == expected_rank * c.
fn certify_flat_spectrum_16(label: &str, k: &[[C; 16]; 16], expected_rank: i128) -> Result<i128, String> {
    let tr = trace_16(k);
    if tr <= 0 {
        return Err(format!("{label}: non-positive Tr(K) = {tr}"));
    }
    if tr % expected_rank != 0 {
        return Err(format!("{label}: Tr(K)={tr} not divisible by expected rank {expected_rank}"));
    }
    let c = tr / expected_rank;
    let k2 = mat_mul_16(k, k);
    for i in 0..16 {
        for j in 0..16 {
            let expected = C::new(
                k[i][j].re.checked_mul(c).expect("scale overflow"),
                k[i][j].im.checked_mul(c).expect("scale overflow"),
            );
            if k2[i][j] != expected {
                return Err(format!(
                    "{label}: K^2[{i}][{j}] = {:?} != c*K[{i}][{j}] = {:?} (c={c})",
                    k2[i][j], expected
                ));
            }
        }
    }
    Ok(tr)
}

/// Certify merged q=3 Gram matrix K_3 for Bell(12)(34) with X=A3, Y=A4, Z=(A1,A2).
/// rho_{A3 A4} = Tr_{A1 A2}(|psi><psi|) = 2 * |Phi+><Phi+|_{34} (integer entries, Tr=4).
/// Realignment M3[(y,y'),(x,x')] has size 4 x 4; K3 = M3 M3^dagger = 4 * I_4 (exact rank 4).
fn certify_bell1234_merged_q3() -> Result<i128, String> {
    let mut psi = [C::default(); 16];
    for a in 0..2 {
        for b in 0..2 {
            psi[(a << 3) | (a << 2) | (b << 1) | b] = C::new(1, 0);
        }
    }
    let mut rho34 = [[C::default(); 4]; 4];
    for r in 0..4 {
        for c in 0..4 {
            let mut s = C::default();
            for z in 0..4 {
                s = s.add(psi[(z << 2) | r].mul(psi[(z << 2) | c].conj()));
            }
            rho34[r][c] = s;
        }
    }
    let mut m3 = [[C::default(); 4]; 4];
    for y in 0..2 {
        for yp in 0..2 {
            let r = y * 2 + yp;
            for x in 0..2 {
                for xp in 0..2 {
                    let c = x * 2 + xp;
                    m3[r][c] = rho34[x * 2 + y][xp * 2 + yp];
                }
            }
        }
    }
    let mut k3 = [[C::default(); 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = C::default();
            for l in 0..4 {
                s = s.add(m3[i][l].mul(m3[j][l].conj()));
            }
            k3[i][j] = s;
        }
    }
    // Expect K3 = c * I_4 (rank 4, flat spectrum (1/4, 1/4, 1/4, 1/4))
    let c = k3[0][0].re;
    if c <= 0 {
        return Err("Bell(12)(34) merged K3 has non-positive diagonal".into());
    }
    for i in 0..4 {
        for j in 0..4 {
            let want = if i == j { C::new(c, 0) } else { C::default() };
            if k3[i][j] != want {
                return Err(format!("Bell(12)(34) merged K3[{i}][{j}] != {want:?}"));
            }
        }
    }
    Ok(4 * c)
}

fn run_all(tamper: usize) -> Result<(), String> {
    println!("=== SEED-08 Zero-Float Exact i128 Verifier (tamper={tamper}) ===");

    // 1. Witness 1: Bell(12)(34) pre-merge (q=4, exact rank 1) vs post-merge (q=3, exact rank 4)
    let mut psi_bell = [C::default(); 16];
    for a in 0..2 {
        for b in 0..2 {
            psi_bell[(a << 3) | (a << 2) | (b << 1) | b] = C::new(1, 0);
        }
    }
    let mut rho_bell = rho_123_from_ket(&psi_bell); // Tr(rho) = 4
    if tamper == 1 {
        rho_bell[0][7] = C::new(1, 0);
        rho_bell[7][0] = C::new(1, 0);
    }
    let k_bell = gram_k_16(&slice_m_q4(&rho_bell, false));
    let tr_bell = certify_flat_spectrum_16("Bell(12)(34) q=4", &k_bell, 1)?;
    let tr_bell_m3 = certify_bell1234_merged_q3()?;
    // Exact check: Tr(K_bell) / 4^4 = 16 / 256 = 1/16
    if tr_bell * 16 != 256 {
        return Err(format!("Bell(12)(34) TrK scaling mismatch: {tr_bell}"));
    }
    println!(
        "[PASS] Witness 1 Bell(12)(34): q=4 exact rank=1 (TrK=1/16, S^DG_4=0) vs merged q=3 exact rank=4 (K3={}*I4, S^DG_3=ln 2)",
        tr_bell_m3 / 4
    );

    // 2. Witness 2(a): GHZ_4 pre-LOCC (exact rank 2, TrK = 1/8, S^DG = (1/4) ln 2)
    let mut psi_ghz = [C::default(); 16];
    psi_ghz[0b0000] = C::new(1, 0);
    psi_ghz[0b1111] = C::new(1, 0);
    let mut rho_ghz = rho_123_from_ket(&psi_ghz); // Tr(rho) = 2
    if tamper == 2 {
        rho_ghz[0][1] = C::new(1, 0);
        rho_ghz[1][0] = C::new(1, 0);
    }
    let k_ghz = gram_k_16(&slice_m_q4(&rho_ghz, tamper == 6));
    let tr_ghz = certify_flat_spectrum_16("GHZ_4 pre-LOCC", &k_ghz, 2)?;
    // Unnormalized Tr(rho)=2 => Tr(rho)^4 = 16 => normalized TrK = tr_ghz / 16 = 2/16 = 1/8
    if tr_ghz * 8 != 16 {
        return Err(format!("GHZ_4 TrK mismatch: got {tr_ghz}/16, expected 1/8"));
    }
    println!("[PASS] Witness 2(a) GHZ_4 pre-LOCC: exact rank=2 flat spectrum (TrK=1/8, S^DG=(1/4) ln 2)");

    // 3. Witness 2(b): GHZ_4 after single local X-measurement on A2 (both |+> and |-> outcomes)
    for (sign_idx, sign) in [(0, 1i128), (1, -1i128)] {
        // Post-measurement state: (|000> + sign*|111>)_{134} x (|0> + sign*|1>)_2 (norm^2 = 4)
        let mut psi_post1 = [C::default(); 16];
        psi_post1[0b0000] = C::new(1, 0);
        psi_post1[0b0100] = C::new(sign, 0);
        psi_post1[0b1011] = C::new(sign, 0);
        psi_post1[0b1111] = C::new(sign * sign, 0);
        let mut rho_post1 = rho_123_from_ket(&psi_post1); // Tr(rho) = 4
        if tamper == 3 && sign_idx == 0 {
            rho_post1[0][7] = C::new(1, 0);
            rho_post1[7][0] = C::new(1, 0);
        }
        let k_post1 = gram_k_16(&slice_m_q4(&rho_post1, false));
        let tr_post1 = certify_flat_spectrum_16("GHZ_4 + X(A2)", &k_post1, 4)?;
        // Normalized TrK = tr_post1 / 4^4 = 64 / 256 = 1/4
        if tr_post1 * 4 != 256 {
            return Err(format!("GHZ_4 + X(A2) outcome {sign_idx} TrK mismatch: {tr_post1}/256"));
        }
    }
    println!("[PASS] Witness 2(b) GHZ_4 + X(A2) (both outcomes): exact rank=4 flat spectrum (TrK=1/4, S^DG=(1/2) ln 2 = 2x)");

    // 4. Witness 2(c): GHZ_4 after local X-measurements on A2 and A4 (all 4 outcomes)
    for &(s2, s4) in &[(1i128, 1), (1, -1), (-1, 1), (-1, -1)] {
        // (|00> + s2*s4*|11>)_{13} x (|0> + s2*|1>)_2 x (|0> + s4*|1>)_4 (norm^2 = 8)
        let mut psi_post2 = [C::default(); 16];
        for a2 in 0..2 {
            for a4 in 0..2 {
                let f2 = if a2 == 0 { 1 } else { s2 };
                let f4 = if a4 == 0 { 1 } else { s4 };
                psi_post2[(0 << 3) | (a2 << 2) | (0 << 1) | a4] = C::new(f2 * f4, 0);
                psi_post2[(1 << 3) | (a2 << 2) | (1 << 1) | a4] = C::new(s2 * s4 * f2 * f4, 0);
            }
        }
        let mut rho_post2 = rho_123_from_ket(&psi_post2); // Tr(rho) = 8
        if tamper == 4 && s2 == 1 && s4 == 1 {
            rho_post2[0][1] = C::new(1, 0);
            rho_post2[1][0] = C::new(1, 0);
        }
        let k_post2 = gram_k_16(&slice_m_q4(&rho_post2, false));
        let tr_post2 = certify_flat_spectrum_16("GHZ_4 + X(A2,A4)", &k_post2, 16)?;
        // Normalized TrK = tr_post2 / 8^4 = 4096 / 4096 = 1
        if tr_post2 != 4096 {
            return Err(format!("GHZ_4 + X(A2,A4) TrK mismatch: {tr_post2}/4096"));
        }
    }
    println!("[PASS] Witness 2(c) GHZ_4 + X(A2,A4) (all 4 outcomes): exact rank=16 K=c*I_16 (TrK=1, S^DG=ln 2 = 4x)");

    // 5. Witness 3: Unconditional positivity floor 256 * Tr(K) >= Tr(rho)^4 on I_8 + 100 random Hermitian matrices
    let floor_mult: i128 = if tamper == 5 { 63 } else { 256 };
    let mut rho_mm = [[C::default(); 8]; 8];
    for i in 0..8 {
        rho_mm[i][i] = C::new(1, 0);
    }
    let tr_mm = trace_16(&gram_k_16(&slice_m_q4(&rho_mm, false)));
    let tr_rho_mm: i128 = 8;
    let rhs_mm = tr_rho_mm.pow(4);
    if floor_mult * tr_mm < rhs_mm {
        return Err(format!(
            "Positivity floor violated on I_8: {} * {} < {}",
            floor_mult, tr_mm, rhs_mm
        ));
    }
    let mut rng = Rng(0x2026_1228_5EED_0008);
    for trial in 0..100 {
        let mut h = [[C::default(); 8]; 8];
        let mut tr_h = 0i128;
        for i in 0..8 {
            let d = rng.range_i(-3, 4);
            h[i][i] = C::new(d, 0);
            tr_h += d;
            for j in (i + 1)..8 {
                let re = rng.range_i(-2, 2);
                let im = rng.range_i(-2, 2);
                h[i][j] = C::new(re, im);
                h[j][i] = C::new(re, -im);
            }
        }
        let trk = trace_16(&gram_k_16(&slice_m_q4(&h, false)));
        let rhs = tr_h.checked_pow(4).expect("tr^4 overflow");
        if floor_mult.checked_mul(trk).expect("mul overflow") < rhs {
            return Err(format!(
                "Positivity floor violated on random Hermitian trial {trial}: {floor_mult}*{trk} < {rhs}"
            ));
        }
    }
    println!(
        "[PASS] Witness 3 Positivity Floor: {} * Tr(K) >= Tr(rho)^4 certified on I_8 (TrK=1/64) + 100 random Hermitian matrices (0 overflows)",
        floor_mult
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut tamper = 0usize;
    if args.len() == 3 && args[1] == "--tamper" {
        tamper = args[2].parse().expect("invalid tamper id");
    } else if args.len() != 1 {
        eprintln!("Usage: dihedral-gram-replica-limit [--tamper 1..6]");
        process::exit(2);
    }
    if let Err(e) = run_all(tamper) {
        eprintln!("[FAIL] {e}");
        process::exit(1);
    }
}
