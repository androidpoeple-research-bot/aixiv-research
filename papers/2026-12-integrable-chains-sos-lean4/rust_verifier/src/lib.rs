#![forbid(unsafe_code)]

pub mod certificates;
pub mod poly;
pub mod rational;

use certificates::{ALL_CERTS, LdltCertData};
use poly::Poly;
use rational::Rat;

// ============================================================
// Pillar I: Periodic 3-Particle Toda Lattice & Toda-FPUT SOS
// ============================================================

fn poisson_toda(f: &Poly, g: &Poly) -> Poly {
    // Variables: 0:a1, 1:a2, 2:a3, 3:b1, 4:b2, 5:b3
    let half = Rat::frac(1, 2);
    let mut res = Poly::zero(f.nvars);
    for j in 0..3 {
        let a_idx = j;
        let b_cur = 3 + j;
        let b_nxt = 3 + ((j + 1) % 3);
        let aj = Poly::var(f.nvars, a_idx);
        let t1 = (f.diff(a_idx) * g.diff(b_cur) - f.diff(b_cur) * g.diff(a_idx))
            * aj.clone();
        let t2 = (f.diff(a_idx) * g.diff(b_nxt) - f.diff(b_nxt) * g.diff(a_idx))
            * aj;
        res = res + t1.scale(&half) - t2.scale(&half);
    }
    res
}

fn mat_mul_poly(a: &[Vec<Poly>], b: &[Vec<Poly>], nvars: usize) -> Vec<Vec<Poly>> {
    let n = a.len();
    let mut out = vec![vec![Poly::zero(nvars); n]; n];
    for i in 0..n {
        for k in 0..n {
            if a[i][k].is_zero() {
                continue;
            }
            for j in 0..n {
                if b[k][j].is_zero() {
                    continue;
                }
                let prod = a[i][k].clone() * b[k][j].clone();
                out[i][j] = out[i][j].clone() + prod;
            }
        }
    }
    out
}

pub fn verify_theorem_1_toda_integrability() -> Result<(), String> {
    // 8 variables: 0:a1, 1:a2, 2:a3, 3:b1, 4:b2, 5:b3, 6:lam, 7:mu
    let nv = 8;
    let a1 = Poly::var(nv, 0);
    let a2 = Poly::var(nv, 1);
    let a3 = Poly::var(nv, 2);
    let b1 = Poly::var(nv, 3);
    let b2 = Poly::var(nv, 4);
    let b3 = Poly::var(nv, 5);
    let lam = Poly::var(nv, 6);
    let lam_inv = Poly::var_pow(nv, 6, -1);
    let mu = Poly::var(nv, 7);

    let half = Rat::frac(1, 2);
    let third = Rat::frac(1, 3);
    let sixth = Rat::frac(1, 6);

    let c_cas = a1.clone() * a2.clone() * a3.clone();
    let i1 = b1.clone() + b2.clone() + b3.clone();
    let i2 = (b1.clone() * b1.clone() + b2.clone() * b2.clone() + b3.clone() * b3.clone())
        .scale(&half)
        + a1.clone() * a1.clone()
        + a2.clone() * a2.clone()
        + a3.clone() * a3.clone();
    let i3 = (b1.clone() * b1.clone() * b1.clone()
        + b2.clone() * b2.clone() * b2.clone()
        + b3.clone() * b3.clone() * b3.clone())
    .scale(&third)
        + a1.clone() * a1.clone() * (b1.clone() + b2.clone())
        + a2.clone() * a2.clone() * (b2.clone() + b3.clone())
        + a3.clone() * a3.clone() * (b3.clone() + b1.clone());

    // 1. Liouville involution & Casimir invariance
    if !poisson_toda(&i1, &i2).is_zero() {
        return Err("{I1, I2} != 0".into());
    }
    if !poisson_toda(&i1, &i3).is_zero() {
        return Err("{I1, I3} != 0".into());
    }
    if !poisson_toda(&i2, &i3).is_zero() {
        return Err("{I2, I3} != 0".into());
    }
    for (name, f) in [("I1", &i1), ("I2", &i2), ("I3", &i3)] {
        if !poisson_toda(&c_cas, f).is_zero() {
            return Err(format!("{{C, {name}}} != 0"));
        }
    }

    // 2. Lax equation Ldot = [L, B]
    let z = Poly::zero(nv);
    let l_mat = vec![
        vec![b1.clone(), a1.clone(), a3.clone() * lam_inv.clone()],
        vec![a1.clone(), b2.clone(), a2.clone()],
        vec![a3.clone() * lam.clone(), a2.clone(), b3.clone()],
    ];
    let b_mat = vec![
        vec![
            z.clone(),
            a1.clone().scale(&half),
            -(a3.clone() * lam_inv.clone()).scale(&half),
        ],
        vec![
            -a1.clone().scale(&half),
            z.clone(),
            a2.clone().scale(&half),
        ],
        vec![
            (a3.clone() * lam.clone()).scale(&half),
            -a2.clone().scale(&half),
            z.clone(),
        ],
    ];
    let da1 = (a1.clone() * (b1.clone() - b2.clone())).scale(&half);
    let da2 = (a2.clone() * (b2.clone() - b3.clone())).scale(&half);
    let da3 = (a3.clone() * (b3.clone() - b1.clone())).scale(&half);
    let db1 = a3.clone() * a3.clone() - a1.clone() * a1.clone();
    let db2 = a1.clone() * a1.clone() - a2.clone() * a2.clone();
    let db3 = a2.clone() * a2.clone() - a3.clone() * a3.clone();

    let ldot = vec![
        vec![db1, da1.clone(), da3.clone() * lam_inv.clone()],
        vec![da1, db2, da2.clone()],
        vec![da3 * lam.clone(), da2, db3],
    ];
    let lb = mat_mul_poly(&l_mat, &b_mat, nv);
    let bl = mat_mul_poly(&b_mat, &l_mat, nv);
    for i in 0..3 {
        for j in 0..3 {
            let diff = ldot[i][j].clone() - (lb[i][j].clone() - bl[i][j].clone());
            if !diff.is_zero() {
                return Err(format!("Lax mismatch at ({i},{j})"));
            }
        }
    }

    // 3. Spectral curve det(mu*I - L(lam))
    let m00 = mu.clone() - b1;
    let m11 = mu.clone() - b2;
    let m22 = mu.clone() - b3;
    let m01 = -a1.clone();
    let m10 = -a1;
    let m12 = -a2.clone();
    let m21 = -a2;
    let m02 = -(a3.clone() * lam_inv.clone());
    let m20 = -(a3 * lam.clone());
    let det = m00.clone() * (m11.clone() * m22.clone() - m12.clone() * m21.clone())
        - m01.clone() * (m10.clone() * m22 - m12 * m20.clone())
        + m02 * (m10 * m21 - m11 * m20);
    let expected = mu.clone() * mu.clone() * mu.clone()
        - i1.clone() * mu.clone() * mu.clone()
        + ((i1.clone() * i1.clone()).scale(&half) - i2.clone()) * mu
        - (i3 - i1.clone() * i2 + (i1.clone() * i1.clone() * i1).scale(&sixth))
        - c_cas * (lam + lam_inv);
    if !(det - expected).is_zero() {
        return Err("Spectral curve factorization mismatch".into());
    }
    Ok(())
}

pub fn toda_deformation_bracket(eps: Rat) -> Poly {
    // 6 variables: 0:a1, 1:a2, 2:a3, 3:b1, 4:b2, 5:b3
    let nv = 6;
    let a1 = Poly::var(nv, 0);
    let a2 = Poly::var(nv, 1);
    let a3 = Poly::var(nv, 2);
    let b1 = Poly::var(nv, 3);
    let b2 = Poly::var(nv, 4);
    let b3 = Poly::var(nv, 5);
    let half = Rat::frac(1, 2);
    let third = Rat::frac(1, 3);
    let a1_2 = a1.clone() * a1.clone();
    let a2_2 = a2.clone() * a2.clone();
    let a3_2 = a3.clone() * a3.clone();
    let i2 = (b1.clone() * b1.clone() + b2.clone() * b2.clone() + b3.clone() * b3.clone())
        .scale(&half)
        + a1_2.clone()
        + a2_2.clone()
        + a3_2.clone();
    let quartic = a1_2.clone() * a1_2.clone() + a2_2.clone() * a2_2.clone() + a3_2.clone() * a3_2.clone();
    let h_eps = i2 + quartic.scale(&eps);
    let i3 = (b1.clone() * b1.clone() * b1.clone()
        + b2.clone() * b2.clone() * b2.clone()
        + b3.clone() * b3.clone() * b3.clone())
    .scale(&third)
        + a1_2 * (b1.clone() + b2.clone())
        + a2_2 * (b2.clone() + b3.clone())
        + a3_2 * (b3 + b1);
    poisson_toda(&h_eps, &i3)
}

pub fn verify_theorem_2_toda_fput() -> Result<(), String> {
    // 1. Quartic deformation breaks {H_eps, I3} = 0 at eps = 1
    let br = toda_deformation_bracket(Rat::one());
    if br.is_zero() {
        return Err("Quartic deformation bracket unexpectedly vanished".into());
    }
    // 2. Exact symbolic SOS identity for V_{alpha, beta}(u, v)
    // Variables: 0:alpha, 1:beta, 2:u, 3:v
    let nv = 4;
    let alpha = Poly::var(nv, 0);
    let beta = Poly::var(nv, 1);
    let u = Poly::var(nv, 2);
    let v = Poly::var(nv, 3);
    let r1 = u.scale(&Rat::from_i64(2));
    let r2 = v.clone() - u.clone();
    let r3 = -u.clone() - v.clone();

    let mut v_pot = Poly::zero(nv);
    for r in [r1, r2, r3] {
        let r2p = r.clone() * r.clone();
        let r3p = r2p.clone() * r.clone();
        let r4p = r2p.clone() * r2p.clone();
        v_pot = v_pot
            + r2p.scale(&Rat::frac(1, 2))
            + (alpha.clone() * r3p).scale(&Rat::frac(1, 3))
            + (beta.clone() * r4p).scale(&Rat::frac(1, 4));
    }

    let q1 = u.clone()
        + (alpha.clone() * u.clone() * u.clone()).scale(&Rat::frac(1, 3))
        - (alpha.clone() * v.clone() * v.clone()).scale(&Rat::frac(1, 9));
    let q2 = v.clone() - (alpha.clone() * u.clone() * v.clone()).scale(&Rat::frac(2, 3));
    let s2_half = (u.clone() * u).scale(&Rat::from_i64(3)) + v.clone() * v;
    let gap = beta - (alpha.clone() * alpha).scale(&Rat::frac(2, 27));
    let sos = (q1.clone() * q1).scale(&Rat::from_i64(3))
        + q2.clone() * q2
        + (gap * s2_half.clone() * s2_half).scale(&Rat::frac(1, 2));

    if !(v_pot - sos).is_zero() {
        return Err("Toda-FPUT exact SOS identity mismatch".into());
    }

    // 3. Verify Toda-matching Taylor point (alpha = -1/2, beta = 1/6) has strictly positive gap 4/27
    let toda_gap = Rat::frac(1, 6) - Rat::frac(2, 27) * Rat::frac(-1, 2) * Rat::frac(-1, 2);
    if toda_gap != Rat::frac(4, 27) {
        return Err("Toda Taylor gap mismatch".into());
    }

    // 4. Symmetry-breaking witness: alpha=1, beta=1/16 < 2/27 at (u, v) = (-3, 0)
    let u_w = Rat::from_i64(-3);
    let b_w = Rat::frac(1, 16);
    // V(u, 0) = 3 u^2 + 2 alpha u^3 + (9/2) beta u^4
    let v_val = Rat::from_i64(3) * u_w.clone() * u_w.clone()
        + Rat::from_i64(2) * u_w.clone() * u_w.clone() * u_w.clone()
        + Rat::frac(9, 2) * b_w * u_w.clone() * u_w.clone() * u_w.clone() * u_w;
    if !v_val.is_neg() {
        return Err("Symmetry-breaking witness failed to be negative".into());
    }
    Ok(())
}

// ============================================================
// Pillar II: Spin-1 BLBQ Yang-Baxter, Temperley-Lieb & SOS
// ============================================================

pub fn mat_mul_rat(a: &[Vec<Rat>], b: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    let n = a.len();
    let mut out = vec![vec![Rat::zero(); n]; n];
    for i in 0..n {
        for k in 0..n {
            if a[i][k].is_zero() {
                continue;
            }
            for j in 0..n {
                if b[k][j].is_zero() {
                    continue;
                }
                out[i][j] = out[i][j].clone() + a[i][k].clone() * b[k][j].clone();
            }
        }
    }
    out
}

pub fn kron_rat(a: &[Vec<Rat>], b: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    let na = a.len();
    let nb = b.len();
    let n = na * nb;
    let mut out = vec![vec![Rat::zero(); n]; n];
    for i in 0..na {
        for j in 0..na {
            if a[i][j].is_zero() {
                continue;
            }
            for k in 0..nb {
                for l in 0..nb {
                    if b[k][l].is_zero() {
                        continue;
                    }
                    out[i * nb + k][j * nb + l] = a[i][j].clone() * b[k][l].clone();
                }
            }
        }
    }
    out
}

fn eye_rat(n: usize) -> Vec<Vec<Rat>> {
    let mut m = vec![vec![Rat::zero(); n]; n];
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = Rat::one();
    }
    m
}

pub fn spin1_operators() -> (
    Vec<Vec<Rat>>, // S1.S2
    Vec<Vec<Rat>>, // (S1.S2)^2
    Vec<Vec<Rat>>, // P0
    Vec<Vec<Rat>>, // P1
    Vec<Vec<Rat>>, // P2
    Vec<Vec<Rat>>, // P (swap)
) {
    let mut sz = vec![vec![Rat::zero(); 3]; 3];
    sz[0][0] = Rat::one();
    sz[2][2] = Rat::from_i64(-1);

    let mut sp = vec![vec![Rat::zero(); 3]; 3];
    sp[0][1] = Rat::one();
    sp[1][2] = Rat::one();

    let mut sm = vec![vec![Rat::zero(); 3]; 3];
    sm[1][0] = Rat::one();
    sm[2][1] = Rat::one();

    let t1 = kron_rat(&sz, &sz);
    let t2 = kron_rat(&sp, &sm);
    let t3 = kron_rat(&sm, &sp);

    let mut sdots = vec![vec![Rat::zero(); 9]; 9];
    for i in 0..9 {
        for j in 0..9 {
            sdots[i][j] = t1[i][j].clone() + t2[i][j].clone() + t3[i][j].clone();
        }
    }
    let sdots2 = mat_mul_rat(&sdots, &sdots);
    let i9 = eye_rat(9);

    let mut p0 = vec![vec![Rat::zero(); 9]; 9];
    let mut p1 = vec![vec![Rat::zero(); 9]; 9];
    let mut p2 = vec![vec![Rat::zero(); 9]; 9];
    let mut p = vec![vec![Rat::zero(); 9]; 9];
    for i in 0..9 {
        for j in 0..9 {
            p0[i][j] = (sdots2[i][j].clone() - i9[i][j].clone()) * Rat::frac(1, 3);
            p1[i][j] = (sdots2[i][j].clone() + sdots[i][j].clone()
                - i9[i][j].clone() * Rat::from_i64(2))
                * Rat::frac(-1, 2);
            p2[i][j] = (sdots2[i][j].clone()
                + sdots[i][j].clone() * Rat::from_i64(3)
                + i9[i][j].clone() * Rat::from_i64(2))
                * Rat::frac(1, 6);
            p[i][j] = p2[i][j].clone() - p1[i][j].clone() + p0[i][j].clone();
        }
    }
    (sdots, sdots2, p0, p1, p2, p)
}

fn embed12_poly(m: &[Vec<Poly>], nv: usize) -> Vec<Vec<Poly>> {
    let mut out = vec![vec![Poly::zero(nv); 27]; 27];
    for i in 0..9 {
        for j in 0..9 {
            if m[i][j].is_zero() {
                continue;
            }
            for k in 0..3 {
                out[i * 3 + k][j * 3 + k] = m[i][j].clone();
            }
        }
    }
    out
}

fn embed23_poly(m: &[Vec<Poly>], nv: usize) -> Vec<Vec<Poly>> {
    let mut out = vec![vec![Poly::zero(nv); 27]; 27];
    for k in 0..3 {
        for i in 0..9 {
            for j in 0..9 {
                if m[i][j].is_zero() {
                    continue;
                }
                out[k * 9 + i][k * 9 + j] = m[i][j].clone();
            }
        }
    }
    out
}

fn embed13_poly(m: &[Vec<Poly>], nv: usize) -> Vec<Vec<Poly>> {
    let mut out = vec![vec![Poly::zero(nv); 27]; 27];
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                for d in 0..3 {
                    let val = &m[a * 3 + c][b * 3 + d];
                    if val.is_zero() {
                        continue;
                    }
                    for mid in 0..3 {
                        out[a * 9 + mid * 3 + c][b * 9 + mid * 3 + d] = val.clone();
                    }
                }
            }
        }
    }
    out
}

pub fn check_ybe_poly(
    r_builder: &dyn Fn(&Poly) -> Vec<Vec<Poly>>,
) -> Result<(), String> {
    // 2 variables: 0:u, 1:v
    let nv = 2;
    let u = Poly::var(nv, 0);
    let v = Poly::var(nv, 1);
    let umv = u.clone() - v.clone();

    let r12 = embed12_poly(&r_builder(&umv), nv);
    let r13 = embed13_poly(&r_builder(&u), nv);
    let r23 = embed23_poly(&r_builder(&v), nv);

    let lhs = mat_mul_poly(&mat_mul_poly(&r12, &r13, nv), &r23, nv);
    let rhs = mat_mul_poly(&mat_mul_poly(&r23, &r13, nv), &r12, nv);
    for i in 0..27 {
        for j in 0..27 {
            if !(lhs[i][j].clone() - rhs[i][j].clone()).is_zero() {
                return Err(format!("YBE mismatch at ({i},{j})"));
            }
        }
    }
    Ok(())
}

fn transfer_matrix_l3(r_mat: &[Vec<Poly>], nv: usize) -> Vec<Vec<Poly>> {
    // R[(a*3+i)][(b*3+j)] -> 3x3 blocks in auxiliary space (a,b)
    let mut r_blk = vec![vec![vec![vec![Poly::zero(nv); 3]; 3]; 3]; 3];
    for a in 0..3 {
        for b in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    r_blk[i][j][a][b] = r_mat[a * 3 + i][b * 3 + j].clone();
                }
            }
        }
    }
    let mut t_mat = vec![vec![Poly::zero(nv); 27]; 27];
    for i1 in 0..3 {
        for j1 in 0..3 {
            let m1 = &r_blk[i1][j1];
            for i2 in 0..3 {
                for j2 in 0..3 {
                    let m12 = mat_mul_poly(m1, &r_blk[i2][j2], nv);
                    for i3 in 0..3 {
                        for j3 in 0..3 {
                            let m123 = mat_mul_poly(&m12, &r_blk[i3][j3], nv);
                            let tr = m123[0][0].clone() + m123[1][1].clone() + m123[2][2].clone();
                            if !tr.is_zero() {
                                t_mat[i1 * 9 + i2 * 3 + i3][j1 * 9 + j2 * 3 + j3] = tr;
                            }
                        }
                    }
                }
            }
        }
    }
    t_mat
}

pub fn build_r_tb(
    x: &Poly,
    p0: &[Vec<Rat>],
    p1: &[Vec<Rat>],
    p2: &[Vec<Rat>],
    flip_p1_sign: bool,
) -> Vec<Vec<Poly>> {
    let nv = x.nvars;
    let one = Poly::constant(nv, Rat::one());
    let two = Poly::constant(nv, Rat::from_i64(2));
    let c2 = (x.clone() + one.clone()) * (x.clone() + two.clone());
    let c1 = if flip_p1_sign {
        (x.clone() - one.clone()) * (x.clone() + two.clone())
    } else {
        (x.clone() + one.clone()) * (x.clone() - two.clone())
    };
    let c0 = (x.clone() - one) * (x.clone() - two);
    let mut out = vec![vec![Poly::zero(nv); 9]; 9];
    for i in 0..9 {
        for j in 0..9 {
            out[i][j] = c2.scale(&p2[i][j]) + c1.scale(&p1[i][j]) + c0.scale(&p0[i][j]);
        }
    }
    out
}

pub fn verify_theorem_3_quantum_integrability() -> Result<(), String> {
    let (sdots, sdots2, p0, p1, p2, p) = spin1_operators();
    let i9 = eye_rat(9);

    // 1. Lai-Sutherland SU(3) YBE
    let r_ls = |x: &Poly| -> Vec<Vec<Poly>> {
        let nv = x.nvars;
        let mut out = vec![vec![Poly::zero(nv); 9]; 9];
        for i in 0..9 {
            for j in 0..9 {
                out[i][j] = x.scale(&i9[i][j]) + Poly::constant(nv, p[i][j].clone());
            }
        }
        out
    };
    check_ybe_poly(&r_ls)?;

    // 2. Fused Spin-1 Takhtajan-Babujian YBE (degree 6)
    let r_tb = |x: &Poly| build_r_tb(x, &p0, &p1, &p2, false);
    check_ybe_poly(&r_tb)?;

    // 3. Exact logarithmic derivative P * R_TB'(0) == 3*I + S1.S2 - (S1.S2)^2
    let mut dr_tb0 = vec![vec![Rat::zero(); 9]; 9];
    for i in 0..9 {
        for j in 0..9 {
            // d/du (u+1)(u+2)|0 = 3, d/du (u+1)(u-2)|0 = -1, d/du (u-1)(u-2)|0 = -3
            dr_tb0[i][j] = p2[i][j].clone() * Rat::from_i64(3)
                - p1[i][j].clone()
                - p0[i][j].clone() * Rat::from_i64(3);
        }
    }
    let h_derived = mat_mul_rat(&p, &dr_tb0);
    for i in 0..9 {
        for j in 0..9 {
            let expected = i9[i][j].clone() * Rat::from_i64(3) + sdots[i][j].clone() - sdots2[i][j].clone();
            if h_derived[i][j] != expected {
                return Err(format!("P*R_TB'(0) mismatch at ({i},{j})"));
            }
        }
    }

    // 4. Spin-1 Temperley-Lieb algebra (e = 3*P0)
    let mut e = vec![vec![Rat::zero(); 9]; 9];
    for i in 0..9 {
        for j in 0..9 {
            e[i][j] = p0[i][j].clone() * Rat::from_i64(3);
        }
    }
    let i3 = eye_rat(3);
    let e1 = kron_rat(&e, &i3);
    let e2 = kron_rat(&i3, &e);
    let e1_sq = mat_mul_rat(&e1, &e1);
    for i in 0..27 {
        for j in 0..27 {
            if e1_sq[i][j] != e1[i][j].clone() * Rat::from_i64(3) {
                return Err("TL e1^2 != 3 e1".into());
            }
        }
    }
    let e121 = mat_mul_rat(&mat_mul_rat(&e1, &e2), &e1);
    let e212 = mat_mul_rat(&mat_mul_rat(&e2, &e1), &e2);
    if e121 != e1 || e212 != e2 {
        return Err("TL braid relation failed".into());
    }

    // 5. L=3 periodic transfer-matrix commutativity [T(u), T(v)] = 0
    let nv = 2;
    let u = Poly::var(nv, 0);
    let v = Poly::var(nv, 1);
    let t_ls_u = transfer_matrix_l3(&r_ls(&u), nv);
    let t_ls_v = transfer_matrix_l3(&r_ls(&v), nv);
    let lhs_tls = mat_mul_poly(&t_ls_u, &t_ls_v, nv);
    let rhs_tls = mat_mul_poly(&t_ls_v, &t_ls_u, nv);
    if lhs_tls != rhs_tls {
        return Err("[T_LS(u), T_LS(v)] != 0".into());
    }

    let t_tb_u = transfer_matrix_l3(&r_tb(&u), nv);
    let t_tb_v = transfer_matrix_l3(&r_tb(&v), nv);
    let lhs_ttb = mat_mul_poly(&t_tb_u, &t_tb_v, nv);
    let rhs_ttb = mat_mul_poly(&t_tb_v, &t_tb_u, nv);
    if lhs_ttb != rhs_ttb {
        return Err("[T_TB(u), T_TB(v)] != 0".into());
    }

    Ok(())
}

pub fn build_cluster_hamiltonian(n: usize, j1: Rat, j2: Rat) -> Vec<Vec<Rat>> {
    let (sdots, sdots2, _, _, _, _) = spin1_operators();
    let mut h = vec![vec![Rat::zero(); 9]; 9];
    for i in 0..9 {
        for j in 0..9 {
            h[i][j] = sdots[i][j].clone() * j1.clone() + sdots2[i][j].clone() * j2.clone();
        }
    }
    let i3 = eye_rat(3);
    if n == 27 {
        let a = kron_rat(&h, &i3);
        let b = kron_rat(&i3, &h);
        let mut out = vec![vec![Rat::zero(); 27]; 27];
        for i in 0..27 {
            for j in 0..27 {
                out[i][j] = a[i][j].clone() + b[i][j].clone();
            }
        }
        out
    } else if n == 81 {
        let i9 = eye_rat(9);
        let a = kron_rat(&h, &i9);
        let b = kron_rat(&kron_rat(&i3, &h), &i3);
        let c = kron_rat(&i9, &h);
        let mut out = vec![vec![Rat::zero(); 81]; 81];
        for i in 0..81 {
            for j in 0..81 {
                out[i][j] = a[i][j].clone() + b[i][j].clone() + c[i][j].clone();
            }
        }
        out
    } else {
        panic!("Unsupported cluster size {n}");
    }
}

pub fn verify_ldlt_certificate(
    cert: &LdltCertData,
    elb_override: Option<Rat>,
    tamper_lower_idx: Option<usize>,
) -> Result<(), String> {
    let n = cert.n;
    let j1 = Rat::frac(cert.j1.0, cert.j1.1);
    let j2 = Rat::frac(cert.j2.0, cert.j2.1);
    let elb = elb_override.unwrap_or_else(|| Rat::frac(cert.elb.0, cert.elb.1));
    let mut m = build_cluster_hamiltonian(n, j1, j2);
    let shift = elb * Rat::from_i64(cert.bonds);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = row[i].clone() - shift.clone();
    }

    let mut d = Vec::with_capacity(n);
    for &(p, q) in cert.diag {
        let val = Rat::parse_frac(p, q);
        if val.is_neg() {
            return Err(format!("Negative diagonal pivot in {}", cert.key));
        }
        d.push(val);
    }

    let mut l = eye_rat(n);
    for (idx, &(i, j, p, q)) in cert.lower.iter().enumerate() {
        let mut val = Rat::parse_frac(p, q);
        if tamper_lower_idx == Some(idx) {
            val = val + Rat::frac(1, 1000);
        }
        l[i][j] = val;
    }

    // Reconstruct (L * D * L^T)_{i,j} = sum_k L_{i,k} * D_k * L_{j,k}
    for i in 0..n {
        for j in 0..=i {
            let mut acc = Rat::zero();
            for k in 0..=j {
                if l[i][k].is_zero() || l[j][k].is_zero() || d[k].is_zero() {
                    continue;
                }
                acc = acc + l[i][k].clone() * d[k].clone() * l[j][k].clone();
            }
            if acc != m[i][j] {
                return Err(format!(
                    "LDL^T reconstruction mismatch in {} at ({i},{j}): got {acc}, expected {}",
                    cert.key, m[i][j]
                ));
            }
        }
    }
    Ok(())
}

/// Exact rational LDL^T attempt (used in negative tamper test to prove an invalid bound has a negative pivot).
pub fn is_psd_exact_ldlt(m: &[Vec<Rat>]) -> bool {
    let n = m.len();
    let mut l = eye_rat(n);
    let mut d = vec![Rat::zero(); n];
    for i in 0..n {
        let mut s = Rat::zero();
        for k in 0..i {
            if !l[i][k].is_zero() && !d[k].is_zero() {
                s = s + l[i][k].clone() * l[i][k].clone() * d[k].clone();
            }
        }
        d[i] = m[i][i].clone() - s;
        if d[i].is_neg() {
            return false;
        }
        if d[i].is_zero() {
            for j in (i + 1)..n {
                let mut sj = Rat::zero();
                for k in 0..i {
                    if !l[j][k].is_zero() && !l[i][k].is_zero() && !d[k].is_zero() {
                        sj = sj + l[j][k].clone() * l[i][k].clone() * d[k].clone();
                    }
                }
                if m[j][i] != sj {
                    return false;
                }
            }
        } else {
            for j in (i + 1)..n {
                let mut sj = Rat::zero();
                for k in 0..i {
                    if !l[j][k].is_zero() && !l[i][k].is_zero() && !d[k].is_zero() {
                        sj = sj + l[j][k].clone() * l[i][k].clone() * d[k].clone();
                    }
                }
                l[j][i] = (m[j][i].clone() - sj) / d[i].clone();
            }
        }
    }
    true
}

pub fn verify_theorem_4_sos_bounds() -> Result<(), String> {
    for cert in ALL_CERTS {
        verify_ldlt_certificate(cert, None, None)?;
    }
    // Verify exact SU(3) antisymmetric singlet kernel witness for 3-site Lai-Sutherland
    let h3_ls = build_cluster_hamiltonian(27, Rat::one(), Rat::one());
    let mut psi = vec![Rat::zero(); 27];
    // |0,1,2> - |0,2,1> - |1,0,2> + |1,2,0> + |2,0,1> - |2,1,0>
    let perms = [
        (0, 1, 2, 1),
        (0, 2, 1, -1),
        (1, 0, 2, -1),
        (1, 2, 0, 1),
        (2, 0, 1, 1),
        (2, 1, 0, -1),
    ];
    for (a, b, c, sgn) in perms {
        psi[a * 9 + b * 3 + c] = Rat::from_i64(sgn);
    }
    for (i, row) in h3_ls.iter().enumerate() {
        let mut acc = Rat::zero();
        for (j, val) in row.iter().enumerate() {
            if !val.is_zero() && !psi[j].is_zero() {
                acc = acc + val.clone() * psi[j].clone();
            }
        }
        if !acc.is_zero() {
            return Err(format!("SU(3) singlet not in kernel at row {i}"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use certificates::{CERT_AKLT, CERT_HAL};

    #[test]
    fn test_all_four_theorems_pass() {
        verify_theorem_1_toda_integrability().unwrap();
        verify_theorem_2_toda_fput().unwrap();
        verify_theorem_3_quantum_integrability().unwrap();
        verify_theorem_4_sos_bounds().unwrap();
    }

    #[test]
    fn test_negative_tamper_ldlt_entry_fails() {
        assert!(verify_ldlt_certificate(&CERT_HAL, None, Some(0)).is_err());
    }

    #[test]
    fn test_negative_tamper_haldane_bound_fails() {
        let invalid = Rat::frac(-3, 2) + Rat::frac(1, 1000);
        let mut m = build_cluster_hamiltonian(27, Rat::one(), Rat::zero());
        for (i, row) in m.iter_mut().enumerate() {
            row[i] = row[i].clone() - invalid.clone() * Rat::from_i64(2);
        }
        assert!(!is_psd_exact_ldlt(&m));
    }

    #[test]
    fn test_negative_tamper_aklt_bound_fails() {
        let invalid = Rat::frac(-2, 3) + Rat::frac(1, 1000);
        assert!(verify_ldlt_certificate(&CERT_AKLT, Some(invalid), None).is_err());
    }

    #[test]
    fn test_negative_tamper_tb_bound_above_exact_fails() {
        // Exact 3-site TB bound is -(11 + sqrt(41))/4 ~= -4.35078, so -87/20 = -4.35 is invalid
        let invalid = Rat::frac(-87, 20);
        let mut m = build_cluster_hamiltonian(27, Rat::one(), Rat::from_i64(-1));
        for (i, row) in m.iter_mut().enumerate() {
            row[i] = row[i].clone() - invalid.clone() * Rat::from_i64(2);
        }
        assert!(!is_psd_exact_ldlt(&m));
    }

    #[test]
    fn test_negative_tamper_ybe_sign_flip_fails() {
        let (_, _, p0, p1, p2, _) = spin1_operators();
        let bad_r_tb = |x: &Poly| build_r_tb(x, &p0, &p1, &p2, true);
        assert!(check_ybe_poly(&bad_r_tb).is_err());
    }

    #[test]
    fn test_negative_tamper_toda_deformation_nonzero() {
        assert!(!toda_deformation_bracket(Rat::frac(1, 1000)).is_zero());
    }
}
