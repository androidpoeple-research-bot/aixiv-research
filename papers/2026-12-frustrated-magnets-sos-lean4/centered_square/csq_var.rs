//! Fast variational upper-bound optimizer for the 2D Centered-Square Antiferromagnetic
//! Heisenberg Model (Paul & Refael 2026, arXiv:2605.06784v2, Sec. III.1).
//!
//! Performs multi-start iterative single-site minimization on periodic Lx x Ly tori
//! (n_s = 2 sites per unit cell: corner A and center B) and also verifies exact
//! rational unit-vector spin configurations with zero floating-point arithmetic.

use std::time::Instant;

#[derive(Clone, Copy, Debug)]
struct Vec3 {
    x: f64,
    y: f64,
    z: f64,
}

impl Vec3 {
    fn dot(self, o: Self) -> f64 {
        self.x * o.x + self.y * o.y + self.z * o.z
    }
    fn norm(self) -> f64 {
        self.dot(self).sqrt()
    }
    fn normalized(self) -> Self {
        let n = self.norm();
        if n > 1e-15 {
            Self {
                x: self.x / n,
                y: self.y / n,
                z: self.z / n,
            }
        } else {
            Self {
                x: 0.0,
                y: 0.0,
                z: 1.0,
            }
        }
    }
    fn add(self, o: Self) -> Self {
        Self {
            x: self.x + o.x,
            y: self.y + o.y,
            z: self.z + o.z,
        }
    }
    fn scale(self, s: f64) -> Self {
        Self {
            x: self.x * s,
            y: self.y * s,
            z: self.z * s,
        }
    }
}

/// Deterministic XorShift64* PRNG for reproducible multi-start sweeps.
struct Rng64(u64);

impl Rng64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }
    fn random_unit_vec(&mut self) -> Vec3 {
        let z = 2.0 * self.next_f64() - 1.0;
        let phi = 2.0 * std::f64::consts::PI * self.next_f64();
        let r = (1.0 - z * z).max(0.0).sqrt();
        Vec3 {
            x: r * phi.cos(),
            y: r * phi.sin(),
            z,
        }
    }
}

/// Compute per-site energy density (n_s = 2) on periodic Lx x Ly centered-square torus.
fn energy_density(lx: usize, ly: usize, a: &[Vec3], b: &[Vec3], j1: f64, j2: f64) -> f64 {
    let mut total = 0.0;
    for x in 0..lx {
        let xp = (x + 1) % lx;
        for y in 0..ly {
            let yp = (y + 1) % ly;
            let idx = x * ly + y;
            let a00 = a[idx];
            let a10 = a[xp * ly + y];
            let a01 = a[x * ly + yp];
            let a11 = a[xp * ly + yp];
            let b00 = b[idx];
            total += j1 * (a00.dot(a10) + a00.dot(a01))
                + j2 * b00.dot(a00.add(a10).add(a01).add(a11));
        }
    }
    total / (2.0 * (lx * ly) as f64)
}

/// Iterative single-site energy minimization (antiparallel to local field) from random starts.
fn optimize_variational(
    lx: usize,
    ly: usize,
    j1: f64,
    j2: f64,
    restarts: usize,
    max_sweeps: usize,
    seed: u64,
) -> (f64, f64) {
    let mut rng = Rng64(seed);
    let n = lx * ly;
    let mut best_e = f64::INFINITY;
    let mut best_max_norm_err = 0.0f64;

    for _ in 0..restarts {
        let mut a: Vec<Vec3> = (0..n).map(|_| rng.random_unit_vec()).collect();
        let mut b: Vec<Vec3> = (0..n).map(|_| rng.random_unit_vec()).collect();

        for _sweep in 0..max_sweeps {
            let mut max_delta = 0.0f64;

            // Update corner spins A_{x,y}
            for x in 0..lx {
                let xp = (x + 1) % lx;
                let xm = (x + lx - 1) % lx;
                for y in 0..ly {
                    let yp = (y + 1) % ly;
                    let ym = (y + ly - 1) % ly;
                    let idx = x * ly + y;

                    let h_aa = a[xp * ly + y]
                        .add(a[xm * ly + y])
                        .add(a[x * ly + yp])
                        .add(a[x * ly + ym])
                        .scale(j1);
                    let h_ab = b[idx]
                        .add(b[xm * ly + y])
                        .add(b[x * ly + ym])
                        .add(b[xm * ly + ym])
                        .scale(j2);
                    let h = h_aa.add(h_ab);
                    if h.norm() > 1e-14 {
                        let new_s = h.scale(-1.0).normalized();
                        let d = (new_s.x - a[idx].x).abs()
                            + (new_s.y - a[idx].y).abs()
                            + (new_s.z - a[idx].z).abs();
                        if d > max_delta {
                            max_delta = d;
                        }
                        a[idx] = new_s;
                    }
                }
            }

            // Update center spins B_{x,y}
            for x in 0..lx {
                let xp = (x + 1) % lx;
                for y in 0..ly {
                    let yp = (y + 1) % ly;
                    let idx = x * ly + y;
                    let h = a[idx]
                        .add(a[xp * ly + y])
                        .add(a[x * ly + yp])
                        .add(a[xp * ly + yp])
                        .scale(j2);
                    if h.norm() > 1e-14 {
                        let new_s = h.scale(-1.0).normalized();
                        let d = (new_s.x - b[idx].x).abs()
                            + (new_s.y - b[idx].y).abs()
                            + (new_s.z - b[idx].z).abs();
                        if d > max_delta {
                            max_delta = d;
                        }
                        b[idx] = new_s;
                    }
                }
            }

            if max_delta < 1e-13 {
                break;
            }
        }

        let e = energy_density(lx, ly, &a, &b, j1, j2);
        if e < best_e {
            best_e = e;
            let mut max_err = 0.0f64;
            for s in a.iter().chain(b.iter()) {
                let err = (s.dot(*s) - 1.0).abs();
                if err > max_err {
                    max_err = err;
                }
            }
            best_max_norm_err = max_err;
        }
    }

    (best_e, best_max_norm_err)
}

/// Luttinger-Tisza lower bound on centered-square lattice (per site, n_s = 2).
fn luttinger_tisza(j1: f64, j2: f64) -> f64 {
    let mut min_val = f64::INFINITY;
    let n = 400;
    for ix in 0..n {
        let kx = 2.0 * std::f64::consts::PI * (ix as f64) / (n as f64);
        for iy in 0..n {
            let ky = 2.0 * std::f64::consts::PI * (iy as f64) / (n as f64);
            let jaa = j1 * (kx.cos() + ky.cos());
            let jab = 2.0 * j2 * (0.5 * kx).cos() * (0.5 * ky).cos();
            let lam = 0.5 * (jaa - (jaa * jaa + 4.0 * jab * jab).sqrt());
            if lam < min_val {
                min_val = lam;
            }
        }
    }
    min_val
}

/// Exact integer verification of a 2x2-periodic rational spin configuration on S^2.
/// Each spin is represented as (nx, ny, nz) / d with nx^2 + ny^2 + nz^2 == d^2.
fn verify_exact_rational_2x2_config(
    j1_num: i128,
    j1_den: i128,
    j2_num: i128,
    j2_den: i128,
    d: i128,
    a: [[(i128, i128, i128); 2]; 2],
    b: [[(i128, i128, i128); 2]; 2],
) -> Result<(i128, i128), String> {
    let d2 = d * d;
    for x in 0..2 {
        for y in 0..2 {
            let (ax, ay, az) = a[x][y];
            if ax * ax + ay * ay + az * az != d2 {
                return Err(format!("A[{x}][{y}] not unit length"));
            }
            let (bx, by, bz) = b[x][y];
            if bx * bx + by * by + bz * bz != d2 {
                return Err(format!("B[{x}][{y}] not unit length"));
            }
        }
    }
    let dot = |u: (i128, i128, i128), v: (i128, i128, i128)| u.0 * v.0 + u.1 * v.1 + u.2 * v.2;
    let mut sum_j1 = 0i128;
    let mut sum_j2 = 0i128;
    for x in 0..2 {
        let xp = (x + 1) % 2;
        for y in 0..2 {
            let yp = (y + 1) % 2;
            sum_j1 += dot(a[x][y], a[xp][y]) + dot(a[x][y], a[x][yp]);
            sum_j2 += dot(b[x][y], a[x][y])
                + dot(b[x][y], a[xp][y])
                + dot(b[x][y], a[x][yp])
                + dot(b[x][y], a[xp][yp]);
        }
    }
    // Per-site energy = (j1_num/j1_den * sum_j1 + j2_num/j2_den * sum_j2) / (2 * 4 * d^2)
    let num = j1_num * j2_den * sum_j1 + j2_num * j1_den * sum_j2;
    let den = 8 * j1_den * j2_den * d2;
    let g = gcd_i128(num, den);
    Ok((num / g, den / g))
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn main() {
    let lx = 8;
    let ly = 8;
    let restarts = 16;
    let max_sweeps = 600;
    let points = [0.0, 0.5, 0.75, 1.0, 1.2, 1.5, 1.6, 2.0, 2.5];

    for (i, &j2) in points.iter().enumerate() {
        let t0 = Instant::now();
        let (e_var, norm_err) =
            optimize_variational(lx, ly, 1.0, j2, restarts, max_sweeps, 1001 + i as u64);
        let lt = luttinger_tisza(1.0, j2);
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        println!(
            "J2={j2:4.2} | LT={lt:+.10} | Rust_Var(8x8)={e_var:+.12} | max_norm_err={norm_err:.2e} | {ms:.1} ms"
        );
    }

    // Verify exact rational Pythagorean frustrated configurations
    let exact_cases = [
        ("J2=6/5 (3-4-5 canted)", 6i128, 5i128, 5i128, 4i128, 3i128),
        ("J2=8/5 (4-3-5 canted)", 8i128, 5i128, 5i128, 3i128, 4i128),
        ("J2=2/1 (ferrimagnetic)", 2i128, 1i128, 1i128, 0i128, 1i128),
        ("J2=5/2 (ferrimagnetic)", 5i128, 2i128, 1i128, 0i128, 1i128),
    ];
    for (label, j2n, j2d, d, s_num, c_num) in exact_cases {
        let a = [
            [(s_num, 0, c_num), (-s_num, 0, c_num)],
            [(-s_num, 0, c_num), (s_num, 0, c_num)],
        ];
        let b = [[(0, 0, -d), (0, 0, -d)], [(0, 0, -d), (0, 0, -d)]];
        let (en, ed) = verify_exact_rational_2x2_config(1, 1, j2n, j2d, d, a, b).unwrap();
        println!("EXACT_RATIONAL_UB {label}: e = {en}/{ed} = {:.10}", (en as f64) / (ed as f64));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_rational_pythagorean_configs() {
        // J2 = 6/5: cos = 3/5, sin = 4/5 -> exact energy = -1 - (6/5)^2/2 = -43/25
        let a = [[(4, 0, 3), (-4, 0, 3)], [(-4, 0, 3), (4, 0, 3)]];
        let b = [[(0, 0, -5), (0, 0, -5)], [(0, 0, -5), (0, 0, -5)]];
        assert_eq!(
            verify_exact_rational_2x2_config(1, 1, 6, 5, 5, a, b),
            Ok((-43, 25))
        );

        // J2 = 8/5: cos = 4/5, sin = 3/5 -> exact energy = -1 - (8/5)^2/2 = -57/25
        let a2 = [[(3, 0, 4), (-3, 0, 4)], [(-3, 0, 4), (3, 0, 4)]];
        assert_eq!(
            verify_exact_rational_2x2_config(1, 1, 8, 5, 5, a2, b),
            Ok((-57, 25))
        );

        // J2 = 5/2: collinear ferrimagnet -> exact energy = 1 - 2*(5/2) = -4/1
        let af = [[(0, 0, 1), (0, 0, 1)], [(0, 0, 1), (0, 0, 1)]];
        let bf = [[(0, 0, -1), (0, 0, -1)], [(0, 0, -1), (0, 0, -1)]];
        assert_eq!(
            verify_exact_rational_2x2_config(1, 1, 5, 2, 1, af, bf),
            Ok((-4, 1))
        );
    }

    #[test]
    fn test_variational_optimizer_matches_exact_frustrated_j2_1() {
        let (e, err) = optimize_variational(4, 4, 1.0, 1.0, 8, 400, 42);
        assert!((e - (-1.5)).abs() < 1e-10, "expected -1.5, got {e}");
        assert!(err < 1e-14);
    }
}
