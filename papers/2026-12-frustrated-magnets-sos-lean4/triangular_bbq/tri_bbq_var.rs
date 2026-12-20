// Fast Rust variational optimizer & exact rational upper-bound checker
// for the 2D Triangular Bilinear-Biquadratic (BBQ) Heisenberg Model
// (Paul & Refael 2026, arXiv:2605.06784v2, Sec. III.2, Eq. 23):
//   H = sum_{<ij>} [ J * (S_i . S_j) + K * (S_i . S_j)^2 ],  ||S_i||^2 = 1.

use std::time::Instant;

#[derive(Clone, Copy, Debug)]
struct Vec3([f64; 3]);

impl Vec3 {
    #[inline]
    fn dot(self, o: Self) -> f64 {
        self.0[0] * o.0[0] + self.0[1] * o.0[1] + self.0[2] * o.0[2]
    }
    #[inline]
    fn norm(self) -> f64 {
        self.dot(self).sqrt()
    }
    #[inline]
    fn normalize(self) -> Self {
        let n = self.norm();
        if n > 1e-15 {
            Self([self.0[0] / n, self.0[1] / n, self.0[2] / n])
        } else {
            Self([0.0, 0.0, 1.0])
        }
    }
}

struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn random_unit_vec(&mut self) -> Vec3 {
        let z = 2.0 * self.next_f64() - 1.0;
        let phi = 2.0 * std::f64::consts::PI * self.next_f64();
        let r = (1.0 - z * z).max(0.0).sqrt();
        Vec3([r * phi.cos(), r * phi.sin(), z]).normalize()
    }
}

#[inline]
fn idx(x: usize, y: usize, ly: usize) -> usize {
    x * ly + y
}

#[inline]
fn neighbors(x: usize, y: usize, lx: usize, ly: usize) -> [usize; 6] {
    let xp = (x + 1) % lx;
    let xm = (x + lx - 1) % lx;
    let yp = (y + 1) % ly;
    let ym = (y + ly - 1) % ly;
    [
        idx(xp, y, ly),
        idx(xm, y, ly),
        idx(x, yp, ly),
        idx(x, ym, ly),
        idx(xm, yp, ly),
        idx(xp, ym, ly),
    ]
}

fn energy_density(spins: &[Vec3], lx: usize, ly: usize, j: f64, k: f64) -> f64 {
    let mut total = 0.0;
    for x in 0..lx {
        let xp = (x + 1) % lx;
        for y in 0..ly {
            let yp = (y + 1) % ly;
            let s0 = spins[idx(x, y, ly)];
            let s1 = spins[idx(xp, y, ly)];
            let s2 = spins[idx(x, yp, ly)];
            let d01 = s0.dot(s1);
            let d12 = s1.dot(s2);
            let d20 = s2.dot(s0);
            total += j * (d01 + d12 + d20) + k * (d01 * d01 + d12 * d12 + d20 * d20);
        }
    }
    total / ((lx * ly) as f64)
}

fn avg_nn_correlator(spins: &[Vec3], lx: usize, ly: usize) -> f64 {
    let mut sum = 0.0;
    for x in 0..lx {
        let xp = (x + 1) % lx;
        for y in 0..ly {
            let yp = (y + 1) % ly;
            let s0 = spins[idx(x, y, ly)];
            let s1 = spins[idx(xp, y, ly)];
            let s2 = spins[idx(x, yp, ly)];
            sum += s0.dot(s1) + s1.dot(s2) + s2.dot(s0);
        }
    }
    sum / ((3 * lx * ly) as f64)
}

#[inline]
fn local_energy(s: Vec3, nb: &[Vec3; 6], j: f64, k: f64) -> f64 {
    let mut e = 0.0;
    for u in nb {
        let d = s.dot(*u);
        e += j * d + k * d * d;
    }
    e
}

#[inline]
fn local_grad(s: Vec3, nb: &[Vec3; 6], j: f64, k: f64) -> Vec3 {
    let mut g = [0.0f64; 3];
    for u in nb {
        let w = j + 2.0 * k * s.dot(*u);
        g[0] += w * u.0[0];
        g[1] += w * u.0[1];
        g[2] += w * u.0[2];
    }
    Vec3(g)
}

fn minimize_single_site(mut s: Vec3, nb: &[Vec3; 6], j: f64, k: f64) -> Vec3 {
    let mut best = s;
    let mut best_e = local_energy(s, nb, j, k);

    let neg_s = Vec3([-s.0[0], -s.0[1], -s.0[2]]);
    let neg_e = local_energy(neg_s, nb, j, k);
    if neg_e < best_e {
        best = neg_s;
        best_e = neg_e;
    }

    if k <= 0.0 {
        let mut h = [0.0f64; 3];
        for u in nb {
            h[0] += j * u.0[0];
            h[1] += j * u.0[1];
            h[2] += j * u.0[2];
        }
        let hn = (h[0] * h[0] + h[1] * h[1] + h[2] * h[2]).sqrt();
        if hn > 1e-12 {
            let cand = Vec3([-h[0] / hn, -h[1] / hn, -h[2] / hn]);
            let ce = local_energy(cand, nb, j, k);
            if ce < best_e {
                best = cand;
                best_e = ce;
            }
        }
    }

    s = best;
    let mut cur_e = best_e;

    for _ in 0..16 {
        let g = local_grad(s, nb, j, k);
        let gs = g.dot(s);
        let tg = Vec3([g.0[0] - gs * s.0[0], g.0[1] - gs * s.0[1], g.0[2] - gs * s.0[2]]);
        let tgn2 = tg.dot(tg);
        if tgn2 < 1e-28 {
            break;
        }
        let mut step = 0.25;
        let mut improved = false;
        for _ in 0..12 {
            let cand = Vec3([
                s.0[0] - step * tg.0[0],
                s.0[1] - step * tg.0[1],
                s.0[2] - step * tg.0[2],
            ])
            .normalize();
            let ce = local_energy(cand, nb, j, k);
            if ce < cur_e - 1e-15 {
                s = cand;
                cur_e = ce;
                improved = true;
                break;
            }
            step *= 0.35;
        }
        if !improved {
            break;
        }
    }
    s
}

/// Optimize on Lx x Ly periodic triangular torus using both unconstrained random restarts
/// and 3-sublattice-seeded periodic restarts (verified directly on the full Lx x Ly torus).
fn optimize_bbq(lx: usize, ly: usize, j: f64, k: f64, restarts: usize, max_sweeps: usize) -> (f64, f64, f64) {
    let n = lx * ly;
    let mut rng = XorShift64(0x9E37_79B9_7F4A_7C15 ^ ((j.to_bits()) ^ (k.to_bits().rotate_left(17))));
    let mut best_e = f64::INFINITY;
    let mut best_gnn = 0.0;
    let mut best_norm_err = 0.0;

    for r in 0..restarts {
        let mut spins: Vec<Vec3> = if r < restarts / 2 {
            // Unconstrained random initial configuration
            (0..n).map(|_| rng.random_unit_vec()).collect()
        } else {
            // 3-sublattice periodic seed (escapes glassy domain walls on frustrated torus)
            let mut sub = [rng.random_unit_vec(), rng.random_unit_vec(), rng.random_unit_vec()];
            // Quick 3-spin optimization first
            for _ in 0..120 {
                for a in 0..3 {
                    let b = (a + 1) % 3;
                    let c = (a + 2) % 3;
                    let nb = [sub[b], sub[b], sub[b], sub[c], sub[c], sub[c]];
                    sub[a] = minimize_single_site(sub[a], &nb, j, k);
                }
            }
            let mut v = vec![Vec3([0.0, 0.0, 1.0]); n];
            for x in 0..lx {
                for y in 0..ly {
                    v[idx(x, y, ly)] = sub[(x + 2 * y) % 3];
                }
            }
            v
        };

        let mut prev_e = energy_density(&spins, lx, ly, j, k);
        for sweep in 0..max_sweeps {
            for x in 0..lx {
                for y in 0..ly {
                    let i = idx(x, y, ly);
                    let nbs_idx = neighbors(x, y, lx, ly);
                    let nb = [
                        spins[nbs_idx[0]],
                        spins[nbs_idx[1]],
                        spins[nbs_idx[2]],
                        spins[nbs_idx[3]],
                        spins[nbs_idx[4]],
                        spins[nbs_idx[5]],
                    ];
                    spins[i] = minimize_single_site(spins[i], &nb, j, k);
                }
            }
            if sweep % 5 == 4 {
                let cur_e = energy_density(&spins, lx, ly, j, k);
                if (prev_e - cur_e).abs() < 1e-14 {
                    break;
                }
                prev_e = cur_e;
            }
        }

        let e = energy_density(&spins, lx, ly, j, k);
        if e < best_e {
            best_e = e;
            best_gnn = avg_nn_correlator(&spins, lx, ly);
            best_norm_err = spins
                .iter()
                .map(|s| (s.dot(*s) - 1.0).abs())
                .fold(0.0f64, f64::max);
        }
    }
    (best_e, best_gnn, best_norm_err)
}

fn verify_exact_3sub_umbrella(
    j_num: i128,
    j_den: i128,
    k_num: i128,
    k_den: i128,
    a: i128,
    b: i128,
    d: i128,
    e_num: i128,
    e_den: i128,
) -> bool {
    if d <= 0 || a * a + 2 * b * b != d * d {
        return false;
    }
    let g_num = 2 * a * b + b * b;
    let g_den = d * d;
    let lhs = 3 * (j_num * k_den * g_num * g_den + k_num * j_den * g_num * g_num) * e_den;
    let rhs = e_num * j_den * k_den * g_den * g_den;
    lhs == rhs
}

fn main() {
    let cases: &[(&str, f64, f64, f64)] = &[
        ("theta=0.0000pi (1,0)        [120-deg AFM]", 1.0, 0.0, 0.0),
        ("theta=0.2048pi (4/5,3/5)    [120-deg AFM]", 0.8, 0.6, (0.6f64).atan2(0.8) / std::f64::consts::PI),
        ("theta=0.2866pi (96,121)     [AFM Umbrel.]", 96.0, 121.0, (121.0f64).atan2(96.0) / std::f64::consts::PI),
        ("theta=0.2952pi (3/5,4/5)    [Frust. Umb.]", 0.6, 0.8, (0.8f64).atan2(0.6) / std::f64::consts::PI),
        ("theta=0.5000pi (0,1)        [Ext. Degen.]", 0.0, 1.0, 0.5),
        ("theta=0.7048pi (-3/5,4/5)   [Frust. Umb.]", -0.6, 0.8, (0.8f64).atan2(-0.6) / std::f64::consts::PI),
        ("theta=0.7952pi (-4/5,3/5)   [Frust. Umb.]", -0.8, 0.6, (0.6f64).atan2(-0.8) / std::f64::consts::PI),
        ("theta=0.8369pi (-16,9)      [FM Umbrell.]", -16.0, 9.0, (9.0f64).atan2(-16.0) / std::f64::consts::PI),
        ("theta=0.8743pi (-12/13,5/13)[Ferromagnet]", -12.0 / 13.0, 5.0 / 13.0, (5.0f64 / 13.0).atan2(-12.0 / 13.0) / std::f64::consts::PI),
        ("theta=1.0000pi (-1,0)       [Ferromagnet]", -1.0, 0.0, 1.0),
    ];

    println!("=== 2D Triangular BBQ Rust Variational Optimizer (12x12 = 144 spins, 16 restarts) ===");
    for &(label, j, k, th_pi) in cases {
        let t0 = Instant::now();
        let (e_ub, g_nn, norm_err) = optimize_bbq(12, 12, j, k, 16, 300);
        let dt_ms = t0.elapsed().as_secs_f64() * 1e3;
        println!(
            "{} | th/pi={:.4} | UB={:+.12} | g_nn={:+.6} | norm_err={:.2e} | {:.1} ms",
            label, th_pi, e_ub, g_nn, norm_err, dt_ms
        );
    }

    assert!(verify_exact_3sub_umbrella(0, 1, 1, 1, -1, 2, 3, 0, 1));
    assert!(verify_exact_3sub_umbrella(96, 1, 121, 1, -7, 6, 11, -6912, 121));
    assert!(verify_exact_3sub_umbrella(-16, 1, 9, 1, 1, 2, 3, -64, 3));
    println!("Exact integer 3-sublattice umbrella checks: 3/3 PASSED.");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_frustrated_and_120_exact() {
        let (e0, g0, n0) = optimize_bbq(6, 6, 0.8, 0.6, 8, 200);
        assert!((e0 - (-0.75)).abs() < 1e-11, "e0={}", e0);
        assert!((g0 - (-0.5)).abs() < 1e-8, "g0={}", g0);
        assert!(n0 < 1e-14);

        let (e1, g1, n1) = optimize_bbq(6, 6, 0.6, 0.8, 8, 200);
        assert!((e1 - (-0.3375)).abs() < 1e-11, "e1={}", e1);
        assert!((g1 - (-0.375)).abs() < 1e-7, "g1={}", g1);
        assert!(n1 < 1e-14);
    }

    #[test]
    fn test_exact_umbrella_identities() {
        assert!(verify_exact_3sub_umbrella(0, 1, 1, 1, -1, 2, 3, 0, 1));
        assert!(verify_exact_3sub_umbrella(96, 1, 121, 1, -7, 6, 11, -6912, 121));
        assert!(verify_exact_3sub_umbrella(-16, 1, 9, 1, 1, 2, 3, -64, 3));
        assert!(!verify_exact_3sub_umbrella(-16, 1, 9, 1, 1, 2, 3, -65, 3));
    }
}
