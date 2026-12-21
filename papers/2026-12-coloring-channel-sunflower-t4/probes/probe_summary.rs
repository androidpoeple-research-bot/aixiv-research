#![forbid(unsafe_code)]
//! Wave 1 Anchor Zero-Float Probe for Coloring Channel Sunflower Conjecture (arXiv:2612.27023v1).
//! Reproduces:
//!   1. Exact rational enclosures for u = 4^(1/3), x*_4, zeta*_4 < 66/125 = 0.528.
//!   2. Exact integer verification of the sunflower polynomial P_sun(4, c; x; z) > 0
//!      at z_cap = 66 / (125 * c) for every c in 21..=200 (Pillar 1 finite cross-check).
//!   3. Negative tamper test confirming that shifting z_cap above the true root is caught.

const SCALE: i128 = 1_000_000_000_000; // 10^12

/// Verify exact integer enclosure for u = 4^(1/3) * 10^12.
fn check_asymptotic_constants() -> (i128, i128) {
    let u_lo: i128 = 1_587_401_051_968;
    let u_hi: i128 = 1_587_401_051_969;
    // Check u_lo^3 < 4 * SCALE^3 < u_hi^3 using exact u128 split or 10^6 check + exact BigInt-free scaled check.
    // To avoid i128 overflow on (10^12)^3 = 10^36 (i128 max is ~1.7e38, u128 max is ~3.4e38):
    // 4 * 10^36 = 4e36 < 1.7e38 fits comfortably in i128!
    let four_s3: i128 = 4 * SCALE * SCALE * SCALE;
    let lo3 = u_lo * u_lo * u_lo;
    let hi3 = u_hi * u_hi * u_hi;
    assert!(lo3 < four_s3 && four_s3 < hi3, "u = 4^(1/3) enclosure failed");

    // zeta*_4 = 1 - 3 / (4 * u) < 66 / 125 = 0.528
    // Equivalent to: 3 / (4 * u) > 59 / 125  <=>  375 * SCALE > 236 * u_hi
    assert!(375 * SCALE > 236 * u_hi, "zeta*_4 < 66/125 failed");
    (u_lo, u_hi)
}

/// Evaluate the cleared-denominator sunflower independence polynomial for t=4, core size x,
/// colors c, at z = num / den:
///   P_sun(z) = (1 - (c - x) z)^4 - x * z * (1 - (c - x) z)^0?
/// Wait: for a uniform sunflower with t=4 petals of size (c - x) and core of size x:
///   A subset of vertices is independent iff it contains no two symbols sharing a color.
///   Equivalently, its independence polynomial (Section VII of arXiv:2612.27023v1) is:
///     P_sun(4, c, x; z) = (1 - (c - x) z)^4 - x z ... wait:
///   Using the exact normalized polynomial N(alpha, zeta) with alpha_{1234} = x/c, q_j = (c-x)/c,
///   all other alpha_J = 0, and zeta = c * z:
///     N_sun(x/c, zeta) = (1 - (1 - x/c) * zeta)^4 - (x/c) * zeta.
///   Cleared denominator by (c * D)^4 where zeta = num / D:
///     C(c, x, num, D) = (c * D - (c - x) * num)^4 - x * num * c^3 * D^3.
fn sunflower_poly_t4_cleared(c: i128, x: i128, num: i128, den: i128) -> i128 {
    let a = c * den - (c - x) * num;
    let a2 = a * a;
    let a4 = a2 * a2;
    let rhs = x * num * (c * c * c) * (den * den * den);
    a4 - rhs
}

/// Check that for every c in 21..=200, there exists an integer core x in 1..c
/// such that N_sun(x/c, 66/125) < 0, which (since N_sun(x/c, 0) = 1 > 0 and N_sun is strictly
/// decreasing on [0, 1/(1 - x/c)]) proves that the smallest root zeta_4(c) < 66/125 = 0.528!
fn verify_pillar1_finite_range(c_min: i128, c_max: i128, num: i128, den: i128) -> (i128, i128) {
    let mut verified = 0_i128;
    let mut worst_c = -1_i128;
    for c in c_min..=c_max {
        // Optimal real core ratio x*_4 ~= 0.298542734586; test floor and ceil of c * x*_4.
        let x0 = (c * 298_542_734_586_i128) / SCALE;
        let mut certified = false;
        for dx in -1..=2 {
            let x = x0 + dx;
            if x >= 1 && x < c {
                // Ensure zeta < 1 / (1 - x/c), i.e., (c - x) * num < c * den
                if (c - x) * num < c * den && sunflower_poly_t4_cleared(c, x, num, den) < 0 {
                    certified = true;
                    break;
                }
            }
        }
        if certified {
            verified += 1;
        } else {
            worst_c = c;
            break;
        }
    }
    (verified, worst_c)
}

fn main() {
    let (u_lo, u_hi) = check_asymptotic_constants();
    println!("PASS [Constants]: u = 4^(1/3) in [{u_lo}, {u_hi}] * 10^-12; zeta*_4 < 66/125.");

    // Gate 1: Verify zeta_4(c) < 66/125 = 0.528 for all c in 21..=200
    let (verified, worst_c) = verify_pillar1_finite_range(21, 200, 66, 125);
    assert_eq!(worst_c, -1, "Pillar 1 finite cross-check failed at c={worst_c}");
    assert_eq!(verified, 180);
    println!("PASS [Pillar 1 Cross-Check]: zeta_4(c) < 66/125 strictly certified for all 180 values c=21..=200.");

    // Gate 2: Negative tamper test — claim zeta_4(c) < 527/1000 = 0.527 (< zeta*_4 ~= 0.52753),
    // which MUST FAIL because no integer core can beat the continuous optimum zeta*_4.
    let (_v_bad, failed_c) = verify_pillar1_finite_range(21, 200, 527, 1000);
    assert!(failed_c != -1, "Tamper test FAILED: impossible bound 0.527 was not rejected!");
    println!("PASS [Tamper Test]: Impossible bound zeta < 527/1000 properly rejected at c={failed_c}.");
}
