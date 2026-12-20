#![forbid(unsafe_code)]

use nlin_si_verifier::{
    certificates::ALL_CERTS,
    verify_theorem_1_toda_integrability,
    verify_theorem_2_toda_fput,
    verify_theorem_3_quantum_integrability,
    verify_theorem_4_sos_bounds,
};

fn main() {
    println!("=== Zero-Float Exact Rational Verifier (nlin.SI / math-ph) ===");
    verify_theorem_1_toda_integrability().expect("Theorem 1 failed");
    println!("[PASS] Theorem 1: 3-Particle Periodic Toda Lax equation, spectral curve, Casimir & Liouville involution");

    verify_theorem_2_toda_fput().expect("Theorem 2 failed");
    println!("[PASS] Theorem 2: Non-integrable quartic Toda deformation obstruction & exact Toda-FPUT SOS threshold");

    verify_theorem_3_quantum_integrability().expect("Theorem 3 failed");
    println!("[PASS] Theorem 3: Spin-1 Lai-Sutherland & Takhtajan-Babujian YBE, Temperley-Lieb, & L=3 [T(u), T(v)]=0");

    verify_theorem_4_sos_bounds().expect("Theorem 4 failed");
    println!("[PASS] Theorem 4: Exact rational LDL^T SOS thermodynamic bounds ({} certificates + SU(3) singlet kernel):", ALL_CERTS.len());
    for c in ALL_CERTS {
        println!(
            "       - {:<28} (n={:>2}, bonds={}, J1={}/{}, J2={}/{}) => e_LB = {}/{}",
            c.label, c.n, c.bonds, c.j1.0, c.j1.1, c.j2.0, c.j2.1, c.elb.0, c.elb.1
        );
    }
    println!("=== ALL CERTIFICATES VERIFIED WITH ZERO FLOATS AND ZERO UNSAFE ===");
}
