"""Generate lean/Certificates.lean from certificates/certificates.json with exact integer SOS data."""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path


def lcm(a: int, b: int) -> int:
    return abs(a * b) // math.gcd(a, b) if a and b else max(abs(a), abs(b))


def pair_to_frac(p: list[int]) -> Fraction:
    return Fraction(int(p[0]), int(p[1]))


# Canonical ordering of the 10 degree-<=2 monomials in (x, y, z):
# 0:1, 1:x, 2:y, 3:z, 4:x^2, 5:xy, 6:xz, 7:y^2, 8:yz, 9:z^2
DEG2_MONOS = [
    (0, 0, 0),
    (1, 0, 0),
    (0, 1, 0),
    (0, 0, 1),
    (2, 0, 0),
    (1, 1, 0),
    (1, 0, 1),
    (0, 2, 0),
    (0, 1, 1),
    (0, 0, 2),
]
DEG2_IDX = {m: i for i, m in enumerate(DEG2_MONOS)}

# Canonical ordering of 14 degree 1..4 monomials in (a, b) for T(a, b):
T_MONOS = [(i, j) for d in range(1, 5) for i in range(d + 1) for j in [d - i]]
# Canonical ordering of 6 odd degree 1,3 monomials in (a, b) for W(a, b):
W_MONOS = [(1, 0), (0, 1), (3, 0), (2, 1), (1, 2), (0, 3)]


def expand_sos_term_to_deg2(basis_polys: list, basis_vec: list[int]) -> list[int]:
    """Expand linear combination of basis_polys with integer coefficients basis_vec into 10-element Int list."""
    coeffs = [Fraction(0)] * 10
    for poly_terms, mult in zip(basis_polys, basis_vec):
        if mult == 0:
            continue
        for m_list, c_pair in poly_terms:
            m = (int(m_list[0]), int(m_list[1]), int(m_list[2]))
            coeffs[DEG2_IDX[m]] += pair_to_frac(c_pair) * mult
    # All our basis polynomials have integer coefficients!
    out = []
    for c in coeffs:
        assert c.denominator == 1, f"Expected integer basis coefficient, got {c}"
        out.append(int(c.numerator))
    return out


def fmt_int(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


def fmt_poly3_deg2(c: list[int]) -> str:
    return "{ " + ", ".join(f"c{i} := {fmt_int(c[i])}" for i in range(10)) + " }"


def generate_sh1d_cert(cert: dict, lean_name: str) -> str:
    r_num, r_den = int(cert["r"][0]), int(cert["r"][1])
    e_num, e_den = int(cert["E_LB"][0]), int(cert["E_LB"][1])
    # Exact identity in Certificates.json:
    #   e_1D(x,y,z) - (T(x,y) - T(y,z)) - e_num/e_den = sum_k w_k * (P_k)^2
    # Multiply both sides by 12 * r_den * e_den:
    #   e_den * sh1dLocal(r_num, r_den) - 12*r_den*e_num - 12*r_den*e_den*(T(x,y) - T(y,z))
    #     = sum_k (12*r_den*e_den*w_k) * (P_k)^2
    factor = Fraction(12 * r_den * e_den)
    # Map t_coeffs into full 14-element T_MONOS
    t_map = {tuple(m): pair_to_frac(c) * factor for m, c in zip(cert["t_monos"], cert["t_coeffs"])}
    t_fracs = [t_map.get(m, Fraction(0)) for m in T_MONOS]

    w_fracs = [pair_to_frac(t["weight"]) * factor for t in cert["sos_terms"]]
    p_vecs = [expand_sos_term_to_deg2(cert["basis_polys"], t["basis_vec"]) for t in cert["sos_terms"]]

    # Common positive integer scale
    scale = 1
    for f in t_fracs + w_fracs:
        scale = lcm(scale, f.denominator)

    t_ints = [int(f * scale) for f in t_fracs]
    w_nats = [int(f * scale) for f in w_fracs]
    assert all(w >= 0 for w in w_nats)

    lines = [
        f"def {lean_name} : SH1DCert := {{",
        f"  r_num := {fmt_int(r_num)},",
        f"  r_den := {fmt_int(r_den)},",
        f"  e_num := {fmt_int(e_num)},",
        f"  e_den := {fmt_int(e_den)},",
        f"  scale := {scale},",
        "  tCoeffs := [" + ", ".join(fmt_int(x) for x in t_ints) + "],",
        "  sosTerms := [",
    ]
    for w, pv in zip(w_nats, p_vecs):
        lines.append(f"    ({w}, {fmt_poly3_deg2(pv)}),")
    lines[-1] = lines[-1].rstrip(",")
    lines.append("  ]")
    lines.append("}")
    return "\n".join(lines)


def generate_sh2d_cert(cert: dict, lean_name: str) -> str:
    r_num, r_den = int(cert["r"][0]), int(cert["r"][1])
    e_num, e_den = int(cert["E_LB"][0]), int(cert["E_LB"][1])
    lam_num, lam_den = int(cert["lambda"][0]), int(cert["lambda"][1])
    # Target univariate polynomial in Lean:
    #   P_1D(u) = 2 * lam_den^2 * e_den * (-6*r_num*u^2 - 4*r_den*u^3 + 3*r_den*u^4)
    #             - 96 * r_den * e_den * lam_num * lam_den * u
    #             - 12 * r_den * e_den * lam_num^2 - 24 * r_den * lam_den^2 * e_num
    # Note that P_1D(u) = 24 * r_den * e_den * lam_den^2 * (1/4 u^4 - 1/3 u^3 - r/2 u^2 - 4*lam*u - lam^2/2 - E_LB)
    factor = Fraction(24 * r_den * e_den * lam_den * lam_den)
    w_fracs = [pair_to_frac(t["weight"]) * factor for t in cert["sos_terms"]]
    p_vecs = [[int(x) for x in t["basis_vec"]] for t in cert["sos_terms"]]

    scale = 1
    for f in w_fracs:
        scale = lcm(scale, f.denominator)
    w_nats = [int(f * scale) for f in w_fracs]
    assert all(w >= 0 for w in w_nats)

    lines = [
        f"def {lean_name} : SH2DCert := {{",
        f"  r_num := {fmt_int(r_num)},",
        f"  r_den := {fmt_int(r_den)},",
        f"  e_num := {fmt_int(e_num)},",
        f"  e_den := {fmt_int(e_den)},",
        f"  lam_num := {fmt_int(lam_num)},",
        f"  lam_den := {fmt_int(lam_den)},",
        f"  scale := {scale},",
        "  sosTerms := [",
    ]
    for w, pv in zip(w_nats, p_vecs):
        lines.append(f"    ({w}, {{ c0 := {fmt_int(pv[0])}, c1 := {fmt_int(pv[1])}, c2 := {fmt_int(pv[2])} }}),")
    lines[-1] = lines[-1].rstrip(",")
    lines.append("  ]")
    lines.append("}")
    return "\n".join(lines)


def generate_kink_cert(cert: dict, lean_name: str) -> str:
    k_num, k_den = int(cert["kappa"][0]), int(cert["kappa"][1])
    e_num, e_den = int(cert["E_LB"][0]), int(cert["E_LB"][1])
    # Identity in certificates.json:
    #   e_kink(x,y,z) - (W(y,z) - W(x,y)) = sum_k w_k * (P_k)^2
    # Multiply by 12 * k_den * e_den:
    #   e_den * kinkLocal(k_num, k_den, x, y, z) - 12*k_den*e_den*(W(y,z) - W(x,y))
    #     = sum_k (12*k_den*e_den*w_k) * (P_k)^2
    # And 2 * W_scaled(1, 1) = scale * 12 * k_den * e_den * (e_num / e_den) = scale * 12 * k_den * e_num!
    factor = Fraction(12 * k_den * e_den)
    w_map = {tuple(m): pair_to_frac(c) * factor for m, c in zip(cert["w_monos"], cert["w_coeffs"])}
    w_poly_fracs = [w_map[m] for m in W_MONOS]
    sos_w_fracs = [pair_to_frac(t["weight"]) * factor for t in cert["sos_terms"]]
    p_vecs = [expand_sos_term_to_deg2(cert["basis_polys"], t["basis_vec"]) for t in cert["sos_terms"]]

    scale = 1
    for f in w_poly_fracs + sos_w_fracs:
        scale = lcm(scale, f.denominator)

    w_poly_ints = [int(f * scale) for f in w_poly_fracs]
    sos_w_nats = [int(f * scale) for f in sos_w_fracs]
    assert all(w >= 0 for w in sos_w_nats)
    assert 2 * sum(w_poly_ints) == scale * 12 * k_den * e_num

    lines = [
        f"def {lean_name} : KinkCert := {{",
        f"  k_num := {fmt_int(k_num)},",
        f"  k_den := {fmt_int(k_den)},",
        f"  e_num := {fmt_int(e_num)},",
        f"  e_den := {fmt_int(e_den)},",
        f"  scale := {scale},",
        f"  w10 := {fmt_int(w_poly_ints[0])},",
        f"  w01 := {fmt_int(w_poly_ints[1])},",
        f"  w30 := {fmt_int(w_poly_ints[2])},",
        f"  w21 := {fmt_int(w_poly_ints[3])},",
        f"  w12 := {fmt_int(w_poly_ints[4])},",
        f"  w03 := {fmt_int(w_poly_ints[5])},",
        "  sosTerms := [",
    ]
    for w, pv in zip(sos_w_nats, p_vecs):
        lines.append(f"    ({w}, {fmt_poly3_deg2(pv)}),")
    lines[-1] = lines[-1].rstrip(",")
    lines.append("  ]")
    lines.append("}")
    return "\n".join(lines)


def main():
    root = Path("/working_dir/c_3cb36ade0bd370f3/batch_sweep/nlin_ps_pattern_soliton")
    data = json.loads((root / "certificates/certificates.json").read_text())

    header = """/-!
# Certificates.lean — Exact Integer SOS Certificate Data

Auto-generated from `certificates/certificates.json`.
All weights are nonnegative `Nat`s and all polynomial / null-Lagrangian / superpotential
coefficients are exact `Int`s. Verified by pure Lean 4 kernel reduction (`by decide`) in `Proofs.lean`.
-/

namespace NlinPsSos

/-- Degree-≤2 polynomial in `(x, y, z)`:
    `c0 + c1*x + c2*y + c3*z + c4*x^2 + c5*x*y + c6*x*z + c7*y^2 + c8*y*z + c9*z^2`. -/
structure Poly3Deg2 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  deriving Repr, DecidableEq

/-- Degree-≤2 univariate polynomial `c0 + c1*u + c2*u^2`. -/
structure Poly1Deg2 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving Repr, DecidableEq

/-- Certificate for 1D Discrete Swift–Hohenberg (`c = 3, γ = 1`). -/
structure SH1DCert where
  r_num : Int
  r_den : Int
  e_num : Int
  e_den : Int
  scale : Nat
  tCoeffs : List Int
  sosTerms : List (Nat × Poly3Deg2)

/-- Certificate for 2D Discrete Swift–Hohenberg (`c = 4, γ = 1`). -/
structure SH2DCert where
  r_num : Int
  r_den : Int
  e_num : Int
  e_den : Int
  lam_num : Int
  lam_den : Int
  scale : Nat
  sosTerms : List (Nat × Poly1Deg2)

/-- Certificate for Discrete `φ⁴` Kink (3-site Bogomol'nyi SOS). -/
structure KinkCert where
  k_num : Int
  k_den : Int
  e_num : Int
  e_den : Int
  scale : Nat
  w10 : Int
  w01 : Int
  w30 : Int
  w21 : Int
  w12 : Int
  w03 : Int
  sosTerms : List (Nat × Poly3Deg2)
"""

    sh1d_names = ["cert_sh1d_r_neg1_5", "cert_sh1d_r_0", "cert_sh1d_r_1_2", "cert_sh1d_r_1", "cert_sh1d_r_2"]
    sh2d_names = ["cert_sh2d_r_neg1_4", "cert_sh2d_r_0", "cert_sh2d_r_1_2", "cert_sh2d_r_2", "cert_sh2d_r_4"]
    kink_names = ["cert_kink_kappa_1_4", "cert_kink_kappa_1_2", "cert_kink_kappa_1", "cert_kink_kappa_2", "cert_kink_kappa_4"]

    blocks = [header]
    for c, nm in zip(data["sh1d"], sh1d_names):
        blocks.append(generate_sh1d_cert(c, nm))
    for c, nm in zip(data["sh2d"], sh2d_names):
        blocks.append(generate_sh2d_cert(c, nm))
    for c, nm in zip(data["phi4_kink"], kink_names):
        blocks.append(generate_kink_cert(c, nm))
    blocks.append("\nend NlinPsSos\n")

    out_path = root / "lean/Certificates.lean"
    out_path.write_text("\n\n".join(blocks))
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
