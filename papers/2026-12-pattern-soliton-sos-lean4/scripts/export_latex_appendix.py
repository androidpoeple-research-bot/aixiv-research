#!/usr/bin/env python3
"""Export all 15 exact rational SOS certificates from certificates/certificates.json
into a clean, zero-overfull-hbox LaTeX appendix file `appendix_certificates.tex`."""

import json
from fractions import Fraction


def fmt_frac(pair, inline=True):
    p, q = int(pair[0]), int(pair[1])
    f = Fraction(p, q)
    if f.denominator == 1:
        return str(f.numerator)
    if inline:
        return f"{f.numerator}/{f.denominator}"
    if f.numerator < 0:
        return f"-\\frac{{{-f.numerator}}}{{{f.denominator}}}"
    return f"\\frac{{{f.numerator}}}{{{f.denominator}}}"


def fmt_mono3(e):
    a, b, c = e
    parts = []
    for var, exp in [("x", a), ("y", b), ("z", c)]:
        if exp == 1:
            parts.append(var)
        elif exp > 1:
            parts.append(f"{var}^{exp}")
    return "".join(parts) if parts else "1"


def fmt_mono2(e, v1="a", v2="b"):
    i, j = e
    parts = []
    for var, exp in [(v1, i), (v2, j)]:
        if exp == 1:
            parts.append(var)
        elif exp > 1:
            parts.append(f"{var}^{exp}")
    return "".join(parts) if parts else "1"


def fmt_poly3(terms):
    out = []
    for mono, coeff_pair in terms:
        f = Fraction(int(coeff_pair[0]), int(coeff_pair[1]))
        if f == 0:
            continue
        m = fmt_mono3(mono)
        sign = "-" if f < 0 else "+"
        af = abs(f)
        if m == "1":
            body = fmt_frac([af.numerator, af.denominator], inline=True)
        elif af == 1:
            body = m
        else:
            body = f"{fmt_frac([af.numerator, af.denominator], inline=True)}{m}"
        if not out:
            out.append(f"-{body}" if sign == "-" else body)
        else:
            out.append(f" {sign} {body}")
    return "".join(out) if out else "0"


def fmt_poly2(monos, coeffs, v1="a", v2="b", per_line=4):
    terms = []
    for mono, coeff_pair in zip(monos, coeffs):
        f = Fraction(int(coeff_pair[0]), int(coeff_pair[1]))
        if f == 0:
            continue
        m = fmt_mono2(mono, v1, v2)
        sign = "-" if f < 0 else "+"
        af = abs(f)
        if m == "1":
            body = fmt_frac([af.numerator, af.denominator], inline=False)
        elif af == 1:
            body = m
        else:
            body = f"{fmt_frac([af.numerator, af.denominator], inline=False)}\\,{m}"
        terms.append((sign, body))
    if not terms:
        return "0"
    out = []
    for idx, (sign, body) in enumerate(terms):
        if idx == 0:
            out.append(f"-{body}" if sign == "-" else body)
        elif idx % per_line == 0:
            out.append(f" \\\\ &\quad {sign} {body}")
        else:
            out.append(f" {sign} {body}")
    return "".join(out)


def fmt_sym_matrix_table(Q, ncols=4):
    n = len(Q)
    entries = []
    for i in range(n):
        for j in range(i, n):
            f = Fraction(int(Q[i][j][0]), int(Q[i][j][1]))
            if f != 0:
                entries.append(f"Q_{{{i+1},{j+1}}} = {fmt_frac([f.numerator, f.denominator], inline=True)}")
    lines = []
    lines.append("\\begin{center}")
    lines.append("\\scriptsize")
    colspec = " ".join(["l"] * ncols)
    lines.append(f"\\begin{{tabular}}{{{colspec}}}")
    lines.append("\\hline")
    for idx in range(0, len(entries), ncols):
        row = entries[idx:idx + ncols]
        while len(row) < ncols:
            row.append("")
        cells = [f"${e}$" if e else "" for e in row]
        lines.append(" & ".join(cells) + " \\\\")
    lines.append("\\hline")
    lines.append("\\end{tabular}")
    lines.append("\\end{center}")
    return "\n".join(lines)


def main():
    with open("certificates/certificates.json") as f:
        data = json.load(f)

    out = []
    out.append("% Auto-generated verbatim exact rational SOS certificates from certificates/certificates.json")
    out.append("\\appendix")
    out.append("\\section{Complete Exact Rational SOS Certificates}\\label{app:certificates}")
    out.append(
        "This appendix prints every exact rational certificate verified by our zero-float Rust checker "
        "and pure-kernel Lean~4 formalization. For every symmetric Gram matrix $Q = Q^T$, we list all "
        "nonzero upper-triangular entries $Q_{ij} = Q_{ji}$ ($1 \\le i \\le j \\le m$) verbatim in lowest "
        "terms (for the $3 \\times 3$ matrices of Model~1B we display the full matrix directly). "
        "In all 15 cases, the polynomial identity $P_{\\mathrm{cert}}(x,y,z) = v(x,y,z)^T Q v(x,y,z)$ "
        "holds identically in $\\mathbb{Q}[x,y,z]$ and $Q \\succ 0$ on the stated reduced basis $v$."
    )

    # --- Model 1A ---
    out.append("\\subsection{Model 1A: 1D Discrete Swift--Hohenberg (\\texorpdfstring{$c=3, \\gamma=1$}{c=3, gamma=1})}\\label{app:sh1d}")
    out.append(
        "Here $x=u_{j-1}$, $y=u_j$, $z=u_{j+1}$, and the certified local identity is "
        "$e_{\\mathrm{1D}}(x,y,z) - E_{\\mathrm{LB}} - (T(x,y) - T(y,z)) = v(x,y,z)^T Q v(x,y,z)$."
    )
    for cert in data["sh1d"]:
        r_str = fmt_frac(cert["r"], inline=True)
        e_str = fmt_frac(cert["E_LB"], inline=True)
        m = len(cert["Q"])
        basis_strs = [fmt_poly3(bp) for bp in cert["basis_polys"]]
        t_str = fmt_poly2(cert["t_monos"], cert["t_coeffs"], "a", "b")
        mode_tex = cert['mode'].replace('_', r'\_')
        out.append(f"\\paragraph{{1D SH, $r = {r_str}$, $E_{{\\mathrm{{LB}}}} = {e_str}$ ({m}$\\times${m} Gram matrix, mode \\texttt{{{mode_tex}}}).}}")
        out.append("\\noindent Basis $v(x,y,z) = (" + ",\\; \\allowbreak ".join(basis_strs) + ")^T$.")
        out.append("\\begin{align*}")
        out.append("T(a,b) &= " + t_str + ".")
        out.append("\\end{align*}")
        out.append(fmt_sym_matrix_table(cert["Q"], ncols=4))

    # --- Model 1B ---
    out.append("\\subsection{Model 1B: 2D Discrete Swift--Hohenberg on the Square Lattice (\\texorpdfstring{$c=4, \\gamma=1$}{c=4, gamma=1})}\\label{app:sh2d}")
    out.append(
        "Here $s = u_e+u_w+u_n+u_s$ and $u = u_c$. The exact decoupled Legendre-shift identity is "
        "$e_{\\mathrm{2D}}(u,s) + \\lambda(s - 4u) - E_{\\mathrm{LB}} = \\tfrac{1}{2}(s+\\lambda)^2 + "
        "[1, u, u^2] Q_{3\\times 3} [1, u, u^2]^T$."
    )
    for cert in data["sh2d"]:
        r_str = fmt_frac(cert["r"], inline=True)
        lam_str = fmt_frac(cert["lambda"], inline=True)
        e_str = fmt_frac(cert["E_LB"], inline=True)
        Q = cert["Q_3x3"]
        rows = []
        for row in Q:
            rows.append(" & ".join(fmt_frac(x, inline=False) for x in row))
        mat = "\\begin{pmatrix} " + " \\\\ ".join(rows) + " \\end{pmatrix}"
        out.append(f"\\paragraph{{2D SH, $r = {r_str}$, $\\lambda = {lam_str}$, $E_{{\\mathrm{{LB}}}} = {e_str}$.}}")
        out.append("\\[ Q_{3\\times 3} = " + mat + ". \\]")

    # --- Model 2 ---
    out.append("\\subsection{Model 2: Discrete \\texorpdfstring{$\\phi^4$}{phi4} Kink / Polynomial Frenkel--Kontorova Lattice}\\label{app:kink}")
    out.append(
        "Here $x=u_j$, $y=u_{j+1}$, $z=u_{j+2}$, and the 3-site discrete Bogomol'nyi SOS identity is "
        "$\\frac{\\kappa}{4}(y-x)^2 + \\frac{\\kappa}{4}(z-y)^2 + \\frac{1}{12}((x^2-1)^2+(y^2-1)^2+(z^2-1)^2) "
        "- (W(y,z)-W(x,y)) = v(x,y,z)^T Q v(x,y,z)$, with odd cubic superpotential $W$ satisfying "
        "$2W(1,1) = E_{\\mathrm{LB}}$."
    )
    # Print shared facial-reduced 8-element basis once
    k0_basis = [fmt_poly3(bp) for bp in data["phi4_kink"][0]["basis_polys"]]
    out.append("\\noindent Shared facial-reduced basis vanishing on $\\{\\pm(1,1,1)\\}$:")
    out.append("\\[ v(x,y,z) = (" + ",\\; ".join(k0_basis) + ")^T. \\]")
    for cert in data["phi4_kink"]:
        k_str = fmt_frac(cert["kappa"], inline=True)
        e_str = fmt_frac(cert["E_LB"], inline=True)
        w_str = fmt_poly2(cert["w_monos"], cert["w_coeffs"], "a", "b")
        out.append(f"\\paragraph{{Discrete $\\phi^4$ kink, $\\kappa = {k_str}$, $E_{{\\mathrm{{LB}}}} = {e_str}$ (8$\\times$8 Gram matrix).}}")
        out.append("\\begin{align*}")
        out.append("W(a,b) &= " + w_str + ".")
        out.append("\\end{align*}")
        out.append(fmt_sym_matrix_table(cert["Q"], ncols=4))

    with open("appendix_certificates.tex", "w") as f:
        f.write("\n".join(out) + "\n")
    print("Wrote appendix_certificates.tex successfully.")


if __name__ == "__main__":
    main()
