#!/usr/bin/env python3
"""Generate publication-quality vector figure `fig_bounds.pdf` summarizing certified bounds."""

import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from fractions import Fraction


def to_f(pair):
    return float(Fraction(int(pair[0]), int(pair[1])))


def main():
    with open("certificates/certificates.json") as f:
        data = json.load(f)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(1, 3, figsize=(11.2, 3.4), constrained_layout=True)

    # Panel A: 1D Discrete Swift-Hohenberg
    ax = axes[0]
    r1 = [to_f(c["r"]) for c in data["sh1d"]]
    lb1 = [to_f(c["E_LB"]) for c in data["sh1d"]]
    ub1 = [to_f(c["upper_bound"]["E_UB"]) for c in data["sh1d"]]
    ax.plot(r1, ub1, "o-", color="#1f5aa6", lw=1.6, ms=5.5, label=r"Upper bound $E_{\mathrm{UB}}$ (periodic)")
    ax.plot(r1, lb1, "s--", color="#c63928", lw=1.4, ms=5.0, mfc="white", label=r"Certified SOS $E_{\mathrm{LB}}$")
    ax.fill_between(r1, lb1, ub1, color="#d9e6f5", alpha=0.6)
    ax.annotate("Exact 0-gap\n$(2,-1,-1)$", xy=(2.0, -7/6), xytext=(0.85, -1.08),
                fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"))
    ax.annotate("Exact 0-gap\n$u\\equiv 0$", xy=(-0.2, 0.0), xytext=(0.05, -0.22),
                fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"))
    ax.set_xlabel(r"Control parameter $r$")
    ax.set_ylabel(r"Energy density $E/N$")
    ax.set_title("(a) 1D Swift--Hohenberg ($c=3$)")
    ax.legend(frameon=False, loc="lower left")
    ax.grid(True, ls=":", alpha=0.4)

    # Panel B: 2D Discrete Swift-Hohenberg
    ax = axes[1]
    r2 = [to_f(c["r"]) for c in data["sh2d"]]
    lb2 = [to_f(c["E_LB"]) for c in data["sh2d"]]
    ub2 = [to_f(c["upper_bound"]["E_UB"]) for c in data["sh2d"]]
    ax.plot(r2, ub2, "o-", color="#1f5aa6", lw=1.6, ms=5.5, label=r"Upper bound $E_{\mathrm{UB}}$")
    ax.plot(r2, lb2, "s--", color="#c63928", lw=1.4, ms=5.0, mfc="white", label=r"Certified SOS $E_{\mathrm{LB}}$")
    ax.fill_between(r2, lb2, ub2, color="#d9e6f5", alpha=0.6)
    ax.annotate("4x4 dimer-spot", xy=(0.5, -0.119), xytext=(0.7, -0.95),
                fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"))
    ax.annotate("2x1 stripe", xy=(2.0, -1.108), xytext=(2.15, -2.1),
                fontsize=7.8, arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"))
    ax.set_xlabel(r"Control parameter $r$")
    ax.set_ylabel(r"Energy density $E/(N_x N_y)$")
    ax.set_title("(b) 2D Swift--Hohenberg ($c=4$)")
    ax.legend(frameon=False, loc="lower left")
    ax.grid(True, ls=":", alpha=0.4)

    # Panel C: Discrete phi^4 Kink
    ax = axes[2]
    kap = [to_f(c["kappa"]) for c in data["phi4_kink"]]
    lbk = [to_f(c["E_LB"]) for c in data["phi4_kink"]]
    ebond = [c["upper_bound"]["E_bond_float"] for c in data["phi4_kink"]]
    esite = [c["upper_bound"]["E_site_float"] for c in data["phi4_kink"]]
    econt = [c["upper_bound"]["E_continuum_float"] for c in data["phi4_kink"]]
    ksmooth = np.linspace(0.22, 4.1, 200)
    ax.plot(ksmooth, (4.0 / 3.0) * np.sqrt(ksmooth / 2.0), ":", color="#555555", lw=1.3,
            label=r"Continuum $\frac{4}{3}\sqrt{\kappa/2}$")
    ax.plot(kap, esite, "^-", color="#2b8a3e", lw=1.2, ms=4.8, label=r"Site-centered $E_{\mathrm{site}}$")
    ax.plot(kap, ebond, "o-", color="#1f5aa6", lw=1.5, ms=5.0, label=r"Bond-centered $E_{\mathrm{bond}}$")
    ax.plot(kap, lbk, "s--", color="#c63928", lw=1.4, ms=4.8, mfc="white", label=r"Certified SOS $E_{\mathrm{LB}}$")
    ax.fill_between(kap, lbk, ebond, color="#d9e6f5", alpha=0.55)
    ax.set_xlabel(r"Lattice coupling $\kappa$")
    ax.set_ylabel(r"Kink energy $H_{\phi^4}$")
    ax.set_title(r"(c) Discrete $\phi^4$ Kink (Bogomol'nyi SOS)")
    ax.legend(frameon=False, loc="lower right")
    ax.grid(True, ls=":", alpha=0.4)

    fig.savefig("fig_bounds.pdf", bbox_inches="tight")
    print("Wrote fig_bounds.pdf successfully.")


if __name__ == "__main__":
    main()
