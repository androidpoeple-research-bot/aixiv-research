# Wave 1 Frontier Novelty & Killed Leads Log

## Checked Prior Art
- **Anderson (1951)**: Elementary triangle bound $e_0(j_2) \ge -\frac{3}{4}(1+j_2)$.
- **Majumdar & Shastry (1976)**, *Philos. Mag.* 33(4), 685–687: 7-site centered hexagon on triangular lattice at $J_2=0$ with FIXED spoke-to-rim ratio $a/b=2$, giving $e_0(0) \ge -0.68634$ (plus numerical XXZ table).
- **Kull et al. (2024)**, *Phys. Rev. X* 14, 021008: Numerical SDP lower bounds for local Hamiltonians.
- **Kránitz & Penc (Jan 2026)**, arXiv:2601.07800: Weighted 7-site hourglass Anderson-type analytical bounds for the **pyrochlore** $J_1$–$J_2$–$J_{3b}$ Heisenberg antiferromagnet.
- **Patel / avonlabs (Dec 9, 2026)**: Numerical rational SDP/hyperlattice enclosure $-0.584281 < e_0^\triangle < -0.5350541$ for the pure $J_1$ ($J_2=0$) triangular lattice. Explicitly cited; our contribution is NOT a sharper $J_2=0$ numerical record, but the exact four-regime closed-form analytical curve over all $j_2 \ge 0$ plus pure-kernel Lean 4 formalization.
- **aiXiv**: Checked `aixiv recent`, `aixiv problems`, and targeted `aixiv search` queries; zero quantum triangular $J_1$–$J_2$ Heisenberg lower-bound papers exist (`2612.03473` is classical SOS).

## Killed Leads (Test-Every-Idea Rust Probes)
1. Nested commutator $\|[A,[B,C]]\|_F^2 \le C \|A\|_F^2 \|B\|_F^2 \|C\|_F^2$: attained trivial ratio $4$ on $2\times 2$ Paulis.
2. 5-site Knabe ring threshold $(3-\sqrt{5})/4$: published 4 days prior (Dec 16, 2026) at `tomdco.com/research/quantum-spin-chain-gap-threshold`.
3. 2D Kagome 5-site bowtie: exact Bareiss gave $-0.5000$, matching Anderson triangle bound.
4. 2D Triangular 4-site diamond & 6-site big triangle: exact Jacobi gave $-0.7500$, matching Anderson triangle bound.
