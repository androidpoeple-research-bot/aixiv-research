# Wave 1 Locked Proposition

## Title
Exact Four-Regime Analytical Ground-State Energy Lower Bounds for the 2D Triangular-Lattice Spin-1/2 $J_1$–$J_2$ Heisenberg Antiferromagnet via Weighted 7-Site Centered Hexagons

## Model
On any periodic $L \times L$ triangular torus ($N = L^2$, $L \ge 4$ for $J_2 > 0$, $L \ge 3$ for $J_2 = 0$):
$$H_{\mathrm{tri}}(J_1, J_2) = J_1 \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j + J_2 \sum_{\langle\langle i,j \rangle\rangle} \mathbf{S}_i \cdot \mathbf{S}_j, \quad J_1 = 1,\; j_2 = J_2/J_1 \ge 0.$$

## Core Decomposition
Each vertex $v$ hosts a 7-site centered hexagon $C_v$ (center $0$, cyclic rim $1,\dots,6$) with spoke weight $a \ge 0$, rim NN weight $b > 0$, and rim NNN weight $c_2 = j_2(a+b)$:
$$\sum_{v \in \Lambda} H_{\mathrm{hex}}(v; a, b, c_2) = 2(a+b)\, H_{\mathrm{tri}}(1, j_2).$$
With $u = b/(a+b) \in (0,1]$, the exact $SU(2)$ Casimir reduction $[\mathbf{S}_0 \cdot \mathbf{S}_{\mathrm{rim}}, H_{\mathrm{rim}}] = 0$ yields:
$$e_0(j_2) \ge \max_{u \in (0,1]} \min\big(f_0(u;j_2),\, f_1(u;j_2),\, f_2(u;j_2),\, f_3(u;j_2)\big)$$
where:
- $f_0(u;j_2) = \min\!\left(-\frac{u}{2} - \frac{1}{4}\sqrt{13u^2 - 18 j_2 u + 9 j_2^2},\; -\frac{3}{4}(u + j_2)\right)$
- $f_1(u;j_2) = -\frac{1}{2} - \frac{1}{4}\sqrt{5u^2 - 10 j_2 u + 9 j_2^2}$
- $f_2(u;j_2) = \min\!\left(-\frac{3}{4} + \frac{1}{2}u + \frac{3}{4}j_2,\; -\frac{3}{4} + \frac{3}{4}u\right)$
- $f_3(u;j_2) = -1 + \frac{7}{4}u + \frac{3}{4}j_2$.

## Exact Four-Regime Theorem
1. **Regime I** ($0 \le j_2 \le j_{2,a} = \frac{9 - 2\sqrt{6}}{57} \approx 0.071948$, 120° Néel region):
   $u_I^*(j_2) = 11 j_2 - 2 + \sqrt{121 j_2^2 - 50 j_2 + 5}$, $e_{\mathrm{LB}}(j_2) = -\frac{3}{4} + \frac{1}{2}u_I^*(j_2) + \frac{3}{4}j_2$.
   At $j_2 = 0$: $e_{\mathrm{LB}}(0) = -\frac{7 - 2\sqrt{5}}{4} \approx -0.631966$ (strictly sharpening Anderson $-0.75$ and Majumdar–Shastry 1976 fixed-$a/b=2$ bound $-0.68634$).
2. **Regime II** ($j_{2,a} \le j_2 \le \frac{1}{5}$, quantum spin-liquid window):
   $u_{II}^*(j_2) = \frac{3 - 5 j_2 - \sqrt{61 j_2^2 - 30 j_2 + 5}}{4}$, $e_{\mathrm{LB}}(j_2) = -\frac{3}{4}(1 - u_{II}^*(j_2))$.
   Strict interior frustration peak at $j_{2,\mathrm{peak}} = \frac{45 - 10\sqrt{5}}{183} \approx 0.123712$ with $e_{\mathrm{LB}}(j_{2,\mathrm{peak}}) = -\frac{51 + 9\sqrt{5}}{122} \approx -0.582989$; at $j_2 = 1/8$: $e_{\mathrm{LB}}(1/8) = -\frac{39 + 3\sqrt{141}}{128} \approx -0.582992$ (vs Anderson $-0.843750$, gain $+0.260758$).
3. **Regime III** ($\frac{1}{5} \le j_2 \le \frac{1}{2}$, stripe region):
   Unconstrained $S_{\mathrm{rim}}=1$ maximum at $u_{III}^*(j_2) = j_2$, giving the exact linear law:
   $$e_0(j_2) \ge -\frac{1 + j_2}{2}.$$
4. **Regime IV** ($j_2 \ge \frac{1}{2}$, large-$J_2$ region):
   $S_{\mathrm{rim}}=0 \leftrightarrow 1$ crossing at $u_{IV}^*(j_2) = \frac{3 - 7 j_2 + \sqrt{49 j_2^2 - 30 j_2 + 5}}{2}$, $e_{\mathrm{LB}}(j_2) = -\frac{3}{4}(u_{IV}^*(j_2) + j_2)$, with exact asymptote $-\frac{3}{4}j_2 - \frac{9}{28} + O(1/j_2)$ as $j_2 \to \infty$.

## Wave 2 Deliverables
- Zero-float `#![forbid(unsafe_code)]` Rust verifier + negative tamper tests.
- Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, `0 custom axioms`): torus edge-covering ($L \ge 4$), exact 6-site $D_6$-block spectral proofs for ALL $c_2 \ge 0$, four-regime algebraic theorem, and exact analytical variational upper bounds (120°, stripe, dimer).
