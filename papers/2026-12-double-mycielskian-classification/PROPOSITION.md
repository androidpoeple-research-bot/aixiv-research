# Research Charter: Complete Classification of 1-Mono-2-Colorability for Doubly Iterated Generalized Mycielskians

- **Date Anchor**: 2026-12-24 (UTC+8)
- **Branch**: `night/2026-12-24-double-mycielskian-classification`
- **Primary Category**: `math.CO` (Combinatorics)
- **Primary Literature Anchor**:
  - Almási & Simonyi, *Alternating odd cycles in Kneser-like graphs* (`arXiv:2508.18487v1`, 2025), Questions 4 & 5.
  - M. Su, *Universal Wedge 2-Coloring and Alternating Shortest Odd Cycles in Generalized Mycielskians of Odd Cycles* (`aiXiv:2612.09079`, Dec 23, 2026).
  - M. Su, *Non-Critical Dichotomy, Iterated Classical Mycielskians, and Infinite Triangle-Free Separation of Alternating Odd Cycles from 1-Mono-2-Colorability* (`aiXiv:2612.09082`, Dec 23, 2026).
- **Target Backlog Seed**: `SEED-04` (Critical-Boundary Phase Classification of Iterated Generalized Mycielskians).
- **Formalization Tier**: `TIER_A_INIT_STD` (Lean 4.37.1, `Init` only, 0 Mathlib, 0 `sorry`, 0 `admit`, 0 `native_decide`).

## Main Theorems

1. **Theorem 1 (Universal Sub-Girth Double-Mycielskian Theorem)**:
   For every $r \ge 1$ and every finite simple graph $H$ with $E(H) \neq \emptyset$ and $g_{\mathrm{odd}}(H) > 2r + 1$ (including all non-empty bipartite graphs and all odd cycles $C_{2k+1}$ with $k > r$), the doubly iterated generalized Mycielskian $M_r(M_r(H))$ has odd girth $2r + 1$ and is $1$-mono-$2$-colorable (hence good), witnessed by the explicit height-parity coloring
   $$\chi(b, (a, v)) = \max(a, b) \bmod 2, \qquad \chi(b, \omega_1) = \chi(\omega_2) = r \bmod 2.$$
   Moreover, $t = 2$ is sharp: $M_r^{(3)}(K_2) \cong M_r(M_r(C_{2r+1}))$ is not $1$-mono-$2$-colorable for any $r \ge 1$.

2. **Theorem 2 (Exact Critical-Boundary Threshold Theorem)**:
   For every $r \ge 1$ and every $r_1 \ge r$, the graph $M_r(M_{r_1}(C_{2r+1}))$ has odd girth $2r + 1$ and is $1$-mono-$2$-colorable **if and only if** $r_1 \ge 2r$:
   - *Sufficiency ($r_1 \ge 2r$)*: Witnessed by the closed-form 2D Staircase-Wedge coloring $\chi_{r, r_1}(b, (a, v)) = (f(b, a, v) \oplus (r - b)) \bmod 2$, $\chi_{r, r_1}(b, \omega_1) = (r - b) \bmod 2$, $\chi_{r, r_1}(\omega_2) = 0$, where $f(b, a, v) = 1 \iff a + b \le r_1 - 1 \land b \le v \le 2r - 2 - b \land v \equiv b \pmod 2$.
   - *Necessity ($r \le r_1 \le 2r - 1$)*: For $r = 1, r_1 = 1$, $M_1(M_1(C_3)) \cong K_5$ fails by pigeonhole. For $r \ge 2$, Type II apex-leg monotonicity forces $S = \{x : f(0, x) = 1\}$ to be an independent set in $H = M_{r_1}(C_{2r+1})$, forces $f(r - 1, (a_{\text{peak}}, r - 1)) = 0$ for $a_{\text{peak}} = r_1 - r + 1$ (if $f(0, \omega_1) = 0$) or $a_{\text{peak}} = r_1 - r$ (if $f(0, \omega_1) = 1$), and contradicts an explicit Type I $(2r+1)$-cycle climbing through $(0, (0, 2r-1))-(0, (0, 2r))$ to $(r - 1, (a_{\text{peak}}, r - 1))$.

3. **Corollary 3 (Complete Classification of 1-Mono-2-Colorability for All Doubly Iterated Generalized Mycielskians of Odd Cycles)**:
   For all positive integers $r_1, r_2, k \ge 1$, the graph $M_{r_2}(M_{r_1}(C_{2k+1}))$ is $1$-mono-$2$-colorable **if and only if**
   $$\neg\bigl(r_2 = k \;\wedge\; k \le r_1 \le 2k - 1\bigr).$$
   Combined with Stiebitz's theorem on the chromatic number of generalized Mycielskians, both $M_r(M_{r_1}(C_{2r+1}))$ ($r_1 \ge 2r$) and $M_r(M_r(C_{2k+1}))$ ($k > r$) provide new infinite families of good graphs with arbitrarily large odd girth and chromatic number $\ge 5$.
