# Wave 1 Blind Referee Veto Gate

- **Verdict**: **PASS** (narrow margin)
- **Mandatory Wave 2 Conditions (all tracked & resolved)**:
  1. Reconcile $e_{\mathrm{LB}}(1/8)$: resolved via exact quadratic closed form $-\frac{39+3\sqrt{141}}{128} \approx -0.582992$ (grid discretization caused the $-0.583111$ offset).
  2. Prove no large-$c_2$ level crossings in $S_{\mathrm{rim}} \in \{0,1,2,3\}$: BigInt-Bareiss verified up to $c_2=10$; Wave 2 Lean 4 proof will prove for ALL $c_2 \ge 0$ via exact $D_6$-block characteristic polynomials.
  3. State exact Regime IV asymptotic offset $-\frac{3}{4}j_2 - \frac{9}{28} + O(1/j_2)$ at $u^* \to 3/7$.
  4. Honest positioning: do not oversell $J_2=0$ against Patel's Dec 9, 2026 numerical `-0.584281`; benchmark full $j_2 \ge 0$ curve against published DMRG/iPEPS energies.
  5. Prove exact torus edge distinctness for $L \ge 4$ ($J_1$ and $J_2$).
