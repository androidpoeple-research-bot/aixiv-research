# Proposition: Exact Goodness Threshold and Arbitrarily Large Odd-Girth / Chromatic-Number Separation in Doubly Iterated Generalized Mycielskians

## Problem Origin & Literature Anchor
- **Primary Source**: Nóra Almási and Gábor Simonyi, *Alternating odd cycles and orientations of Kneser-like graphs*, `arXiv:2508.18487v1` (25 Aug 2025).
- **Recent Follow-Up**: Tejasvi Singh Tomar, *On questions of Almási and Simonyi about alternating odd cycles in Kneser-like graphs*, `hexagon:2612.05181v1` (21 Dec 2026) — resolves Kneser/Schrijver questions via parity-sign orientations; does not study doubly iterated generalized Mycielskians.
- **Prior Repository Foundation**:
  - `2026-12-mycielskian-alternating-odd-cycles` (`aiXiv:2612.09079`): single-step Mycielskians.
  - `2026-12-iterated-mycielskian-separation` (`aiXiv:2612.09082`): $M_2(M_3(C_5))$ separates goodness from 1-mono-2-colorability at odd girth 5.
  - `2026-12-double-mycielskian-classification` (local repository preprint, `origin/main` `887d0f3`): proves that for all $r \ge 1$ and $r_1 \ge r$, $M_r(M_{r_1}(C_{2r+1}))$ is 1-mono-2-colorable if and only if $r_1 \ge 2r$.

## Formal Theorems (Target Deliverables)
Let $G_{r, r_1} := M_r(M_{r_1}(C_{2r+1}))$, whose odd girth is $2r+1$ whenever $r_1 \ge r \ge 1$. A finite simple graph $G$ of odd girth $g = 2r+1$ is **good** (`IsGoodAt G (2r+1)`) if it admits an orientation $D$ in which every closed walk of length $2r+1$ (equivalently, every shortest odd cycle) has exact transition count (number of adjacent edge pairs with matching traversal direction, i.e., `transCount D w`) equal to $1$. It is **1-mono-2-colorable** (`IsOneMonoAt G (2r+1)`) if it admits a 2-coloring $\chi : V(G) \to \mathrm{Bool}$ in which every closed $(2r+1)$-walk has exact monochromatic edge count $1$.

1. **Theorem 1 (Universal All-$r$ Peak-Source Staircase Orientation at $r_1 = 2r - 1$)**:
   For every integer $r \ge 2$, the graph $G_{r, 2r-1} = M_r(M_{2r-1}(C_{2r+1}))$ is **good** at odd girth $2r+1$.
   *Explicit witness $\vec{D}_r$*: Start from the 2D staircase-wedge coloring $\chi_{r, 2r-1}$ supported on $a + b \le 2r - 2$, $b \le v \le 2r - 2 - b$, $v \equiv b \pmod 2$, with $\chi(b, a, v) = f(b, a, v) \oplus ((r - b) \bmod 2)$, $\chi(b, \omega_1) = (r - b) \bmod 2$, $\chi(\omega_2) = 0$. Orient every bichromatic edge of $\chi_{r, 2r-1}$ from color $0$ to color $1$; orient every monochromatic edge incident to the unique peak vertex $v_{\mathrm{peak}} = (r-1, r, r-1)$ **outward** from $v_{\mathrm{peak}}$; orient all remaining monochromatic edges arbitrarily.
   *Proof sketch*: Type II walks (visiting $\omega_2$) have `monoCount = 1` under $\chi_{r, 2r-1}$, hence `transCount = 1` under $\vec{D}_r$ regardless of how monochromatic edges are oriented. Type I walks (avoiding $\omega_2$) cannot visit $\omega_1$ (since $2(2r-1)+1 = 4r-1 > 2r+1$ for $r \ge 2$) and satisfy $a + b \le 2r - 1$ with equality iff $(b, a, v) = v_{\mathrm{peak}}$ (in the wedge); hence $\chi_{r, 2r-1}$ differs from the lifted single-step coloring $\psi = \mathrm{singleChi}_r \circ \pi$ on Type I vertices *only* at $v_{\mathrm{peak}}$, where $\psi(v_{\mathrm{peak}}) = 0$ and every Type I neighbor $u$ of $v_{\mathrm{peak}}$ has $\psi(u) = 1$. Thus $\vec{D}_r$ agrees edge-for-edge on all Type I walks with the orientation induced by the 1-mono-2-coloring $\psi$, giving `transCount D_r w = 1` identically.

2. **Theorem 2 (Arbitrarily Large Odd-Girth and Chromatic-Number Separation)**:
   For every $r \ge 2$, $G_{r, 2r-1}$ is good at odd girth $2r+1$ yet not 1-mono-2-colorable. Moreover, for any finite sequence $r_3, \dots, r_t > r$, the iterated generalized Mycielskian $M_{r_t}(\cdots M_{r_3}(G_{r, 2r-1})\cdots)$ preserves odd girth $2r+1$, goodness, and non-1-mono-2-colorability (all formalized in pure-kernel `Init`-only Lean 4), while Stiebitz's theorem (1985; Gyárfás–Jensen–Stiebitz 2004) guarantees chromatic number $\chi \ge t + 2 \to \infty$. Thus goodness strictly separates from 1-mono-2-colorability at simultaneously arbitrarily large odd girth and arbitrarily large chromatic number.

3. **Theorem 3 (Refutation of $r_1^{\mathrm{good}}(r) = r+1$ and Exact $r=3$ Goodness Threshold)**:
   For $r = 2$ ($M_2(M_2(C_5))$) and $r = 3$ ($M_3(M_3(C_7))$ and $M_3(M_4(C_7))$), the graphs are **not good** at their odd girth $2r+1$. Combined with Theorem 1 and the $r = 1$ case $M_1(M_1(C_3)) \cong K_5$, the exact goodness threshold satisfies
   $$r_1^{\mathrm{good}}(r) = 2r - 1 \quad \text{for } r \in \{1, 2, 3\},$$
   refuting the linear-offset hypothesis $r_1^{\mathrm{good}}(r) = r + 1$ and sharpening the open problem to the constant-gap conjecture $r_1^{\mathrm{good}}(r) = 2r - 1$ for all $r \ge 1$ (gap $1$ below the 1-mono-2-colorability threshold $r_1^{\mathrm{1m2c}}(r) = 2r$).

## Verification & Formalization Plan (D3 Tier: `TIER_A_INIT_STD`)
- **Lean 4.37.1 (`Init`-only, 0 Mathlib, 0 `sorry`, 0 `native_decide`)**:
  - Universal all-$r$ proof of Theorem 1 (`PeakSourceOrientation.lean`).
  - Universal all-$r$ proof of Theorem 2 (`SeparationLift.lean`, including non-1-mono-2-colorability and super-girth lift preserving odd girth, goodness, and non-1-mono-2-colorability).
  - Kernel-checked DPLL refutation certificates (`UnsatRefutation.lean`) proving `¬ IsGoodAt (M_2(M_2(C_5))) 5`, `¬ IsGoodAt (M_3(M_3(C_7))) 7`, and `¬ IsGoodAt (M_3(M_4(C_7))) 7` with verified cycle membership against `mycAdj`.
- **Rust Verifier (`#![forbid(unsafe_code)]`, zero floats, `-D warnings`)**:
  - Exhaustive verification of $\vec{D}_r$ across all 611 5-cycles ($r=2$), 20,889 7-cycles ($r=3$), and 602,755 9-cycles ($r=4$) under both arbitrary-mono-edge polarities.
  - Compact DPLL refutation-tree generation and independent verification for $M_2(M_2(C_5))$, $M_3(M_3(C_7))$, and $M_3(M_4(C_7))$.
  - 6 live fault-injection negative tamper tests.
