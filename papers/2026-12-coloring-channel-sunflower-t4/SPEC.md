# Wave 1 Research Specification: Settling the $t=4$ Uniform Sunflower Conjecture for Coloring Channels (`arXiv:2612.27023v1`, Conjecture VII.14)

- **Slug**: `2026-12-coloring-channel-sunflower-t4`
- **Branch**: `night/2026-12-21-coloring-channel-sunflower-t4`
- **Mode**: `CAMPAIGN` (Multi-night Campaign Blueprint; Wave 1 complete, Wave 2 closes Pillar 4 + Tier A Lean 4 + EN/ZH PDFs)
- **Target Primary Paper**: Bariffi, Cohen, Wachter-Zeh, and Yaakobi, *Capacity and Reconstructibility of Coloring Channels*, `arXiv:2612.27023v1` (`cs.IT`, Dec 16, 2026), `https://arxiv.org/html/2612.27023v1`.
- **Related Prior Work**: Yu & Schwartz (`arXiv:2604.08234`, Apr 2026) on Cartier–Foata trace monoids / Shearer's Lovász Local Lemma threshold for coloring channels.
- **Formalization Routing (D3)**: **Tier A (`Init`/`Std` only, zero Mathlib)** for the elementary algebraic core (Pillar 1 rational bound, Pillar 2 nested-chain positivity induction, Pillar 3 exact algebraic Taylor remainder on $B_\epsilon$, and $t=6, c=3$ exact Möbius–Descartes replay). For Pillar 4, Tier A reflection replay if Wave 2 collapses the certificate below $\sim 50\text{k}$ boxes; otherwise explicit **Tier A core + independently replayable zero-float Rust outer table** (strictly disclosed, zero hidden axioms, zero `native_decide`, zero `sorry`).

## 1. Exact Problem Statement & Scope Caveat

For integers $t \ge 2$ and $c \ge 2$, a coloring-channel profile $\mathbf{I}$ on $t$ symbols with $c$ colors per symbol induces an independence polynomial $P_{\mathbf{I}}(z)$ whose smallest positive real root $\rho(\mathbf{I}) = 1/\Theta(\mathbf{I})$ determines the zero-error capacity rate via Shearer's threshold (in the unfixed-alphabet / coloring-channel formulation of Section II & VII of `arXiv:2612.27023v1`; Wave 2 must state the Section II unfixed-$q$ vs. fixed-$q=20$ distinction verbatim so theorem scope is never overstated).

**Conjecture VII.14 (`arXiv:2612.27023v1`)**: For all $t \ge 2, c \ge 2$, $\Theta(t,c) = \Theta_{\mathrm{sun}}(t,c)$, and the set of optimal profiles $\mathcal{O}(t,c)$ consists *exclusively* of uniform sunflowers with core size $x \in X_{\mathrm{sun}}(t,c)$.

**Published Frontier (`arXiv:2612.27023v1`)**:
- Proved analytically: $t=2$, $t=3$ ($c \ge 3$, Theorem VII.10), $c=2$ (Theorem VII.13).
- Computer-certified: $t=4, c \le 10$ and $t=5, c \le 4$.
- **Open**: $t=4, c \ge 11$; $t=5, c \ge 5$; $t \ge 6, c \ge 3$.

## 2. Target Theorems

1. **Main Theorem (Infinite Family $t=4, \forall c \ge 2$)**: Conjecture VII.14 holds for $t=4$ and *every* integer $c \ge 2$ (both optimality and strict uniqueness of uniform sunflowers with core size in $X_{\mathrm{sun}}(4,c)$).
2. **Finite Frontier Advances ($t=5, 6$)**:
   - $t=5, c \in \{5, 6, 7\}$: exhaustively certified via 100% Möbius–Descartes zero-float integer positivity (`0` fallbacks, `0` ties, `0` counterexamples).
   - $t=6, c = 3$: first solved $t=6$ open case (`1,074` Möbius–Descartes certificates, `14ms`, directly Tier A Lean 4 replayable).

## 3. Four-Pillar Proof Architecture for $t=4, \forall c \ge 2$

Define the normalized cleared-denominator polynomial on the 11-dimensional simplex polytope $\Delta_4$:
$$N(\alpha,\zeta) = \prod_{j=1}^4 (1 - q_j \zeta) - \sum_{|J|\ge 2} \alpha_J \zeta \prod_{j \notin J} (1 - q_j \zeta) + \zeta^2 (\alpha_{12}\alpha_{34} + \alpha_{13}\alpha_{24} + \alpha_{14}\alpha_{23}).$$
Exact asymptotic constants ($u = 4^{1/3}$):
- $u = 4^{1/3} \in [1.587401051968, 1.587401051969]$,
- $x^*_4 = \frac{1}{4u - 3} \in [0.298542734585, 0.298542734587]$,
- $\zeta^*_4 = 1 - \frac{3}{4u} \in [0.527529606289, 0.527529606290]$.

| Pillar | Mathematical Statement | Wave 1 Status |
| :--- | :--- | :--- |
| **Pillar 1** | $\forall c \ge 21,\; \zeta_4(c) \le \zeta^*_4 + \frac{1}{5c^2} < \frac{66}{125} = 0.528$ | **PROVED** (`BigRat` exact algebra) |
| **Pillar 2** | Nested-chain positivity of $R_U(z_0) > 0$ implies $P_{\mathbf{I}}(z) > 0$ on $[0, z_0]$ | **PROVED** (10-line induction, Tier A) |
| **Pillar 3** | On $B_\epsilon = \{s_\perp \le 0.02, \alpha_{1234} \in [0.26, 0.34]\}$, all 10 transverse partials $\ge m_\perp = 0.012938 > 0$, giving $c_0 = 16 \le 20$ | **PROVED** (`i128` interval arithmetic) |
| **Pillar 4** | Global strict positivity of $N(\alpha, 66/125)$ and 15 subset polynomials on $\Delta_4 \setminus B_\epsilon$ | **IN PROGRESS** (Wave 2 primary target) |

Finite base $t=4, c \le 20$: $c \le 10$ known (`arXiv:2612.27023v1`), $c = 11 \dots 20$ exhaustively certified in Wave 1 (`37.38s`, zero-float Rust, 0 counterexamples, 0 ties).

## 4. Wave 2 Mandatory Acceptance Criteria (From Blind Referee Gate)

1. **Zero-Gap Pillar 4 Closure**: Close 100% of $\Delta_4 \setminus B_\epsilon$ with `0` remaining stack boxes, `0` atomic uncertified boxes, and `0` counterexamples. Use $S_4$ symmetry breaking, multilinear/monotonicity face collapse, Bernstein or centered-form enclosures, and regime splitting to collapse the certificate below `50,000` boxes (replacing the 5M-box naive B&B).
2. **Margin Discrepancy Audit**: Explicitly reconcile the Wave 1 face-margin figure (`+0.017238`) vs. 200k-sample minimum (`+0.007929`) and confirm strict uniqueness across both $B_\epsilon$ and $\Delta_4 \setminus B_\epsilon$.
3. **No `[Triviality Retreat]`**: Never silently downgrade "$t=4, \forall c \ge 2$" to finite $c \le 20$. If Pillar 4 cannot close, re-scope title/abstract explicitly or pivot to Candidate 2 (Half-Duplex).
4. **Tier A Lean 4 Axiom Cleanliness**: Formalize Pillars 1–3, $t=6, c=3$ (1,074 Möbius–Descartes certs), and Pillar 4 (if $<50\text{k}$ boxes; else honest Tier A core + Rust outer table) with `#print axioms` showing zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.
5. **Section II Scope Precision**: Accurately reflect the unfixed-alphabet vs. fixed-$q$ caveat from Section II of `arXiv:2612.27023v1`.
