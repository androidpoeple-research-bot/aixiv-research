# Research Proposition: Complete Arithmetic Classification of Weight-5 Orthogonal Binary Circulants via $K_5$ Edge-Pairing Obstructions

- **Date**: 2026-12-27
- **Branch**: `night/2026-12-27-weight5-orth-circulants`
- **Category**: `math.CO` (Combinatorics / Discrete Algebra & Coding Theory)
- **Origin**: D0 Original Discovery (Wave 1, `2026-12-27`), anchored to MacWilliams (*J. Combin. Theory Ser. A* **10** (1971), 1–17) on orthogonal circulants over finite fields, binary circulant lift structure in quantum LDPC codes (`arXiv:2612.13664`), and low-weight circulant constructions in QC-LDGM codes (`arXiv:1309.1286`, `arXiv:1801.06736`).
- **Wave 1 Blind Referee & D3 Router**: `APPROVE`, `TIER_A_INIT_STD` (pure `Init` Lean 4.37.1, zero Mathlib).

## Definitions

For an integer $n \ge 1$, a polynomial $f(x) = \sum_{s \in S} x^s \in \mathbb{F}_2[x]/(x^n - 1)$ with support $S \subseteq \mathbb{Z}/n\mathbb{Z}$ and Hamming weight $w = |S|$ is **orthogonal** if $f(x) f(x^{-1}) = 1$ in $\mathbb{F}_2[x]/(x^n - 1)$ (equivalently, its $n \times n$ binary circulant matrix $C$ satisfies $C C^\top = I_n$ over $\mathbb{F}_2$). Equivalently:
1. $w = |S|$ is odd (so the constant term $w \equiv 1 \pmod 2$), and
2. every nonzero cyclic difference $d \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$ occurs with **even** multiplicity among the $w(w - 1)$ ordered pairs $(x, y) \in S \times S$ ($x \neq y$).

## Main Theorems (All Unconditional for Every $n \ge 1$)

1. **Theorem 1 (Odd-$n$ Weight-Mod-4 Parity Obstruction)**:
   For every odd $n \ge 1$ and every orthogonal binary circulant $f \in \mathbb{F}_2[x]/(x^n - 1)$, $\operatorname{wt}(f) \equiv 1 \pmod 4$. In particular, no weight-$3$ orthogonal binary circulant exists for any odd $n$.

2. **Theorem 2 (Complete Exact Classification of Weight-5 Orthogonal Binary Circulants for All Odd $n$)**:
   For an odd integer $n \ge 1$, a weight-$5$ orthogonal binary circulant $f \in \mathbb{F}_2[x]/(x^n - 1)$ exists **if and only if**
   $$(3 \mid n \text{ and } n \ge 9) \quad \text{or} \quad 11 \mid n.$$
   - *Sufficiency*: Lifted coset family $\{0, n/3, 2n/3, 1, 1 + n/3\}$ for $3 \mid n$ ($n \ge 9$), and lifted $(11, 5, 2)$ Paley quadratic-residue difference set $\{0, m, 2m, 4m, 7m\}$ ($m = n/11$) for $11 \mid n$.
   - *Necessity (Sharp $K_5$ Edge-Pairing Certificate)*: Every odd-$n$ weight-$5$ orthogonal support induces a partition of the $10$ edges of $K_5$ into $5$ difference-matched pairs $x_a - x_b \equiv \pm(x_c - x_d) \pmod n$. Modulo $S_5$ vertex relabelling, there are exactly $15$ edge-pairing orbits and (after eliminating adjacent-edge `$+$` collisions) exactly $96$ sign-reduced linear systems. Every one of the $96$ systems admits an explicit integer linear combination $c \in \mathbb{Z}^5$ yielding $k(x_u - x_v) \equiv 0 \pmod n$ for some distinct $u \neq v$ with $k \in \{1, 2, 3, 11\}$ (specifically $73$ with $k=1$, $20$ with $k=2$, $2$ with $k=3$, and $1$ unique system with $k=11$ corresponding to the Paley $(11,5,2)$ difference set). Whenever $\gcd(n, 66) = 1$, this forces $x_u \equiv x_v \pmod n$, contradicting $|S| = 5$; and $|S| = 5 > 3$ rules out $n = 3$.

3. **Theorem 3 (Complete Classification for All Even $n$ & Unified Characterization)**:
   For an even integer $n \ge 2$, a weight-$5$ orthogonal binary circulant exists **if and only if** $n \ge 6$, witnessed by $\{0, 1, 2, 3, 4\}$ for $n = 6$ and $\{0, 1, 2, n/2, n/2 + 2\}$ for $n = 2m \ge 8$. Combining Theorems 2 and 3 gives the complete arithmetic characterization across all $n \ge 1$:
   $$\exists \text{ weight-5 orthogonal } f \in \mathbb{F}_2[x]/(x^n - 1) \iff (2 \mid n \land n \ge 6) \lor (3 \mid n \land n \ge 9) \lor (11 \mid n).$$
