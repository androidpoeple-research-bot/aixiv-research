# Research Proposition: Quadratic-Lift Obstructions and Group-Structure Separation for Bi-Distinct Directed Terraces in Finite Abelian Groups

- **Date**: 2026-12-24
- **Branch**: `night/2026-12-24-bidistinct-abelian-terraces`
- **Category**: `math.CO` (cross-list `math.NT`, `math.GR`)
- **Origin**: D0 Original Conjecture & Obstruction-Lifting Architect (Wave 1 Blind Referee verdict: `PASS_WITH_FIXES`, novelty verified as of 2026-12-24).

## Main Theorems

1. **Theorem 1 (Universal Finite Abelian Obstruction)**:
   Let $(G, +)$ be a finite abelian group of order $n \ge 2$. A permutation $a = (a_0, \dots, a_{n-1})$ of $G$ is a **bi-distinct directed terrace** if both the $n-1$ consecutive differences $d_i = a_{i+1} - a_i$ and the $n-1$ consecutive sums $s_i = a_{i+1} + a_i$ ($0 \le i \le n-2$) are pairwise distinct in $G$. If $G$ admits a bi-distinct directed terrace, then:
   - **(1a) Unique-Involution & Zero-Missing-Sum Law**: After translating $a_i \mapsto a_i - a_0$, we have $a_0 = 0$, $a_{n-1} = \sum_{g \in G} g \neq 0$ (so $G$ has a unique element $t$ of order $2$), and $\{d_i\} = \{s_i\} = G \setminus \{0\}$.
   - **(1b) Sylow-2 Quadratic-Lift Obstruction**: $G$ cannot admit a surjective homomorphism $\varphi : G \to \mathbb{Z}_{2^e}$ ($e \ge 2$) with odd fiber $F$ and $\varphi(t) = 2^{e-1}$. Equivalently, the Sylow $2$-subgroup of $G$ must be $\mathbb{Z}_2$, i.e. $|G| \equiv 2 \pmod 4$ ($G \cong \mathbb{Z}_2 \times H$ with $|H|$ odd).
   - **(1c) Cyclic Sylow-3 Quadratic Obstruction**: $G$ cannot admit a surjective homomorphism $\varphi : G \to \mathbb{Z}_{3^r}$ ($r \ge 1$) with fiber $F$ ($3 \nmid F$) and $\varphi(t) = 0$. Equivalently, the Sylow $3$-subgroup of $G$ cannot be a non-trivial cyclic group $\mathbb{Z}_{3^r}$ ($r \ge 1$).

2. **Theorem 2 (Sharp Cyclic Mod-12 Dichotomy)**:
   For every integer $n \ge 2$, the cyclic group $\mathbb{Z}_n$ admits a bi-distinct directed terrace **only if** $n \equiv 2 \text{ or } 10 \pmod{12}$.

3. **Theorem 3 (Sharp Order-18 Group-Structure Separation & Exact Witnesses)**:
   - At order $n = 18$, $\mathbb{Z}_{18}$ admits **no** bi-distinct directed terrace (by Theorem 2), whereas the non-cyclic abelian group $\mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}_3$ (with mixed-radix encoding $x \mapsto (\lfloor x/9\rfloor \bmod 2, \lfloor x/3\rfloor \bmod 3, x \bmod 3)$) **does** admit one: `[0, 1, 3, 2, 6, 11, 5, 15, 10, 8, 14, 13, 16, 7, 17, 4, 12, 9]`.
   - Under the normalization $a_0 = 0$, exact counts in $\mathbb{Z}_n$ are: $n=2$ (`1`), $n=10$ (`8`), $n=14$ (`60`), and explicit kernel-verified witnesses exist for $\mathbb{Z}_{22}$ and $\mathbb{Z}_{26}$.

## Formalization & Verification Plan (Wave 2)
- **Lean 4.37.1 (`Init`-only, Tier A)**: 5 modules under `lean/AbTerrace/` + `AbTerrace.lean` + `Verify.lean` proving Theorems 1, 2, and 3 with zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
- **Rust Verifier**: Standalone `#![forbid(unsafe_code)]`, zero-float exact verifier certifying exhaustive counts for $n \le 14$, non-existence for $n \in \{3..9, 11, 12, 13, 15, 16\}$, witnesses for $\mathbb{Z}_{22}, \mathbb{Z}_{26}, \mathbb{Z}_2 \times \mathbb{Z}_3^2$, and 6/6 genuine live fault-injection negative tamper tests.
