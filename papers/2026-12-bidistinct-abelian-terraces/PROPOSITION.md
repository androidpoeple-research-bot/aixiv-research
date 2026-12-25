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

4. **Theorem A (Unconditional Strong Complete Mapping on $\mathbb{Z}_{2k}$)**:
   For all $k \ge 1$ with $\gcd(k,6) = 1$ ($n = 2k \equiv 2, 10 \pmod{12}$), the piecewise-linear map $\pi_{k,a}$ with slope $a = k + 2$ satisfies $a$ odd and $\gcd(a,k)=\gcd(a-1,k)=\gcd(a+1,k)=1$, and is an unconditional strong complete mapping on $\mathbb{Z}_{2k} \setminus \{k\}$ (with closing edge $k \mapsto 0$). Conversely, any valid slope forces $\gcd(k,6) = 1$.

5. **Theorem B (Surgery Obstructions & Algebraic Multi-Swaps)**:
   No $2$-swap, $3$-cycle, or non-degenerate $2$-edge sum-invariant reversal splice can modify an SCM, while Gaussian double-transposition $4$-swaps ($m \mid av+u, au-v$; $p \equiv 1 \pmod 4$) and Eisenstein double-$3$-cycle reflection $6$-swaps ($m \mid a^2-a+1, (a+1)(S-2x_0)-2u$; $p \equiv 7 \pmod{12}$) preserve both difference and sum multisets.

6. **Theorem C (Coset-Shift Lifting & Family 3 Inner Path)**:
   Shifting a single nonzero coset $x \equiv r \pmod d$ by $s$ ($d \mid k, d \mid s, r \not\equiv 0 \pmod d$) preserves SCM bijectivity, nonzero injective differences, and nonzero injective sums on $\mathbb{Z}_k \setminus \{0\}$. For any $p \ge 1$ and inverse pair $(Q, Q^{-1})$, the index-$2$ cyclotomic Family 3 construction ($f(x)=Q(x+1), g(x)=Q(x)$) unconditionally has inner path $f^{-1}(g(x)) \equiv x - 1 \pmod p$ from $p-1$ to $0$.

## Formalization & Verification Status (Verified)
- **Lean 4.37.1 (`Init`-only, Tier A)**: 7 modules under `lean/AbTerrace/` (`Defs.lean`, `Structure.lean`, `QuotientObstruction.lean`, `CyclicMod12.lean`, `Witnesses.lean`, `StrongCompleteMapping.lean`, `SurgeryAndLift.lean`) + `lean/Verify.lean`; **35/35** exported theorems (23 build jobs, 0 errors, 0 warnings, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Rust Verifier (`rust/verify_bidistinct_terraces.rs`, `verifier_results.txt`)**: `#![forbid(unsafe_code)]`, zero floats, `-D warnings` (`0.54s` runtime); certifies 13/13 exhaustive cyclic counts ($n \le 14$), 5/5 non-cyclic groups ($\le 12$), 6/6 original witnesses, **167/167** admissible cyclic orders $n \le 1000$, **301/301** prime-half orders $2p \le 4000$, **5/5** Gaussian/Eisenstein surgery witnesses, and **9/9** live fault-injection tamper rejections.
- **Honest Scoping**: Universal SCM existence is proved unconditionally; single-cycle Hamiltonian-path sufficiency (Conjecture 1) remains open for arbitrary $n \equiv 2, 10 \pmod{12}$.
