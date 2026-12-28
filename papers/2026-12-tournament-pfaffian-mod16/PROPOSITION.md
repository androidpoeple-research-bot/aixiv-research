# Proposition: Universal Mod-16 Tournament Pfaffian Congruence, Exact 4-Cycle Coupling, and Skew-Doubling Sign Invariance

- **Slug**: `2026-12-tournament-pfaffian-mod16`
- **Branch**: `night/2026-12-27-tournament-pfaffian-mod16`
- **Date**: 2026-12-27
- **Category**: `math.CO`
- **Resolves Backlog Seeds**: `SEED-23` (Skew-Doubling Pfaffian Sign), `SEED-24` (Mod-16 Tournament Pfaffian Congruence — resolving and refuting its conjectured $c_5$ dependence)

## Core Definitions

For a tournament $T$ on $2k$ vertices ($k \ge 1$) with skew-symmetric Seidel matrix $S = S(T) \in \{0, \pm 1\}^{2k \times 2k}$ ($S_{ii}=0$, $S_{ij}=-S_{ji}$, $S_{ij} \in \{\pm 1\}$ for $i \neq j$):
- $\mathrm{inv}(S) := |\{(i,j) : 0 \le i < j < 2k,\; S_{ij} = -1\}|$,
- $P^*(S) := (-1)^{\mathrm{inv}(S)} \operatorname{Pf}(S)$ (with $P^*(\emptyset) = 1$, $\mathrm{inv}(\emptyset) = 0$),
- $c_3(S)$ is the number of directed $3$-cycles in $S$,
- $c_4(S)$ is the number of directed $4$-cycles in $S$ (equivalently, the number of unordered pairs of directed $3$-cycles sharing an arc; equivalently, the number of $4$-vertex subsets inducing a strong subtournament of order $4$).

## Main Theorems

### Theorem 1 (Canonical Signed Pfaffian Invariant & Arc-Flip Recurrence)
1. $P^*(S)$ is invariant under every vertex permutation $\pi \in S_{2k}$ (every adjacent transposition $(i, i+1)$ negates $\operatorname{Pf}(S)$ and flips $\mathrm{inv}(S) \bmod 2$), satisfies $P^*(U_{2k}) = +1$ for the transitive tournament $U_{2k}$, and obeys $P^*(S)^2 = \det(S)$.
2. For any $2k$-vertex tournament $S$ with $S_{0,1} = +1$ and $S' = S \oplus (0,1)$ obtained by reversing arc $(0,1)$,
$$P^*(S') + P^*(S) = 2 (-1)^{d^-_{V \setminus \{0,1\}}(0) + d^-_{V \setminus \{0,1\}}(1)} P^*(S \setminus \{0,1\}),$$
where $d^-_{V \setminus \{0,1\}}(v)$ denotes the in-degree of $v \in \{0,1\}$ from $V \setminus \{0,1\}$ (equivalently, $d^-(0) + d^-(1) - 1$ using full in-degrees).

### Theorem 2 (Universal Mod-16 Pfaffian Law & Mod-32 Determinant Congruence)
1. For every $k \ge 1$ and every $2k$-vertex tournament $S$,
$$P^*(S) \equiv 1 - 4 c_3(S) + 8 c_4(S) \pmod{16}, \qquad \det(S) \equiv 1 - 8 c_3(S) + 16\bigl(c_3(S) + c_4(S)\bigr) \pmod{32}.$$
In particular, $P^*(S) \bmod 16$ and $\det(S) \bmod 32$ depend strictly on $(c_3(S), c_4(S))$ with **zero $c_5$-dependence** (refuting the conjectured $c_5$ term in `SEED-24`).
2. **Proof Method**: Double induction on $k$ and $\mathrm{inv}(S)$ via Theorem 1(2), the binomial congruence $2(-1)^m \equiv 2 - 4m + 8\binom{m}{2} \pmod{16}$, the mod-8 congruence on $S \setminus \{0,1\}$, and the exact 32-case pointwise mod-2 four-vertex identity on every pair $\{x,y\} \subseteq V \setminus \{0,1\}$:
$$(c_4(S) + c_4(S'))_{\{0,1,x,y\}} \equiv \bigl(c_3^{(0)} + c_3^{(1)} + \mathbf{1}[\{x,y\} \subseteq C \cup D]\bigr)_{\{0,1,x,y\}} \pmod 2.$$
3. **Near-Regular Corollary**: If $S$ is near-regular of order $2k$ ($c_3(S) = 2\binom{k+1}{3}$), then
$$P^*(S) \equiv 1 + 8\Bigl(\binom{k+1}{3} + c_4(S)\Bigr) \pmod{16}, \qquad \det(S) \equiv 1 + 16\Bigl(\binom{k+1}{3} + c_4(S)\Bigr) \pmod{32}.$$

### Theorem 3 (Universal Skew-Doubling Sign Invariance & 4-Cycle Parity)
For every $k \ge 1$ and every $k$-vertex tournament $A$, define the skew-doubling tournament
$$\Phi(A) = \begin{pmatrix} A & I_k - A \\ -I_k - A & A \end{pmatrix} \in \{0, \pm 1\}^{2k \times 2k}.$$
Then:
1. $\mathrm{inv}(\Phi(A)) = 2\,\mathrm{inv}(A) + \binom{k}{2} \equiv \binom{k}{2} \pmod 2$,
2. $\operatorname{Pf}(\Phi(A)) = (-1)^{\binom{k}{2}}$, equivalently $P^*(\Phi(A)) = +1$,
3. $c_4(\Phi(A)) \equiv \binom{k+1}{3} \pmod 2$.

## Verification Plan
- **Rust (Zero-`unsafe`, Zero-Float)**: Exhaustive verification for $n=2,4,6$ ($32{,}834$ tournaments), deterministic random stress tests for $n=8,10$ ($6{,}000$ tournaments), exhaustive skew-doubling for $k=1..5$ ($1{,}099$ tournaments) + random $k=6$ ($200$ tournaments), explicit $c_5$-independence witness pairs at $n=6$, and 6/6 negative tamper tests.
- **Lean 4.37.1 (Tier A, Pure `Init`)**: Full formalization of Theorems 1, 2, 3 with `0 sorry`, `0 native_decide`, `0` Mathlib/Std imports, and axioms strictly `[propext, Classical.choice, Quot.sound]`.
