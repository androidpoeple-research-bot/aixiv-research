# Research Proposition: Exact Mod-8 Pfaffian Congruence, Near-Regular Half-Spectrum Obstruction, and Skew-Doubling Unimodularity for Seidel Tournament Matrices

- **Date**: 2026-12-27
- **Branch**: `night/2026-12-27-tournament-pfaffian-mod8`
- **Category**: `math.CO` (Combinatorics / Algebraic Graph Theory)
- **Origin**: D0 Original Discovery (Wave 1, `2026-12-27`), anchored to the Seidel tournament determinant spectrum program of Klanderman, Montee, Piotrowski, Rice, and Shader (*Linear Algebra Appl.* **707** (2025), 126–151, `arXiv:2406.09697`) and mod-$2^e$ $\{\pm 1\}$-matrix characteristic polynomials (Greaves and Phan, `arXiv:2511.08333`).
- **Wave 1 Blind Referee & D3 Router**: `APPROVE`, `TIER_A_INIT_STD` (pure `Init` Lean 4.37.1, zero Mathlib).

## Definitions

For an even integer $n = 2k \ge 2$, let $T$ be a labeled tournament on $\{0, \dots, n-1\}$ with skew-symmetric Seidel matrix $S(T) \in \{0, \pm 1\}^{n \times n}$ defined by $S(T)_{ij} = +1$ if $i \to j$, $-1$ if $j \to i$, and $0$ if $i = j$. Define:
- the inversion count $\mathrm{inv}(T) := |\{(i, j) : 0 \le i < j < n,\; j \to i\}|$,
- the directed $3$-cycle count $c_3(T) := |\{(i, j, \ell) : 0 \le i < j < \ell < n,\; (i \to j \to \ell \to i) \lor (i \leftarrow j \leftarrow \ell \leftarrow i)\}| = \binom{n}{3} - \sum_{i=0}^{n-1} \binom{d^+(i)}{2}$,
- the recursive row-$0$ Laplace Pfaffian $\operatorname{Pf}(S(T))$ (with $\operatorname{Pf}(\emptyset) = 1$, satisfying $\operatorname{Pf}(S(T))^2 = \det(S(T))$),
- the tournament Pfaffian spectrum $\mathcal{D}(2k) := \{|\operatorname{Pf}(S(T))| : T \text{ tournament on } 2k \text{ vertices}\}$ and near-regular spectrum $\mathcal{D}_{\mathrm{nr}}(2k) := \{|\operatorname{Pf}(S(T))| : T \text{ near-regular on } 2k \text{ vertices}\}$ (where every out-degree lies in $\{k-1, k\}$).

## Main Theorems (All Unconditional for Every $k \ge 1$)

1. **Theorem 1 (Universal Signed Mod-8 Pfaffian & Mod-16 Determinant Congruence)**:
   For every $k \ge 1$ and every tournament $T$ on $2k$ vertices:
   $$\operatorname{Pf}(S(T)) \equiv (-1)^{\mathrm{inv}(T)} \bigl(1 + 4\, c_3(T)\bigr) \pmod{8}, \qquad \operatorname{Pf}(S(T))^2 \equiv 1 + 8\, c_3(T) \pmod{16}.$$
   *Proof mechanism*: Exact single-arc-flip Pfaffian identity $\operatorname{Pf}(S(T')) = \operatorname{Pf}(S(T)) - 2(-1)^{v-u-1} S_{uv} \operatorname{Pf}(S(T - \{u, v\}))$ for $u < v$, coupled with the exact parity identity $\Delta c_3 \equiv \mathrm{inv}(T) - \mathrm{inv}(T - \{u, v\}) + (v - u - 1) + \mathbf{1}_{S_{uv} = -1} \pmod 2$ and induction on $(k, \mathrm{inv}(T))$ from the transitive base case $\operatorname{Pf}(S(U_{2k})) = 1$.

2. **Theorem 2 (Exact Score-Sequence Half-Spectrum Obstruction & Near-Regular Strict Containment)**:
   For every $k \ge 1$, every tournament $T$ on $2k$ vertices with $c_3(T) \equiv 0 \pmod 2$ satisfies $|\operatorname{Pf}(S(T))| \equiv \pm 1 \pmod 8$ and $\operatorname{Pf}(S(T))^2 \equiv 1 \pmod{16}$, forbidding all odd integers $\equiv \pm 3 \pmod 8$. In particular, every near-regular tournament on $2k$ vertices has $c_3(T) = 2\binom{k+1}{3} \equiv 0 \pmod 2$, so $\mathcal{D}_{\mathrm{nr}}(2k) \cap (8\mathbb{Z} \pm 3) = \emptyset$. Conversely, for every $k \ge 2$, flipping the single arc $(0, 2)$ in the transitive tournament $U_{2k}$ yields $\operatorname{Pf}(S(U_{2k} \oplus (0,2))) = 3$, establishing the strict containment $\mathcal{D}_{\mathrm{nr}}(2k) \subsetneq \mathcal{D}(2k)$ for every $k \ge 2$.

3. **Theorem 3 (Universal Skew-Doubling Near-Regular Unimodular Family $\Phi(A)$)**:
   For every $k \ge 1$ and every $k$-vertex tournament $A$, the $2k$-vertex skew-doubled tournament $\Phi(A)$ with block Seidel matrix
   $$S(\Phi(A)) = \begin{pmatrix} A & I_k - A \\ -I_k - A & A \end{pmatrix}$$
   is (a) a valid skew-symmetric tournament Seidel matrix, (b) always **near-regular** (out-degrees $k$ on $\{0,\dots,k-1\}$ and $k-1$ on $\{k,\dots,2k-1\}$), and (c) **unimodular with explicit tournament-Seidel inverse**
   $$S(\Phi(A)) \cdot \begin{pmatrix} A & A - I_k \\ A + I_k & A \end{pmatrix} = I_{2k} \quad \text{over } \mathbb{Z},$$
   yielding $2^{\binom{k}{2}}$ labeled unimodular near-regular tournaments and proving $1 \in \mathcal{D}_{\mathrm{nr}}(2k)$ for all $k \ge 1$.
