# Proposition: Exact Finite-Fiber 4-Cycle Decomposition, Sharp Mod-8/Mod-16 Rigidity, and the $2^{4m-1}$-Adic Tower for Iterated Skew-Doubled Tournaments

- **Slug**: `2026-12-skew-doubling-c4-rigidity`
- **Branch**: `night/2026-12-28-skew-doubling-c4-rigidity`
- **Category**: `math.CO`
- **Author**: MingKai Su (`苏铭楷`, ORCID `0009-0008-2312-6913`)
- **Origin**: Resolves `SEED-30` (derived from the skew-doubling $c_4$ parity theorem in `2026-12-tournament-pfaffian-mod16`).
- **Formalization Tier**: `TIER_A_INIT_STD` (pure `Init`-only Lean 4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`).

## Definitions

Let $A$ be a labeled tournament on $V(A) = \{0, \dots, k-1\}$ ($k \ge 1$) with skew-symmetric adjacency matrix $A \in \{0, \pm 1\}^{k \times k}$ ($A_{ii} = 0$, $A_{ij} = 1$ iff $i \to_A j$, $A_{ji} = -A_{ij}$).
Its **skew-doubled tournament** $D(A)$ on $2k$ vertices $V(D(A)) = \{0, \dots, k-1\} \times \{0, 1\}$ has block Seidel matrix
$$S(D(A)) = \begin{pmatrix} A & I_k - A \\ -I_k - A & A \end{pmatrix}.$$
Equivalently, for each $i \in \{0, \dots, k-1\}$, $(i,0) \to (i,1)$; and for $i \neq j$ with $i \to_A j$, $(i,0) \to (j,0)$, $(i,1) \to (j,1)$, $(j,0) \to (i,1)$, and $(j,1) \to (i,0)$.
Define the $m$-fold iterated skew-doubling inductively by $D^{(0)}(A) = A$ and $D^{(m+1)}(A) = D(D^{(m)}(A))$.
Let $c_3(T)$ and $c_4(T)$ denote the numbers of directed $3$-cycles and directed $4$-cycles in a tournament $T$, respectively, and let $U_k$ denote the transitive tournament on $k$ vertices.

## Main Theorems

### Theorem 1 (Exact Finite-Fiber $c_4$-Decomposition, over $\mathbb{Z}$)
For every $k \ge 1$ and every $k$-vertex tournament $A$,
$$c_4(D(A)) = \binom{k}{2} + 9\binom{k}{3} + 8\binom{k}{4} - 8(k - 3)\,c_3(A) + 16\,c_4(A).$$
Moreover, partitioning directed $4$-cycles of $D(A)$ by the cardinality $s = |\pi(C)| \in \{2, 3, 4\}$ of their projection onto $V(A)$ yields exact finite-fiber counts:
- every $2$-subset contributes exactly $1$ directed $4$-cycle;
- every $3$-subset contributes exactly $9$ directed $4$-cycles (independent of whether the induced $3$-subtournament is transitive or cyclic);
- every $4$-subset $H = A|_S$ contributes exactly $8 - 8\,c_3(H) + 16\,c_4(H) \in \{0, 8\}$ directed $4$-cycles ($8$ when $H$ is transitive $T_4$ or strong $S_4$; $0$ when $c_3(H) = 1$).

### Theorem 2 (Sharp Mod-8 Universal Rigidity & Mod-16 Parity Dichotomy)
For every $k \ge 1$ and every $k$-vertex tournament $A$:
1. **Universal mod-8 rigidity**: $c_4(D(A)) \equiv \binom{k+1}{3} \pmod{8}$, sharpening the mod-2 Pfaffian congruence by a factor of $4$.
2. **Mod-16 parity dichotomy**:
   - If $k$ is odd, then $c_4(D(A)) \equiv \binom{k}{2} + 9\binom{k}{3} + 8\binom{k}{4} \pmod{16}$, independent of $A$; this is sharp modulo $32$ at $k = 5$ ($140$ vs. $124$, difference $16$).
   - If $k$ is even, then $c_4(D(A)) \equiv \binom{k}{2} + 9\binom{k}{3} + 8\binom{k}{4} + 8\,c_3(A) \pmod{16}$, depending solely on $c_3(A) \bmod 2$; this is sharp modulo $16$ at $k = 4$ ($50$ vs. $42$, difference $8$).

### Theorem 3 (Exact $c_3$-Invariance & Iterated $2^{4m-1}$-Adic Rigidity Tower)
For every $m \ge 1$, every $k \ge 1$, and every $k$-vertex tournament $A$:
1. **Exact $c_3$-invariance**: $c_3(D^{(m)}(A)) = 2\binom{2^{m-1}k + 1}{3}$, independent of $A$.
2. **Exact iterated difference**:
   $$c_4(D^{(m)}(A)) - c_4(D^{(m)}(U_k)) = 2^{4m-1}\bigl(-(k - 3)\,c_3(A) + 2\,c_4(A)\bigr).$$
3. **Sharp $2$-adic rigidity tower**: $c_4(D^{(m)}(A)) \equiv c_4(D^{(m)}(U_k)) \pmod{2^{4m-1}}$ for all $k \ge 1$ (sharp for every $m \ge 1$ at $k = 4$ with difference $-2^{4m-1}$), and $c_4(D^{(m)}(A)) \equiv c_4(D^{(m)}(U_k)) \pmod{2^{4m}}$ for all odd $k \ge 1$ (sharp for every $m \ge 1$ at $k = 5$ with difference $-2^{4m}$).

### Theorem 4 (Extremal Upper Bound & Equality Characterization)
For every $k \ge 1$ and every $k$-vertex tournament $A$,
$$c_4(D(A)) \le c_4(D(U_k)) = \binom{k}{2} + 9\binom{k}{3} + 8\binom{k}{4},$$
with equality if and only if $(k - 3)\,c_3(A) = 2\,c_4(A)$, equivalently if and only if every induced $4$-subtournament of $A$ is either transitive ($T_4$) or strong ($S_4$). Equality is attained by $U_k$ for all $k \ge 1$, by $S_4$ at $k = 4$ ($c_4(D(S_4)) = 50$), and by the regular $5$-tournament $R_5$ at $k = 5$ ($c_3(R_5) = c_4(R_5) = 5$, $c_4(D(R_5)) = 140$).
