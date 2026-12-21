# Proposition Specification — Wave 1 (`2026-12-mycielskian-alternating-odd-cycles`)

- **Slug**: `2026-12-mycielskian-alternating-odd-cycles`
- **Branch**: `night/2026-12-22-mycielskian-alternating-odd-cycles`
- **Mode**: `SINGLE_NIGHT`
- **Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (Lean 4.37.1, `Init`-only, 0 `sorry`, 0 `native_decide`, standard 3 axioms only)
- **External Open Problem Anchor**: Nóra Almási & Gábor Simonyi, *Alternating odd cycles and orientations of Kneser-like graphs* (`arXiv:2508.18487v1`, Aug 2025, Section 5, Question 4) — indexed on aiXiv as `almasi-simonyi-question-on-alternating-shortest-odd-cycles-in-generalized-myciel`.

## 1. Exact Problem Statement

Let $G = (V, E)$ be a simple graph. An oriented odd cycle $C$ of length $\ell$ is **alternating** if every vertex of $C$ except exactly one is either a source (in-degree $0$ on $C$) or a sink (out-degree $0$ on $C$); equivalently, exactly one vertex has in-degree $1$ and out-degree $1$ along $C$.

For integers $r \ge 1$ and $k \ge 1$ (with $m = 2k + 1$), the **$r$-level generalized Mycielskian** $M_r(C_m)$ (Almási–Simonyi, Definition 6) has vertex set
$$V(M_r(C_m)) = \{(v, i) : v \in \mathbb{Z}/m\mathbb{Z},\ 0 \le i \le r - 1\} \cup \{z\}$$
and edge set
$$E(M_r(C_m)) = \{\{(u, i), (v, j)\} : \{u, v\} \in E(C_m) \text{ and } (|i - j| = 1 \text{ or } i = j = 0)\} \cup \{\{z, (v, r - 1)\} : v \in \mathbb{Z}/m\mathbb{Z}\}.$$

**Almási–Simonyi Question 4 (`arXiv:2508.18487v1`, Sec. 5):** *Is $M_r(C_{2k+1})$ orientable in such a way that every shortest odd cycle is alternating?*

## 2. Main Universal Theorem (Complete Affirmative Settlement)

**Theorem 1 (2-Coloring Reduction Lemma).** *Let $G$ be a simple graph and $\chi : V(G) \to \{0, 1\}$ a vertex 2-coloring such that every shortest odd cycle of $G$ contains **exactly one** monochromatic edge. Then orienting every bichromatic edge from color $0$ to color $1$ (and every monochromatic edge arbitrarily) produces an orientation of $G$ in which every shortest odd cycle is alternating.*

**Theorem 2 (Universal Wedge 2-Coloring of $M_r(C_{2k+1})$).** *For every pair of positive integers $r \ge 1$ and $k \ge 1$, the odd girth of $M_r(C_{2k+1})$ is $\min(2k + 1, 2r + 1)$, and the explicit 2-coloring $\chi_{r,k} : V(M_r(C_{2k+1})) \to \{0, 1\}$ defined on $v \in \{0, 1, \dots, 2k\}$, $i \in \{0, \dots, r-1\}$ by*
$$\chi_{r,k}(v, i) = \begin{cases} v \bmod 2, & \text{if } i \le v \le 2k - i, \\ i \bmod 2, & \text{otherwise}, \end{cases} \qquad \chi_{r,k}(z) = r \bmod 2$$
*satisfies that **every shortest odd cycle** of $M_r(C_{2k+1})$ contains **exactly one** monochromatic edge.*

**Corollary (Complete Settlement of Almási–Simonyi Question 4).** *For all $r \ge 1$ and $k \ge 1$, $M_r(C_{2k+1})$ admits an explicit orientation in which every shortest odd cycle is alternating.*

## 3. Proof Architecture & Wave 2 Tier A Lean 4 Plan

1. **Exact Monochromatic Edge Classification ($E_M$)**:
   - Level-$0$ seam: unique edge $\{(2k, 0), (0, 0)\}$ (both color $0$).
   - Inter-level diagonal walls ($0 \le i \le \min(r-2, k-1)$): left wall $\{(i+1, i), (i, i+1)\}$ and right wall $\{(2k-i-1, i), (2k-i, i+1)\}$ (both color $(i+1) \bmod 2$). For $i \ge k$, all inter-level edges are bichromatic.
   - Apex edges: $\{(v, r-1), z\}$ is monochromatic iff $r - 1 \le v \le 2k - (r - 1)$ and $v \equiv r \pmod 2$. For $r \ge k + 1$, **zero** apex edges are monochromatic (including the wedge tip $(k, k)$ at $r = k + 1$, since $k \not\equiv k + 1 \pmod 2$).
2. **Parity Lemma**: Every odd cycle under any 2-coloring contains an odd number ($\ge 1$) of monochromatic edges; hence excluding $\ge 3$ monochromatic edges proves the count is exactly $1$.
3. **Non-Apex Shortest Odd Cycles ($r \ge k$, length $2k + 1$)**: Along the clockwise direction $0 \to 2k$, both potentials $f(v, i) = v - i$ and $g(v, i) = v + i$ are weakly increasing. Left-wall crossings jump $f$ from $-1 \to +1$ ($\le 1$ crossing), right-wall crossings jump $g$ from $2k - 1 \to 2k + 1$ ($\le 1$ crossing), and using the seam forces $i(0) = i(2k) = 0$, giving $f(0, 0) = 0 > -1$ and $g(2k, 0) = 2k < 2k + 1$, blocking both walls. Counter-clockwise follows by reflection $v \mapsto 2k - v$. Hence count $< 3$, so count $= 1$.
4. **Apex Shortest Odd Cycles ($r \le k$, length $2r + 1$)**: Decomposes as $z - P_1 - e_0 - P_2 - z$ with $P_1$ strictly descending ($r - 1$ steps), $e_0$ a single level-$0$ edge, and $P_2$ strictly ascending ($r - 1$ steps). Each side has $v$-span $\le r - 1 \le k - 1$ and contributes $\le 1$ monochromatic edge. Reaching $3$ requires $e_0 = \{(2k, 0), (0, 0)\}$ and $1$ monochromatic edge on each side; however, ascending from $(0, 0)$ keeps $f \le 0$, keeps $g \le 2(k - 2) < 2k - 1$, and reaches $(u, r-1)$ with $u \equiv r - 1 \not\equiv r \pmod 2$ (blocking both walls and monochromatic apex edges). Symmetric for $(2k, 0)$. Hence count $< 3$, so count $= 1$.
5. **Mandatory Boundary Checks**: Explicitly formalize $k = 1, r = 1$ ($M_1(C_3) = K_4$, triangles) and $r = k + 1$ (wedge tip $(k, k)$).
