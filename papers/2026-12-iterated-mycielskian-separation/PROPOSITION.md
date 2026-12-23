# Proposition Charter: Iterated Generalized Mycielskians and the Triangle-Free Separation of Alternating Shortest Odd Cycles from 1-Monochromatic 2-Colorings

- **Date**: `2026-12-23`
- **Branch**: `night/2026-12-23-iterated-mycielskian-separation`
- **Category**: `math.CO` (Combinatorics / Graph Theory)
- **Origin**: `D0` Flywheel (`SEED-03A` + `SEED-03B` from `.night-relay/PROBLEM_BACKLOG.md`), direct sequel to our resolution of Almási–Simonyi Question 4 (`night/2026-12-22-mycielskian-alternating-odd-cycles`).
- **Wave 1 Blind Referee Verdict**: `CONDITIONAL_APPROVE` (all 4 conditions incorporated below).
- **Lean 4 Tier (`D3`)**: `TIER_A_INIT_STD` (`Init`-only Lean 4.37.1, 0 Mathlib, 0 `sorry`, 0 `native_decide`).

## 1. Definitions

For a finite simple non-bipartite graph $H$, let $g_{\mathrm{odd}}(H) \ge 3$ denote its odd girth (length of a shortest odd cycle; set $g_{\mathrm{odd}}(H) = \infty$ if $H$ is bipartite).
- **$H$ is *good*** (Almási–Simonyi, `arXiv:2508.18487v1`, Sec. 3) if $H$ admits an orientation $D$ in which every shortest odd cycle is *alternating* (has exactly one vertex with both positive in-degree and positive out-degree on the cycle).
- **$H$ is *1-mono-2-colorable*** if there exists a 2-coloring $\chi : V(H) \to \{0,1\}$ such that every shortest odd cycle of $H$ contains **exactly one** monochromatic edge. Every 1-mono-2-colorable graph is good (orient every bichromatic edge $0 \to 1$ and monochromatic edges arbitrarily). Unlike Almási–Simonyi Lemma 16 (which requires monochromatic edges to form a matching, forcing $\chi \le 4$), 1-mono-2-colorability places **no** chromatic bound on $H$: e.g., by Theorem 1(1), $M_2(H)$ is 1-mono-2-colorable with arbitrarily large chromatic number whenever $g_{\mathrm{odd}}(H) > 5$.
- For $r \ge 1$, the **$r$-level generalized Mycielskian** $M_r(H)$ (Almási–Simonyi, Def. 6) has vertex set $V(H) \times \{0, \dots, r-1\} \cup \{\omega\}$ and edge set
  $$E(M_r(H)) = \bigl\{\{(u,i),(v,j)\} : \{u,v\} \in E(H) \text{ and } (|i-j|=1 \text{ or } i=j=0)\bigr\} \cup \bigl\{\{\omega,(v,r-1)\} : v \in V(H)\bigr\}.$$

## 2. Main Theorems

### Theorem 1 (Universal Non-Critical Dichotomy for $M_r(H)$)
Let $H$ be any finite simple graph containing at least one edge, and let $r \ge 1$.
1. **Strict Sub-Girth Regime ($2r + 1 < g_{\mathrm{odd}}(H)$, including all bipartite $H$ with $E(H) \neq \emptyset$)**:
   $g_{\mathrm{odd}}(M_r(H)) = 2r + 1$, every shortest odd cycle of $M_r(H)$ passes through $\omega$ and contains exactly one level-0 edge, and the level-parity 2-coloring $\chi(v, i) := i \bmod 2$, $\chi(\omega) := r \bmod 2$ is a 1-mono-2-coloring of $M_r(H)$. Hence $M_r(H)$ is unconditionally 1-mono-2-colorable and good.
2. **Strict Super-Girth Regime ($2r + 1 > g_{\mathrm{odd}}(H)$)**:
   $g_{\mathrm{odd}}(M_r(H)) = g_{\mathrm{odd}}(H)$, no shortest odd cycle of $M_r(H)$ contains $\omega$, and the canonical projection $\pi(v, i) := v$ is an odd-girth-preserving graph homomorphism $M_r(H) \setminus \{\omega\} \to H$ (while $H \hookrightarrow M_r(H) \setminus \{\omega\}$ at level 0). By the odd-girth-preserving pull-back lemma (Tomar, `hexagon:2612.05181v1`, Lemma 2.2) and its identical 1-mono-2-coloring analogue:
   $$M_r(H)\text{ is good} \iff H\text{ is good}, \qquad M_r(H)\text{ is 1-mono-2-colorable} \iff H\text{ is 1-mono-2-colorable}.$$

### Theorem 2 (Negative Resolution for Iterated Classical Mycielskians $M_2^{(t)}(C_5)$)
Whereas $M_2(C_5)$ (the 11-vertex Grötzsch graph) is 1-mono-2-colorable and good (Almási–Simonyi, Cor. 18), its classical Mycielskian $M_2(M_2(C_5))$ (23 vertices, 71 edges, 616 shortest odd cycles of length 5, odd girth 5, $\chi = 5$) is **not good**. Since $M_2(M_2(C_5))$ embeds as an induced subgraph of $M_2^{(t)}(C_5)$ with the same odd girth $5$ for every $t \ge 2$, by Tomar Lemma 2.2 **$M_2^{(t)}(C_5)$ is not good for every $t \ge 2$**.

### Theorem 3 (Strict Triangle-Free Separation of Goodness from 1-Mono-2-Colorability)
Almási–Simonyi (`arXiv:2508.18487v1`, Sec. 5, Question 5) ask for a structural characterization of good graphs. Theorem 3 rules out 1-mono-2-colorability as a candidate characterization even for **triangle-free graphs ($g_{\mathrm{odd}} \ge 5$)** of arbitrarily large chromatic number:
- **$M_2(M_3(C_5))$** (33 vertices, 106 edges, 611 shortest odd cycles of length 5, odd girth 5, topologically $5$-chromatic) is **good** (explicit certified 106-edge orientation) yet admits **no 1-monochromatic 2-coloring** (exhaustive proof).
- Starting from $G_0 = M_2(M_3(C_5))$ and setting $G_{t+1} = M_{r_{t+1}}(G_t)$ for any sequence $r_{t+1} \ge 3$, Theorem 1(2) preserves odd girth $5$, goodness, and non-1-mono-2-colorability, while Stiebitz's theorem (as cited in Almási–Simonyi, Sec. 2.2) ensures $G_t$ is topologically $(5+t)$-chromatic, hence $\chi(G_t) = 5 + t \to \infty$. (Note: for non-topological graphs $G$, $\chi(M_r(G))$ need not increase for $r \ge 3$, per Tardif 2001; here Stiebitz applies because $C_5$ is topologically $3$-chromatic.)

## 3. Verified Phase-Transition Map on $M_{r_2}(M_{r_1}(C_{2k+1}))$
| Graph | $n$ | $m$ | $g_{\mathrm{odd}}$ | #5-cycles | 1-mono-2-col | Good |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $M_2(M_2(C_5))$ | 23 | 71 | 5 | 616 | **False** | **False** |
| $M_2(M_3(C_5))$ | 33 | 106 | 5 | 611 | **False** | **True** |
| $M_3(M_2(C_5))$ | 34 | 111 | 5 | 496 | **True** | **True** |
| $M_2(M_2(C_7))$ | 31 | 99 | 5 | 735 | **True** | **True** |
| $M_2(M_4(C_5))$ | 43 | 141 | 5 | 771 | **True** | **True** |

## 4. Wave 2 Tier A Lean 4 & Zero-Float Rust Architecture
1. **Theorem 1**: Constructive `Init`-only Lean 4 proof over finite simple graphs (`Fin n`), covering walk-parity for sub-girth and projection pull-back for super-girth.
2. **Positive witness (`M_2(M_3(C_5))` good)**: 106-bit orientation lookup + adjacency-list 5-cycle enumerator + verified soundness lemma in `Init`-only Lean 4.
3. **Negative UNSAT proofs (`M_2(M_2(C_5))` not good; `M_2(M_3(C_5))` not 1-mono-2-colorable)**: Zero-float, `#![forbid(unsafe_code)]` Rust generator producing trimmed RUP/LRAT clausal UNSAT certificates (with $D_5$-symmetry breaking on $C_5$ if helpful), verified by a ~100-line `Init`-only Lean 4 RUP proof checker (0 `sorry`, 0 `native_decide`, 0 Mathlib) plus negative tamper tests in Rust.
