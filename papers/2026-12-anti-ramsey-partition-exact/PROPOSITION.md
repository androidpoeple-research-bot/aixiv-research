# Research Charter: Exact Anti-Ramsey Partition Number $\operatorname{ar}^*(7) = 17$ and Universal Min-Size Representative Obstructions

- **Slug**: `2026-12-anti-ramsey-partition-exact`
- **Branch**: `night/2026-12-23-anti-ramsey-partition-exact`
- **Category**: `math.CO`
- **Primary Anchor**: Ivan Janjić, Nina Kamčev, and Tadej Petar Tukara, *Anti-Ramsey problems for matchings, partitions and linear equations*, `arXiv:2612.30376v1 [math.CO]` (Dec 18, 2026).
- **Wave 1 Referee Verdict**: `CONDITIONAL_APPROVE` (both conditions incorporated: explicit Section 3 convention $\operatorname{ar}^*(r) = \max\{|\mathrm{Im}(f)| : f\text{ RPF on }P([r])\}$ matching Theorem 1.1's `+1`, and explicit $P([r]) \setminus \{\emptyset, [r]\}$ + complement symmetry encoding in Tier A Lean 4).

## Main Theorems

1. **Theorem 1 (Universal Min-Size Representative Obstructions & Allowed-Set Propagation Soundness, $\forall r \ge 3$)**:
   - (a) *Disjointness-Minimality Law*: For any rainbow-partition-free coloring $f : P([r]) \to \mathbb{N}$ (with $f(S) = f([r]\setminus S)$) and minimum-size representatives $R_i, R_j$ of distinct colors $i \neq j$, if $R_i \cap R_j = \emptyset$ then $2\min(|R_i|, |R_j|) + \max(|R_i|, |R_j|) \le r$. In particular, $\mathcal{R}_{> r/3}$ is intersecting.
   - (b) *Pair-Confinement Law*: Every size-2 minimum-size representative $\{u, v\} \in \mathcal{R}_2$ satisfies $f(\{u\}) = f(\{v\})$.
   - (c) *Allowed-Set Propagation Soundness*: The deterministic closure operator tracking per-subset allowed color masks from any candidate minimum-size representative set $S$ is sound.
   - *Formalization*: 100% pure-kernel Tier A Lean 4 (`Init`-only).
2. **Theorem 2 (Exact Determination of $\operatorname{ar}^*(4)=4, \operatorname{ar}^*(5)=5, \operatorname{ar}^*(6)=11$, and Settling the Open Case $\operatorname{ar}^*(7) = 17$)**:
   - Explicit RPF witnesses certified in pure-kernel Tier A Lean 4 (0 axioms) give lower bounds $4, 5, 11, 17$.
   - Exhaustive zero-unsafe, zero-float Rust branch-and-bound with Theorem 1's allowed-set propagation, exact 15-partition $S_7$ symmetry reduction, and Erdős–Ko–Rado ($|\mathcal{R}_3| \le 15$ on $[7]$) certifies $\operatorname{ar}^*(4) \le 4$ (21 nodes), $\operatorname{ar}^*(5) \le 5$ (544 nodes), $\operatorname{ar}^*(6) \le 11$ (18,281 nodes), and $\operatorname{ar}^*(7) \le 17$ (57,081 nodes).
   - **Corollary**: Combined with Theorem 1.1 of Janjić–Kamčev–Tukara (`arXiv:2612.30376v1`), for sufficiently large $s$ ($n = 6s$), $\operatorname{ar}(6s, 6, M_s) = \binom{6s-7}{6} + 18$, resolving the first open case ($r = 7, k = 6$) of Question 6.1.
3. **Theorem 3 (Explicit Analysis of the $r = 7$ Gap in Proposition 4.7)**:
   - Proves that $\binom{r - s - 2}{\lceil r/2 \rceil - s} \ge 3$ holds for $r = 8, m = 4$ (correcting the minor "$m \ge 5$" remark typo in Proposition 4.7 of `arXiv:2612.30376v1`), whereas at $r = 7, m = 4, s = 3$ it fails ($\binom{2}{1} = 2 < 3$), and is unconditionally superseded by Theorem 2.
