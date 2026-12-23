# Nightly Research Relay — Derived Conjecture Backlog

## SEED-09: Exact Determination of $\operatorname{ar}^*(8) = 37$ via $S_8$ Singleton-Partition Decomposition & GitHub Actions Compute Offload
- **Origin**: Derived from `papers/2026-12-anti-ramsey-partition-exact` (`ar*(7) = 17`, `arXiv:2612.30376v1` Question 6.1).
- **Conjecture / Target**: Prove unconditionally that $\operatorname{ar}^*(8) = \binom{7}{4} + c(4) = 35 + 2 = 37$ (without Proposition 4.7's assumption $f|_{\mathcal{S}_8} = \psi|_{\mathcal{S}_8}$), thereby settling $\operatorname{ar}(7s, 7, M_s) = \binom{7s-8}{7} + 38$ for sufficiently large $s$.
- **Method & Compute Profile**: Decompose $S_8$ orbits across all $p(8) = 22$ singleton-color partitions of $[8]$ with zero-unsafe, zero-float `u128` allowed-set propagation + Bollobás/EKR intersecting bounds on $\mathcal{R}_3 \cup \mathcal{R}_4$. Suitable for 16-shard GitHub Actions `compute-offload.yml` matrix execution.

## SEED-10: Tightening the General $\mathcal{R}_{\le r/3}$ Upper Bound in Theorem 1.3 via Pair-Confinement & Matching-Number Obstructions
- **Origin**: Derived from Theorem 1(2) (Pair-Confinement Law) and Theorem 1(3) (Allowed-Set Propagation) of `papers/2026-12-anti-ramsey-partition-exact`.
- **Conjecture / Target**: In Janjić–Kamčev–Tukara (`arXiv:2612.30376v1`, Theorem 1.3), the excess term $2\binom{r}{\lfloor r/3 \rfloor}$ ignores the Pair-Confinement Law ($f(\{u\}) = f(\{v\})$ for every $\{u,v\} \in \mathcal{R}_2$) and higher-order disjointness constraints among $\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_{\le r/3}$. Prove an improved universal upper bound replacing $2\binom{r}{\lfloor r/3 \rfloor}$ by $O(\binom{r}{\lfloor r/3 \rfloor - 1})$ or a sharp function of the singleton partition $(n_1, \dots, n_{c_1})$ for all $r \ge 8$, with core lemmas formalized in pure-kernel Tier A Lean 4 (`Init`-only).
