# Nightly Research Relay — Derived Conjecture Backlog

## SEED-09: Exact Determination of $\operatorname{ar}^*(8) = 37$ via $S_8$ Singleton-Partition Decomposition & GitHub Actions Compute Offload
- **Origin**: Derived from `papers/2026-12-anti-ramsey-partition-exact` (`ar*(7) = 17`, `arXiv:2612.30376v1` Question 6.1).
- **Conjecture / Target**: Prove unconditionally that $\operatorname{ar}^*(8) = \binom{7}{4} + c(4) = 35 + 2 = 37$ (without Proposition 4.7's assumption $f|_{\mathcal{S}_8} = \psi|_{\mathcal{S}_8}$), thereby settling $\operatorname{ar}(7s, 7, M_s) = \binom{7s-8}{7} + 38$ for sufficiently large $s$.
- **Method & Compute Profile**: Decompose $S_8$ orbits across all $p(8) = 22$ singleton-color partitions of $[8]$ with zero-unsafe, zero-float `u128` allowed-set propagation + Bollobás/EKR intersecting bounds on $\mathcal{R}_3 \cup \mathcal{R}_4$. Suitable for 16-shard GitHub Actions `compute-offload.yml` matrix execution.

## SEED-10: Tightening the General $\mathcal{R}_{\le r/3}$ Upper Bound in Theorem 1.3 via Pair-Confinement & Matching-Number Obstructions
- **Origin**: Derived from Theorem 1(2) (Pair-Confinement Law) and Theorem 1(3) (Allowed-Set Propagation) of `papers/2026-12-anti-ramsey-partition-exact`.
- **Conjecture / Target**: In Janjić–Kamčev–Tukara (`arXiv:2612.30376v1`, Theorem 1.3), the excess term $2\binom{r}{\lfloor r/3 \rfloor}$ ignores the Pair-Confinement Law ($f(\{u\}) = f(\{v\})$ for every $\{u,v\} \in \mathcal{R}_2$) and higher-order disjointness constraints among $\mathcal{R}_1, \mathcal{R}_2, \mathcal{R}_{\le r/3}$. Prove an improved universal upper bound replacing $2\binom{r}{\lfloor r/3 \rfloor}$ by $O(\binom{r}{\lfloor r/3 \rfloor - 1})$ or a sharp function of the singleton partition $(n_1, \dots, n_{c_1})$ for all $r \ge 8$, with core lemmas formalized in pure-kernel Tier A Lean 4 (`Init`-only).

## [SEED-01] Non-Abelian Dihedral-Gram Multi-Entropy & Non-Involutive Group Replica Monotonicity ($D_{2m} \times \mathbb{Z}_2^{q-3}$ and $Q_8 / \mathrm{Dic}_m$)

- **Origin**: Lifted via `D0` Obstruction-to-Question Lifting from `2026-12-renyi2-multientropy-monotonicity` (`night/2026-12-21-renyi2-multientropy-monotonicity`) and survived blind Doc Tavern v5.0 Red Team (`06`) stress-testing on `2026-12-21`.
- **Prior Art Boundary (Do Not Reinvent $q=3$)**:
  - Tripartite ($q=3$) dihedral invariants $D_{2m}$ are **already established** in the physics literature: first defined as dihedral multi-invariants, studied numerically at quantum critical points in *Multientropy and the dihedral measures at quantum critical points* (Phys. Rev., Nov. 2025, `https://doi.org/10.1103/67k4-vc74`), and proved equal to Rényi reflected entropies $S^R_{2,m}(A:C)$ (via density-matrix realignment / Gram structure) in *Genuine multientropy, dihedral invariants, and Lifshitz theory* (Phys. Rev., Mar. 2026, `https://doi.org/10.1103/vcqd-rkmn`).
  - **Strictly Novel Scope to Target**: (1) the **$q \ge 4$ multipartite lift** $D_{2m} \times \mathbb{Z}_2^{q-3}$ via the slice operator $\mathcal{Q}(\mathbf{a})$ (strictly beyond tripartite $q=3$ reflected entropy), and (2) **non-involutive finite-group replicas** ($Q_8$ and $\mathrm{Dic}_m$), especially the Hermitian-vs-PSD algebraic mechanism behind $0 \le Z_{Q_8}(\rho_{AB}; i, j, 1) \le (\operatorname{Tr} \rho_{AB}^4)^2$.
- **Core Exact Entry Theorem (Verified in Zero-Float Rust)**:
  For every integer $m \ge 1$ and $q \ge 3$, consider the non-abelian finite group $G = D_{2m} \times \mathbb{Z}_2^{q-3}$ with involutive party shifts $g_1 = (s, 0)$, $g_{q-1} = (rs, 0)$, $g_k = (1, e_k)$ ($2 \le k \le q-2$), $g_q = (1, 0)$. Using the slice operator $\mathcal{Q}(\mathbf{a})$ and its PSD Hilbert–Schmidt Gram matrix $\mathcal{K}_{\mathbf{a},\mathbf{c}} := \operatorname{Tr}(\mathcal{Q}(\mathbf{a})^\dagger \mathcal{Q}(\mathbf{c}))$,
  $$Z_{D_{2m} \times \mathbb{Z}_2^{q-3}}(A_1 : \dots : A_q) = \operatorname{Tr}(\mathcal{K}^m),$$
  yielding unconditional strict positivity, subgroup-index monotonicity $Z_{D_{2m} \times \mathbb{Z}_2^{q-3}} \le (Z_2^{(q-1)})^m$, and a well-posed $m \to 1$ replica limit $-\frac{1}{2^{q-2}} \operatorname{Tr}(\hat{\mathcal{K}} \ln \hat{\mathcal{K}})$.
- **Open Conjecture & Red-Team Discovery ($Q_8 / \mathrm{Dic}_m$)**:
  For the non-involutive quaternion group $Q_8 = \langle i, j \mid i^2 = j^2 = (ij)^2 = -1 \rangle$ and dicyclic groups $\mathrm{Dic}_m$, blind zero-float Rust probes (`1,100` complex 3-qubit pure states + `500` full-rank-4 complex PSD + `200` indefinite Hermitian $4 \times 4$ matrices) found **0 counterexamples** to $0 < Z_{Q_8}(\rho_{AB}; i, j, 1) \le (\operatorname{Tr} \rho_{AB}^4)^2$ — even on **indefinite** Hermitian matrices!
  - **Key Question**: Does $0 \le Z_{Q_8}(\rho_{AB}; i, j, 1) \le (\operatorname{Tr} \rho_{AB}^4)^2$ hold for *all* finite-dimensional Hermitian $\rho_{AB}$ (via exact cycle-pairing along $\langle i \rangle \triangleleft Q_8$), and does $Z_{\mathrm{Dic}_m}(r, s, 1) \le (\operatorname{Tr} \rho_{AB}^{2m})^2$ hold for all $m \ge 2$?
- **Recommended Formalization Tier (`D3`)**:
  - Discrete $D_{2m} \times \mathbb{Z}_2^{q-3}$ Gram theorem: `TIER_A_INIT_STD` / `TIER_B_LIGHTWEIGHT_COMMUNITY` (1–2 night anchor).
  - Full $m \to 1$ analytic limit & general $\mathrm{Dic}_m$ classification: `TIER_C_TARGETED_HEAVY` (`MULTI_NIGHT`).

## [SEED-02] Minimally Non-Cyclic Carmichael Numbers & the Reduced Cyclicity Defect ($\delta(n) = 1$)

- **Origin**: Originated by `D0` (Problem-Posing & Conjecture Architect) on `2026-12-21` by lifting the author's initial Lean 4 Carmichael witness `carmichael_561` (Zenodo `10.5281/zenodo.22683622`) to a structural group-exponent classification problem. Chartered in `papers/2026-12-minimally-noncyclic-carmichael/PROPOSITION.md`.
- **Prior Art Boundary (Do Not Reinvent)**:
  - Arithmetic-progression classification (`arXiv:2504.09056v2`, Larsen), `CARMICHAELS ∈ P` under ERH & $10^{24}$ tabulation (`arXiv:2506.09903v3`, Shallue–Webster), Lucas-balancing 3-prime Korselt characterization (`arXiv:2611.02054v1`, Bensella), least Carmichael multiple $c(n) \le n^{3+\varepsilon}$ (`hexagon:2612.03197v1`, Padhi), and basic Korselt/Agoh–Giuga Lean 4 formalizations are already established.
  - **Strictly Novel Scope**: The **reduced non-cyclicity defect** $\delta(n) := \varphi(n)/(2^{\omega(n)-1}\lambda(n)) \in \mathbb{Z}_{\ge 1}$ for odd squarefree composites, its exact Egyptian-fraction Diophantine reduction at $\delta(n) = 1$, and the sharp Carmichael vs. Lucas–Carmichael symmetry breaking.
- **Core Exact Theorems (Certified by Zero-Float Rust Branch-and-Bound)**:
  1. **Fixed-$k$ Finiteness**: For every fixed $k \ge 3$, there are only finitely many odd squarefree pairwise-coprime tuples $(d_1 < \dots < d_k)$ satisfying $2\prod d_i \mid (\prod (2d_i+1) - 1)$, via strict prefix asymptotes $m > 2^{k-1-j}\prod_{i=1}^j (p_i/d_i)$ and the exact linear terminal identity $d_k = (\prod_{i<k} p_i - 1)/(2(m\prod_{i<k} d_i - \prod_{i<k} p_i))$.
  2. **Complete $k=3$ Classification**: Exactly **2** minimally non-cyclic 3-factor Carmichael numbers exist in all of $\mathbb{Z}$: $561 = 3\cdot 11\cdot 17$ ($d=[1,5,8], m=7$) and $6601 = 7\cdot 23\cdot 41$ ($d=[3,11,20], m=5$).
  3. **Complete $k=4$ Primality-Free Emptiness**: Exactly **0** solutions exist in all of $\mathbb{Z}$ for $k=4$, even when primality of $2d_i+1$ is dropped completely (search tree has only 59 $d_2$-nodes and 490 $d_3$-nodes with primality, making it directly formalizable in Tier A `Init`-only Lean 4).
  4. **Complete $k=5$ Emptiness**: Exactly **0** minimally non-cyclic 5-factor Carmichael numbers exist in all of $\mathbb{Z}$ ($d_1 \le 39$, 422,673 $d_4$-nodes).
  5. **Dual Lucas–Carmichael Symmetry Breaking**: For $(p+1)\mid(n+1)$ with pairwise-coprime $(p_i+1)/2$, $k=3$ has the unique solution $2015 = 5\cdot 13\cdot 31$, whereas $k=4$ admits genuine solutions including $30{,}222{,}023 = 13\cdot 23\cdot 61\cdot 1657$ and $193{,}849{,}487 = 13\cdot 17\cdot 661\cdot 1327$.
- **Overarching Open Conjecture**: Are $\{561, 6601\}$ the **only** minimally non-cyclic Carmichael numbers across all $k \ge 3$? (Weaker form: does $\min\{\delta(n) : \omega(n)=k,\, n\text{ Carmichael}\} \to \infty$ as $k \to \infty$?)
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (pure-kernel `Init`-only Lean 4 proves fixed-$k$ finiteness, $k=3$ classification `{561, 6601}`, and $k=4$ primality-free emptiness with zero Mathlib and zero `sorry`; zero-float Rust certifies $k=5$ emptiness and dual Lucas–Carmichael $k=4$ witnesses).

## [SEED-03] 1-Monochromatic 2-Coloring Separation (Almási–Simonyi Question 5) & Iterated Mycielskians $M_{r_2}(M_{r_1}(C_{2k+1}))$

- **Origin**: Distilled via `D0` flywheel from `2026-12-mycielskian-alternating-odd-cycles` (`night/2026-12-22-mycielskian-alternating-odd-cycles`, settling Almási–Simonyi Question 4 for all $r, k \ge 1$) on `2026-12-23`.
- **Prior Art Boundary**:
  - Almási–Simonyi (`arXiv:2508.18487v1`, Sec. 5, Question 5) asks for a characterization of graphs admitting an orientation making every shortest odd cycle alternating. Question 4 (`M_r(C_{2k+1})`) is now completely settled by our universal wedge 2-coloring $\chi_{r,k}$.
- **Derivative Conjecture 3A (Separation vs. Equivalence for Question 5)**:
  Call a graph $G$ *1-mono-2-colorable* if it admits a 2-coloring $\chi : V(G) \to \{0,1\}$ in which every shortest odd cycle has exactly one monochromatic edge (which unconditionally implies an alternating shortest-odd-cycle orientation by Lemma 2.3). **Question**: Does there exist a finite graph $G$ that admits an orientation making every shortest odd cycle alternating, yet admits *no* 1-mono-2-coloring? (Directly testable via zero-float Rust SAT/exact search on small triangle-free / odd-girth-5 graphs and Schrijver/Kneser graphs $SG(n,k)$, $KG(n,k)$.)
- **Derivative Conjecture 3B (Doubly Iterated Mycielskians)**:
  For all $r_1, r_2, k \ge 1$, does $M_{r_2}(M_{r_1}(C_{2k+1}))$ admit a closed-form 1-mono-2-coloring (hence an orientation making every shortest odd cycle alternating)? More generally, if $G$ has odd girth $2k+1$ and admits a 1-mono-2-coloring whose monochromatic edges form a matching or acyclic cut, does $M_r(G)$ inherit a 1-mono-2-coloring for all $r \ge 1$?
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (exact finite witness or closed-form lifting theorem in `Init`-only Lean 4 + zero-float Rust SAT/DFS oracle).

## SEED-04: Critical-Boundary Phase Classification of Iterated Generalized Mycielskians $M_{r_2}(M_{r_1}(C_{2k+1}))$ (Derived from `2026-12-iterated-mycielskian-separation`, 2026-12-23)
- **Origin**: Theorem 1 reduces all non-critical steps ($2r_2+1 \neq g_{\mathrm{odd}}(H)$) to level-parity or pullback, leaving only the critical boundary $2r_2+1 = g_{\mathrm{odd}}(M_{r_1}(C_{2k+1})) = \min(2k+1, 2r_1+1)$. At $g_{\mathrm{odd}}=5$, we observed a sharp three-way transition across $r_1 \in \{2,3,4\}$ for $M_2(M_{r_1}(C_5))$: not good ($r_1=2$), good but not 1-mono-2-colorable ($r_1=3$), and 1-mono-2-colorable ($r_1=4$).
- **Derived Conjectures**:
  1. **Critical Triple-Collision Obstruction ($r \ge 3$)**: Does $M_r(M_r(C_{2r+1}))$ fail goodness for every $r \ge 2$ (generalizing Theorem 2 at $r=2$), or does higher odd girth $2r+1 \ge 7$ restore goodness?
  2. **Threshold in $M_r(M_{r_1}(C_{2r+1}))$**: For fixed $r \ge 2$, determine the exact threshold $r_1^*(r)$ above which $M_r(M_{r_1}(C_{2r+1}))$ becomes good and above which it becomes 1-mono-2-colorable (e.g., whether $r_1 = r+1$ always yields a separation witness and $r_1 \ge r+2$ restores 1-mono-2-colorability).
- **Recommended Pipeline**: Rust SAT/LRAT scout + pure-kernel Lean 4 (`Init`-only) certificates + general $r$ structural proof.

## [SEED-07] Universal Hermitian Positivity and $(\operatorname{Tr}\rho_{AB}^4)^m$ Upper Bound for Non-Involutive Dicyclic Replicas ($m \ge 2$)

- **Origin**: Distilled by `D0` from the sharp $m=1$ vs. $m \ge 2$ dichotomy proved in `2026-12-nonabelian-gram-multientropy` (`night/2026-12-23-nonabelian-gram-multientropy`).
- **Open Conjecture**: For every integer $m \ge 2$ and every finite-dimensional Hermitian matrix $\rho_{AB}$ (definite or indefinite),
  $$0 \le Z_{\mathrm{Dic}_m}(\rho_{AB}; r, s, 1) \le (\operatorname{Tr}\rho_{AB}^4)^m.$$
- **Why Non-Trivial**: At $m=1$ ($\mathrm{Dic}_1 \cong \mathbb{Z}_4$), we proved universal Hermitian positivity is **false** ($Z_{\mathrm{Dic}_1}(W) = -2 < 0$), and for $m \ge 3$ we proved the naive bound $(\operatorname{Tr}\rho_{AB}^{2m})^2$ is **false** on the maximally mixed state by a factor $d_B^{m-2}$. Yet for $m = 2$ ($Q_8$) and $m = 3$ ($\mathrm{Dic}_3$), exact zero-float Gaussian-integer Rust testing found 0 violations across 2,000 ($Q_8$) and 100 ($\mathrm{Dic}_3$) random indefinite complex Hermitian $4\times 4$ matrices.
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` if a sum-of-squares or higher-order Gram factorization exists; `TIER_B_LIGHTWEIGHT_COMMUNITY` / GitHub Actions matrix search if seeking subtle indefinite counterexamples at $d_A, d_B \ge 3$.

## [SEED-08] Analytic $m \to 1$ Replica Limit and Continuity of Non-Abelian Dihedral-Gram Multi-Entropy ($q \ge 4$)

- **Origin**: Distilled by `D0` from Theorem 1 of `2026-12-nonabelian-gram-multientropy` (`Z_{D_{2m} \times \mathbb{Z}_2^{q-3}}(\rho) = \operatorname{Tr}(\mathcal{K}^m)`).
- **Problem Statement**: Define the normalized slice Gram operator $\hat{\mathcal{K}} := \mathcal{K} / \operatorname{Tr}\mathcal{K}$ for $q \ge 4$ and its analytic $m \to 1$ replica limit $S^{\mathrm{DG}}(A_1 : \dots : A_q) := -\frac{1}{2^{q-2}} \operatorname{Tr}(\hat{\mathcal{K}} \ln \hat{\mathcal{K}})$. Establish exact subadditivity, continuity bounds (Fannes–Audenaert-type), and whether $S^{\mathrm{DG}}$ satisfies multipartite LOCC monotonicity or exhibits a sharp threshold where party-merging fails.
- **Recommended Formalization Tier (`D3`)**: `TIER_C_TARGETED_HEAVY` (requires real/complex logarithm, von Neumann entropy inequalities, and spectral continuity in Mathlib via CI offload).

## [SEED-09] Exact Critical-Boundary Goodness Threshold $r_1^{\mathrm{good}}(r)$ in $M_r(M_{r_1}(C_{2r+1}))$ ($r \ge 3$)

- **Origin**: Distilled via `D0` from `2026-12-double-mycielskian-classification` (`night/2026-12-24-double-mycielskian-classification`), which settled the exact $1$-mono-$2$-colorability threshold at $r_1 = 2r$ for all $r \ge 1$.
- **Open Question**: For $r = 2$, $M_2(M_2(C_5))$ is not good whereas $M_2(M_3(C_5))$ is already good (yet not $1$-mono-$2$-colorable, `aiXiv:2612.09082`), so $r_1^{\mathrm{good}}(2) = 3 < 4 = 2r$. For general $r \ge 3$, determine the exact threshold $r_1^{\mathrm{good}}(r) \in [r+1, 2r]$ at which $M_r(M_{r_1}(C_{2r+1}))$ admits an orientation making every $(2r+1)$-cycle alternating. In particular, does $M_r(M_r(C_{2r+1}))$ fail goodness for all $r \ge 2$, and is $M_r(M_{r+1}(C_{2r+1}))$ always good (yielding an infinite family of odd-girth-$(2r+1)$ separation witnesses for every $r \ge 2$)?
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (Rust SAT/LRAT scout + pure-kernel Lean 4 LRAT/orientation checker + general-$r$ orientation construction).

## [SEED-10] Higher-Depth Iterated Generalized Mycielskian Staircase Barrier ($t \ge 3$)

- **Origin**: Distilled via `D0` from `2026-12-double-mycielskian-classification` (Theorem 1 sharpness at depth $t = 2$ and Theorem 2 linear threshold $r_1 \ge 2r$).
- **Open Question**: For $t$-fold iterated generalized Mycielskians $M_{r_t}(\cdots M_{r_1}(C_{2k+1}) \cdots)$ ($t \ge 3$), characterize the exact set of tuples $(r_1, \dots, r_t, k) \in \mathbb{Z}_{\ge 1}^{t+1}$ that are $1$-mono-$2$-colorable at odd girth $\min(2k+1, 2r_1+1, \dots, 2r_t+1)$. Does the sub-girth equal-height depth barrier remain $t = 2$ for arbitrary non-bipartite bases of odd girth $> 2r+1$, and how does the $r_1 \ge 2r$ linear barrier generalize to the critical tuple $(r_1, \dots, r_{t-1})$ when $r_t = k$?
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (zero-float Rust phase-map explorer + `Init`-only Lean 4 walk-level formalization).

## [SEED-11] Even-$m$ Universal Hermitian Positivity and $(\operatorname{Tr}\rho_{AB}^4)^{2k}$ Upper Bound for Dicyclic Replicas ($Q_8, \mathrm{Dic}_4, \dots$)

- **Origin**: Distilled by `D0` from the sharp odd-vs-even parity dichotomy proved in `2026-12-dicyclic-parity-obstruction` (`night/2026-12-24-dicyclic-parity-obstruction`), which unconditionally refuted Conjecture 4 of `aiXiv:2612.09088` for every odd $m \ge 3$ while proving $Z_{\mathrm{Dic}_{2k}}(W(a,b)) \ge 4a^{8k} \ge 0$ for every even $m = 2k \ge 2$ and exact $m=2$ saturation $Z_{Q_8}(W(a,0)) = 4a^8 = (\operatorname{Tr} W(a,0)^4)^2$.
- **Open Conjecture**: For every even integer $m = 2k \ge 2$ (in particular the quaternion group $Q_8 = \mathrm{Dic}_2$) and every finite-dimensional Hermitian matrix $\rho_{AB}$ (definite or indefinite), does
  $$0 \le Z_{\mathrm{Dic}_{2k}}(\rho_{AB}; r, s, 1) = \operatorname{Tr}(\Pi_{\mathrm{swap}} \mathcal{L}^{2k}) \le (\operatorname{Tr}\rho_{AB}^4)^{2k}$$
  hold unconditionally?
- **Evidence & Approach**: Exact zero-float Rust probes found $0$ violations across $4{,}000$ random indefinite complex Hermitian matrices at $m \in \{2, 4\}$. Since $\mathcal{L}^\dagger = P\mathcal{L}P$ and $[\mathcal{L}, \Pi_{\mathrm{swap}}] = 0$, the sign of $\operatorname{Tr}(\Pi_{\mathrm{swap}} \mathcal{L}^{2k})$ hinges on whether $\Pi_{\mathrm{swap}} \mathcal{L}^{2k}$ admits a Gram/sum-of-squares factorization or whether non-real complex-conjugate eigenvalue pairs $(\lambda, \bar{\lambda})$ in the $\Pi_{\mathrm{swap}} = -1$ sector can force $\operatorname{Re}(\lambda^{2k}) > 0$ large enough to beat the $\Pi_{\mathrm{swap}} = +1$ trace at $d_A, d_B \ge 3$.
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (pure-kernel `Init`-only Lean 4 sum-of-squares proof or explicit finite-dimensional counterexample witness).

## [SEED-12] All-$m$ Physical Quantum State (PSD) Positivity for Non-Involutive Dicyclic Replicas ($\rho_{AB} \succeq 0$)

- **Origin**: Distilled by `D0` from `2026-12-dicyclic-parity-obstruction`: every odd-$m$ counterexample $W(a,b)$ is indefinite ($\pm a$ diagonal split), whereas exact zero-float Rust probes found $0$ violations across $4{,}000$ random positive semidefinite (PSD) density matrices $\rho_{AB} \succeq 0$ at odd orders $m \in \{3, 5\}$.
- **Open Conjecture**: Whenever $\rho_{AB} \succeq 0$ is a finite-dimensional positive semidefinite density operator, does $Z_{\mathrm{Dic}_m}(\rho_{AB}; r, s, 1) \ge 0$ hold for \emph{every} integer $m \ge 1$ (including $m = 1$ and all odd $m \ge 3$)?
- **Evidence & Approach**: For $\rho_{AB} = M M^\dagger \succeq 0$, the 4-strand transfer matrix $\mathcal{L}$ inherits additional complete-positivity / partial-transpose structure on the $B$-slices $R_{a_0, a_1} = M_{a_0} M_{a_1}^\dagger$. Either establish an explicit sum-of-squares or positive-operator trace inequality for $\operatorname{Tr}(\Pi_{\mathrm{swap}} \mathcal{L}^m)$ on $\rho_{AB} = M M^\dagger$, or hunt for a minimal PSD counterexample at $m = 1$ or $m = 3$ via zero-float Rust optimization.
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (algebraic Gram/SoS identity or explicit integer PSD witness $M M^\dagger$ over $\mathbb{Z}[i]$).

## [SEED-13] Cyclic Bi-Distinct Directed Terrace Sufficiency for $n \equiv 2, 10 \pmod{12}$ (Explicit Parametric Construction & $\Z_{34}, \Z_{38}$ Witnesses)

- **Origin**: Distilled by `D0` from Conjecture 1 of `2026-12-bidistinct-abelian-terraces` (`night/2026-12-24-bidistinct-abelian-terraces`).
- **Conjecture / Target**: Does every cyclic group $\Z_n$ with $n \equiv 2 \text{ or } 10 \pmod{12}$ ($n \ge 2$) admit a bi-distinct directed terrace? Construct explicit general parametric families (or inductive doubling/extension rules preserving both $\{d_i\} = \Z_n \setminus \{0\}$ and $\{s_i\} = \Z_n \setminus \{0\}$) and certify witnesses starting at $\Z_{34}, \Z_{38}, \Z_{46}, \Z_{50}$.
- **Recommended Pipeline**: Zero-float Rust SAT/dancing-links/backtracking probe for $n \in \{34, 38, 46, 50\}$ to extract structural symmetry patterns (such as palindromic/skew-symmetric difference-sum pairings), followed by pure-kernel Tier A Lean 4 (`Init`-only) verification of any closed-form infinite family.

## [SEED-14] Exact $\mathcal{R}_3$–$\mathcal{R}_4$ Coupling and Leftover-Pair Obstruction at $r = 9$ (JKT Question 6.1)

- **Origin**: Distilled by `D0` from Theorem 1 of `2026-12-ar8-exact-37` (`(5, 8)`-biregular $\mathcal{R}_3$–$\mathcal{R}_4$ incompatibility on $[8]$ with $\max(|\mathcal{R}_3| + |\mathcal{R}_4|) = 35$, uniquely at $|\mathcal{R}_3| = 0$, and $\le 31$ for $|\mathcal{R}_3| \ge 1$).
- **Problem Statement**: For $r = 9$ (where $\lceil r/2 \rceil = 5$, $\lfloor r/2 \rfloor = 4$, and Erdős–Ko–Rado gives $|\mathcal{R}_4| \le \binom{8}{3} = 56$ since disjoint $4$-sets leave a singleton of size $1$), two disjoint representatives $A \in \mathcal{R}_3$ and $B \in \mathcal{R}_4$ leave a pair $X = [9] \setminus (A \cup B)$ of size $2$, which is forbidden unless $f(X) \in \{f(A), f(B)\}$ (impossible by minimality!). Thus every $A \in \mathcal{R}_3$ is incompatible with all $\binom{6}{4} = 15$ disjoint $4$-sets $B \in \mathcal{R}_4$. Determine the exact Pareto frontier $\max_{|\mathcal{R}_3| = k} |\mathcal{R}_4|$ over all intersecting $3$-uniform families $\mathcal{R}_3 \subseteq \binom{[9]}{3}$ ($0 \le k \le \binom{8}{2} = 28$) and intersecting $4$-uniform families $\mathcal{R}_4 \subseteq \binom{[9]}{4}$, and test whether $\max(|\mathcal{R}_3| + |\mathcal{R}_4|) = 56$ is attained uniquely at $|\mathcal{R}_3| = 0$ with a strict drop for $|\mathcal{R}_3| \ge 1$.
- **Why Non-Trivial**: Lifts the exact $\mathcal{R}_3$–$\mathcal{R}_4$ coupling engine from $r = 8$ to the first odd case above $7$, where $\mathcal{R}_4$ is no longer a complement-paired middle layer ($\binom{9}{4} = 126$ vs. EKR cap $56$) and both $\mathcal{R}_3$ and $\mathcal{R}_4$ are independently intersecting.
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (zero-float Rust exact branch-and-bound + Actions matrix offload if needed for full $r = 9$ partition sweep, paired with `Init`-only Lean 4 incidence/obstruction laws).

## [SEED-15] Unconditional Determination and Extremal Representative Uniqueness for $\operatorname{ar}^*(9)$

- **Origin**: Distilled by `D0` from Theorems 2–3 of `2026-12-ar8-exact-37` ($\operatorname{ar}^*(8) = 37$ and unique extremal signature $(c_1, |\mathcal{R}_2|, |\mathcal{R}_3|, |\mathcal{R}_4|) = (1, 1, 0, 35)$).
- **Problem Statement**: Settle Question 6.1 of Janjić–Kamčev–Tukara (`arXiv:2612.30376v1`) unconditionally at $r = 9$: determine whether $\operatorname{ar}^*(9) = \binom{8}{5} + c(5) = 56 + 3 = 59$ (yielding $\operatorname{ar}(8s, 8, M_s) = \binom{8s-9}{8} + 60$ for all sufficiently large $s$), and test whether every extremal RPF coloring on $[9]$ has a unique minimum-size representative profile $(c_1, |\mathcal{R}_2|, |\mathcal{R}_3|, |\mathcal{R}_4|)$ (or whether odd-$r$ layer asymmetry permits non-unique extremal profiles).
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` + `github-actions` `rust-shard` matrix offload over the $p(9) = 30$ singleton partitions of $[9]$ with $S_9$ stabilizer symmetry breaking.

## [SEED-16] Anomaly-Extended One-Counter SPA Classification of `{0.53, 0.55} × {0.31, 0.33}`

- **Origin**: Distilled by `D0` from `papers/2026-12-partizan-octal-spa/` (`night/2026-12-25-partizan-octal-spa`), where `0.57:0.31` (slope-1) and `0.57:0.33` (slope-1/2) were unconditionally settled while the sibling block `{0.53, 0.55} × {0.31, 0.33}` failed pure 1-bit parity SPA rules (`[4]` for `0.53:*`, `[1,4]`/`[5]` for `0.55:*`).
- **Conjecture**: For every game $G \in \{0.53, 0.55\} \times \{0.31, 0.33\}$ and every finite multiset $M$ of positive heap sizes, the normal-play outcome $o(M) \in \{\mathrm{L}, \mathrm{R}, \mathrm{N}, \mathrm{P}\}$ is decided by an extended one-counter SPA $\Phi(M) = (Q(M), q(M), s(M))$ with finite-state guard $Q(M)$ over small heaps ($h \le h_0$), $q(M) = n_2$, $W(M) = s(M) - q(M) - p(Q(M))$, and Right-controlled slope $s(M) = \sum_{h \ge h_+} \lfloor \alpha_G (h - h_+) \rfloor n_h$ where $\alpha_G = 1$ for $G \in \{0.53,0.55\}\times\{0.31\}$ and $\alpha_G = 1/2$ for $G \in \{0.53,0.55\}\times\{0.33\}$.
- **Why Non-Trivial**: Single-heap $\mathrm{P}$-anomalies ($h=4$ for `0.53:*`, $h=5$ for `0.55:*`) break pure 1-bit parity $p(M) = n_1 \bmod 2$ in Theorem 2, testing whether the $b_1$-bit slope-doubling mechanism survives finite-state guard enrichment.
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` (zero-float Rust DP up to $N = 28$ to identify $Q(M)$ and $(h_+, 2)$ Myhill–Nerode witnesses, followed by pure-kernel `Init`-only Theorem 1 extension).

## [SEED-17] One-Counter Rank & Slope-Doubling Dichotomy on `{0.60..0.63}` and `{0.64..0.67}`

- **Origin**: Distilled by `D0` from the `0.57:0.31` vs. `0.57:0.33` slope jump in `papers/2026-12-partizan-octal-spa/` (`night/2026-12-25-partizan-octal-spa`), leaving 40 unclassified games in Liang `arXiv:2612.33204v1` Problem 8.1.
- **Conjecture**: Across the two remaining triangular blocks on $\{0.60..0.63\}$ and $\{0.64..0.67\}$ in `arXiv:2612.33204v1` Problem 8.1, at least one game $G$ either (a) is *non-one-counter* (no single integer counter $W$ and finite state $Q$ decide $o(M)$ on all multisets), or (b) satisfies a strict slope-ratio doubling $\alpha(L, R') = 2\alpha(L, R)$ induced solely by clearing Right's $b_1$ bit in $e_2$.
- **Why Non-Trivial**: Every game settled so far falls in 1-counter semilinear rank with $\alpha \in \{1/2, 1\}$; the triangular blocks couple larger Left octal digits ($e_1 \in \{6,7\}$), probing whether Problem 8.1 alternative (iii) genuinely requires rank $\ge 2$ counters.
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` for rank-1 SPA proofs; `TIER_B_LIGHTWEIGHT_COMMUNITY` if proving a rank-2 pumping lower bound.

## [SEED-18] [DONE — 2026-12-27, `papers/2026-12-octal-33-spa/`] Mixed-Budget vs. Generalized Up-Star SPA Dichotomy for `0.53:0.33` and `0.55:0.33`
- **Source Paper**: `papers/2026-12-upstar-octal-spa` (`2026-12-25`)
- **Exact Mathematical Statement / Question**: In `0.55:0.33`, does the single-heap $\mathrm{R}$ outcome at $h=6$ witness an exact mixed pair budget (Liang `arXiv:2612.33204v1`, Def. 2.2), or does it admit a slope-$1/2$ one-counter SPA with $\Delta W_R \ge -2$? For `0.53:0.33` (which breaks $\Phi_{53}$ at $[6]\mapsto\mathrm{N}$ and $[6,2]\mapsto\mathrm{R}$), does a modified $(W,p,c) \in \mathbb{Z}\times\{0,1\}\times\{0,\dots,K\}$ specification with $h\mapsto(h-2)$ Right-deltas unconditionally classify all finite positive-heap multisets?
- **Motivation**: Restoring Right's $b_1$ bit in $e_2=3$ destroys Lemma 2's $\Delta W_R \ge -1$ invariant, yielding $256$ (`0.53:0.33`) and $682$ (`0.55:0.33`) mismatches vs. $\Phi_{53}/\Phi_{55}$ across $1{,}597$ partitions ($N \le 18$), plus a single-heap $\mathrm{R}$ outcome at $[6]$ in `0.55:0.33`.
- **Concrete Rust Probe / Falsification Test**: Run zero-unsafe, zero-float normal-play DP for both games up to $N \le 28$ ($18{,}460$ partitions) and sweep single-heap outcomes for $1 \le h \le 100$; test candidate mixed pair budgets and slope-$1/2$ or $K$-capped $(W,p,c)$ rules.
- **Estimated Lean 4 Tier**: `TIER_A_INIT_STD`

## [SEED-19] Capped-Infinitesimal One-Counter SPA Coverage Across the 38 Open Games of Problem 8.1
- **Source Paper**: `papers/2026-12-upstar-octal-spa` (`2026-12-25`)
- **Exact Mathematical Statement / Question**: Among the $38$ remaining open two-digit partizan octal games in Liang `arXiv:2612.33204v1` Problem 8.1, determine which admit an exact generalized one-counter SPA $(W,p,c) \in \mathbb{Z}\times\{0,1\}\times\{0,\dots,K\}$ (with $K \le 3$ and possibly shifted slope $s \in \{1,2\}$). Conjecture: every game in this set with Right code $e_1=3, e_2=1$ (no Right $2$-reduction $b_1$ bit) admits a slope-$1$ weight $w$ with $\min\Delta W_R \ge -1$ and has no single-heap $\mathrm{R}$ outcomes whenever $\min_h w(h) \ge -1$.
- **Motivation**: Completing the entire `:0.31` column (`0.53`, `0.55`, `0.57`) showed that lifting $1$-bit parity SPAs to a $3$-state infinitesimal counter ($K=2$) suffices whenever $e_2=1$ caps Right's step size at $\Delta W_R \ge -1$.
- **Concrete Rust Probe / Falsification Test**: Automated zero-float Rust census across all $38$ open games ($0 \le N \le 22$), fitting $(w, \mathrm{isOne}, \mathrm{cwt}, K)$ and checking for $0$ DP mismatches and single-heap $\mathrm{R}$ outcomes ($h \le 100$).
- **Estimated Lean 4 Tier**: `TIER_A_INIT_STD`

## [SEED-20] Non-Cyclic Sylow-3 Sufficiency & Order-54 Separation ($\Z_2 \times \Z_3^3$ and $\Z_2 \times \Z_3 \times \Z_9$)

- **Origin**: Distilled by `D0` from Theorem 3 (Order-18 separation $\Z_{18}$ vs. $\Z_2 \times \Z_3^2$) and Conjecture 2 of `2026-12-bidistinct-abelian-terraces`.
- **Conjecture / Target**: Currently $\Z_2 \times \Z_3^2$ is the sole non-cyclic witness. At the next order with non-cyclic Sylow $3$-subgroups ($n = 54$), determine whether both $\Z_2 \times \Z_3^3$ and $\Z_2 \times \Z_3 \times \Z_9$ admit bi-distinct directed terraces (or whether $\Z_2 \times \Z_3 \times \Z_9$, which projects onto $\Z_9$ with fiber $6$ divisible by $3$, reveals a finer $3$-adic higher-moment obstruction).
- **Recommended Pipeline**: Zero-float Rust constraint-propagation search (or GitHub Actions matrix offload if order-54 search requires sharding) + pure-kernel Tier A Lean 4 (`Init`-only) witness/obstruction certification.

## [SEED-21] Universal $b_1$-Bit Slope-Doubling Law Across the 36 Open Games of Problem 8.1
- **Source Paper**: `papers/2026-12-octal-33-spa/` (`2026-12-27`), Theorem 3(2).
- **Exact Statement**: Let $(L:R,\, L:R')$ be any pair among the $36$ remaining open two-digit partizan octal games in Liang (`arXiv:2612.33204v1`, Problem 8.1) sharing Left code $L$ whose Right codes differ solely in the $2$-reduction bit $b_1$ of $e_2$ ($e_2(R') = e_2(R) + 2$, $e_2(R) \bmod 4 \in \{0,1\}$). If both admit one-counter SPAs with asymptotic counter slopes $\alpha(L:R), \alpha(L:R') \in \mathbb{Q}_{>0}$, then $\alpha(L:R) = 2\,\alpha(L:R')$. Equivalently, test whether any paired open game violates $\alpha(L:R)/\alpha(L:R') = 2$ or exits rank-$1$ one-counter class.
- **Why Non-Trivial**: Directly lifts the complete `{0.53, 0.55, 0.57} × {0.31, 0.33}` dichotomy (`0.33 → 0.31` uniformly doubles $\alpha : 1/2 \to 1$) to test whether clearing Right's $b_1$ bit is a universal slope-doubling operator or breaks down for larger Left/Right octal digits.
- **Rust DP Falsification Hook & Lean 4 Tier**: Zero-float Rust DP sweep ($0 \le N \le 24$, single-heap $h \le 100$) extracting candidate $(w, \alpha)$ across all $b_1$-paired open games; falsified by any pair with $\alpha(L:R) \neq 2\alpha(L:R')$ or non-semilinear residuals. Lean 4: `TIER_A_INIT_STD` (rank-$1$ SPAs); `TIER_B_LIGHTWEIGHT_COMMUNITY` if proving a rank-$2$ separation.

## [SEED-22] Parity-Asymmetric Absorbing-Monoid Shifts in the Remaining 36 Open Games
- **Source Paper**: `papers/2026-12-octal-33-spa/` (`2026-12-27`), Theorem 2.
- **Exact Statement**: Call an extended one-counter SPA over $\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z}) \times Q$ (with absorbing $\infty \in Q$) *parity-asymmetric absorbing* if replacing $q = 0$ by $q = \infty$ leaves every $p = 1$ cell invariant while shifting at least two $p = 0$ cells strictly toward $\mathcal{R}$ (as in `0.53:0.33`: `(-1,0): N → R`, `(0,0): P → R`). **Conjecture**: Among the $36$ open games in `arXiv:2612.33204v1` Problem 8.1, every one-counter SPA with an absorbing state $\infty$ satisfies $q = 0 \to \infty$ invariance on all $p = 1$ cells and confines all $p = 0$ shifts to $|W| \le 1$; no game exhibits an isolated $p = 1$ shift or $|W| \ge 2$ jump.
- **Why Non-Trivial**: Lifts Theorem 2's unexpected monoid mechanism—where $h \ge 6$ activates $q = \infty$ asymmetrically on $p = 0$ instead of translating $W$ uniformly—to test whether parity-selective absorption is a structural law of partizan octal games.
- **Rust DP Falsification Hook & Lean 4 Tier**: Zero-float Rust outcome-table fitter ($0 \le N \le 24$) comparing $(W, p, q=0)$ against $(W, p, q=\infty)$ slices across all $36$ open games; falsified by any $p = 1$ cell change or $|W| \ge 2$ shift. Lean 4: `TIER_A_INIT_STD` (`Init`-only).

## SEED-31: Parametric Non-Goodness of $M_r(M_{2r-2}(C_{2r+1}))$ and Uniform All-$r$ Threshold $r_1^{\\mathrm{good}}(r) = 2r - 1$ (Derived from `2026-12-mycielskian-goodness-threshold`, 2026-12-28)
- **Statement**: Prove uniformly for all $r \ge 2$ that $M_r(M_{2r-2}(C_{2r+1}))$ is not good at odd girth $2r+1$ (establishing $r_1^{\\mathrm{good}}(r) = 2r - 1$; warm-up sub-target: $M_r(M_r(C_{2r+1}))$ not good for all $r \ge 2$).
- **Why Non-Trivial**: Instance-level pure-kernel refutation trees grow rapidly (`317`, `1508`, `2488` cited cycles for $r=2,3$); all-$r$ requires a uniform symbolic parity or implication-cycle obstruction around the missing staircase level at $v_{\\mathrm{peak}}$.
- **Feasibility**: Zero-float Rust probe on $r=4$ ($M_4(M_6(C_9))$, $M_4(M_4(C_9))$) to extract minimal UNSAT cores and identify an $r$-indexed forcing motif, then formalize directly by induction on $r$ in Tier A (`Init`-only) Lean 4.

## SEED-32: Strict Growth of the Second-Order Goodness Threshold $r_2^{\\mathrm{good}}(r)$ in Triply Iterated Generalized Mycielskians (Derived from `2026-12-mycielskian-goodness-threshold`, 2026-12-28)
- **Statement**: Define $r_2^{\\mathrm{good}}(r) = \min\{t \ge r : M_r(M_r(M_t(C_{2r+1}))) \text{ is good}\}$. Determine $r_2^{\\mathrm{good}}(2)$ exactly and test whether $M_r(M_r(M_{2r-1}(C_{2r+1})))$ is non-good for all $r \ge 2$ (hence $r_2^{\\mathrm{good}}(r) \ge 2r > r_1^{\\mathrm{good}}(r)$).
- **Why Non-Trivial**: Setting the outer lift $s_1 = r$ introduces coupled triple-level $(2r+1)$-cycles where the single-peak local-source modification can collide across copies.
- **Feasibility**: Rust scan on $M_2(M_2(M_t(C_5)))$ ($t=3,4,5,6$) and $M_3(M_3(M_5(C_7)))$; witnesses or compact refutation trees directly checkable in Tier A (`Init`-only) Lean 4.

## [SEED-35] Uniform Positivity Floor for Multipartite Dihedral-Gram Partition Functions ($q \ge 5$)

- **Origin**: Distilled by `D0` from the open gap identified in `2026-12-dihedral-gram-replica-limit` (Theorem 2(1), which proved $\operatorname{Tr}\mathcal{K} = Z_{\mathbb{Z}_2^2}(\rho) \ge (d_1^3 d_2^2 d_3^3)^{-1} > 0$ strictly at $q = 4$).
- **Problem Statement**: For every $q \ge 5$ and every finite-dimensional trace-$1$ Hermitian operator $\rho$ on $\bigotimes_{j=1}^{q-1} \mathcal{H}_{A_j}$, prove an explicit strictly positive lower bound $Z_{\mathbb{Z}_2^{q-2}}(\rho) = \operatorname{Tr}\mathcal{K}(\rho) \ge c(d_1, \dots, d_{q-1}) > 0$ (or exhibit a valid density operator with $Z_{\mathbb{Z}_2^{q-2}}(\rho) = 0$).
- **Recommended Formalization Tier (`D3`)**: `TIER_A_INIT_STD` / `TIER_C_TARGETED_HYBRID` (inductive hypercube Cauchy–Schwarz bound on diagonal slice blocks + Rust witness check at $q=5$).

## [SEED-36] Exact Multipartite LOCC-Monotone Modification of the Dihedral-Gram Slice Operator

- **Origin**: Distilled by `D0` from Theorem 3(2) of `2026-12-dihedral-gram-replica-limit` (exact $2^{q-2}$-fold deterministic LOCC amplification of $S^{\mathrm{DG}}$ on $\mathrm{GHZ}_q$ via local $X$-basis measurements).
- **Problem Statement**: Determine whether replacing the raw slice normalization $\hat{\mathcal{K}} = \mathcal{K}/\operatorname{Tr}\mathcal{K}$ with the *unnormalized* log-ratio $-\ln \operatorname{Tr}(\mathcal{K}^m)$ or a convex-roof/symmetrized Coxeter average restores weak or strong LOCC monotonicity across $q \ge 4$ qubit pure states, or whether every non-abelian dihedral-Gram functional fails pure-state LOCC monotonicity on $\mathrm{GHZ}_q$.
- **Recommended Formalization Tier (`D3`)**: `TIER_C_TARGETED_HYBRID` (exact Rust optimization over local Kraus channels + Lean 4 certificate of any surviving monotone or minimal counterexample).
## [SEED-33] Switching-Class Rigidity & Exact Enumeration of $\{T_4, S_4\}$-Extremal Tournaments
- **Source Paper**: `papers/2026-12-skew-doubling-c4-rigidity/` (`2026-12-28`), Theorem 5.1 & Remark 5.2.
- **Exact Statement**: Prove that for every $k \ge 1$, a $k$-vertex tournament $A$ satisfies $(k-3)c_3(A) = 2c_4(A)$ (equivalently, every induced $4$-subtournament lies in $\{T_4, S_4\}$, avoiding $C_3^\pm$) if and only if $A$ is Seidel-switching-equivalent (reversing all arcs across some cut $(X, V \setminus X)$) to a transitive tournament $U_k$. Deduce that the exact labeled maximizer count for $c_4(D(A))$ is $(k-1)!\,2^{k-1}$ for all $k \ge 1$.
- **Why Non-Trivial**: Connects an extremal $4$-cycle inequality on the $2k$-vertex skew-doubled tournament $D(A)$ to a global cut-equivalence rigidity theorem; the factor $(k-1)!\,2^{k-1}$ (rather than $k!\,2^{k-1}$) requires proving that the stabilizer of the transitive switching class under switching plus relabeling has exact order $k$.
- **Rust Probe & Lean 4 Tier**: Exhaustive Rust census already matches $1, 2, 8, 48, 384, 3{,}840 = (k-1)!\,2^{k-1}$ for $1 \le k \le 6$; Rust backtracking can verify $k = 7, 8$. Pure-`Init` Lean 4 (`TIER_A_INIT_STD`) is tractable via induction on $k$ after switching $N^-(v)$ to make a fixed vertex $v$ a source.

## [SEED-34] Finite-Fiber $c_5(D(A))$ Decomposition and $2$-Adic Rigidity Under Iterated Skew Doubling
- **Source Paper**: `papers/2026-12-skew-doubling-c4-rigidity/` (`2026-12-28`), Theorems 3.2 & 4.2.
- **Exact Statement**: Determine the exact finite-fiber expansion of the directed $5$-cycle count $c_5(D(A))$ over $s$-vertex subsets of $A$ ($s \in \{2, 3, 4, 5\}$) as a linear combination of $\binom{k}{s}$ and induced subtournament invariants ($c_3(A), c_4(A), c_5(A)$, plus any mixed $5$-vertex motifs if $s = 5$ does not collapse). Determine the sharpest modulus $2^{r(k)}$ making $c_5(D(A)) \bmod 2^{r(k)}$ independent of $A$, and test whether $D^{(m)}(A)$ exhibits a linear-in-$m$ $2$-adic rigidity tower.
- **Why Non-Trivial**: Unlike $c_3$ and $c_4$, $5$-cycles wrap asymmetrically between the two copies of $A$ (profiles $(4,1)$ and $(3,2)$), testing whether skew doubling's cancellation persists beyond $4$-cycles or forces a new invariant at the first non-trivial power of $2$.
- **Rust Probe & Lean 4 Tier**: Exhaustive zero-float Rust enumeration across all $33{,}867$ tournaments for $k \le 6$ directly solves for exact fiber coefficients and $2$-adic valuation; pure-`Init` Lean 4 (`TIER_A_INIT_STD`) via finite-fiber case splits on `Fin s -> Bool`.

## [SEED-39] Third Quantitative Stability Gap $\Delta_3(k)$ & Spectral Multiplicity Splitting at $k = 9$
- **Origin**: Distilled via Wave 3 `D1` audit from `papers/2026-12-tournament-second-stability-gap` (`night/2026-12-30-tournament-second-stability-gap`, `2026-12-30`).
- **Exact Statement**: For $k \ge 8$, determine the exact third positive spectral minimum $\Delta_3(k) := \min\{\Delta(T) : \Delta(T) > 2(k-4)\}$ above the second quantitative stability gap. Three minimal $(c_3, c_4)$ tournament representatives compete:
  1. two disjoint $3$-cycles $(c_3=2, c_4=0)$ giving $\Delta = 2(k-3)$;
  2. the strong $5$-tournament $S_5$ with $(c_3=3, c_4=2)$ giving $\Delta = 3k - 13$;
  3. the gap-$4$ single-arc reversal $U_k^{(0,4)}$ with $(c_3=3, c_4=3)$ giving $\Delta = 3(k-5)$.
  Note that $3(k-5) < 2(k-3)$ for $k = 8$ ($9 < 10$), they **collide** at $k = 9$ ($3(9-5) = 12 = 2(9-3)$), and $2(k-3) < 3(k-5)$ for all $k \ge 10$! Determine whether $\Delta_3(k) = \min(3(k-5), 2(k-3))$ for all $k \ge 8$, and whether single-class rigidity splits into a multi-class equality phase at $k = 9$ before re-stabilizing to disjoint-$C_3$ rigidity for $k \ge 10$.
- **Rust Probe & Lean 4 Tier**: Exhaustive zero-float Rust spectrum scan at $k = 6, 7$ plus targeted switching-class enumeration at $k = 8, 9, 10$; pure-`Init` Lean 4 (`TIER_A_INIT_STD`) via third-level $c_3$-switching gaps on $U_m$, $U_m^{(0,2)}$, and $U_m^{(0,3)}$.

## [SEED-40] Uniform Higher-Order Fiber Collapse at $k = 2d$ for Gap-$d$ Reversals $U_k^{(0,d)}$ ($d \ge 3$)
- **Origin**: Distilled via Wave 3 `D1` audit from Theorem 4 of `papers/2026-12-tournament-second-stability-gap` ($|\mathcal{F}_6| = 6 = 2(6-3)$ vs. $|\mathcal{F}_k| = k - 3$ for all $k \ge 7$ at $d = 3$).
- **Exact Statement**: For fixed $d \ge 3$ and $k \ge d + 3$, let $\mathcal{F}_k^{(d)}$ be the fiber (modulo complementation) of switching masks $X \subseteq [k]$ such that $(U_k^{(0,d)})^X$ attains the minimal $(c_3, c_4)$ pair $\bigl(d - 1,\, \binom{d-1}{2}\bigr)$ of $U_k^{(0,d)}$. Determine whether:
  1. $|\mathcal{F}_k^{(d)}| = k - d$ for all $k > 2d$ (only constant-on-$Q$ prefix cuts survive), and
  2. an exact $2\times$ (or higher) symmetry fiber collapse occurs at $k = 2d$ (generalizing $|\mathcal{F}_6^{(3)}| = 6 = 2(6-3)$ via balanced $|Q' \cap Q| = |Q' \cap O|$ swapping between the reversed block $Q$ of size $d+1$ and outer block $O$ of size $k - d - 1$).
- **Rust Probe & Lean 4 Tier**: Zero-float Rust exact mask sweeps for $d = 4$ ($7 \le k \le 14$) and $d = 5$ ($8 \le k \le 14$) directly test the $k = 2d$ threshold ($k = 8$ for $d = 4$, $k = 10$ for $d = 5$); structural proof and enumeration fit `TIER_A_INIT_STD` Lean 4.
