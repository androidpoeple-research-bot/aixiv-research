# Exact Determination and Extremal Uniqueness of the Anti-Ramsey Partition Number $\operatorname{ar}^*(8) = 37$

- **Branch**: `campaign/2026-12-ar8-exact-37`
- **Primary Anchor**: Ivan Janjić, Nina Kamčev, and Tadej Petar Tukara, *Anti-Ramsey problems for matchings, partitions and linear equations*, `arXiv:2612.30376v1 [math.CO]` (Dec 18, 2026), Question 6.1 and Proposition 4.7.
- **Predecessor**: MingKai Su, *Exact Determination of the Anti-Ramsey Partition Number $\operatorname{ar}^*(7) = 17$ and Universal Minimum-Size Representative Obstructions*, `aiXiv:2612.09094` / `doi:10.5281/zenodo.25565919` (Dec 2026).

## Main Theorems

1. **Theorem 1 ($\mathcal{R}_3$–$\mathcal{R}_4$ Incidence Law and Exact Coupling Bound on $[8]$)**:
   - For every rainbow-partition-free (RPF) coloring $f : \mathcal{P}([8])\setminus\{\emptyset, [8]\} \to \mathbb{N}$ (without loss of generality complement-symmetric), if $A \in \mathcal{R}_3$ is a minimum-size representative of a size-3 color and $B \in \mathcal{R}_4$ is a canonical minimum-size representative of a size-4 color ($7 \notin B$), then $A \cap B \neq \emptyset$ and $A \cap ([8]\setminus B) \neq \emptyset$ (equivalently $A \not\subset B$ and $A \cap B \neq \emptyset$).
   - The incompatibility graph between $\mathcal{S}_3 = \binom{[8]}{3}$ ($56$ sets) and canonical $\mathcal{S}_4$ ($35$ pairs) is $(5, 8)$-biregular.
   - Across all intersecting $3$-uniform families $\mathcal{R}_3 \subseteq \binom{[8]}{3}$ ($0 \le |\mathcal{R}_3| \le 21$), the exact maximum compatible $|\mathcal{R}_4|$ is
     $$\texttt{EXACT\_MAX\_R4} = [35, 30, 26, 23, 21, 20, 20, 16, 13, 11, 10, 10, 7, 5, 4, 4, 2, 1, 1, 0, 0, 0],$$
     matching the colex star lower bound at every $k \in \{0,\dots,21\}$. In particular, $\max(|\mathcal{R}_3| + |\mathcal{R}_4|) = 35$, achieved uniquely at $|\mathcal{R}_3| = 0$, and $|\mathcal{R}_3| + |\mathcal{R}_4| \le 31$ for all $|\mathcal{R}_3| \ge 1$.

2. **Theorem 2 (Unconditional Exact Determination $\operatorname{ar}^*(8) = 37$ and $7$-Uniform Hypergraph Corollary)**:
   - $\operatorname{ar}^*(8) = \binom{7}{4} + c(4) = 35 + 2 = 37$, removing the $f|_{\mathcal{S}_8} = \psi|_{\mathcal{S}_8}$ restriction of Janjić–Kamčev–Tukara Proposition 4.7 and settling Question 6.1 at $r = 8$.
   - Lower bound: explicit complement-symmetric 37-color RPF witness $f_{37}$ (color 0 on odd sizes $1,3,5,7$, color 1 on sizes $2,6$, and 35 distinct colors on canonical 4-set pairs), verified in pure-kernel Lean 4 (`AntiRamsey8.f37_is_rpf`, `f37_surj`, `f37_sym`) and over all $4{,}012$ partitions of $[8]$ with $\ge 3$ parts in Rust.
   - Upper bound: exhaustive zero-unsafe, zero-float Rust branch-and-bound with `EXACT_MAX_R4` pruning, allowed-set propagation, and $S_8$ stabilizer symmetry breaking closes all $22/22$ integer partitions of $8$ at target $38$ in $403{,}620$ nodes ($1.63\text{ s}$).
   - **Corollary**: Combined with Theorem 1.1 of Janjić–Kamčev–Tukara, for all sufficiently large $s$,
     $$\operatorname{ar}(7s, 7, M_s) = \binom{7s - 8}{7} + 38.$$

3. **Theorem 3 (Exact Extremal Representative Uniqueness at $r = 8$)**:
   - Every 37-color RPF coloring $f$ on $[8]$ has the unique minimum-size representative signature $(c_1, |\mathcal{R}_2|, |\mathcal{R}_3|, |\mathcal{R}_4|) = (1, 1, 0, 35)$: all 8 singletons share one color, there is a unique min-size-2 color, no min-size-3 color, and all 35 canonical 4-set pairs receive distinct colors.
   - Certified by closing all $21$ non-`[8]` partitions (including all 36 cases of $|\mathcal{R}_2| = 0, |\mathcal{R}_4| \ge 34$ on `[6,1,1]`) and `[8]` with $|\mathcal{R}_2| \ge 2$ at target $37$ ($668{,}850$ nodes, $2.80\text{ s}$), while the positive control on `[8]` with a single pair $\{0,1\}$ rediscovers the unique $(1, 1, 0, 35)$ representative family ($580{,}929$ nodes).

## Verification Boundary
- **Pure-kernel Lean 4.37.1 (`Init`-only, 0 Mathlib, 0 `sorry`, 0 `native_decide`)**: 24 exported theorems audited in `Verify.lean` (`lake build AntiRamsey8 Verify`: 15 jobs, 0 errors/warnings; `audit_lean_imports_and_axioms.py`: PASS), proving `r3_r4_forbid_law`, `r3_intersecting`, `pair_confinement_law`, `card_s3` (56), `card_s4_canon` (35), `r3_forbids_five_r4` (5), `r4_forbidden_by_eight_r3` (8), `r3_r4_small_k_bound`, `allowed_set_propagation_sound`, `allowed_set_propagation_contradiction`, and the 37-color witness (`f37_sym`, `f37_surj`, `f37_is_rpf`).
- **Standalone Rust Verifier (`#![forbid(unsafe_code)]`, zero floats, `-D warnings`, zero external crates)**: Certifies `EXACT_MAX_R4[0..=21]` (with brute-force cross-check for $k \le 4$), all 4,012 $\ge 3$-part partitions on the 37-color witness, 22/22 partitions at target 38 (`403,620` nodes), 22/22 uniqueness refutation at target 37 (`668,850` nodes), positive control at 37 (`580,929` nodes), and 6/6 live fault-injection tamper tests (`11.31 s` total).
