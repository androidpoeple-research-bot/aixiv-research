# Proposition: Unconditional One-Counter SPA Classification for the Partizan Octal Games 0.55:0.33 and 0.53:0.33

**Target Paper Directory:** `papers/2026-12-octal-33-spa/`
**Branch:** `night/2026-12-27-octal-33-spa`
**Primary Anchor:** Liang (Dec 20, 2026), *The Budgetary Hierarchy of Partizan Octal Games*, `arXiv:2612.33204v1` (Problem 8.1)
**Prior Work Built Upon:**
- `aiXiv:2612.10263` (`{0.45, 0.47} × {0.22, 0.23}`, `0.57:0.31`, `0.57:0.33`)
- `aiXiv:2612.10639` (`0.53:0.31`, `0.55:0.31`)
**Backlog Seed:** `SEED-18` (closes the entire `{0.53, 0.55, 0.57} × {0.31, 0.33}` 6-game block)
**D3 Formalization Tier:** `TIER_A_INIT_STD` (Lean 4.37.1, `Init`-only, 0 `sorry`, 0 `native_decide`)

## Main Theorems

### Theorem 1 (`0.55:0.33`: Boolean-Flag One-Counter SPA with Single-Heap $\mathcal{R}$-Anomaly)
For the two-digit partizan octal game $G = \mathbf{0.55:0.33}$ (Left moves $e_1 = 5, e_2 = 5$; Right moves $e_1 = 3, e_2 = 3$), define the additive-monoid homomorphism on finite multisets $M$ of positive integers:
- Counter weight $W(M) = \sum_{h \in M} w(h)$ with $w(1) = 0$, $w(2) = -1$, $w(3) = w(4) = w(5) = 0$, $w(6) = -1$, and $w(h) = \lfloor (h - 7)/2 \rfloor$ for $h \ge 7$ (asymptotic slope $\alpha = 1/2$).
- Parity $p(M) = (\sum_{h \in M} p(h)) \bmod 2$ with $p(h) = 1 \iff h \in \{1, 6\} \cup [7, \infty)$.
- Boolean flag $c(M) = \bigvee_{h \in M} c(h)$ with $c(h) = \mathrm{true} \iff h \in \{3, 4\} \cup [7, \infty)$.

Then for **every** finite multiset $M$ of positive integers, the outcome class $o(M) \in \{\mathcal{L}, \mathcal{R}, \mathcal{N}, \mathcal{P}\}$ is given unconditionally by:
- $W \ge 1 \implies \mathcal{L}$
- $W = 0, p = 1 \implies \mathcal{N}$
- $W = 0, p = 0, c = \mathrm{true} \implies \mathcal{L}$
- $W = 0, p = 0, c = \mathrm{false} \implies \mathcal{P}$
- $W = -1, p = 0 \implies \mathcal{N}$
- $W = -1, p = 1 \implies \mathcal{R}$
- $W \le -2 \implies \mathcal{R}$

Corollaries:
1. **Invisible $\mathcal{P}$-heap:** $h = 5$ has $(w, p, c) = (0, 0, \mathrm{false})$, hence $[5] = 0$ in the game-equivalence quotient ($o(M + [5]) = o(M)$ for all $M$).
2. **Unique single-heap $\mathcal{R}$-position:** $o([6]) = \mathcal{R}$ (and $[6] \equiv [1, 2]$), while $o([h]) \ne \mathcal{R}$ for all $h \ne 6$. This is the first game in the `{0.53, 0.55, 0.57} × {0.31, 0.33}` block exhibiting a single-heap $\mathcal{R}$-position.

### Theorem 2 (`0.53:0.33`: Absorbing-Parity-Asymmetric 4-State One-Counter SPA)
For the two-digit partizan octal game $G = \mathbf{0.53:0.33}$ (Left moves $e_1 = 5, e_2 = 3$; Right moves $e_1 = 3, e_2 = 3$), define the commutative-monoid homomorphism into $\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z}) \times Q$ where $Q = \{0, 1, 2, \infty\}$ under capped addition with absorbing element $\infty$:
- Counter weight $W(M) = \sum_{h \in M} w(h)$ with $w(1) = 0$, $w(2) = -1$, $w(3) = w(4) = 0$, $w(5) = w(6) = 1$, and $w(h) = \lfloor (h - 3)/2 \rfloor$ for $h \ge 7$ (asymptotic slope $\alpha = 1/2$).
- Parity $p(M) = (\sum_{h \in M} \mathbf{1}_{h=1}) \bmod 2$.
- Absorbing monoid component $q(M) \in \{0, 1, 2, \infty\}$: $q(M) = \infty$ if $\exists h \in M, h \ge 6$; otherwise $q(M) = \min(2, |\{h \in M : h = 3\}|)$.

Then for **every** finite multiset $M$ of positive integers, the outcome class $o(M)$ is given unconditionally by:
- **When $q = \infty$:**
  - $W \ge 2 \implies \mathcal{L}$
  - $W = 1, p = 1 \implies \mathcal{L}$; $W = 1, p = 0 \implies \mathcal{N}$
  - $W = 0, p = 1 \implies \mathcal{N}$; $W = 0, p = 0 \implies \mathcal{R}$
  - $W \le -1 \implies \mathcal{R}$
- **When $q \in \{0, 1, 2\}$:**
  - $W \ge 2 \implies \mathcal{L}$
  - $W = 1 \implies \mathcal{L}$ if $(p = 1 \lor q = 2)$, else $\mathcal{N}$
  - $W = 0 \implies \mathcal{N}$ if $p = 1$, else ($\mathcal{L}$ if $q \ge 1$, else $\mathcal{P}$)
  - $W = -1 \implies \mathcal{N}$ if $p = 0$, else $\mathcal{R}$
  - $W \le -2 \implies \mathcal{R}$

Note on the $q = \infty$ transition (referee-refined): transitioning from $q = 0$ to $q = \infty$ is **parity-asymmetric**—every $p = 1$ cell is invariant, while on $p = 0$, $\mathcal{L}$-winning loses $W = -1$ and $\mathcal{R}$-winning gains $W = 0$ (`(-1,0): N → R`, `(0,0): P → R`).

Corollaries:
1. **Invisible $\mathcal{P}$-heap:** $h = 4$ has $(w, p, q) = (0, 0, 0)$, so $o(M + [4]) = o(M)$ for all $M$.
2. **Exact additive inverse pair:** $h = 2$ has $(-1, 0, 0)$ and $h = 5$ has $(+1, 0, 0)$, so $o(M + [2, 5]) = o(M)$ for all $M$ (in particular $[2, 5] = 0$, $[2, 2, 5, 5] \in \mathcal{P}$).
3. **No single-heap $\mathcal{R}$-position:** $o([h]) \ne \mathcal{R}$ for all $h \ge 1$.

### Theorem 3 (Myhill–Nerode Non-Regularity & Complete 6-Game Slope-Doubling Dichotomy)
1. **No-DFA Impossibility:** Both `0.55:0.33` and `0.53:0.33` have infinitely many Myhill–Nerode equivalence classes over the positive-integer heap alphabet, hence admit no finite-state DFA classifier. (Explicit distinguishing families: $k$ copies of $[9]$ separated by copies of $[2]$ in `0.55:0.33`; $k$ copies of $[5]$ separated by copies of $[2]$ in `0.53:0.33`.)
2. **Complete `{0.53, 0.55, 0.57} × {0.31, 0.33}` Slope-Doubling Dichotomy:** Combining `aiXiv:2612.10263`, `aiXiv:2612.10639`, and Theorems 1–2 above settles all 6 games in the block unconditionally: clearing Right's $b_1$ bit (`0.33 → 0.31`) uniformly doubles the asymptotic counter slope $\alpha : 1/2 \to 1$ across all three Left codes `{0.53, 0.55, 0.57}`.

## Empirical Verification Anchor (Wave 1)
- Zero-float Rust DP (`/tmp/test_both_33_n28.rs`): **0 mismatches** across all **18,460 partitions ($0 \le N \le 28$)** for both `0.55:0.33` and `0.53:0.33`.
- Blind Wave-1 Referee (`c_2f9a7ba38b2259ab`): `CONDITIONAL_APPROVE` (`TIER_A_INIT_STD`), independent Python DP 0 conflicts through $N = 17$, exact wording of $q = \infty$ parity-asymmetry incorporated above.
