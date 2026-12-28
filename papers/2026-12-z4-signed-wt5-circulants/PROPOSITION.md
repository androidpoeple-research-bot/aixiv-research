# Complete Arithmetic Classification of Weight-5 Signed Orthogonal Circulants over $\mathbb{Z}/4\mathbb{Z}$

- **Seed ID**: `SEED-26` (lifted from `papers/2026-12-weight5-orth-circulants/`, `2026-12-27`)
- **Primary Anchor**: MacWilliams (1971), *JCTA* 10, 1–17; Alahmadi et al. / $\mathbb{Z}_4$-circulant & weighing matrix literature (`arXiv:1011.5382`, `arXiv:1801.06736`, `arXiv:2105.01208`)
- **Lean 4 Tier**: `TIER_A_INIT_STD` (pure `Init`, zero Mathlib, zero `sorry`, zero `native_decide`)

## Main Theorems

Let $n \ge 1$. A **signed circulant** of weight $w$ over $\mathbb{Z}/4\mathbb{Z}$ is $f(x) = \sum_{s \in S} \epsilon_s x^s \in (\mathbb{Z}/4\mathbb{Z})[x]/(x^n - 1)$ with $S \subseteq \mathbb{Z}/n\mathbb{Z}$, $|S| = w$, and $\epsilon_s \in \{+1, -1\}$. Its integer autocorrelation at shift $d \in \{0, \dots, n-1\}$ is $c_d = \sum_{a, b \in S,\, a-b \equiv d \pmod n} \epsilon_a \epsilon_b$. Orthogonality ($f(x)f(x^{-1}) = 1$ in $(\mathbb{Z}/4\mathbb{Z})[x]/(x^n - 1)$) holds iff $c_0 = w \equiv 1 \pmod 4$ and $4 \mid c_d$ for all $1 \le d < n$.

1. **Theorem 1 (Odd-Order Weight-Mod-8 Obstruction over $\mathbb{Z}/4\mathbb{Z}$)**: For every odd $n \ge 1$ and every signed orthogonal circulant $f$ over $\mathbb{Z}/4\mathbb{Z}$, $\operatorname{wt}(f) \equiv 1 \pmod 8$. In particular, no signed orthogonal circulant of weight $3$, $5$, or $7$ exists for any odd $n \ge 1$.
2. **Theorem 2 (Even-Order Antipodal-Pair Structure for $w \equiv 5 \pmod 8$)**: For every even $n = 2m \ge 2$ and every signed orthogonal circulant over $\mathbb{Z}/4\mathbb{Z}$ of weight $w \equiv 5 \pmod 8$, $c_m \equiv 4 \pmod 8$. In particular, for $w = 5$, $\Delta_n(S, m) = 4$ and $c_m = \pm 4$, so $S$ consists of two disjoint antipodal pairs $\{a, a+m\}, \{b, b+m\}$ with equal sign product $\epsilon_a\epsilon_{a+m} = \epsilon_b\epsilon_{b+m} \in \{\pm 1\}$ plus a fifth element $z$.
3. **Theorem 3 (Complete Arithmetic Classification of Weight-5 Signed Orthogonal Circulants over $\mathbb{Z}/4\mathbb{Z}$)**: For every integer $n \ge 1$, a weight-$5$ signed orthogonal circulant over $\mathbb{Z}/4\mathbb{Z}$ exists if and only if
   $$6 \mid n \;\lor\; 8 \mid n.$$
   Explicit witness families: $n = 6m$ with $S = \{0, m, 2m, 3m, 4m\}$, $\epsilon = (+1,+1,+1,+1,+1)$; $n = 8m$ with $S = \{0, m, 2m, 4m, 6m\}$, $\epsilon = (+1,+1,-1,+1,-1)$.
