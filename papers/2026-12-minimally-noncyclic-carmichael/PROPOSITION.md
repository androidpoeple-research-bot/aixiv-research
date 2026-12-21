# Wave 1 Locked Proposition (`[SEED-02]`)

## Title
Minimally Non-Cyclic Carmichael Numbers: Complete Classification for $k \le 5$, Pure-Kernel Lean 4 Verification, and Lucas–Carmichael Symmetry Breaking

## Algebraic Setting
For any odd squarefree composite integer $n = p_1 \cdots p_k$ ($k \ge 2$, $p_1 < \dots < p_k$), write $p_i - 1 = 2 d_i$. Because every $(\mathbb{Z}/p_i\mathbb{Z})^\times$ has even order, $2^{k-1} \mid \varphi(n)/\lambda(n)$ unconditionally. Define the **reduced non-cyclicity defect**:
$$\delta(n) := \frac{\varphi(n)}{2^{\omega(n)-1}\lambda(n)} = \frac{d_1 \cdots d_k}{\operatorname{lcm}(d_1, \dots, d_k)} \in \mathbb{Z}_{\ge 1}.$$
We call a Carmichael number ($\lambda(n) \mid n - 1$) **minimally non-cyclic** if $\delta(n) = 1$, i.e., the halved totients $d_1, \dots, d_k$ are pairwise coprime (every odd Sylow subgroup of $(\mathbb{Z}/n\mathbb{Z})^\times$ is cyclic, and at most one $p_i \equiv 1 \pmod 4$).

## Exact Egyptian-Fraction & Linear-Terminal Reduction
Setting $m = (n-1)/\lambda(n) = (n-1)/(2 d_1 \cdots d_k) \in \mathbb{Z}$ gives:
$$m - 2^{k-1} = \sum_{\emptyset \ne S \subsetneq \{1,\dots,k\}} \frac{2^{k-1-|S|}}{\prod_{i \in S} d_i}, \qquad \gcd(d_i, d_j) = 1.$$
For every prefix $(d_1, \dots, d_j)$ ($1 \le j < k$), expanding $n - 1$ yields the strict rational asymptote
$$m > 2^{k-1-j} \prod_{i=1}^j \frac{p_i}{d_i},$$
and at $j = k - 1$ the terminal parameter $d_k$ is uniquely determined without search:
$$d_k = \frac{\prod_{i=1}^{k-1} p_i - 1}{2\left(m \prod_{i=1}^{k-1} d_i - \prod_{i=1}^{k-1} p_i\right)}.$$

## Locked Theorems & Empirical Certificates
1. **Theorem 1 (Fixed-$k$ Finiteness)**: For every fixed $k \ge 3$, the set of minimally non-cyclic Carmichael numbers with $\omega(n) = k$ is finite (even without requiring primality of $2d_i+1$).
2. **Theorem 2 (Complete $k=3$ Classification)**: The only minimally non-cyclic 3-factor Carmichael numbers in $\mathbb{Z}$ are $561 = 3 \cdot 11 \cdot 17$ ($d=[1,5,8], m=7$) and $6601 = 7 \cdot 23 \cdot 41$ ($d=[3,11,20], m=5$).
3. **Theorem 3 (Complete $k=4$ Primality-Free Emptiness)**: There are **zero** pairwise-coprime integer quadruples $d_1 < d_2 < d_3 < d_4$ satisfying $2 d_1 d_2 d_3 d_4 \mid (\prod_{i=1}^4 (2d_i+1) - 1)$; hence no minimally non-cyclic 4-factor Carmichael number exists.
4. **Theorem 4 (Complete $k=5$ Emptiness)**: There are **zero** minimally non-cyclic 5-factor Carmichael numbers in $\mathbb{Z}$ ($d_1 \le 39$, 422,673 terminal $d_4$-nodes certified by zero-float Rust).
5. **Theorem 5 (Lucas–Carmichael Symmetry Breaking)**: For dual minimally non-cyclic Lucas–Carmichael numbers ($(p_i+1) \mid (n+1)$, pairwise-coprime $(p_i+1)/2$), $k=3$ has the unique solution $2015 = 5 \cdot 13 \cdot 31$, whereas $k=4$ admits at least two solutions: $30{,}222{,}023 = 13 \cdot 23 \cdot 61 \cdot 1657$ and $193{,}849{,}487 = 13 \cdot 17 \cdot 661 \cdot 1327$.

## Overarching Conjecture
**Conjecture**: $\{561, 6601\}$ are the only minimally non-cyclic Carmichael numbers across all $k \ge 3$.

## Formalization Routing (`D3`: `TIER_A_INIT_STD`)
- **Lean 4 (`Init` only, 0 `sorry`, 0 `native_decide`, 0 Mathlib)**: Theorems 1, 2, 3, plus explicit verification of the $k=3$ Lucas–Carmichael witness `2015` and $k=4$ Lucas–Carmichael witnesses `30222023`, `193849487`.
- **Zero-Float Rust (`#![forbid(unsafe_code)]`, `u128` checked arithmetic + tamper tests)**: Complete certification of Theorems 2, 3, 4, and 5 (`rust/verify_minimally_noncyclic.rs`).
