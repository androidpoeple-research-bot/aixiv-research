# Wave 1 Research Charter: Second Quantitative Stability Gap, Equality Rigidity, and $k = 6$ Fiber Collapse for Tournament Seidel Switching

- **Slug**: `2026-12-tournament-second-stability-gap`
- **Branch**: `night/2026-12-30-tournament-second-stability-gap`
- **Seed Origin**: `SEED-37` (D0 original conjecture lifted from `papers/2026-12-tournament-switching-stability`)
- **Mode**: `SINGLE_NIGHT` · **Lean 4 Tier**: `TIER_A_INIT_STD` (pure-`Init` Lean 4.37.1, zero Mathlib)
- **Wave 1 Blind Referee Verdict**: `APPROVE` (live literature check as of 2026-12-30 confirms novelty; exhaustive Python & zero-float Rust probes verified through $k = 7$ / $m = 14$)

## Main Theorems to Formalize & Verify

For a labeled $k$-vertex tournament $T$ ($k \ge 4$), let $c_3(T)$ be the number of directed $3$-cycles, $c_4(T)$ the number of induced strong $4$-subtournaments ($S_4$), and $\Delta(T) := (k - 3)c_3(T) - 2c_4(T) \ge 0$ the Seidel-switching invariant counting induced $C_3^+$ and $C_3^-$ subtournaments.

1. **Theorem 1 (Second Quantitative Stability Gap, all $k \ge 6$)**:
   $$\Delta(T) = 0 \quad\lor\quad \Delta(T) = k - 3 \quad\lor\quad \Delta(T) \ge 2(k - 4).$$
   In particular, in the $2k$-vertex skew-doubled tournament $D(T)$ (where $c_4(D(T)) = c_4(D(U_k)) - 8\Delta(T)$), any tournament $T$ switching-equivalent to neither $U_k$ nor $U_k^{(0,2)}$ satisfies the exact **third-maximum barrier**
   $$c_4(D(T)) \le c_4(D(U_k)) - 16(k - 4).$$

2. **Theorem 2 (Second-Level Equality Rigidity, all $k \ge 6$)**:
   $$\Delta(T) = 2(k - 4) \iff \exists\, X \subseteq V(T) \text{ such that } c_3(T^X) = 2 \land c_4(T^X) = 1$$
   (equivalently, $T$ is Seidel-switching-equivalent up to relabeling to $U_k^{(0,3)}$).

3. **Theorem 3 (Two Sharp Switching-Class Lower Bounds, all $m \ge 5$)**:
   - **Second Alternating-Triple Gap (Transitive Class)**: For any transitive $U$ on $m \ge 5$ vertices and any mask $X$,
     $$c_3(U^X) = 0 \quad\lor\quad c_3(U^X) = m - 2 \quad\lor\quad c_3(U^X) \ge 2(m - 3),$$
     with equality $c_3(U^X) = 2(m - 3)$ characterized completely (5 masks at $m = 5$ due to $m - 3 = 2$ overlap; $2m$ masks for all $m \ge 6$ mod complement), each having either $\mathrm{inv}(U, X, c) = 2$ or a $(1, m-3, 2)$ / $(2, m-3, 1)$ boundary mask.
   - **Unique-$C_3$ Switching-Class Gap**: For any $B$ with $c_3(B) = 1$ on $m \ge 5$ vertices and any mask $X$,
     $$c_3(B^X) = 1 \quad\lor\quad c_3(B^X) \ge m - 3,$$
     with equality $c_3(B^X) = m - 3$ iff $X$ splits the unique $3$-cycle $C$ as $(1, 2)$ and is constant on $V \setminus C$ (exactly 6 masks up to complement for all $m \ge 5$).

4. **Theorem 4 (Exact $k = 6$ Fiber Collapse & Enumeration)**:
   Every tournament with $(c_3, c_4) = (2, 1)$ is isomorphic to $U_k^{(p, p+3)}$ for a unique $p \in \{0, \dots, k-4\}$ (giving $(k-3)k!$ labeled tournaments). Inside $[U_k^{(0,3)}]_{\mathrm{sw}}$, the $(c_3, c_4) = (2, 1)$ fiber has size **$6$ at $k = 6$** ($2\times$ collapse from $k - 3 = 3$) and **$k - 3$ for all $k \ge 7$**, yielding $\frac{6!}{2}\cdot 2^5 = 11{,}520$ labeled tournaments with $\Delta = 4$ at $k = 6$ and $k!\cdot 2^{k-1}$ labeled tournaments with $\Delta = 2(k - 4)$ for all $k \ge 7$.
