# Wave 1 Research Charter: Obstructions to Half-Duplex Fooling Sets

- **Topic Slug**: `2026-12-half-duplex-fooling-obstructions`
- **Branch**: `night/2026-12-23-half-duplex-fooling-obstructions`
- **Date Anchor**: `2026-12-23`
- **Primary arXiv Category**: `cs.CC` (Computational Complexity); secondary `math.CO`
- **Primary Anchor**: Mikhail Dektiarev, *Fooling Sets in Half-Duplex Communication with an Adversary: A Linear Separation and an Upper Bound*, `arXiv:2612.14026v1 [cs.CC]` (8 Dec 2026), `https://arxiv.org/abs/2612.14026`
- **Wave 1 Blind Referee Verdict**: `CONDITIONAL_APPROVE`
- **Wave 3 Doc Tavern v5 Verdict**: `APPROVE_AFTER_PATCH` (all 5 mandatory patch items applied)

## Main Theorems & Formalization Boundary

1. **Theorem 1 (Adversary-Invariance Horn-Closure Obstruction & Complete Collapse of Dektiarev's Proposition 3)**:
   - **Scope**: General total Boolean $d$-round **non-adaptive, silent-free-diagonal Phase-1 AND-gadgets** $(a_i, b_i, \alpha_i, \beta_i)_{i=1}^k$ whose diagonal pairs $(x_i, y_i)$ form a 1-fooling set for $f$.
   - **General Soundness ($\forall d \ge 1$, proved in pure-kernel `Init`-only Lean 4)**: Monotone Horn closure is sound for every `Phase1Gadget d k`, so no distinct pair $i \neq j$ may be mutually forced (`horn_closure_sound`, `horn_no_mutual_forced`).
   - **Complete Collapse of Proposition 3**: All $66/66$ unordered pairs are pairwise separated (`prop3_all_66_separated`), all $48/132$ directed cross-consistent pairs contain a silent round (Rust), and Horn closure forces all $66/66$ unordered pairs (`prop3_horn_collapse_66`). Exhaustive enumeration over all $2^{12}-1 = 4095$ nonempty subsets proves the maximum Horn-legal subset has size **$4$** (attained by $51$ subsets; $0$ subsets of size $\ge 5$; certified in Rust).

2. **Theorem 2 (Exact Non-Adaptive Silent-Free-Diagonal Depth-3 Ceiling $k_{\max}^{\mathrm{na}}(3) = 10 < 12 = \omega(H_3^{\mathrm{pair}})$)**:
   - Across all $512 = 8^3$ non-silent depth-3 outcome triples, $H_3^{\mathrm{pair}}$ has $88{,}480$ edges and exact clique number $\omega(H_3^{\mathrm{pair}}) = 12$ ($85{,}267{,}610$ Tomita B&B nodes in Rust).
   - Under full monotone Horn closure, the exact ceiling is **$k_{\max}^{\mathrm{na}}(3) = 10$** ($97{,}189{,}943$ Tomita B&B nodes in Rust; $0$ sets of size $\ge 11$), realized by the product gadget $f_0 \wedge \mathrm{EQ}_1$ ($5 \times 2 = 10$, formally proved in Lean 4 as `witness10_exists`), strictly below $\lfloor (29/12)^3 \rfloor = 14$, $\lfloor (7/3)^3 \rfloor = 12$, and $\lfloor \sqrt{5}^3 \rfloor = 11$.

3. **Theorem 3 (Formalized Integer Dual of Dektiarev Proposition 2 and $d$-Fold Tensor-Power Barrier)**:
   - Pure-kernel `Init`-only Lean 4 formalizes Dektiarev's Proposition 2 exact integer dual matrix $M \in \mathbb{Z}^{12 \times 12}$ ($30$ confusable pairs vanish, $S = 1392$, $H = 58$, $29 \cdot 1392 = 12 \cdot 58^2 = 40{,}368$) and its $d$-fold Kronecker tensor-power cancellation (`dualMList_confusable_zero`) and multiplicative scaling identity $29^d \cdot 1392^d = 12^d \cdot (58^d)^2$ (`dualMd_exact_ratio`), with $d=2$ explicitly checked ($S^{(2)} = 1{,}937{,}664$, $H^{(2)} = 3364$, $1392^2 / 58^4 = 144/841$), consistent with Lovász (1979) product multiplicativity on $G_1^{\boxtimes d}$.
