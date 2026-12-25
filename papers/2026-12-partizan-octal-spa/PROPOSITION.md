# Wave 1 Research Charter: Unconditional One-Counter Semilinear Automaton Classification for Six Unresolved Partizan Octal Games

- **Slug:** `2026-12-partizan-octal-spa`
- **Category:** `math.CO` (Combinatorics; Combinatorial Game Theory & Formal Languages)
- **Date Anchor:** `2026-12-25`
- **Primary Anchor:** Kai Liang, *The Budgetary Hierarchy of Partizan Octal Games*, `arXiv:2612.33204v1 [math.CO]` (20 Dec 2026), Problems 8.1 & 8.2, Example 8.3, Proposition 8.4.
- **Lean 4 Tier:** `TIER_A_INIT_STD` (pure-kernel Lean 4.37.1, `Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`).

## 1. Main Theorems (Unconditional for All Finite Multisets of Arbitrary Heap Sizes)

1. **Theorem 1 (Abstract One-Counter SPA Certification Criterion).**
   Let $\mathcal{G}$ be any token-decreasing normal-play partizan octal game, and let $\Phi(M) = (H(M), p(M), q(M), s(M))$ with $p(M) \in \{0, 1\}$, $q(M), s(M) \in \mathbb{N}$, and counter $W(M) := s(M) - q(M) - p(M) \in \mathbb{Z}$. Define
   $$\mathrm{LWin}_\Phi(M) \iff \big(H(M) \vee p(M)=1 \vee q(M) > 0\big) \wedge W(M) \ge -1, \qquad \mathrm{RWin}_\Phi(M) \iff W(M) \le -1.$$
   If the four local move obligations hold for every finite multiset $M$:
   - **(L-Win)** $\mathrm{LWin}_\Phi(M) \implies \exists M' \in \mathcal{L}(M),\; W(M') \ge 0$;
   - **(L-Loss)** $\neg \mathrm{LWin}_\Phi(M) \implies \forall M' \in \mathcal{L}(M),\; W(M') \le -1$;
   - **(R-Win)** $W(M) \le -1 \implies \exists M' \in \mathcal{R}(M),\; \neg \mathrm{LWin}_\Phi(M')$;
   - **(R-Loss)** $W(M) \ge 0 \implies \forall M' \in \mathcal{R}(M),\; \mathrm{LWin}_\Phi(M')$;
   then for **every** finite multiset $M$ of positive integer heap sizes, the exact normal-play outcome $o(M) \in \{\mathrm{L}, \mathrm{R}, \mathrm{N}, \mathrm{P}\}$ equals the one-counter SPA rule: $\mathrm{P}$ if $\neg H(M) \wedge p(M)=0 \wedge q(M)=0$; else $\mathrm{L}$ ($W \ge 0$), $\mathrm{N}$ ($W = -1$), or $\mathrm{R}$ ($W \le -2$).

2. **Theorem 2 (Unconditional All-$h$ Classification of Six Partizan Octal Games, Settling Five Open Games in Problems 8.1 & 8.2).**
   All six games below satisfy the exact one-counter SPA rule of Theorem 1 for every finite multiset $M$ of arbitrary positive integer heap sizes:
   - **Family I (Unshifted Slope-$1/2$, full rectangular block $\{0.45, 0.47\} \times \{0.22, 0.23\}$):** `0.45:0.22` (Liang Example 8.3 baseline), **`0.45:0.23`**, **`0.47:0.22`**, and **`0.47:0.23`** with $H(M) \equiv (\exists h \in M,\, h \ge 4)$, $p(M) = n_2 \bmod 2$, $q(M) = n_3$, $s(M) = \sum_{h \ge 4} \lfloor (h-4)/2 \rfloor n_h$.
   - **Family II (Shifted Slope-$1/2$):** **`0.57:0.33`** with $h \mapsto h+1$, i.e., $H(M) \equiv (\exists h \in M,\, h \ge 3)$, $p(M) = n_1 \bmod 2$, $q(M) = n_2$, $s(M) = \sum_{h \ge 3} \lfloor (h-3)/2 \rfloor n_h$.
   - **Family III (Newly Discovered Shifted Slope-$1$, not conjectured in `arXiv:2612.33204v1`):** **`0.57:0.31`** with $H(M) \equiv (\exists h \in M,\, h \ge 3)$, $p(M) = n_1 \bmod 2$, $q(M) = n_2$, $s(M) = \sum_{h \ge 3} (h - 3) n_h$.
   In particular, this completely resolves all four conjectured games of Problem 8.2 and settles one additional unconjectured game (`0.57:0.31`), reducing the 45 unclassified games of Problem 8.1 to **40**.

3. **Theorem 3 (No Outcome DFA and Non-Partial-Budgetary Barrier for All Six Games).**
   For every game in Families I–III:
   - **(No Outcome DFA / Myhill–Nerode Infinite Index):** Using the two-heap witness $(h_+, h_-) = (6, 3)$ (Family I), $(5, 2)$ (Family II), or $(4, 2)$ (Family III), the multiset $n \cdot (h_+) + m \cdot (h_-)$ ($n, m \ge 1$) has $W = n - m$ and hence outcome $\mathrm{L}$ iff $n \ge m$. No finite-state automaton (with any $k \in \mathbb{N}$ states) decides the outcome language.
   - **(Outside the Budgetary Hierarchy):** Every single heap $(h)$ ($h \ge 1$) satisfies $W((h)) \ge -1$, so no single heap has outcome $\mathrm{R}$. Hence none of the six games admits a mixed pair budget, proving all six fall into alternative (iii) of Problem 8.1 (neither regular nor partial budgetary).

## 2. Verification Plan
- **Pure-Kernel Lean 4.37.1 (`lean/`):** `PartizanOctal/{Core,SPA,Families,Barriers}.lean` + `Verify.lean`, `Init`-only, 0 Mathlib, 0 `sorry`, 0 `native_decide`, audited with `scripts/audit_lean_imports_and_axioms.py`.
- **Zero-Unsafe Zero-Float Rust Verifier (`scripts/verify_partizan_octal_spa.rs`):** Exhaustive DP verification of all 6 games against the SPA formulas across all partitions up to $N = 24$ (matching and surpassing `arXiv:2612.33204v1`), algebraic move-delta verification up to $h = 100$, Myhill–Nerode witness checks, and 6/6 genuine live fault-injection tamper tests.
- **Standalone EN (`pdflatex`) & ZH (`lualatex`) PDFs + `aixiv.json` + `aixiv publish --dry-run --no-sessions --json --category math.CO`.**
