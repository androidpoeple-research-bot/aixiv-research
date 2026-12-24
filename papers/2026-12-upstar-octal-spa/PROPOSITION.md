# Research Charter: Unconditional Up-Star Three-State One-Counter SPA Classification for 0.53:0.31 and 0.55:0.31

- **Slug**: `2026-12-upstar-octal-spa`
- **Category**: `math.CO`
- **Date Anchor**: `2026-12-25`
- **Origin**: Lifted from `SEED-16` (`PROBLEM_BACKLOG.md`), contextualized against Kai Liang, *The Budgetary Hierarchy of Partizan Octal Games*, `arXiv:2612.33204v1 [math.CO]` (Dec 20, 2026), Problem 8.1, and our companion classification `papers/2026-12-partizan-octal-spa/` (which settled 6 games including Example 8.3 `0.45:0.22`, reducing Problem 8.1 from 45 open games to 40).
- **Lean 4 Tier (`D3`)**: `TIER_A_INIT_STD` (pure-kernel `Init`-only Lean 4.37.1, zero Mathlib, zero `sorry`, zero `native_decide`).

## Main Theorems

1. **Theorem 1 (Abstract Up-Star Three-State One-Counter SPA Certification Criterion)**:
   Let $\Phi = (w, \mathrm{isOne}, \mathrm{cwt})$ define $W(M) = \sum_{h\in M} w(h) \in \mathbb{Z}$, $p(M) = (W(M) + |\{h\in M : \mathrm{isOne}(h)\}|) \bmod 2$, and $c(M) = \min(2, \sum_{h\in M} \mathrm{cwt}(h)) \in \{0,1,2\}$. Define:
   - $\mathrm{LWin}_\Phi(M) :\equiv (W \ge 1) \vee (W = 0 \wedge (p = 1 \vee c \ge 1)) \vee (W = -1 \wedge p = 1)$,
   - $\mathrm{RWin}_\Phi(M) :\equiv (W \le -1) \vee (W = 0 \wedge p = 1) \vee (W = 1 \wedge p = 1 \wedge c \le 1)$.
   By strong induction on total tokens $|M|_{\mathrm{tok}}$, four local move-obligation invariants (`(L-Win)`, `(L-Loss)`, `(R-Win)`, `(R-Loss)`) unconditionally imply $\mathrm{WinsL}(M) \iff \mathrm{LWin}_\Phi(M)$ and $\mathrm{WinsR}(M) \iff \mathrm{RWin}_\Phi(M)$ for every finite multiset $M$ of positive integers.

2. **Theorem 2 (Unconditional All-$h$ Classification of `0.53:0.31` and `0.55:0.31`)**:
   - **`0.53:0.31`**: $w(1)=0, w(2)=-1, w(3)=0, w(h)=h-4$ ($h \ge 4$), $\mathrm{isOne}(h) \equiv (h=1)$, $\mathrm{cwt}(3)=1$ (else $0$). In particular, $h=4$ is an exact invisible $\mathrm{P}$-heap ($G((4)) = 0$), every $h \ge 4$ behaves as $(h-4)\cdot(\uparrow*)$, and $h=3$ introduces a sharp multiplicity-2 threshold at $(W,p)=(1,1)$.
   - **`0.55:0.31`**: $w(1)=0, w(2)=-1, w(3)=0, w(4)=1, w(h)=h-5$ ($h \ge 5$), $\mathrm{isOne}(h) \equiv (h=1)$, $\mathrm{cwt}(3)=1, \mathrm{cwt}(4)=2$ (else $0$). In particular, $h=5$ is an exact invisible $\mathrm{P}$-heap ($G((5)) = 0$).
   - Together with `0.57:0.31`, this completes the entire `:0.31` column $\{0.53, 0.55, 0.57\} \times \{0.31\}$ and reduces Liang Problem 8.1 from **40** open games to **38**.

3. **Theorem 3 (Non-Regularity & Hierarchy Exclusion)**:
   - **No outcome DFA**: Myhill–Nerode infinite-index witnesses $(h_+, h_-) = (5, 2)$ for `0.53:0.31` and $(6, 2)$ for `0.55:0.31` yield $W(n\cdot(h_+) + m\cdot(2)) = n - m$ with $c = 0$, so the outcome is $\mathrm{L}$ iff $n - m \ge 2$ (since $n - m = 1$ has $p = 1, c = 0 \implies \mathrm{N}$), ruling out any $k$-state DFA.
   - **Outside the budgetary hierarchy**: For all $h \ge 1$, $W((h)) \ge -1$, and when $W((h)) = -1$ ($h=2$) we have $p((2)) = 1$ (outcome $\mathrm{N}$), so no single heap has outcome $\mathrm{R}$; hence neither game admits a mixed pair budget.
