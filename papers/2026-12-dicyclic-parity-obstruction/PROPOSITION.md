# Research Proposition: Exact Transfer-Matrix Theory and Parity Obstruction for Non-Involutive Dicyclic Replica Partition Functions

- **Date**: 2026-12-24
- **Branch**: `night/2026-12-24-dicyclic-parity-obstruction`
- **Category**: `quant-ph` (cross-list `math-ph`)
- **Origin**: Direct resolution of Conjecture 4 (`SEED-07` in `.night-relay/PROBLEM_BACKLOG.md`) from MingKai Su, *Non-Abelian Dihedral-Gram Multi-Entropy and Non-Involutive Dicyclic Replica Bounds* (`aiXiv:2612.09088`, Dec 2026).

## Main Theorems (Verified in Wave 1 & Refereed `PASS_WITH_FIXES`)

1. **Theorem 1 (Exact 4-Strand Transfer-Matrix & $P$-Pseudo-Hermiticity Identity)**:
   For every finite-dimensional Hermitian $\rho_{AB}$ on $\mathbb{C}^{d_A}\otimes\mathbb{C}^{d_B}$ and every $m \ge 1$, defining $(R_{a_0,a_1})_{b,c} := \rho_{(a_0,b),(a_1,c)}$ and the $d_A^4 \times d_A^4$ transfer matrix
   $$\mathcal{L}_{(a_0, a_2, a'_0, a'_2), (a_1, a_3, a'_1, a'_3)} := \operatorname{Tr}_B\!\left(R_{a_0, a_1} R_{a'_1, a'_0} R_{a_2, a_3} R_{a'_3, a'_2}\right),$$
   with $\Pi_{\mathrm{swap}} = \mathrm{SWAP}_{1,2} \otimes \mathrm{SWAP}_{3,4}$ and $P = \mathrm{Id}_{1,2} \otimes \mathrm{SWAP}_{3,4}$:
   - $Z_{\mathrm{Dic}_m}(\rho_{AB}; r, s, 1) = \operatorname{Tr}(\Pi_{\mathrm{swap}}\,\mathcal{L}^m)$,
   - $\mathcal{L}\Pi_{\mathrm{swap}} = \Pi_{\mathrm{swap}}\mathcal{L}$,
   - $\mathcal{L}^\dagger = P\mathcal{L}P$ (equivalently $P\mathcal{L}$ is Hermitian), hence $Z_{\mathrm{Dic}_m}(\rho_{AB}; r, s, 1) \in \mathbb{R}$ unconditionally.

2. **Theorem 2 (Exact $2\times 2$ Four-Block Reduction & Unconditional All-Odd-$m \ge 3$ Disproof of Conjecture 4)**:
   For the 4-entry real symmetric family $W(a,b)$ ($d_A=d_B=2$, $\rho^{(0,0)}=\mathrm{diag}(-a,a)$, $\rho^{(0,1)}=b E_{01}$, $\rho^{(1,0)}=b E_{10}$, $\rho^{(1,1)}=0$; $u=a^2, v=b^2$):
   - **(2A)** For all $m \ge 1$, $Z_{\mathrm{Dic}_m}(W(a,b)) = P_m(u,v) := \operatorname{Tr}(A_s^m) + \operatorname{Tr}(A_a^m) + 2\operatorname{Tr}(B_+^m) - 2\operatorname{Tr}(B_-^m)$, via an explicit integer intertwining similarity $Q \mathcal{L}(W(a,b)) = D(u,v) Q$, $Q \Pi_{\mathrm{swap}} = \Pi_D Q$, $Q Q^{-1}_{\mathrm{int}} = 4 I$.
   - **(2B)** For **every odd $m = 2k+1 \ge 3$**, $Z_{\mathrm{Dic}_m}(W(\sqrt{3m}, 2)) = P_m(3m, 4) < 0$, unconditionally disproving Conjecture 4 (`aiXiv:2612.09088`) at every odd order $m \ge 3$ (proved via exact binomial expansion + $c_5 = 10 w^8$ + $j \ge 6$ rational geometric tail $\le 112/225$ for $m \ge 19$ and exact integer evaluation for $m \in \{3,5,\dots,17\}$).
   - **(2C)** Minimal integer-entry witness at $m=3$: $Z_{\mathrm{Dic}_3}(W(1,1)) = -2 < 0$.

3. **Theorem 3 (Sharp Parity Dichotomy for $W(a,b)$ & Saturation at $m=2$)**:
   For **every even $m = 2k \ge 2$** and all $a, b \in \mathbb{R}$, $Z_{\mathrm{Dic}_{2k}}(W(a,b)) \ge 4 a^{8k} \ge 0$, with exact upper-bound saturation $Z_{\mathrm{Dic}_2}(W(a,0)) = 4a^4 = (\operatorname{Tr} W(a,0)^4)^2$ at $m=2$.

4. **Corollary 4 (Exact Scaling Limit)**:
   For odd $m \to \infty$ with $w = \alpha/m$ ($\alpha > 0$), $Z_{\mathrm{Dic}_m}(W(\sqrt{m}, \sqrt{\alpha}))/m^{2m} \to 2(\cosh(\sqrt{2}\alpha) + \cos(\sqrt{2}\alpha)) - 4(\cosh\alpha - \cos\alpha)$.

## Formalization & Verification Plan (Wave 2)
- **Lean 4.37.1 (`Init`-only, Tier A)**: 7 modules under `papers/2026-12-dicyclic-parity-obstruction/lean/DicyclicTransfer/` proving Theorems 1, 2A, 2B (for all odd $m \ge 3$), 2C, and 3 with zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
- **Rust Verifier**: Standalone `#![forbid(unsafe_code)]`, zero-float exact `i128` verifier certifying Theorem 1 on complex Hermitian matrices, Theorem 2A/2B/2C/3, large-scale even-$m$ ($Q_8, \mathrm{Dic}_4, \mathrm{Dic}_6$) & PSD ($m=1..5$) positivity probes, and 6/6 negative tamper tests.
