# [Research Log] Exact Maximal Energy of Multi-Prime Even-Total-Exponent Integral Circulant Graphs via SOS Bipartite Cut Induction

- **Target Problem**: `maximal-energy-of-integral-circulant-graphs` (OPEN on aiXiv)
- **Category**: `math.CO` (Combinatorics) / `math.NT` (Number Theory)
- **Local Branch**: `night/2026-12-20-icg-odd-maximal-energy`
- **Status**: `READY_FOR_REVIEW` (all local gates + Wave 1/Wave 3 blind audits + aiXiv `--dry-run` PASS; awaiting owner approval for push/publish)

## 1. Main Mathematical Result
Extending Jiang & Yang (`arXiv:2610.36883`, Oct 2026, which resolved $r = 2$ primes $n = p^a q^b$, $a + b$ even), we prove for **arbitrary $r \ge 2$ distinct primes** with even total exponent $\Omega(n) = \sum_{k=1}^r a_k$:
- **General prime powers**: all $p_k \ge 13$, arbitrary $a_k \ge 1$;
- **Squarefree orders**: all $p_k \ge 7$, $a_1 = \dots = a_{2m} = 1$.

In both regimes, the maximal graph energy over all nonempty proper divisor sets $D \subsetneq \mathrm{Div}(n)$ is exactly
$$\mathcal{E}_{\max}(n) = \frac{1}{2}\left(n + \prod_{k=1}^r d_{a_k}(p_k) - 2\prod_{k=1}^r g_{a_k}(p_k)\right),$$
attained by **exactly two** complementary divisor sets: $D_{\mathrm{odd}}(n)$ and $D_{\mathrm{even}}(n) \setminus \{n\}$.

## 2. Proof Method (Dimension-Independent SOS Bipartite Cut Induction)
1. **3-Chord Quadratic Transfer**: Proves $\Delta_a(p) - B_a(p) \succeq 0$ (with $\ker = \mathrm{span}(\mathbf{1})$) and $\Delta_a(p) + B_a(p) \succ 0$ for all $p \ge 7$, propagating to arbitrary $r$-fold Kronecker products.
2. **Dimension-Independent 4-Point SOS Cut Inequalities**: Exact 3-term, weighted $2/4/4$, and 2-term inequalities valid for any bipartite PSD matrix $M$ in arbitrary tensor dimension.
3. **Uniform $4/5$ Non-Constant Cut Ratio Induction**: Inducts directly on $r$ with zero case explosion across tensor dimensions, certifying both the exact terminal-cut minimum and two-maximizer uniqueness.

## 3. Verification & Blind Audit Summary
- **Wave 1 Blind Referee**: `VERDICT: PASS` (independently verified energy formula, 4-point SOS inequality, and flagged 2 bibliography/boundary items resolved in Wave 2).
- **Pure-Kernel Lean 4.37.1** (`lean/IcgMaximalEnergy.lean`): `Init` only, zero Mathlib, `0 sorry`, `0 native_decide`, `0 warnings`; `#print axioms` on all 15 main theorems depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Zero-Float Rust Verifier** (`rust/verify_icg_energy.rs`): `#![forbid(unsafe_code)]`, `rustc -O --edition 2024 -D warnings`, zero `f32`/`f64`; passed all 4 gates (56 prime-power decompositions, 25 exact rational $LDL^T$ PSD/PD certs, exhaustive global enumeration across 10 multi-prime orders for $r \in \{2,3,4\}$, and 4 negative tamper tests).
- **Wave 3 Doc Tavern v5.0 Parallel Blind Audit**:
  - `E1` (Spectral Graph Theory Referee): `VERDICT: PASS` (0 blocking gaps; 5 minor boundary/clarity nits applied and re-verified).
  - `D1` (Citation & Bibliography Forensic Auditor — 11/11 live primary-source verified): Initial `FAIL` caught 2 real bibliography defects (`SanderSander2013` wrong page range `107--118` -> `no. 2, 19--40`; unverifiable secondary ID `aiXiv:2610.02954` removed) plus 2 chronology/semantic polishes (`JiangYang2026odd`, `IlicBasic2011`); all 4 fixed in EN + ZH and re-compiled cleanly.
  - `D2` / `E2` (Formal Verification & Reproducibility Auditor): `VERDICT: PASS` (0 blocking discrepancies; 3 minor header/metadata nits applied and re-verified).
- **Manuscripts & aiXiv Preflight**:
  - Standalone EN PDF (`paper/main.pdf`, `pdflatex`, 9 pages, 0 errors).
  - Standalone ZH PDF (`paper/main_zh.pdf`, `lualatex`, 5 pages, 0 errors).
  - `aixiv publish paper/main.tex --category math.CO --dry-run --no-sessions --json`: `ok: true` (remote `pdflatex` compilation & validation succeeded in 6s).
