# Discussion & Reproduction Draft — `2026-12-tournament-second-stability-gap`

## Overview / 概述

- **Title (EN)**: The Second Quantitative Stability Gap and $S_4$-Equality Rigidity for Tournament Seidel Switching
- **Title (ZH)**: 锦标赛 Seidel 切换的第二定量稳定性间隙与 $S_4$-等号刚性
- **Author**: MingKai Su (ORCID: `0009-0008-2312-6913`)
- **Category / License**: `math.CO` / `CC-BY-4.0`
- **Branch**: `night/2026-12-30-tournament-second-stability-gap`

### Headline Results / 核心结果

1. **Theorem 1 (Sharp Second Quantitative Stability Gap)** & **Corollary 1 (Third-Maximum Skew-Doubling Barrier)**:
   - $k = 5$ dichotomy: $\Delta(T) \in \{0, 2\}$.
   - $k \ge 6$: $\Delta(T) \in \{0, k-3\} \cup [2(k-4), \infty)$, sharp at $U_k^{(0,3)}$.
   - Skew-doubling barrier: $c_4(D(T)) \le c_4(D(U_k)) - 16(k-4)$ whenever $T$ is neither switching-transitive nor switching-unique-$C_3$ (at $k = 6$: $315 - 32 = 283$).
2. **Theorem 2 (Two Standalone $c_3$-Switching Gaps for $m \ge 5$)**:
   - Transitive second alternating-triple gap: $c_3(U_m^X) \in \{0, m-2\} \cup [2(m-3), \infty)$ with exact equality mask count $5$ ($m=5$) and $2m$ ($m \ge 6$) modulo complementation.
   - Unique-$C_3$ switching-class gap: $c_3(B^X) \in \{1\} \cup [m-3, \infty)$ whenever $c_3(B)=1$, with exact counts $m-2$ ($c_3=1$) and $6$ ($c_3=m-3$) modulo complementation for every $m \ge 5$.
3. **Theorem 3 (Second-Level $S_4$-Equality Rigidity, $k \ge 6$)**:
   - $\Delta(T) = 2(k-4) \iff \exists X,\, (c_3(T^X), c_4(T^X)) = (2, 1) \iff T \sw U_k^{(0,3)}$.
   - Among all single-arc reversals $U_k^{(i,j)}$, $\Delta(U_k^{(i,j)}) = 2(k-4) \iff j - i \in \{3, k-3\}$.
4. **Theorem 4 ($k = 6$ Fiber Collapse & Exact Enumeration)**:
   - $|\mathcal{F}_6| = 6$ vs. $|\mathcal{F}_k| = k - 3$ for all $k \ge 7$.
   - Exact labeled extremal count $N_2(6) = 11{,}520$ ($360$ source-normalized) and $N_2(k) = k!\cdot 2^{k-1}$ ($k!$ source-normalized) for all $k \ge 7$.

## Deterministic Verification Summary / 确定性核验汇总

- **Lean 4.37.1 (`lean/`, pure `Init`, 0 Mathlib, 0 external deps)**:
  - `lake build Verify && lake env lean Verify.lean`: **17/17 jobs PASS**, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, 0 `unsafe`.
  - All **19** exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - `python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-tournament-second-stability-gap/lean`: **PASS** (5 files, 0 forbidden constructs).
- **Zero-Float Rust Verifier (`rust/`, `#![forbid(unsafe_code)]`, 0 external deps, `RUSTFLAGS="-D warnings"`)**:
  - `cargo test --release`: **6/6 negative tamper tests PASS**.
  - `cargo run --release`: **ALL CHECKS PASSED** across all $33{,}864$ source-normalized ($2{,}131{,}008$ labeled) tournaments for $4 \le k \le 7$ plus exact mask/fiber sweeps for $5 \le m, k \le 14$.
- **Bilingual PDFs & Preflight**:
  - `paper/main.pdf` (`363 KB`, `pdflatex`, 0 errors, max overfull `6.99pt`) & `paper/main_zh.pdf` (`340 KB`, `lualatex`, 0 errors, 0 overfull).
  - `python3 scripts/audit_paper_preflight.py papers/2026-12-tournament-second-stability-gap`: **PASS** (`0 multilingual/AI-disclosure/URL violations`).
  - `aixiv publish --dry-run --no-sessions --json --category math.CO papers/2026-12-tournament-second-stability-gap`: **PASS** (`"ok": true`).
- **Wave 3 Strict-Blind Doc Tavern v6 Audit (4/4 Auditors)**:
  - `D1` (Math Proofs), `D2` (Lean 4 Fidelity), `D3` (Rust & Tamper Tests), `E1` (Bilingual Parity & Metadata): **0 P0** across all 4 auditors; all P1 & P2 prose/proof/label/table/tamper-description/assertion issues patched and re-verified cleanly.
  - Derived conjecture seeds `SEED-39` and `SEED-40` appended to `.night-relay/PROBLEM_BACKLOG.md`.

## Reproduction Commands / 复现命令

```bash
# 1. Lean 4.37.1 pure-Init verification & axiom audit
(cd papers/2026-12-tournament-second-stability-gap/lean && lake build Verify && lake env lean Verify.lean)
python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-tournament-second-stability-gap/lean

# 2. Zero-float Rust tamper tests & exhaustive verifier
(cd papers/2026-12-tournament-second-stability-gap/rust && CARGO_TARGET_DIR=/tmp/cargo-second-gap RUSTFLAGS="-D warnings" cargo test --release && CARGO_TARGET_DIR=/tmp/cargo-second-gap RUSTFLAGS="-D warnings" cargo run --release)

# 3. Preflight & aiXiv dry-run
python3 scripts/audit_paper_preflight.py papers/2026-12-tournament-second-stability-gap
aixiv publish --dry-run --no-sessions --json --category math.CO papers/2026-12-tournament-second-stability-gap
```
