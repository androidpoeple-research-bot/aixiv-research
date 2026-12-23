# Research Reproduction & Audit Log: Alternating Shortest Odd Cycles in Generalized Mycielskians $M_r(C_{2k+1})$

**中文标题**：广义 Mycielski 奇圈图中的普适楔形二染色与交替最短奇圈（Almási–Simonyi 问题 4 完整肯定解）  
**English Title**: Universal Wedge 2-Coloring and Alternating Shortest Odd Cycles in Generalized Mycielskians of Odd Cycles  
**Branch**: `night/2026-12-22-mycielskian-alternating-odd-cycles`  
**Target aiXiv Problem**: `almasi-simonyi-question-on-alternating-shortest-odd-cycles-in-generalized-myciel` (`math.CO`)  
**Status**: `READY_FOR_REVIEW` (Pure-kernel Tier A Lean 4.37.1 + Zero-Float Rust + Doc Tavern v5 Blind Audit Passed)

## 1. Main Theorem / 主定理

For every integer $r \ge 1$ and $k \ge 1$, the generalized Mycielskian $M_r(C_{2k+1})$ has odd girth $\min(2k+1, 2r+1)$, and the explicit orientation $D_{r,k}$ induced by the closed-form **universal wedge 2-coloring**
$$\chi_{r,k}(v, i) = \begin{cases} v \bmod 2, & i \le v \le 2k-i, \\ i \bmod 2, & \text{otherwise}, \end{cases} \qquad \chi_{r,k}(\omega) = r \bmod 2$$
makes **every shortest odd cycle** of $M_r(C_{2k+1})$ alternating (`almasi_simonyi_q4_all_r_k`). This completely resolves Question 4 of Almási & Simonyi (`arXiv:2508.18487v1`, Sec. 5) for all $(r, k) \in \mathbb{Z}_{\ge 1}^2$, superseding the 9-pair finite SAT check of Tomar (`hexagon:2612.05181v1`).

## 2. Verification & Audit Summary / 形式化与盲审验证摘要

- **Pure-Kernel Lean 4.37.1 (`Init`-only, Tier A)**:
  - Files: `lean/Statement.lean`, `lean/MycielskianAlternating.lean`, `lean/Verify.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`.
  - `lake build`: **0 errors, 0 warnings**, **0 `sorry`**, **0 `native_decide`**, zero external packages (`"packages": []`).
  - `#print axioms` (`Verify.lean`): **20/20** exported theorems and cycle witnesses (`level0OddCycle`, `apexOddCycle`, `almasi_simonyi_q4_all_r_k`, boundary corollaries `r=k=1` and `r=k+1`, etc.) depend solely on `[propext, Classical.choice, Quot.sound]`.
  - `python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-mycielskian-alternating-odd-cycles`: **PASS**.
- **Zero-Float, Zero-`unsafe` Rust Verifier (`rust/verify_mycielskian.rs`)**:
  - Compiled with `rustc -O --edition 2024 -D warnings` under `#![forbid(unsafe_code)]`, pure integer arithmetic.
  - Exhaustively certifies **42** $(r,k)$ pairs ($1 \le r \le 7, 1 \le k \le 6$) covering **35,120** shortest odd cycles (`0` bad mono, `0` bad alt, `42/42` exact closed-form count matches) + **72** large-parameter pairs ($8 \le r \le 15, 7 \le k \le 15$).
  - Negative tamper tests: **6/6 caught** (wedge interior flip, apex flip, boundary flip, single bichromatic edge reversal, naive $v \bmod 2$ coloring, asymmetric wedge shift).
- **Bilingual Preprints & Preflight**:
  - `paper/main.pdf` (8 pp, `pdflatex`) & `paper/main_zh.pdf` (6 pp, `lualatex` + `babel` `Noto Serif CJK SC`): 0 LaTeX errors, 0 undefined refs, 0 missing characters.
  - `python3 scripts/audit_paper_preflight.py papers/2026-12-mycielskian-alternating-odd-cycles`: **PASS**.
  - `aixiv publish --dry-run --no-sessions --json`: **`"ok": true`**, `"Validation and compilation succeeded"`.
- **Doc Tavern v5 Local-First Blind Audit (5 Specialists + Cold Arbiter)**:
  - D1 (Bibliography & Prior Art): **PASS** (8/8 live-verified references, novelty confirmed as of 2026-12-23).
  - D2 (Lean & Rust Repro): **PASS** (exact byte-for-byte match, semantic audit clean).
  - D3 (Dependency & Signatures): Caught 5 cited identifiers omitted from `Verify.lean` -> **PATCHED** (15 -> 20 axioms audited).
  - D4 (EN/ZH Parity): Caught omitted ZH tamper `bad_alt` counts and 2 omitted proof blocks -> **PATCHED** (1-to-1 parity restored).
  - E1 (Graph Theory Referee): Confirmed core theorem & Lean proof 100% sound (0 CRITICAL); caught 2 MAJOR prose errors (false "no directed path of length 3" equivalence for $L \ge 7$, and wrong $r=k$ combinatorial explanation for $-(2k+1)$ in Remark 5.1) + 4 MINOR wrap-around/boundary notes -> **ALL PATCHED & RE-VERIFIED**.

## 3. Reproduction Commands / 一键复现命令

```bash
# 1. Lean 4 pure-kernel build & 20-theorem axiom audit
cd papers/2026-12-mycielskian-alternating-odd-cycles/lean && lake build

# 2. Zero-float, zero-unsafe Rust verifier
cd papers/2026-12-mycielskian-alternating-odd-cycles
rustc -O --edition 2024 -D warnings rust/verify_mycielskian.rs -o /tmp/verify_mycielskian
/tmp/verify_mycielskian

# 3. Repo preflight audits
python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-mycielskian-alternating-odd-cycles
python3 scripts/audit_paper_preflight.py papers/2026-12-mycielskian-alternating-odd-cycles
```

## 4. Derivative Conjectures Added to `.night-relay/PROBLEM_BACKLOG.md`

- **SEED-03A**: Does there exist a finite graph admitting an orientation making all shortest odd cycles alternating that admits *no* 1-monochromatic 2-coloring? (Towards Almási–Simonyi Question 5.)
- **SEED-03B**: Universal 1-monochromatic 2-coloring lift for doubly iterated generalized Mycielskians $M_{r_2}(M_{r_1}(C_{2k+1}))$.
