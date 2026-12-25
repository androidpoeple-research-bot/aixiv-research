# Unconditional One-Counter SPA Classification for Six Partizan Octal Games (arXiv:2612.33204v1 Problems 8.1 & 8.2)

## English Summary & Reproduction Log

- **Paper Directory**: `papers/2026-12-partizan-octal-spa/`
- **Branch**: `night/2026-12-25-partizan-octal-spa`
- **Primary Anchor**: Kai Liang, *The Budgetary Hierarchy of Partizan Octal Games*, `arXiv:2612.33204v1 [math.CO]` (Dec 20, 2026), Problems 8.1 & 8.2.

### Main Results
1. **Theorem 1 (Abstract One-Counter SPA Criterion)**: Strong induction on total tokens proves that four local move-obligation invariants (`(L-Win)`, `(L-Loss)`, `(R-Win)`, `(R-Loss)`) for an additive-plus-parity counter $W = s - q - p$ completely characterize normal-play outcomes for all finite positive-heap multisets.
2. **Theorem 2 (Six Games Unconditionally Classified for All $h \ge 1$)**:
   - **Family I (unshifted slope-$1/2$)**: `0.45:0.22` (Example 8.3 baseline), `0.45:0.23`, `0.47:0.22`, `0.47:0.23`.
   - **Family II (shifted slope-$1/2$)**: `0.57:0.33`.
   - **Family III (shifted slope-$1$, newly discovered & unconjectured in `2612.33204v1`)**: `0.57:0.31`, with $W(M) = \sum_{h \ge 3}(h-3)n_h - n_2 - (n_1 \bmod 2)$.
   - Resolves all 4 conjectured games of Problem 8.2 plus 1 unconjectured game (`0.57:0.31`), reducing Problem 8.1 from **45** open games to **40**.
3. **Theorem 3 (Non-Regularity & Hierarchy Exclusion)**: Myhill–Nerode infinite-index witnesses (`(6,3)`, `(5,2)`, `(4,2)`) prove no $k$-state outcome DFA exists, and universal $W((h)) \ge -1$ rules out single-heap $\mathrm{R}$ outcomes (hence no mixed pair budget).

### Machine Verification & Reproducibility
- **Lean 4.37.1 (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`)**:
  - `lake build PartizanOctal Verify`: **17 jobs**, 0 errors, 0 warnings.
  - **19 exported theorems** (`spa_soundness_and_completeness`, 6 `thm_*`, 6 `no_dfa_*`, 6 `no_single_heap_R_*`), strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
  - `audit_lean_imports_and_axioms.py`: **PASS** (6 files, 0 forbidden constructs).
- **Zero-Unsafe Zero-Float Rust Verifier (`scripts/verify_partizan_octal_spa.rs`)**:
  - Compiled with `rustc -O -D warnings` (`#![forbid(unsafe_code)]`, zero floats), runtime `0.114 s`.
  - **0 mismatches** across all `7,338` partitions ($0 \le N \le 24$) and `18,460` partitions ($0 \le N \le 28$) for all 6 games; `59,012` L-moves + `2,180` R-moves ($1 \le h \le 100$); `16/16` Myhill–Nerode pairs per game; sibling block `{0.53,0.55} × {0.31,0.33}` counterexamples verified; **6/6** live fault-injection tamper tests caught.
- **Wave 3 Blind Audit**: 5 blind reviewers (`D1` PASS, `D2` PASS, `D3`/`D4`/`E1` MINOR_PATCH) + `01 Cold Arbiter` (`APPROVE_AFTER_PATCHES`). All 5 prose/layout patches (`P1–P5`) applied and re-verified with 0 warnings and `aixiv publish --dry-run --no-sessions --json --category math.CO` PASS.

---

## 中文复现日志与验收摘要

- **论文目录**：`papers/2026-12-partizan-octal-spa/`
- **本地分支**：`night/2026-12-25-partizan-octal-spa`
- **主锚点**：Kai Liang，《*The Budgetary Hierarchy of Partizan Octal Games*》，`arXiv:2612.33204v1 [math.CO]`（2026-12-20），Problems 8.1 与 8.2。

### 核心定理
1. **定理 1（抽象单计数器 SPA 认证准则）**：按总石子数强归纳证明，只要四项局部走法义务成立，计数器 $W = s - q - p$ 即可对所有有限正整数堆多重集精确刻画正规玩法结果。
2. **定理 2（六个博弈的全 $h$ 无条件分类）**：完整解决矩形块 `{0.45, 0.47} × {0.22, 0.23}`（族 I，未平移斜率 $1/2$）、`0.57:0.33`（族 II，平移斜率 $1/2$），并**新发现且无条件证明**原文未猜想的 `0.57:0.31`（族 III，平移斜率 $1$，$W(M) = \sum_{h\ge 3}(h-3)n_h - n_2 - (n_1 \bmod 2)$）。彻底解决 Problem 8.2 全部 4 个猜想博弈并额外攻克 1 个，将 Problem 8.1 未分类博弈由 **45** 个缩减至 **40** 个。
3. **定理 3（非正则与非部分预算障碍）**：通过 `(6,3)`、`(5,2)`、`(4,2)` 的 Myhill–Nerode 无限指标见证证明六博弈均无任意 $k$ 状态结果 DFA；由 $W((h)) \ge -1$ 排除一切单堆 $\mathrm{R}$ 结果，从而排除混合配对预算。

### 复现命令
```bash
cd papers/2026-12-partizan-octal-spa
# 1. Lean 4.37.1 纯内核构建与公理审计
(cd lean && lake build PartizanOctal Verify)
python3 ../../scripts/audit_lean_imports_and_axioms.py lean/PartizanOctal lean/Verify.lean
# 2. 无 unsafe 零浮点 Rust 验证与 6/6 篡改测试
rustc -O -D warnings scripts/verify_partizan_octal_spa.rs -o /tmp/verify_spa && /tmp/verify_spa
# 3. aiXiv 预检
aixiv publish --dry-run --no-sessions --json --category math.CO paper/main.tex
```
