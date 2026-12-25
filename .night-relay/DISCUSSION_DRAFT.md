# Discussion Draft: Unconditional Up-Star Three-State One-Counter SPA Classification for `0.53:0.31` and `0.55:0.31`

## 中文摘要 / Chinese Summary

本工作针对 Liang《*The Budgetary Hierarchy of Partizan Octal Games*》（`arXiv:2612.33204v1`, Problem 8.1）在姊妹工作 `2026-12-partizan-octal-spa` 之后剩余的 **40** 个开放两位偏党八进制博弈，揭示了整个 `:0.31` 列背后的组合博弈机制，并给出 **`0.53:0.31`** 与 **`0.55:0.31`** 在全部正整数有限堆多重集上的无条件全 $h$ 分类，将 Problem 8.1 剩余开放博弈进一步缩减至 **38** 个：

- **上星（$\uparrow*$）三态单计数器 SPA 认证准则（Theorem 1）**：将斜率 $1$ 整数计数器 $W(M) = \sum w(h)$、耦合奇偶位 $p(M) = (W(M)+n_1(M)) \bmod 2$ 与上限为 $2$ 的无穷小重数计数器 $c(M) = \min(2, \sum \mathrm{cwt}(h)) \in \{0,1,2\}$ 结合，按总石子数 $|M|_{\mathrm{tok}}$ 强归纳证明四项局部义务即可精确判定全部正规玩法结果。
- **全 $h$ 分类与精确隐形 $\mathrm{P}$-堆（Theorem 2）**：
  - `0.53:0.31`（$\Phi_{53}$）：$w(1)=0, w(2)=-1, w(3)=0, w(h)=h-4\ (h\ge 4)$，$\mathrm{cwt}(3)=1$；$h=4$ 为严格隐形 $\mathrm{P}$-堆（$o((4)+M)=o(M)$）。
  - `0.55:0.31`（$\Phi_{55}$）：$w(1)=0, w(2)=-1, w(3)=0, w(4)=1, w(h)=h-5\ (h\ge 5)$，$\mathrm{cwt}(3)=1, \mathrm{cwt}(4)=2$；$h=5$ 为严格隐形 $\mathrm{P}$-堆（$o((5)+M)=o(M)$）。
- **非正则性与预算层级排除（Theorem 3）**：Myhill–Nerode 见证 $(5,2)$ 与 $(6,2)$ 证明不存在任意 $k$ 状态结果 DFA；单堆 $\mathrm{R}$ 缺失性（结合 Liang Def. 2.2 / Prop. 8.4）排除混合配对预算，确认两博弈严格落入 Problem 8.1 情形 (iii)。
- **零信任复现与 Wave 3 盲审**：
  - **纯内核 Lean 4.37.1（`Init`-only，零 Mathlib、零 `sorry`、零 `native_decide`）**：`lake build UpStarOctal Verify` 共 `17` 个编译任务零错误零警告；全部 `9` 条导出定理仅依赖 `[propext, Classical.choice, Quot.sound]`；`audit_lean_imports_and_axioms.py` 5/5 文件零违规通过。
  - **无 `unsafe` 零浮点 Rust 验证器**：`< 0.1 s` 覆盖 $N \le 28$ 全部 `18,460` 个分拆（0 失配）、$h \le 100$ 单堆增量全扫、`6/6` 实时故障注入篡改测试全部捕获，并对比兄弟博弈 `0.53:0.33`（256 失配）与 `0.55:0.33`（682 失配，且 `[6] -> R`）。
  - **Wave 3 盲审（`D1–D4`, `E1`, `01 Cold Arbiter`）**：`APPROVE_WITH_MINOR_PATCH`，全部 6 项排版与证明草稿细节已修复，中英文 PDF 零警告编译，`aixiv publish --dry-run` 通过（`"ok": true`）。

---

## English Summary & Reproducibility Log

This paper resolves the entire `:0.31` column of the second rectangular block in Liang's Problem 8.1 (`arXiv:2612.33204v1`) by unconditionally classifying **`0.53:0.31`** and **`0.55:0.31`** across all finite multisets of positive heap sizes, reducing the remaining open games from **40** (after companion `2026-12-partizan-octal-spa`) to **38**.

### Key Results
1. **Abstract Up-Star ($\uparrow*$) Three-State One-Counter SPA Criterion (`upstar_soundness_and_completeness`)**: Couples $(W, p, c) \in \mathbb{Z} \times \{0,1\} \times \{0,1,2\}$ via strong induction on $|M|_{\mathrm{tok}}$.
2. **All-$h$ Classification & Invisible $\mathrm{P}$-Heaps (`thm_053_031`, `thm_055_031`, `p_heap_invisible_053_031`, `p_heap_invisible_055_031`)**: Exact all-$h$ normal-play outcome formulas with invisible $\mathrm{P}$-heaps at $h=4$ (`0.53:0.31`) and $h=5$ (`0.55:0.31`).
3. **Barriers (`no_dfa_053_031`, `no_dfa_055_031`, `no_single_heap_R_053_031`, `no_single_heap_R_055_031`)**: Myhill–Nerode witnesses $(5,2)$ and $(6,2)$ rule out any finite-state outcome DFA, and $\forall h \ge 1, o((h)) \ne \mathrm{R}$ excludes mixed pair budgets via Liang Def. 2.2 / Prop. 8.4.

### Reproduction Commands
```bash
# 1. Pure-kernel Lean 4.37.1 verification (Init-only, 0 Mathlib, 0 sorry)
cd papers/2026-12-upstar-octal-spa/lean
lake build UpStarOctal Verify
python3 ../../../scripts/audit_lean_imports_and_axioms.py UpStarOctal Verify.lean

# 2. Zero-unsafe, zero-float Rust verifier (18,460 partitions up to N=28 + 6/6 tamper tests)
cd ../..
rustc -O -D warnings papers/2026-12-upstar-octal-spa/scripts/verify_upstar_octal_spa.rs -o /tmp/verify_upstar
/tmp/verify_upstar && rm -f /tmp/verify_upstar

# 3. aiXiv dry-run check
aixiv publish --dry-run --no-sessions --json --category math.CO papers/2026-12-upstar-octal-spa/paper/main.tex
```

### Derivative Conjectures Logged
- `SEED-18`: Mixed-Budget vs. Generalized Up-Star SPA Dichotomy for `0.53:0.33` and `0.55:0.33`.
- `SEED-19`: Capped-Infinitesimal One-Counter SPA Coverage Across the 38 Open Games of Problem 8.1.
