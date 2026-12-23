# [Research Reproducibility Log] Exact Determination of $\operatorname{ar}^*(7) = 17$ and Universal Minimum-Size Representative Obstructions

## English Summary

- **Paper Path**: `papers/2026-12-anti-ramsey-partition-exact/` (`math.CO`)
- **Primary Anchor**: I. Janjić, N. Kamčev, and T. P. Tukara, *Anti-Ramsey problems for matchings, partitions and linear equations*, `arXiv:2612.30376v1 [math.CO]` (Dec. 18, 2026).
- **Main Results**:
  1. **Theorem 1 ($\forall r \ge 3$)**: Pure-kernel Lean 4 formalization of the Disjointness-Minimality Law (`arXiv:2612.30376v1`, Lemma 5.2), plus two new universal obstructions: Pair-Confinement Law ($f(\{u\}) = f(\{v\})$ for every $\{u,v\} \in \mathcal{R}_2$) and Allowed-Set Propagation Soundness.
  2. **Theorem 2 & Corollary 1**: Exact values $\operatorname{ar}^*(4) = 4$, $\operatorname{ar}^*(5) = 5$, $\operatorname{ar}^*(6) = 11$, and settlement of the first open case $\operatorname{ar}^*(7) = 17$ (57,081 exhaustive branch-and-bound nodes across all $p(7) = 15$ singleton partitions of $[7]$), yielding $\operatorname{ar}(6s, 6, M_s) = \binom{6s-7}{6} + 18$ for sufficiently large $s$.
  3. **Proposition 3**: Exact binomial boundary of Proposition 4.7 at $r = 8, m = 4$ ($\{10, 6, 3\} \ge 3$) vs. sharp failure at $r = 7, m = 4, s = 3$ ($\binom{2}{1} = 2 < 3$).
- **Verification**:
  - **Lean 4.37.1 (`Init`-only, `"packages": []`)**: 16/16 exported theorems, 0 `sorry`, 0 `native_decide`, 0 warnings; 8 theorems with 0 axioms, 4 with `[propext, Classical.choice]`, 4 with `[propext, Classical.choice, Quot.sound]`.
  - **Rust (`#![forbid(unsafe_code)]`, zero-float `u64`)**: Explicit witnesses ($4, 5, 11, 17$ colors), soundness on $r=7$ 17-color witness, exhaustive upper bounds ($21 / 544 / 18{,}281 / 57{,}081$ nodes), and 6/6 negative tamper rejections.
  - **Wave 3 Doc Tavern v5 Blind Audit**: `APPROVE_AFTER_PATCHES` -> all P0/P1/P2 patches applied and re-verified (`aixiv publish --dry-run` `ok: true`).

## 中文复现日志

- **论文目录**：`papers/2026-12-anti-ramsey-partition-exact/`（`math.CO`）
- **核心成果**：在纯内核 Lean 4.37.1 中形式化了 `arXiv:2612.30376v1` 引理 5.2 的不相交极小律并证明二元代表元单色约束与允许色集传播可靠性；结合无 `unsafe` 零浮点 Rust 穷举验证器在 $[7]$ 的全部 15 种单点颜色划分（共 57,081 节点）上彻底解决首个开放情形 $\operatorname{ar}^*(7) = 17$，推得充分大 $s$ 下 6-一致超图完美匹配反拉姆齐数 $\operatorname{ar}(6s, 6, M_s) = \binom{6s-7}{6} + 18$，并精确验证了命题 4.7 在 $r = 8$ 与 $r = 7$ 处的抽屉边界。
- **验证与盲审**：Lean 4.37.1 仅依赖 `Init` 导出 16 条定理（8 条 0 公理、4 条 `[propext, Classical.choice]`、4 条 `[propext, Classical.choice, Quot.sound]`，0 `sorry`，0 `native_decide`）；Rust 验证器通过 6/6 负向篡改测试；Wave 3 盲审（含独立冷仲裁者）提出 P0（显式归属引理 5.2）及 P1/P2 排版与公理精确表述修补，已全部落实并通过 `aixiv publish --dry-run` 预检。
