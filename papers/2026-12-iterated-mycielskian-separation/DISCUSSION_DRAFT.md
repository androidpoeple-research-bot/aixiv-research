# Doc Tavern v5 Wave 3 Audit & Release Brief / 盲审与发布简报
## `2026-12-iterated-mycielskian-separation`

### English Summary

- **Title**: Non-Critical Dichotomy, Iterated Classical Mycielskians, and Infinite Triangle-Free Separation of Alternating Odd Cycles from 1-Mono-2-Colorability
- **Branch**: `night/2026-12-23-iterated-mycielskian-separation` (`math.CO`)
- **Core Results**:
  1. **Theorem 1 (Universal Non-Critical Dichotomy)**: For any finite nonempty simple graph $H$ and $r \ge 1$, if $2r+1 < g_{\mathrm{odd}}(H)$ then $M_r(H)$ is unconditionally 1-mono-2-colorable (via level-parity) and good; if $2r+1 > g_{\mathrm{odd}}(H)$ then $M_r(H)$ is good (resp. 1-mono-2-colorable) if and only if $H$ is.
  2. **Theorem 2 (Iterated Classical Mycielskians Fail Goodness)**: $M_2(M_2(C_5))$ ($23$ vertices, $71$ edges, $g_{\mathrm{odd}}=5$, $616$ five-cycles, $\chi=5$) is **not good** (429+1 trimmed clauses, 41-step kernel-checked LRAT proof). Consequently, $M_2^{(t)}(C_5)$ is not good for all $t \ge 2$.
  3. **Theorem 3 (Infinite Triangle-Free Separation for Almási–Simonyi Question 5)**: $M_2(M_3(C_5))$ ($33$ vertices, $106$ edges, $g_{\mathrm{odd}}=5$, $611$ five-cycles) is **good** (explicit 106-bit orientation verified on all 6,110 directed closed 5-walks) yet **not 1-mono-2-colorable** (49+1 trimmed clauses, 4-step kernel-checked LRAT proof). Iterating $G_{t+1} = M_{r_{t+1}}(G_t)$ ($r_{t+1} \ge 3$) yields an infinite family of triangle-free graphs of odd girth 5 that are good, not 1-mono-2-colorable, and satisfy $\chi(G_t) = 5+t \to \infty$ (via Stiebitz's theorem on topological chromatic number).
- **Verification**:
  - **Lean 4.37.1 (`Init`-only, `"packages": []`)**: 19/19 `#print axioms` checks pass with standard axioms only (`[propext, Classical.choice, Quot.sound]`, 3 axiom-free), 0 `sorry`, 0 `native_decide`, 0 warnings.
  - **Rust (`#![forbid(unsafe_code)]`, 0 floats)**: Certifies all 5 phase-transition graphs and catches 6/6 negative tamper tests.
  - **Doc Tavern v5 Wave 3 Blind Audit**: 5 blind specialists (D1–D4, E1) + independent Cold Arbiter (`APPROVE_AFTER_PATCH`). All 8 patches applied (removed `enumitem`, fixed `xcolor` + `\newtheorem` syntax, fixed inverted abstract clause, tightened Lean formalization boundary for Theorem 3(1) and `Dichotomy.lean`, verified fresh EN 8pp + ZH 7pp PDFs with 0 errors).

### 中文摘要

- **题目**：广义 Mycielski 迭代图的非临界二分性、经典迭代失效与无三角形图的 1-单色-2-着色分离
- **分支**：`night/2026-12-23-iterated-mycielskian-separation`（`math.CO`）
- **核心定理**：
  1. **定理 1（通用非临界二分定理）**：对任意非空有限简单图 $H$ 与 $r \ge 1$，当 $2r+1 < g_{\mathrm{odd}}(H)$ 时层奇偶着色直接给出 1-单色-2-着色（从而必为好图）；当 $2r+1 > g_{\mathrm{odd}}(H)$ 时好图性与 1-单色-2-可着色性与底图 $H$ 严格等价。
  2. **定理 2（经典迭代失效）**：$M_2(M_2(C_5))$（$23$ 顶点、$71$ 条边、$g_{\mathrm{odd}}=5$、$616$ 个五圈、$\chi=5$）**不是好图**（$429+1$ 条精简子句、$41$ 步内核验证 LRAT 反驳），从而对一切 $t \ge 2$，$M_2^{(t)}(C_5)$ 均非好图。
  3. **定理 3（针对 Almási–Simonyi 问题 5 的无穷无三角形分离族）**：$M_2(M_3(C_5))$（$33$ 顶点、$106$ 条边、$g_{\mathrm{odd}}=5$、$611$ 个五圈）是**好图**（显式 106-bit 定向经全部 6,110 条有向闭 5-游走验证）但**不可 1-单色-2-着色**（$49+1$ 条精简子句、$4$ 步内核验证 LRAT 反驳）；对任意 $r_{t+1} \ge 3$ 迭代 $G_{t+1}=M_{r_{t+1}}(G_t)$ 即得奇围长恒为 5、$\chi(G_t)=5+t\to\infty$ 的无穷无三角形分离族。
- **验证与盲审闭环**：Lean 4.37.1（仅 `Init`，19/19 公理审计通过，0 `sorry`，0 `native_decide`）、零 `unsafe` 零浮点 Rust（5 图全验 + 6/6 篡改全捕获）、Doc Tavern v5 5+1 盲审全部 8 项补丁已落盘，中英文 PDF（EN 8 页 / ZH 7 页）零错误通过预检，`aixiv publish --dry-run` 通过。
