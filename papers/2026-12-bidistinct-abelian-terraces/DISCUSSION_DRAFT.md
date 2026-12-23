# Reproducibility & Verification Log: Bi-Distinct Directed Terraces in Finite Abelian Groups

**Branch**: `night/2026-12-24-bidistinct-abelian-terraces`
**Directory**: `papers/2026-12-bidistinct-abelian-terraces/`
**Category**: `math.CO` (`math.NT`, `math.GR`)
**Status**: `READY_FOR_REVIEW` (Doc Tavern v5 5-auditor + Cold Arbiter blind audit passed; all patches P1–P5 applied and re-verified)

---

## English Summary

### Main Results
1. **Universal Finite Abelian Obstruction (`thm:universal`)**: For any finite abelian group $G$ of order $n \ge 2$ admitting a bi-distinct directed terrace (both consecutive differences $d_i = a_{i+1} - a_i$ and consecutive sums $s_i = a_{i+1} + a_i$ pairwise distinct), normalization ($a_0 = 0$) forces $a_{n-1} = S(G) \neq 0$ (unique involution $t = S(G)$) and $\{d_i\} = \{s_i\} = G \setminus \{0\}$ (Zero-Missing-Sum Law). Lifting the modular parallelogram law through homomorphisms $\varphi : G \to \Z_m$ rules out equal-fiber quotients onto $\Z_{2^e}$ ($e \ge 2$, odd fiber, $\varphi(t) = 2^{e-1}$) and $\Z_{3^r}$ ($r \ge 1$, $3 \nmid F$, $\varphi(t) = 0$), forcing the Sylow $2$-subgroup to be $\Z_2$ ($|G| \equiv 2 \pmod{4}$) and forbidding non-trivial cyclic Sylow $3$-subgroups.
2. **Sharp Cyclic Mod-12 Necessary Condition (`thm:mod12`)**: For all $n \ge 2$, $\Z_n$ admits a bi-distinct directed terrace only if $n \equiv 2 \text{ or } 10 \pmod{12}$.
3. **Sharp Order-18 Group-Structure Separation (`thm:sep18`)**: $\Z_{18}$ admits no bi-distinct directed terrace, whereas $\Z_2 \times \Z_3 \times \Z_3$ admits the explicit kernel-verified witness `(0, 1, 3, 2, 6, 11, 5, 15, 10, 8, 14, 13, 16, 7, 17, 4, 12, 9)`.

### Verification & Audit Record
- **Pure-Kernel Lean 4.37.1 (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`)**: 5 modules under `lean/AbTerrace/` + `lean/Verify.lean`; 19 jobs, 0 warnings; all 17 exported theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- **Standalone Rust Verifier (`rust/verify_bidistinct_terraces.rs`)**: `#![forbid(unsafe_code)]`, zero floats, `-D warnings`; certifies all 13 exhaustive cyclic counts ($2 \le n \le 14$: `1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 60`), all 5 non-cyclic abelian groups of order $\le 12$ (`0`), all 6 explicit witnesses ($\Z_2, \Z_{10}, \Z_{14}, \Z_{22}, \Z_{26}, \Z_2 \times \Z_3 \times \Z_3$), and $6/6$ live fault-injection tamper rejections.
- **Doc Tavern v5 Blind Audit**: 5 parallel blind auditors (D1–D4, E1) + Cold Arbiter (`APPROVE_AFTER_PATCHES`). Fixed Table 1 $\Z_{26}$ right-edge clipping, Section 5.1 `\texttt` overflow and float placement, theorem auto-numbering collisions, formalization boundary disclosure, "Necessary Condition" terminology, 1-line mathematical justifications, and `Gallian2026` DOI.

---

## 中文复现与验收摘要

### 核心结论
1. **有限阿贝尔群普适障碍（定理 `thm:universal`）**：若 $n \ge 2$ 阶有限阿贝尔群 $G$ 存在双异有向梯列（相邻差与相邻和同时两两互异），归一化 $a_0 = 0$ 后必有 $a_{n-1} = S(G) \neq 0$（唯一对合 $t = S(G)$）且 $\{d_i\} = \{s_i\} = G \setminus \{0\}$（零缺失和定律）。经同态 $\varphi : G \to \Z_m$ 提升模平行四边形律，排除所有奇数纤维满射至 $\Z_{2^e}$（$e \ge 2$）与 $3 \nmid F$ 满射至 $\Z_{3^r}$（$r \ge 1$），从而强制 Sylow $2$-子群必为 $\Z_2$（$|G| \equiv 2 \pmod{4}$）且 Sylow $3$-子群不能为非平凡循环群。
2. **循环群模 12 尖锐必要条件（定理 `thm:mod12`）**：对任意 $n \ge 2$，$\Z_n$ 存在双异有向梯列仅当 $n \equiv 2 \text{ 或 } 10 \pmod{12}$。
3. **18 阶尖锐群结构分离（定理 `thm:sep18`）**：$\Z_{18}$ 无解，而同阶非循环阿贝尔群 $\Z_2 \times \Z_3 \times \Z_3$ 存在内核核验的显式构造见证。

### 机器验证与盲审记录
- **纯内核 Lean 4.37.1**：仅依赖 `Init`（零 Mathlib、零 `sorry`、零 `native_decide`），19 个构建任务 0 警告，17 个导出定理公理审计仅含 `[propext, Classical.choice, Quot.sound]`。
- **无 unsafe 零浮点 Rust 验证器**：`-D warnings` 编译，独立核验 13 组循环群穷举计数、5 组小阶非循环群、6 个显式见证与 6/6 组实时故障注入篡改拒收。
- **Doc Tavern v5 盲审与修复**：5 位盲审专家 + 冷血仲裁官给出 `APPROVE_AFTER_PATCHES`，已完成全部 5 项补丁（Table 1 换行防裁切与 `[H]` 锚定、Section 5.1 标识符防溢出与形式化边界声明、定理编号去重、“必要条件”术语校准、3 处一行证明补齐、`Gallian2026` DOI 补全），中英文 PDF 重编与 `aixiv publish --dry-run` 全部通过。
