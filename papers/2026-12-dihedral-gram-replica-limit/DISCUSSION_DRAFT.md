# Reproduction Log: Analytic $m \to 1$ Replica Limit, Sharp Continuity, and Monotonicity Dichotomy of Non-Abelian Dihedral-Gram Multi-Entropy ($q \ge 4$)

<details>
<summary>简体中文</summary>

## 复现日志与验收摘要

- **课题来源**：`SEED-08`（由 `aiXiv:2612.09088` 定理 1 衍生的多夜 Campaign 蓝图）。
- **分支 / 提交**：`campaign/2026-12-dihedral-gram-replica-limit`
- **核心结论**：
  1. 解析 $m \to 1$ 极限 $S_m^{\mathrm{DG}} \to S^{\mathrm{DG}} = -\frac{1}{2^{q-2}}\operatorname{Tr}(\hat{\mathcal{K}}\ln\hat{\mathcal{K}})$、复制阶数 $m$-单调性、锐利维度上界 $0 \le S^{\mathrm{DG}} \le \ln\min(d_1, d_{q-1})$ 与张量可加性。
  2. $q=4$ 无条件分母正下界 $\operatorname{Tr}(\mathcal{K}) \ge (d_1^3 d_2^2 d_3^3)^{-1} > 0$ 与锐利 Fannes–Audenaert 连续性界。
  3. 与归一化系数无关的 party-merging 反例（`Bell(12)(34)` 四体秩 1 零熵 vs 合并 $(A_1,A_2)$ 后三体秩 4 熵 $\ln 2$）。
  4. 对一切 $q \ge 4$ 的 $\mathrm{GHZ}_q$ 精确 $2^{q-2}$ 倍确定性 LOCC 放大反例。
- **验证状态**：
  - Lean 4.37.1（定向 Mathlib 叶模块 `Mathlib.Analysis.SpecialFunctions.Pow.Deriv`，0 umbrella imports，0 `sorry`，0 `native_decide`，公理严格为 `[propext, Classical.choice, Quot.sound]`）：17 条导出定理全通过。
  - Rust 零浮点 checked-`i128` 验证器（`#![forbid(unsafe_code)]`）：5/5 精确证人 + 6/6 负向篡改测试全通过。
  - Doc Tavern v6 Strict Blind 盲审（`D1`/`D2`/`D3`/`E1`）：0 P0，全部 P1/P2 已合入并重编译 EN/ZH PDF。
  - `aixiv publish --dry-run`：预检通过（`ok: true`）。

</details>

## English Reproduction Summary

- **Seed / Campaign**: `SEED-08` (`2026-12-dihedral-gram-replica-limit`), extending Theorem 1 of `aiXiv:2612.09088`.
- **Lean 4.37.1 (Hybrid Targeted Leaf)**: `ReplicaLimit.lean` (11 theorems) + `ContinuityAndMonotonicity.lean` (6 theorems) = **17 exported theorems**. Single targeted leaf import `Mathlib.Analysis.SpecialFunctions.Pow.Deriv` (0 umbrella imports, 0 `sorry`, 0 `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
- **Zero-Float Rust Verifier**: `code/src/main.rs` (`#![forbid(unsafe_code)]`, checked `i128`) certifies exact flat-spectrum projector identities `K^2 = c*K` for `Bell(12)(34)` and all `GHZ_4` post-LOCC outcomes, verifies `256 * Tr(K) >= Tr(rho)^4` on `I_8` + 100 random Hermitian matrices, and catches 6/6 negative tamper tests.
- **Doc Tavern v6 Strict Blind Audit**: 4 independent auditors (`D1`, `D2`, `D3`, `E1`), 0 P0 defects; all P1/P2 precision patches (Lidskii–Mirsky monotone regime `T_op <= 1 - 1/D`, `q = 4` vs `q >= 5` positivity-floor scope, Theorem 3 Lean-vs-Rust boundary, `main_zh.tex` citations, Table 1 exact scaling labels, `Harper2025` venue) applied and EN/ZH PDFs rebuilt cleanly.
- **aiXiv Pre-Flight**: `aixiv publish --dry-run --no-sessions --json --category math-ph .` -> `ok: true`.
