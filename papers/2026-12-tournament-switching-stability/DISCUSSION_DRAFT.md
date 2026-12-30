# Discussion Draft: Sharp Quantitative Stability and Equality Rigidity for Tournament Seidel Switching

## English Summary

**Paper**: *Sharp Quantitative Stability and Equality Rigidity for Tournament Seidel Switching*  
**Author**: MingKai Su (`https://orcid.org/0009-0008-2312-6913`)  
**Directory**: `papers/2026-12-tournament-switching-stability`  
**Category**: `math.CO` · **License**: `CC-BY-4.0`

### Main Results (All $k \ge 4$)
Let $\Delta(T) := (k-3)c_3(T) - 2c_4(T) \ge 0$ be the Seidel-switching invariant counting induced copies of $C_3^+$ and $C_3^-$ in a $k$-vertex tournament $T$:

1. **Theorem 1.1 (Zero-Defect Characterization)**: $\Delta(T) = 0 \iff T \sim_{\mathrm{sw}} U_k$ (for all $k \ge 1$, vacuous for $k \le 3$).
2. **Theorem 1.2 (Sharp Quantitative Stability Gap)**: $\Delta(T) = 0$ or $\Delta(T) \ge k - 3$, with no values in $(0, k - 3)$. Combined with the companion skew-doubling identity $c_4(D(T)) = c_4(D(U_k)) - 8\Delta(T)$, any $T \not\sim_{\mathrm{sw}} U_k$ satisfies the exact second-maximum barrier $c_4(D(T)) \le c_4(D(U_k)) - 8(k - 3)$.
3. **Theorem 1.3 (Equality Rigidity)**: $\Delta(T) = k - 3 \iff \exists X \subseteq V(T)$ such that $c_3(T^X) = 1$.
4. **Theorem 1.4 (Exact Single-Arc-Reversal Spectrum)**: For $U_k^{(i,j)}$ ($d = j - i$, $0 \le i < j < k$), $c_3 = d - 1$, $c_4 = \binom{d-1}{2}$, and $\Delta(U_k^{(i,j)}) = (d - 1)(k - 1 - d)$, so $\Delta = 0 \iff d \in \{1, k-1\}$ and $\Delta = k - 3 \iff d \in \{2, k-2\}$.
5. **Remark 1.5 (Switching-Class Fiber Collapse)**: Every $c_3 = 1$ tournament is isomorphic to a unique $U_k^{(p, p+2)}$ ($0 \le p \le k - 3$) and switching-equivalent to $U_k^{(0,2)}$; the $c_3 = 1$ fiber of $[U_k^{(0,2)}]_{\mathrm{sw}}$ has size $8$ at $k = 4$ and $k - 2$ for all $k \ge 5$, yielding $\frac{k!}{3} \cdot 2^{k-1}$ labeled tournaments with $\Delta = k - 3$ for $k \ge 5$ versus $16$ at $k = 4$.

### Reproduction & Verification Log
- **Lean 4.37.1 (`lean/`)**: Pure-`Init` (zero Mathlib, zero external packages). `lake build Verify && lake env lean Verify.lean` passes with 0 errors and 0 warnings across all 15 exported theorems; `#print axioms` confirms exclusively `[propext, Classical.choice, Quot.sound]`; `audit_lean_imports_and_axioms.py` PASS.
- **Rust Verifier (`rust/src/main.rs`)**: `#![forbid(unsafe_code)]`, zero floats, zero external dependencies, `RUSTFLAGS="-D warnings"`. Exhaustively verifies 33,864 source-normalized (2,131,008 labeled) tournaments for $4 \le k \le 7$, 1,326 single-arc-reversal pairs ($4 \le k \le 20$), exact $[U_k^{(0,2)}]_{\mathrm{sw}}$ fiber sizes ($4 \le k \le 12$), and 6/6 negative tamper tests.
- **LaTeX & aiXiv Preflight**: EN (`paper/main.pdf`, 7 pp) and ZH (`paper/main_zh.pdf`, 6 pp) compile cleanly; `audit_paper_preflight.py` PASS; `aixiv publish --dry-run --no-sessions --json --category math.CO` PASS (`"ok": true`).

---

## 中文复现与验收日志

**论文**：*竞赛图 Seidel 切换的尖锐定量稳定性与等号刚性*  
**作者**：MingKai Su (`https://orcid.org/0009-0008-2312-6913`)  
**目录**：`papers/2026-12-tournament-switching-stability`

### 核心定理（对一切 $k \ge 4$）
记 $\Delta(T) := (k-3)c_3(T) - 2c_4(T) \ge 0$ 为统计诱导 $C_3^+, C_3^-$ 个数的 Seidel 切换不变量：

1. **定理 1.1（零亏损刻画）**：$\Delta(T) = 0 \iff T \sim_{\mathrm{sw}} U_k$（对一切 $k \ge 1$ 成立，$k \le 3$ 时平凡）。
2. **定理 1.2（尖锐定量稳定性间隙）**：$\Delta(T) = 0$ 或 $\Delta(T) \ge k - 3$，开区间 $(0, k-3)$ 无任何取值；结合伴随论文斜倍增恒等式 $c_4(D(T)) = c_4(D(U_k)) - 8\Delta(T)$，得出精确次极大壁垒 $c_4(D(T)) \le c_4(D(U_k)) - 8(k - 3)$。
3. **定理 1.3（等号刚性）**：$\Delta(T) = k - 3 \iff \exists X \subseteq V(T)$ 使 $c_3(T^X) = 1$。
4. **定理 1.4（单弧翻转族精确谱）**：$\Delta(U_k^{(i,j)}) = (d - 1)(k - 1 - d)$（$d = j - i$），当且仅当 $d \in \{1, k-1\}$ 时为零、$d \in \{2, k-2\}$ 时取到 $k - 3$。
5. **注 1.5（切换类纤维坍缩）**：$[U_k^{(0,2)}]_{\mathrm{sw}}$ 的 $c_3 = 1$ 纤维在 $k = 4$ 处大小为 $8$、对一切 $k \ge 5$ 恒为 $k - 2$，给出 $k \ge 5$ 时 $\frac{k!}{3} \cdot 2^{k-1}$ 个标号极值图（$k = 4$ 处坍缩为 $16$ 个）。

### 形式化与计算核验
- **纯 `Init` Lean 4.37.1**：15 条导出定理零报错零警告编译通过，零 `sorry`、零 `native_decide`、仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **无 `unsafe` 零浮点 Rust 验证器**：穷举验证 $4 \le k \le 7$ 全部 33,864 个源点归一化竞赛图（2,131,008 个标号竞赛图）、$4 \le k \le 20$ 全部 1,326 个单弧翻转对、$4 \le k \le 12$ 切换类纤维计数，6/6 负向篡改测试全部通过。
- **双语 PDF 与 aiXiv 预检**：中英文 PDF 编译清洁，`audit_paper_preflight.py` 与 `aixiv publish --dry-run` 均通过。
