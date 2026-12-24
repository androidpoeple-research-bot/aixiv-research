# Discussion Draft — Complete Classification of $1$-Mono-$2$-Colorability for Doubly Iterated Generalized Mycielskians of Odd Cycles

> **Paper Directory**: `papers/2026-12-double-mycielskian-classification/`
> **Branch**: `night/2026-12-24-double-mycielskian-classification`
> **Category**: `math.CO`
> **Status**: `READY_FOR_REVIEW` (Local-only overnight relay complete; awaiting owner review & daytime push/publish)

---

## English Summary

We completely classify $1$-mono-$2$-colorability across all doubly iterated generalized Mycielskians $M_{r_2}(M_{r_1}(C_{2k+1}))$ for $(r_1, r_2, k) \in \mathbb{Z}_{\ge 1}^3$:

1. **Theorem 1 (Universal Sub-Girth Double-Mycielskian Theorem)**: For all $r \ge 1$ and every finite simple graph $H$ with $E(H) \neq \emptyset$ and $\godd(H) > 2r + 1$, $M_r(M_r(H))$ has odd girth $2r + 1$ and is $1$-mono-$2$-colorable via $\chi(v, a, b) = \max(a, b) \bmod 2$, $\chi(\omega_1, b) = \chi(\omega_2) = r \bmod 2$. Sharp at iteration depth $t = 2$ since $M_r^{(3)}(K_2) \cong M_r(M_r(C_{2r+1}))$ fails for every $r \ge 1$.
2. **Theorem 2 (Exact Critical-Boundary Threshold Theorem)**: For all $r \ge 1$ and $r_1 \ge r$, $M_r(M_{r_1}(C_{2r+1}))$ is $1$-mono-$2$-colorable **if and only if** $r_1 \ge 2r$.
   - *Sufficiency ($r_1 \ge 2r$)*: Explicit 2D staircase-wedge coloring supported on $a + b \le r_1 - 1$, $b \le v \le 2r - 2 - b$, $v \equiv b \pmod 2$.
   - *Necessity ($r \le r_1 \le 2r - 1$)*: $K_5$ pigeonhole ($r = 1$) and two-leg apex-forcing combined with an explicit Type I peak $(2r+1)$-walk ($r \ge 2$).
3. **Corollary 3 (Complete Classification)**: For all $r_1, r_2, k \ge 1$, $M_{r_2}(M_{r_1}(C_{2k+1}))$ is $1$-mono-$2$-colorable at odd girth $\min(2k+1, 2r_1+1, 2r_2+1)$ **if and only if** $\neg(r_2 = k \wedge k \le r_1 \le 2k - 1)$.

### Verification & Doc Tavern v5 Audit Record
- **Pure-Kernel Tier A Lean 4.37.1 (`Init`-only, 0 Mathlib, 0 `sorry`, 0 `native_decide`)**: 8 modules (`Statement`, `Dichotomy`, `SubGirthDouble`, `SingleStepWedge`, `StaircaseWedge`, `Obstruction`, `Classification`, `Verify`), `lake build` (26 jobs, 0 errors/warnings), `#print axioms` exclusively `[propext, Classical.choice, Quot.sound]`.
- **Zero-Float `#![forbid(unsafe_code)]` Rust Verifier**: Enumerated all simple shortest odd cycles through $151$ vertices ($28{,}057$ $7$-cycles, $0$ bad), exhaustive backtracking on all sub-threshold cases $r \in \{1,2,3\}$ (`false`), and caught $6/6$ negative tamper tests ($3$--$82$ bad cycles).
- **Doc Tavern v5 Blind Audit (5 Blind Auditors + 01 Cold Arbiter)**: Verdict `APPROVE_AFTER_PATCHES` -> all 5 mandatory patches (P1–P5: Theorem 3.1 Case 2 leg-crossing invariant alignment with `rising_leg_mono_count`, `N. Almási` & full title of `arXiv:2508.18487v1`, terminology attribution precision, Lean scope boundary note, prose polish) applied and re-verified (`audit_paper_preflight.py` PASS, `aixiv publish --dry-run` `ok: true`).

---

## 中文摘要

本文对全部正整数三元组 $(r_1, r_2, k) \in \mathbb{Z}_{\ge 1}^3$ 彻底完成了奇圈二重广义 Mycielski 图 $M_{r_2}(M_{r_1}(C_{2k+1}))$ 的 $1$-单色边-$2$-可着色性分类：

1. **定理 1（万有次围长二重 Mycielski 定理）**：对任意 $r \ge 1$ 及非空边且奇围长 $> 2r+1$ 的有限简单图 $H$，$M_r(M_r(H))$ 可由显式高度奇偶着色 $\chi(v,a,b) = \max(a,b) \bmod 2$ 实现 $1$-单色边-$2$-着色；且在迭代深度 $t=2$ 处严格尖锐。
2. **定理 2（临界边界精确阈值定理）**：对一切 $r \ge 1, r_1 \ge r$，$M_r(M_{r_1}(C_{2r+1}))$ 为 $1$-单色边-$2$-可着色的**当且仅当** $r_1 \ge 2r$（充分性由二维阶梯楔形着色给出，必要性由双腿顶点强迫与显式 I 型峰值游走导出矛盾）。
3. **推论 3（全参数完全分类）**：对一切 $r_1, r_2, k \ge 1$，$M_{r_2}(M_{r_1}(C_{2k+1}))$ 在奇围长 $\min(2k+1, 2r_1+1, 2r_2+1)$ 处 $1$-单色边-$2$-可着色**当且仅当** $\neg(r_2 = k \wedge k \le r_1 \le 2k - 1)$。

全部游走级定理已通过纯内核 Lean 4.37.1（仅依赖 `Init`，零 `sorry`，仅标准内核公理）形式化认证，并经零浮点、无 `unsafe` Rust 验证器（至多 $151$ 顶点、$28{,}057$ 条 $7$-圈，$6/6$ 负向篡改全捕获）及 Doc Tavern v5 五路盲审 + 冷静仲裁官裁决与补丁闭环验证。
