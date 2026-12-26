# Reproduction & Verification Log / 复现与验证日志

## English Summary

**Paper**: *Complete Arithmetic Classification of Weight-5 Orthogonal Binary Circulants via $K_5$ Edge-Pairing Obstructions* (`papers/2026-12-weight5-orth-circulants/`)

### Main Theorems
1. **Theorem 1 (Odd-Order Weight-Mod-4 Parity Obstruction)**: For every odd $n \ge 1$ and every orthogonal $f \in \mathbb{F}_2[x]/(x^n - 1)$, $\operatorname{wt}(f) \equiv 1 \pmod 4$. In particular, no weight-3 orthogonal binary circulant exists for any odd $n \ge 1$.
2. **Theorem 2 (Complete Odd-Order Weight-5 Classification)**: For every odd $n \ge 1$, a weight-5 orthogonal binary circulant exists iff $(3 \mid n \land n \ge 9) \lor (11 \mid n)$. Proved via an exact $K_5$ edge-pairing certificate ($945$ perfect matchings $\to 15$ $S_5$-orbits $\to 96$ sign-reduced systems, minimal multiplier distribution $\{1: 73,\; 2: 20,\; 3: 2,\; 11: 1\}$, with a unique Paley $(11,5,2)$ midpoint-cycle system at $k = 11$).
3. **Theorem 3 (Unified Classification)**: For all $n \ge 1$, a weight-5 orthogonal binary circulant exists iff $(2 \mid n \land n \ge 6) \lor (3 \mid n \land n \ge 9) \lor (11 \mid n)$.

### One-Shot Local Verification Commands
```bash
# 1. Pure-Init Lean 4.37.1 proof & axiom audit (0 sorry, 0 native_decide, 0 external deps)
cd papers/2026-12-weight5-orth-circulants/lean
lake build && lake env lean Verify.lean
cd ../../..
python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-weight5-orth-circulants/lean

# 2. Zero-unsafe, zero-float Rust verifier + 6 negative tamper tests
rustc -O --edition 2024 -F unsafe-code -D warnings -o /tmp/verify_w5 \
  papers/2026-12-weight5-orth-circulants/scripts/verify_weight5_orth_circulants.rs
/tmp/verify_w5 | diff -u papers/2026-12-weight5-orth-circulants/verifier_results.txt -

# 3. Preflight check
python3 scripts/audit_paper_preflight.py papers/2026-12-weight5-orth-circulants
```

---

## 中文复现摘要

**论文**：《基于 $K_5$ 边配对障碍的权 $5$ 正交二元循环矩阵完整算术分类》（`papers/2026-12-weight5-orth-circulants/`）

### 核心定理
1. **定理 1（奇数阶权模 4 奇偶障碍）**：对任意奇数 $n \ge 1$ 及任意正交二元循环多项式 $f \in \mathbb{F}_2[x]/(x^n - 1)$，必有 $\operatorname{wt}(f) \equiv 1 \pmod 4$；特别地，任意奇数阶均不存在权 3 正交二元循环矩阵。
2. **定理 2（奇数阶权 5 完整分类）**：对任意奇数 $n \ge 1$，权 5 正交二元循环矩阵存在当且仅当 $(3 \mid n \land n \ge 9) \lor (11 \mid n)$。必要性由 $K_5$ 边配对精确整数证书给出（$945$ 匹配 $\to 15$ 条 $S_5$ 轨道 $\to 96$ 个符号约化系统，最小乘子精确分布 $\{1: 73,\; 2: 20,\; 3: 2,\; 11: 1\}$，其中 $k = 11$ 唯一对应 Paley $(11,5,2)$ 差集中点环）。
3. **定理 3（全体正整数统一分类）**：对所有 $n \ge 1$，权 5 正交二元循环矩阵存在当且仅当 $(2 \mid n \land n \ge 6) \lor (3 \mid n \land n \ge 9) \lor (11 \mid n)$。

### 审计与验证摘要
- **Lean 4.37.1（纯 `Init`）**：11 条导出定理全部零 `sorry`、零 `native_decide`、零外部依赖，公理严格限定于 `[propext, Classical.choice, Quot.sound]`。
- **Rust 验证器**：`#![forbid(unsafe_code)]`、零浮点，覆盖奇数 $n \le 19$ 全穷举、$n \le 60$ 权 5 穷举、$945 \to 15 \to 96$ 独立重算、$n \le 500$ 显式族验证及 6/6 负向篡改测试。
- **盲审结论**：Doc Tavern v6 五位隔离盲审 + 冷静仲裁者裁决 `PASS_AFTER_P1_PATCHES`（0 P0，2 P1 已全部修补并重编通过，中英文 PDF 均 0 警告/0 溢出）。
