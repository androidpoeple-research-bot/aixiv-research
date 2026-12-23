# Reproducibility & Audit Log / 复现与盲审日志 — `2026-12-dicyclic-parity-obstruction`

## English Summary

- **Title**: *Parity Obstruction and Exact Transfer-Matrix Spectral Collapse for Non-Involutive Dicyclic Replica Partition Functions*
- **Target Problem**: Direct resolution of Conjecture 4 (`SEED-07`) from MingKai Su, *Non-Abelian Dihedral-Gram Multi-Entropy and Non-Involutive Dicyclic Replica Bounds* (`aiXiv:2612.09088`, Dec 2026).
- **Main Results**:
  1. **Theorem 1 (`TransferMatrix.lean`)**: Exact 4-strand transfer-matrix identity $Z_{\mathrm{Dic}_m}(\rho_{AB}; r, s, 1) = \operatorname{Tr}(\Pi_{\mathrm{swap}}\mathcal{L}^m)$, commutation $\mathcal{L}\Pi_{\mathrm{swap}} = \Pi_{\mathrm{swap}}\mathcal{L}$, $P$-pseudo-Hermiticity $\mathcal{L}^\dagger = P\mathcal{L}P$, and unconditional reality $Z_{\mathrm{Dic}_m} \in \mathbb{R}$ for all $d_A, d_B, m \ge 1$ (proved over $\mathbb{Z}[i]$ in pure-kernel Lean 4.37.1; the identical ring-theoretic argument holds over $\mathbb{C}$).
  2. **Theorem 2 (`BlockDecomp.lean`, `BinomialBounds.lean`, `ParityObstruction.lean`)**: Exact integer intertwining $Q\mathcal{L}_W = D Q$ ($Q Q_{\mathrm{inv}} = 4I$) collapses $\mathcal{L}_W$ into four $2\times 2$ blocks $A_s, A_a, B_+, B_-$, proving $Z_{\mathrm{Dic}_m}(W(a,b)) = P_m(a^2, b^2)$ for all $m \ge 1$, **unconditionally disproving Conjecture 4 for every odd $m \ge 3$** via $P_m(3m, 4) < 0$ ($W(\sqrt{3m}, 2)$), with minimal $\pm 1$-entry witness $Z_{\mathrm{Dic}_3}(W(1,1)) = -2 < 0$ and integer witnesses $W(2,1) < 0$ at $m \in \{5,7,9\}$.
  3. **Theorem 3 & Corollary 4 (`ParityObstruction.lean`)**: Sharp parity dichotomy $Z_{\mathrm{Dic}_{2k}}(W(a,b)) \ge 4a^{8k} \ge 0$ for every even $m = 2k \ge 2$, exact $m=2$ saturation $Z_{\mathrm{Dic}_2}(W(a,0)) = 4a^8 = (\operatorname{Tr} W(a,0)^4)^2$, and exact odd-$m$ scaling limit $2(\cosh(\sqrt{2}\alpha) + \cos(\sqrt{2}\alpha)) - 4(\cosh\alpha - \cos\alpha)$ (with $f(4/3) \approx -1.0507 < 0$ inside the negative lobe $(1.1225, 2.2122)$).
- **Verification & Blind Audit**:
  - **Lean 4.37.1 (`Init`-only)**: 9 files, 23 build jobs, 0 errors/warnings/sorry/Mathlib, 11 exported theorems depending strictly on `[propext, Classical.choice, Quot.sound]`.
  - **Rust (`#![forbid(unsafe_code)]`, zero-float)**: Compiled with `rustc -O --edition 2024 -D warnings`; certifies Theorems 1–3, odd $m=3..51$, $0/4{,}000$ even-$m$ Hermitian violations, $0/4{,}000$ odd-$m$ PSD violations, and `6/6` live fault-injection tamper rejections.
  - **Wave 3 Blind Audit (`Doc Tavern v5`, 5 blind auditors + Cold Arbiter)**: Verdict `APPROVE_AFTER_PATCHES`; all 6 mandatory patches (`P1`–`P6`) applied and re-verified (`audit_paper_preflight.py` PASS, `aixiv publish --category quant-ph --dry-run --no-sessions --json` returned `"ok": true`).
- **Derived Open Conjectures Added to `.night-relay/PROBLEM_BACKLOG.md`**: `SEED-11` (Even-$m$ / $Q_8$ Universal Hermitian Positivity) and `SEED-12` (All-$m$ Physical PSD Quantum State Positivity).

---

## 中文复现与盲审摘要

- **题目**：《非对合二循环群副本配分函数的宇称障碍与精确转移矩阵谱坍缩》
- **核心结论**：针对 `aiXiv:2612.09088` 猜想 4，建立精确四股转移矩阵 $\mathcal{L}$ 及其 $P$-伪厄米律 $\mathcal{L}^\dagger = P\mathcal{L}P$；在 4 非零元实对称族 $W(a,b)$ 上通过整数交织矩阵 $Q$（$QQ_{\mathrm{inv}}=4I$）实现 $2\times 2$ 四块精确谱坍缩，对**一切奇数 $m \ge 3$** 无条件证得 $P_m(3m,4)<0$（极小见证 $Z_{\mathrm{Dic}_3}(W(1,1))=-2$），彻底否证不定厄米矩阵上的奇数阶猜想 4；同时证得同一族上对**一切偶数 $m=2k\ge 2$** 恒有 $Z_{\mathrm{Dic}_{2k}}(W(a,b))\ge 4a^{8k}\ge 0$ 且在 $m=2$ 处精确饱和上界 $4a^8$。
- **形式化与复现**：纯内核 Lean 4.37.1（仅 `Init`，零 Mathlib / `sorry` / `native_decide`，11 条主定理仅用标准公理 `[propext, Classical.choice, Quot.sound]`）；独立无 `unsafe` 零浮点 Rust 验证器通过全部 6 项校验与 6/6 真故障注入负向篡改测试；Wave 3 五位盲审员 + 冷静裁决官结论 `APPROVE_AFTER_PATCHES`，P1–P6 补丁全部落地并复验通过；`aixiv publish --category quant-ph --dry-run` 返回 `ok: true`。
