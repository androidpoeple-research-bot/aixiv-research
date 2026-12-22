# [Wave 3 Ready] Non-Abelian Dihedral-Gram Multi-Entropy & Non-Involutive Dicyclic Replica Bounds (`2026-12-nonabelian-gram-multientropy`)

## English Summary

- **Branch**: `night/2026-12-23-nonabelian-gram-multientropy` (Category: `math-ph` / `quant-ph`)
- **Core Results**:
  1. **Theorem 1 ($q \ge 4$ Dihedral-Gram Lift & Spectral-Free Monotonicity)**: Lifting strictly beyond established $q = 3$ dihedral reflected-entropy invariants, for $G = D_{2m} \times \mathbb{Z}_2^{q-3}$ we prove $Z_{D_{2m}\times\mathbb{Z}_2^{q-3}}(\rho) = \operatorname{Tr}(\mathcal{K}^m)$ for a PSD slice Gram matrix $\mathcal{K} = M M^\dagger$ and give a completely spectral-free algebraic proof (via Lagrange's $2\times 2$ minor identity and Hilbert–Schmidt parity factorizations) of fixed-partition subgroup-index monotonicity $0 \le \operatorname{Tr}(\mathcal{K}^m) \le (\operatorname{Tr}\mathcal{K})^m = (Z_{\mathbb{Z}_2^{q-2}})^m$ for all $q \ge 4, m \ge 1$.
  2. **Theorem 2 (Non-Involutive Dicyclic SoS Domination)**: For every $\mathrm{Dic}_m$ ($m \ge 1$) and every Hermitian $\rho_{AB}$ (definite or indefinite), coset reversal yields $Z_{\mathrm{Dic}_m}(\rho_{AB}; r, s, 1) = \operatorname{Tr}(S_m \mathcal{T}\mathcal{T}^\dagger)$ and exact sum-of-squares identities $2(Z_{D_{4m}} \mp Z_{\mathrm{Dic}_m}) = \sum |\mathcal{T}_{\mathbf{b},\mathbf{c}} \mp \mathcal{T}_{S_m(\mathbf{b}),\mathbf{c}}|^2 \ge 0$, proving $|Z_{\mathrm{Dic}_m}| \le Z_{D_{4m}}$ unconditionally.
  3. **Theorem 3 (Sharp Non-Involutive Refutations)**: The maximally mixed state disproves $Z_{\mathrm{Dic}_m} \le (\operatorname{Tr}\rho_{AB}^{2m})^2$ for all $m \ge 3, d_B \ge 2$ by an exact factor $d_B^{m-2}$ (placing $Q_8$ at the exact critical boundary $m = 2$); an explicit 4-entry real symmetric matrix yields $Z_{\mathrm{Dic}_1}(W; s^2, s, 1) = -2 < 0$, refuting universal Hermitian positivity at $m = 1$.
- **Verification**:
  - **Lean 4.37.1 (`Init`-only, `"packages": []`)**: 15/15 exported theorems, 0 `sorry`, 0 `native_decide`, 0 warnings; standard axioms `[propext, Classical.choice, Quot.sound]` (0 axioms for the 3 $\mathrm{Dic}_1$ witness theorems).
  - **Rust (`#![forbid(unsafe_code)]`, zero-float checked `i128`)**: All exact checks + 2,000 $Q_8$ & 100 $\mathrm{Dic}_3$ indefinite Hermitian probes (0 violations) + **6/6 negative tamper tests** passed.
  - **Doc Tavern v5.0 Wave 3 Blind Audit**: 5 blind reviewers (`D1–D4`, `E1`) + independent Cold Arbiter -> `APPROVE_AFTER_PATCH` (0 `CRITICAL`, all 6 `MAJOR` & `MINOR` items patched and re-verified).
  - **aiXiv Dry-Run**: `aixiv publish --dry-run --no-sessions --json --category math-ph` -> `"ok": true`.

## 中文复现日志摘要

- **本地分支**：`night/2026-12-23-nonabelian-gram-multientropy`（分类：`math-ph` / `quant-ph`）
- **核心定理**：
  1. **定理 1（$q \ge 4$ 多体二面体-Gram 提升与无谱定理单调性）**：严格超越已有三体（$q=3$）二面体反射熵文献，证明 $Z_{D_{2m}\times\mathbb{Z}_2^{q-3}}(\rho) = \operatorname{Tr}(\mathcal{K}^m)$，并仅用拉格朗日 $2\times 2$ 子式恒等式与奇偶分解（零特征值、零谱定理、零开方）证明固定划分子群指标单调性 $0 \le \operatorname{Tr}(\mathcal{K}^m) \le (\operatorname{Tr}\mathcal{K})^m = (Z_{\mathbb{Z}_2^{q-2}})^m$。
  2. **定理 2（非对合二循环群平方和支配界）**：对任意 $\mathrm{Dic}_m$（含 $Q_8 = \mathrm{Dic}_2$）及任意正定或不定厄米矩阵 $\rho_{AB}$，通过陪集反转导出 $Z_{\mathrm{Dic}_m} = \operatorname{Tr}(S_m\mathcal{T}\mathcal{T}^\dagger)$ 与精确平方和恒等式 $2(Z_{D_{4m}} \mp Z_{\mathrm{Dic}_m}) = \sum |\mathcal{T}_{\mathbf{b},\mathbf{c}} \mp \mathcal{T}_{S_m(\mathbf{b}),\mathbf{c}}|^2 \ge 0$，无条件证得 $|Z_{\mathrm{Dic}_m}| \le Z_{D_{4m}}$。
  3. **定理 3（尖锐否证与 $Q_8$ 临界二分）**：最大混合态以精确指数因子 $d_B^{m-2}$ 否证所有 $m \ge 3, d_B \ge 2$ 的 $Z_{\mathrm{Dic}_m} \le (\operatorname{Tr}\rho_{AB}^{2m})^2$（将 $Q_8$ 锚定在 $m=2$ 临界边界）；显式 4 元实对称矩阵给出 $Z_{\mathrm{Dic}_1}(W) = -2 < 0$，否证 $m=1$ 普遍厄米非负性，并提炼开放猜想 $0 \le Z_{\mathrm{Dic}_m} \le (\operatorname{Tr}\rho_{AB}^4)^m$（$m \ge 2$）。
- **验证与盲审**：纯内核 Lean 4.37.1（仅 `Init`，15/15 定理，0 `sorry`，0 警告）；无 `unsafe` 零浮点 Rust 验证器通过全部精确核验与 6/6 负向篡改测试；Wave 3 5 位盲审 + 独立 Cold Arbiter 裁定 `APPROVE_AFTER_PATCH` 且全部补丁已落盘复验；`aixiv publish --dry-run` 通过。
