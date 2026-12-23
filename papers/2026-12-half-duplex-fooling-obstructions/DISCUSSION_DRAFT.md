# GitHub Discussion Draft — `2026-12-half-duplex-fooling-obstructions`

## English Summary

**Paper**: *Obstructions to Half-Duplex Fooling Sets: Horn-Closure Collapse, Exact Depth-3 Non-Adaptive Ceiling, and Tensor-Power Dual Barriers* (`cs.CC`, `math.CO`)
**Branch**: `night/2026-12-23-half-duplex-fooling-obstructions`
**Primary Anchor**: Mikhail Dektiarev, `arXiv:2612.14026v1 [cs.CC]` (8 Dec 2026)

### Main Results
1. **Theorem 1 (Horn-Closure Obstruction & Complete Collapse of Proposition 3)**: General depth-$d$ soundness of adversary-invariance monotone Horn closure for total Boolean non-adaptive Phase-1 AND-gadgets (`horn_closure_sound`, `horn_no_mutual_forced`). On Dektiarev's 12-triple Proposition 3 family (`66/66` pairwise separated, `48/132` directed cross-consistent pairs all containing a silent round), Horn closure collapses `66/66` pairs (`prop3_horn_collapse_66`); exhaustive check over all `4095` nonempty subsets proves max Horn-legal subset size is `4` (`51` subsets; `0` of size `>= 5`).
2. **Theorem 2 (Exact Non-Adaptive Silent-Free-Diagonal Depth-3 Ceiling)**: Across all `512 = 8^3` non-silent triples, `H_3^pair` has `88,480` edges and exact clique number `omega(H_3^pair) = 12` (`85,267,610` Tomita B&B nodes), yet under full Horn closure the exact ceiling is `k_max^na(3) = 10` (`97,189,943` nodes, `0` sets of size `>= 11`), realized by `f_0 /\ EQ_1` (`witness10_exists`), strictly below `floor((29/12)^3)=14`, `floor((7/3)^3)=12`, and `floor(sqrt(5)^3)=11`.
3. **Theorem 3 (Formalized Integer Dual & `d`-Fold Tensor-Power Barrier)**: Pure-kernel Lean 4 formalization of Dektiarev's Proposition 2 exact integer dual (`S=1392`, `H=58`, `29*1392 = 12*58^2`) and its `d`-fold Kronecker tensor-power cancellation and scaling identity `29^d * 1392^d = 12^d * (58^d)^2` (`d=2`: `1,937,664 / 3364^2 = 144/841`), certifying the `G_1^{boxtimes d}` product barrier.

### Verification & Doc Tavern v5 Audit
- **Lean 4.37.1 (`Init`-only)**: `17/17` exported theorems, `"packages": []`, `0` sorry, `0` `native_decide`, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Rust (`#![forbid(unsafe_code)]`, zero-float)**: Full Tomita B&B + Prop 3 census + `6/6` negative tamper tests PASS.
- **Doc Tavern v5 (5 blind reviewers D1–D4, E1 + independent Cold Arbiter)**: `APPROVE_AFTER_PATCH`; all 5 mandatory patch items applied (removed unproved `(Z_2^2)^2` symmetrization claim, fixed 5 bibliography entries verbatim against `arXiv:2612.14026v1`, synced `PROPOSITION.md`, added explicit PSD/Cauchy–Schwarz & B&B monotonicity proofs and trust-boundary disclosures, expanded `main_zh.tex` parity).
- **Preflight & aiXiv Dry-Run**: `audit_paper_preflight.py` PASS; `aixiv publish --dry-run --no-sessions --json` PASS.

---

## 中文复现与审稿摘要

**论文**：*半双工通信愚弄集的障碍定理：Horn 闭包坍塌、深度 3 非自适应精确上限与张量幂对偶壁垒*（`cs.CC`, `math.CO`）
**分支**：`night/2026-12-23-half-duplex-fooling-obstructions`

### 核心结论
1. **定理 1（Horn 闭包障碍与命题 3 完全坍塌）**：纯核 Lean 4 证明任意深度 $d \ge 1$ 非自适应 Phase-1 AND 小器件的单调 Horn 闭包健全性；Dektiarev 命题 3 的 12 个三元组虽 $66/66$ 两两分离，但在 Horn 闭包下 $66/66$ 完全坍塌，穷举 4095 个非空子集证明最大合法子集规模为 $4$（恰 51 个）。
2. **定理 2（深度 3 非自适应无静默对角精确上限）**：在 512 个非静默三元组上，两两图 $H_3^{\mathrm{pair}}$ 有 $88{,}480$ 条边、团数 $\omega = 12$（$85{,}267{,}610$ 节点），但完整 Horn 闭包下的精确上限为 $k_{\max}^{\mathrm{na}}(3) = 10$（$97{,}189{,}943$ 节点，$0$ 个 $\ge 11$），由 $f_0 \wedge \mathrm{EQ}_1$ 达到。
3. **定理 3（形式化整数对偶与 $d$ 阶张量幂壁垒）**：纯核形式化 Dektiarev 命题 2 对偶（$S=1392, H=58, 1392/58^2=12/29$）及其任意 $d \ge 1$ 阶 Kronecker 张量幂抵消与标度恒等式 $29^d \cdot 1392^d = 12^d \cdot (58^d)^2$。

### 本地一键复现命令
```bash
# 1. Lean 4.37.1 纯核编译与公理审计
cd papers/2026-12-half-duplex-fooling-obstructions/lean && lake build && lake env lean Verify.lean
# 2. 无 unsafe 零浮点 Rust 验证器（含 6/6 负向篡改测试）
cd ../rust && rustc -O verify_half_duplex_obstructions.rs -o /tmp/verify_hd && /tmp/verify_hd
```
