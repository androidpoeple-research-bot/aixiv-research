# [Research Log] Exact Determination and Extremal Uniqueness of $\operatorname{ar}^*(8) = 37$

## English Summary

- **Branch / Paper**: `campaign/2026-12-ar8-exact-37` (`papers/2026-12-ar8-exact-37/`)
- **Primary Anchor**: I. Janjić, N. Kamčev, and T. P. Tukara, *Anti-Ramsey problems for matchings, partitions and linear equations*, `arXiv:2612.30376v1` (Dec 18, 2026), Question 6.1 and Proposition 4.7.
- **Main Results**:
  1. **Theorem 1 ($\mathcal{R}_3$–$\mathcal{R}_4$ Coupling Bound on $[8]$)**: Proves the $(5,8)$-biregular incompatibility between $\mathcal{S}_3$ ($56$ triples) and canonical $\mathcal{S}_4$ ($35$ pairs) and certifies `EXACT_MAX_R4[0..=21]` ($72{,}523$ nodes, $6\text{ ms}$, with symmetry-free brute-force cross-check for $k \le 4$): $\max(|\mathcal{R}_3| + |\mathcal{R}_4|) = 35$ uniquely at $|\mathcal{R}_3| = 0$, and $|\mathcal{R}_3| + |\mathcal{R}_4| \le 31$ for all $|\mathcal{R}_3| \ge 1$.
  2. **Theorem 2 & Corollary 1 ($\operatorname{ar}^*(8) = 37$)**: Unconditionally removes Proposition 4.7's $f|_{\mathcal{S}_8} = \psi|_{\mathcal{S}_8}$ restriction by closing all $22/22$ singleton partitions of $[8]$ at target $38$ ($403{,}620$ nodes, $1.63\text{ s}$), yielding $\operatorname{ar}(7s, 7, M_s) = \binom{7s-8}{7} + 38$ for all sufficiently large $s$.
  3. **Theorem 3 (Extremal Representative Uniqueness)**: Proves every $37$-color RPF coloring on $[8]$ has the unique minimum-size representative signature $(c_1, |\mathcal{R}_2|, |\mathcal{R}_3|, |\mathcal{R}_4|) = (1, 1, 0, 35)$ ($668{,}850$ nodes across all $22$ branches; positive control rediscovers $(1,1,0,35)$ in $580{,}929$ nodes).
- **Verification**:
  - **Lean 4.37.1 (`Init`-only)**: `lake build AntiRamsey8 Verify` (15 jobs, 0 errors/warnings, 0 Mathlib, 0 `sorry`, 0 `native_decide`), `audit_lean_imports_and_axioms.py` PASS, 24/24 exported theorems audited (`[propext, Classical.choice, Quot.sound]` or 0 axioms).
  - **Rust (`#![forbid(unsafe_code)]`, 0 floats, `-D warnings`)**: 5/5 blocks PASS, 6/6 live fault-injection tamper tests PASS (`11.31 s` total).
  - **Wave 3 Blind Audit**: Cold Arbiter `APPROVE_AFTER_PATCHES`; all 5 mandatory patches (P1–P5) applied and re-verified (`0` EN warnings, `0` ZH overfull/hyperref warnings).

---

## 中文复现日志

- **分支与目录**：`campaign/2026-12-ar8-exact-37`（`papers/2026-12-ar8-exact-37/`）
- **核心成果**：
  1. **定理 1**：建立 $[8]$ 上 $56$ 个三元集与 $35$ 对规范四元集的 $(5,8)$-双正则不相容关联结构，精确认证 `EXACT_MAX_R4[0..=21]`，证明 $\max(|\mathcal{R}_3|+|\mathcal{R}_4|)=35$（仅 $|\mathcal{R}_3|=0$ 取等，且 $|\mathcal{R}_3|\ge 1$ 时 $\le 31$）。
  2. **定理 2 与推论 1**：移除 Janjić–Kamčev–Tukara 命题 4.7 的条件限制，穷举闭合 $8$ 的全部 $22/22$ 个单元素划分（$403{,}620$ 节点，$1.63\text{ s}$），无条件确定 $\operatorname{ar}^*(8) = 37$ 及充分大 $s$ 时 $\operatorname{ar}(7s, 7, M_s) = \binom{7s-8}{7} + 38$。
  3. **定理 3**：在目标 $37$ 色下闭合全部 $21$ 个非 $[8]$ 划分及 $[8]$ 且 $|\mathcal{R}_2|\ge 2$ 两轨（$668{,}850$ 节点），确立任意 $37$ 色 RPF 染色的最小代表族特征向量唯一为 $(1, 1, 0, 35)$。
- **复现命令**：
```bash
cd papers/2026-12-ar8-exact-37/lean && lake build AntiRamsey8 Verify
python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-ar8-exact-37/lean
RUSTFLAGS="-D warnings" CARGO_TARGET_DIR=/tmp/cargo-target-ar8 cargo run --release --offline --manifest-path papers/2026-12-ar8-exact-37/code/Cargo.toml
```
