# Reproduction & Verification Log: Complete Arithmetic Classification of Weight-5 Signed Orthogonal Circulants over $\mathbb{Z}/4\mathbb{Z}$

**Paper Directory:** `papers/2026-12-z4-signed-wt5-circulants/`  
**Branch:** `night/2026-12-27-z4-signed-wt5-circulants`  
**Date:** 2026-12-27  
**Author:** MingKai Su (ORCID: 0009-0006-7494-9943)

---

## English Summary

### Main Results
1. **Theorem 1 (Odd-order mod-8 weight law):** For every odd $n \ge 1$, every signed orthogonal circulant over $\mathbb{Z}/4\mathbb{Z}$ has Hamming weight $w \equiv 1 \pmod 8$; hence no weight-$3$, weight-$5$, or weight-$7$ signed orthogonal circulant exists at any odd order.
2. **Theorem 2 (Even-order antipodal forcing):** For even $n = 2m \ge 2$ and weight $w \equiv 5 \pmod 8$, the half-period autocorrelation satisfies $c_m \equiv 4 \pmod 8$. For $w = 5$, this forces $c_m = \pm 4$ and decomposes the support into two disjoint antipodal pairs with equal sign product plus a fifth element.
3. **Theorem 3 (Complete weight-5 classification):** A weight-$5$ signed orthogonal circulant over $\mathbb{Z}/4\mathbb{Z}$ exists if and only if $6 \mid n$ or $8 \mid n$. Explicit base witnesses are $L_6 = [(0,+1),(1,+1),(2,+1),(3,+1),(4,+1)]$ and $L_8 = [(0,+1),(1,+1),(2,-1),(4,+1),(6,-1)]$, lifted via the universal $m$-dilation lemma.
4. **$\mathbb{F}_2 \to \mathbb{Z}/4\mathbb{Z}$ lifting gap:** Over $\mathbb{F}_2$, weight-$5$ orthogonal circulants have natural density $23/33 \approx 69.70\%$; over signed $\mathbb{Z}/4\mathbb{Z}$, the density drops to $1/4 = 25\%$ ($125$ hits in $1 \le n \le 500$), so $59/92 \approx 64.1\%$ of binary orders fail to lift.

### Machine Verification & Reproduction Commands
- **Pure-`Init` Lean 4.37.1 (0 `sorry`, 0 `native_decide`, 0 Mathlib/Std):**
  ```bash
  cd papers/2026-12-z4-signed-wt5-circulants/lean
  lake build && lake env lean Verify.lean
  ```
  All 12 exported theorems (`signedOrth_iff_rowDotZ4`, `odd_signed_orth_wt_mod8`, `odd_no_wt3_z4`, `odd_no_wt5_z4`, `odd_no_wt7_z4`, `even_wt5_mod8_autocorr_mid`, `even_wt5_antipodal_pairs`, `signedOrth_lift`, `witness_6m`, `witness_8m`, `z4_signed_wt5_necessity`, `z4_signed_wt5_iff`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Zero-`unsafe`, Zero-float Rust Verifier + 6/6 Tamper Tests:**
  ```bash
  rustc -O --edition 2024 -F unsafe-code -D warnings \
    papers/2026-12-z4-signed-wt5-circulants/scripts/verify_z4_signed_wt5.rs \
    -o /tmp/verify_z4_signed_wt5 && /tmp/verify_z4_signed_wt5
  ```
  Verifies exhaustive odd $n \in \{1,3,5,7,9,11,13\}$ (counts `[2,6,10,14,18,22,858]`, 0 mod-8 violations), exhaustive weight-5 for $1 \le n \le 40$ (10 hits, 0 mismatches), antipodal scan for even $6 \le n \le 120$ (30 hits, 0 mismatches), witness families for $1 \le n \le 500$ (83/62/125), and 6/6 tamper tests.
- **Blind Doc Tavern v6 Audit:** Unconditional `PASS` (5/5 blind seats `PASS`: D1, D2, D3, D4, E1; 0 P0, 0 P1; selected E1/D4 P2 polish applied).

---

## 中文复现日志

### 核心结论
1. **定理 1（奇数阶模 8 权重律）：** 对任意奇数 $n \ge 1$，$\mathbb{Z}/4\mathbb{Z}$ 上任意有符号正交循环矩阵权重均满足 $w \equiv 1 \pmod 8$，从而所有奇数阶均不存在 $3$、$5$、$7$ 权解。
2. **定理 2（偶数阶对径强迫定理）：** 对偶数 $n = 2m \ge 2$ 及 $w \equiv 5 \pmod 8$，半周期自相关满足 $c_m \equiv 4 \pmod 8$；当 $w = 5$ 时迫使 $c_m = \pm 4$，支撑集必由两对等符号乘积的对径点对与第五个元素组成。
3. **定理 3（5 权完整算术分类）：** $\mathbb{Z}/4\mathbb{Z}$ 上存在 $5$ 权有符号正交循环矩阵当且仅当 $6 \mid n$ 或 $8 \mid n$。两个基见证 $L_6$ 与 $L_8$ 经通用 $m$ 倍伸缩引理给出全部充分阶数；必要性由情形 A（$2b=m \implies 8 \mid n$）与情形 B（$2b \neq m$ 四剩余类鸽巢论证 $\implies 6 \mid n$）闭合。
4. **$\mathbb{F}_2 \to \mathbb{Z}/4\mathbb{Z}$ 提升障碍：** 存在集自然密度从 $\mathbb{F}_2$ 的 $23/33$ 骤降至 $\mathbb{Z}/4\mathbb{Z}$ 的 $1/4$（$1 \le n \le 500$ 精确命中 $125$ 阶），约 $64.1\%$（$59/92$）的二元可行阶数无法提升。

### 验证摘要
- **Lean 4.37.1（纯 `Init`）：** `13/13` 构建通过，12 个导出定理严格仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零 `native_decide`、零 Mathlib/Std。
- **Rust 独立验证器（零 `unsafe` / 零浮点）：** 5 项全覆盖校验 + 6/6 负向篡改测试全部通过。
- **盲审结论（Doc Tavern v6）：** 5/5 盲审席位全票 `PASS`（0 P0 / 0 P1），冷仲裁无条件 `PASS`。
- **衍生猜想：** 已向 `.night-relay/PROBLEM_BACKLOG.md` 追加 `SEED-27`（含幂零元 $2$ 的完整 $\mathbb{Z}/4\mathbb{Z}$ 5 权分类）与 `SEED-28`（奇数阶 9 权有符号 $\mathbb{Z}/4\mathbb{Z}$ 分类，首例 $n=13$）。
