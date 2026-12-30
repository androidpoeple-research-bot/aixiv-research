# Reproducibility & Verification Log — Unconditional Sharp Degree of Distinct $k$-Decks

**Branch**: `campaign/2026-12-universal-kdeck-sharp-degree`
**Paper Dir**: `papers/2026-12-universal-kdeck-sharp-degree`
**Primary Anchor**: Nilforoushan & Parvaresh (`arXiv:2609.23106v2`, Conjecture 8.1)

## English Summary

We unconditionally resolve Conjecture 8.1 of Nilforoushan and Parvaresh (`arXiv:2609.23106v2`), proving $D_{q,k}(n) = \Theta_{q,k}(n^{E_q(k)})$ for all $q \ge 2$ and $k \ge 1$, where $E_q(k) = \sum_{j=1}^k j L_q(j) - 1$.

- **Pure-Kernel Lean 4.37.1 (`Init`-only, 6 files, 0 `sorry`, 0 `native_decide`, 0 warnings)**:
  - `UniversalKDeck.universal_kdeck_lower_bound` and `UniversalKDeck.universal_kdeck_cardinality_lower_bound` depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - Covers Manvel's length-$k$ reduction (`MagnusAlgebra.lean`), 5-block Universal Commutator Lifting (`CommutatorLift.lean`), Lyndon triangularity + Jacobi left-normed spanning + Steinitz basis extraction (`LyndonLieRank.lean`), and multi-layer dyadic encoding injectivity (`DyadicLowerBound.lean`).
- **Zero-Float Safe Rust Verifier (`rust/src/main.rs`, `#![forbid(unsafe_code)]`, `-D warnings`)**:
  - Verifies exact closed form $K_j = ((21j+16)4^{j-2} - 6j - 1)/9$ for $2 \le j \le 14$.
  - Verifies 100% bit-exact polynomial-time algebraic peeling decoding from the length-$k$ deck alone across 11 $(q,k,L)$ configurations (up to 104 bits/word at $q=3, k=4, L=1, n=3431$).
  - Passes 3/3 negative tamper tests (single-bit flip alters $k$-deck; $+1$ deck corruption explicitly rejected; truncated degree-3 basis fails span).
- **Doc Tavern v6 Strict Blind Audit**: 4 independent auditors (`D1`, `D2`, `D3`, `E1`), 0 P0 findings, all 6 minor patches applied and re-verified. `aixiv publish --dry-run --no-sessions --json --category math.CO` returned `ok: true`.

---

## 中文复现与核验日志

本文无条件解决了 Nilforoushan 与 Parvaresh（`arXiv:2609.23106v2`）提出的猜想 8.1：对一切 $q \ge 2$ 与 $k \ge 1$ 均成立 $D_{q,k}(n) = \Theta_{q,k}(n^{E_q(k)})$。

- **纯内核 Lean 4.37.1 形式化**：6 个文件仅依赖 `Init`，零 Mathlib、零 `sorry`、零 `native_decide`、零警告，两条主定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`。
- **零浮点零 `unsafe` Rust 验证器**：验证 $j=2\dots 14$ 的精确闭式 $K_j$，在 11 组 $(q,k,L)$ 参数上实现仅凭长度-$k$ deck 的 100% 精确剥离译码（最高 104 比特/词），并通过 3/3 项负向篡改检测。
- **盲审与预检**：通过 Doc Tavern v6 四专家严格盲审（0 项 P0 缺陷，6 项建议全部合入复测），中英文 PDF 零错编译，`aixiv --dry-run` 返回 `ok: true`。
