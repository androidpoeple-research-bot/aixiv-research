# Reproduction Log / 复现日志: Exact Finite-Fiber 4-Cycle Decomposition, Sharp Mod-8/Mod-16 Rigidity, and the $2^{4m-1}$-Adic Tower for Iterated Skew-Doubled Tournaments

## English Summary

- **Paper directory**: `papers/2026-12-skew-doubling-c4-rigidity/`
- **Main results**:
  1. **Exact finite-fiber decomposition** (Prop. 3.1 & Thm. 3.2): For every $k \ge 1$ and $k$-vertex tournament $A$,
     $$c_3(D(A)) = 2\binom{k+1}{3}, \qquad c_4(D(A)) = \binom{k}{2} + 9\binom{k}{3} + 8\binom{k}{4} - 8(k-3)\,c_3(A) + 16\,c_4(A).$$
  2. **Sharp mod-8 / mod-16 rigidity** (Thm. 4.1): $c_4(D(A)) \equiv \binom{k+1}{3} \pmod{8}$ for all $k$; $c_4(D(A)) \bmod 16$ is independent of $A$ for all odd $k$ (sharp mod $32$ at $k=5$: $140$ vs $124$) and determined solely by $c_3(A) \bmod 2$ for even $k$ (unconditional invariance fails mod $16$ at $k=4$: $50$ vs $42$).
  3. **Exact $2^{4m-1}$-adic tower** (Thm. 4.2): For all $m \ge 1$,
     $$c_4(D^{(m)}(A)) - c_4(D^{(m)}(U_k)) = 2^{4m-1}\bigl(-(k-3)\,c_3(A) + 2\,c_4(A)\bigr),$$
     yielding sharp $2^{4m-1}$-adic invariance (and $2^{4m}$-adic invariance for odd $k$) for every $m \ge 1$.
  4. **Extremal upper bound** (Thm. 5.1): $c_4(D(A)) \le c_4(D(U_k))$ with equality iff $(k-3)\,c_3(A) = 2\,c_4(A)$ iff every induced $4$-subtournament of $A$ is transitive ($T_4$) or strong ($S_4$).
- **Formal & Computational Verification**:
  - **Lean 4.37.1 (`Init`-only, zero Mathlib)**: `2,363` lines across 4 files (`Statement.lean`, `FiberDecomp.lean`, `RigidityTower.lean`, `Verify.lean`); **20/20** exported theorems verified strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
  - **Rust (`#![forbid(unsafe_code)]`, zero floats)**: `416` lines, compiled with `rustc -O --edition 2024 -F unsafe-code -D warnings` (0 warnings); exhaustive checks on all `33,867` tournaments ($k \le 6$), all `75` $D^{(2)}(A)$ instances ($k \le 4$), `800` PRNG instances ($k \in \{7..10\}$, seed `0x2026_1228_c4f0_0030`), $D^{(2)}$ at $k=5$ (`2,805` vs `2,549`), and `6/6` negative tamper tests (`T1`–`T6`).
  - **Doc Tavern v6 Blind Audit**: 5 blind auditors (`D1`, `D2`, `D3`, `D4`, `E1`) + Cold Arbiter ruling `PASS_AFTER_P1_PATCHES`; all 3 P1 patches and P2 polish items applied, PDFs rebuilt, preflight `0` violations, `aixiv publish --dry-run` `"ok": true`.

### Reproducibility Commands
```bash
# 1. Pure-Init Lean 4.37.1 verification & axiom audit
cd papers/2026-12-skew-doubling-c4-rigidity/lean
lake env lean Verify.lean
cd ../../..
python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-skew-doubling-c4-rigidity/lean

# 2. Zero-unsafe Rust verifier & 6/6 tamper tests
rustc -O --edition 2024 -F unsafe-code -D warnings -o /tmp/verify_skew papers/2026-12-skew-doubling-c4-rigidity/rust/verify_skew_doubling_c4.rs
/tmp/verify_skew

# 3. Preflight audit
python3 scripts/audit_paper_preflight.py papers/2026-12-skew-doubling-c4-rigidity --check-latex --max-overfull-pt 2.0
```

---

## 中文摘要

- **论文目录**：`papers/2026-12-skew-doubling-c4-rigidity/`
- **核心结果**：
  1. **精确有限纤维分解**（命题 3.1、定理 3.2）：对任意 $k \ge 1$ 与 $k$ 阶竞赛图 $A$，有 $c_3(D(A)) = 2\binom{k+1}{3}$ 及 $c_4(D(A)) = \binom{k}{2} + 9\binom{k}{3} + 8\binom{k}{4} - 8(k-3)c_3(A) + 16c_4(A)$。
  2. **尖锐模 8 / 模 16 刚性**（定理 4.1）：全 $k$ 普适模 $8$ 不变性 $c_4(D(A)) \equiv \binom{k+1}{3} \pmod{8}$；奇数 $k$ 模 $16$ 与 $A$ 无关（$k=5$ 处模 $32$ 尖锐：$140$ 对 $124$），偶数 $k$ 模 $16$ 仅依赖 $c_3(A) \bmod 2$（$k=4$ 处无条件不变性模 $16$ 失效：$50$ 对 $42$）。
  3. **迭代 $2^{4m-1}$-adic 刚性塔**（定理 4.2）：对所有 $m \ge 1$，$c_4(D^{(m)}(A)) - c_4(D^{(m)}(U_k)) = 2^{4m-1}(-(k-3)c_3(A) + 2c_4(A))$，全 $k$ 模 $2^{4m-1}$ 不变、奇数 $k$ 模 $2^{4m}$ 不变，且对每个 $m \ge 1$ 严格尖锐。
  4. **极值上界与局部刻画**（定理 5.1）：$c_4(D(A)) \le c_4(D(U_k))$，等号成立当且仅当 $(k-3)c_3(A) = 2c_4(A)$，亦当且仅当 $A$ 的每个 $4$-导出子竞赛图为传递图 $T_4$ 或强连通图 $S_4$。
- **验证与盲审状态**：纯 `Init` Lean 4.37.1 机器验证全部 `20/20` 条导出定理（`2,363` 行，零 Mathlib/sorry/native_decide，仅标准公理）；零 `unsafe` 零浮点 Rust 验证器穷举全部 `33,867` 个 $k \le 6$ 竞赛图、`75` 个 $D^{(2)}$ 实例、`800` 个 $k \in \{7..10\}$ 随机样本及 `6/6` 篡改测试；Doc Tavern v6 五人盲审 + 冷仲裁裁决 `PASS_AFTER_P1_PATCHES`，所有 P1/P2 缺陷已修复并重编通过预检与 `aixiv publish --dry-run`。
