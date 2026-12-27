# Reproduction Log & Discussion Draft — `2026-12-tournament-pfaffian-mod16`

## English Summary

**Title**: Universal Mod-16 Tournament Pfaffian Congruence, Exact 4-Cycle Coupling, and Skew-Doubling Sign Invariance  
**Author**: MingKai Su (Independent Researcher, Qedium; ORCID: 0009-0006-7494-9943)  
**Category**: `math.CO` · **License**: CC BY 4.0 · **Resolves**: `SEED-23`, `SEED-24`

### Main Theorems
1. **Theorem 1 (Relabeling Invariance & Exact Arc-Flip Recurrence)**: For every tournament $T$ on $n = 2k$ vertices ($k \ge 1$), the canonical signed Pfaffian $P^*(T) = (-1)^{\operatorname{inv}(T)} \operatorname{Pf}(S(T))$ is invariant under all vertex relabelings in $S_{2k}$. Reversing a single arc $(u,v)$ satisfies the exact integer additive recurrence
   $$P^*(T') + P^*(T) = 2(-1)^{d^-_{\mathrm{rest}}(u) + d^-_{\mathrm{rest}}(v)} P^*(T - \{u,v\}),$$
   inducing $P^*(T') + P^*(T) \equiv 2 - 4(c_3(T') + c_3(T)) + 8(c_4(T') + c_4(T)) \pmod{16}$.
2. **Theorem 2 (Universal Mod-16 Pfaffian & Mod-32 Determinant Law)**: For every $2k$-vertex tournament $T$,
   $$P^*(T) \equiv 1 - 4c_3(T) + 8c_4(T) \pmod{16}, \qquad \det(S(T)) = P^*(T)^2 \equiv 1 + 8c_3(T) + 16c_4(T) \pmod{32}.$$
   On near-regular tournaments ($c_3(T) = 2\binom{k+1}{3} = k(k^2-1)/3$), this specializes to $P^*(T) \equiv 1 + 8(\binom{k+1}{3} + c_4(T)) \pmod{16}$ and $\det(S(T)) \equiv 1 + 16(\binom{k+1}{3} + c_4(T)) \pmod{32}$. Strict independence of $c_5(T)$ modulo $16$ is witnessed at $n = 6$ by `mask0 = 72` ($c_3=4, c_4=3, c_5=3, P^*=+9$) vs. `mask1 = 73` ($c_3=4, c_4=3, c_5=2, P^*=-7$).
3. **Theorem 3 (Skew-Doubling Sign Invariance & 4-Cycle Parity)**: For every $k$-vertex tournament $A$, the unimodular skew-doubling tournament $D(A)$ satisfies $\operatorname{Pf}(S(D(A))) = (-1)^{k(k-1)/2}$, $\operatorname{inv}(D(A)) = 2\operatorname{inv}(A) + k(k-1)/2$, $P^*(D(A)) = +1$ identically, and $c_4(D(A)) \equiv \binom{k+1}{3} \pmod{2}$.

### Deterministic Reproduction
- **Lean 4.37.1 (`Init`-only, 9 files, 5,630 lines, 15 exported theorems)**:
  ```bash
  cd papers/2026-12-tournament-pfaffian-mod16/lean
  lake build
  lake env lean Verify.lean
  python3 ../../../scripts/audit_lean_imports_and_axioms.py .
  ```
  Result: `lake build` 23/23 jobs PASS; all 15 exported theorems strictly `[propext, Classical.choice, Quot.sound]`, `0 sorry`, `0 native_decide`, `0` Mathlib/Std imports.
- **Rust Verifier (`#![forbid(unsafe_code)]`, zero floats, exact `i128` Bareiss)**:
  ```bash
  cd papers/2026-12-tournament-pfaffian-mod16/scripts
  rustc -O --edition 2024 -F unsafe-code -D warnings verify_tournament_pfaffian_mod16.rs -o /tmp/verify_mod16
  /tmp/verify_mod16 | diff -u verifier_results.txt -
  ```
  Result: Byte-identical output; certifies all 32,834 tournaments for $n \le 6$, 16,417 arc-flips, 32/32 4-vertex mod-2 identities, 6,000 random instances at $n \in \{8, 10\}$, 1,099 exhaustive skew-doublings ($k \le 5$), 200 random $k = 6$ skew-doublings, and 6/6 negative tamper tests.

---

## 中文复现日志与摘要

**标题**：普遍模 16 竞赛图 Pfaffian 同余律、精确 4-圈耦合与斜倍增符号不变性  
**作者**：苏铭楷（MingKai Su，独立研究者 / Qedium，ORCID: 0009-0006-7494-9943）  
**分类**：`math.CO` · **许可**：CC BY 4.0 · **解决猜想**：`SEED-23`、`SEED-24`

### 核心结论
1. **定理 1（重标号不变性与精确弧翻转递推）**：任意 $n = 2k$ 阶竞赛图 $T$ 的规范符号 Pfaffian $P^*(T) = (-1)^{\operatorname{inv}(T)} \operatorname{Pf}(S(T))$ 在 $S_{2k}$ 全体顶点重标号下严格不变；翻转单条弧 $(u,v)$ 满足精确整数递推 $P^*(T') + P^*(T) = 2(-1)^{d^-_{\mathrm{rest}}(u) + d^-_{\mathrm{rest}}(v)} P^*(T - \{u,v\})$，并导出模 16 增量同余。
2. **定理 2（普遍模 16 Pfaffian 与模 32 行列式同余律）**：对任意 $2k$ 阶竞赛图 $T$，恒有 $P^*(T) \equiv 1 - 4c_3(T) + 8c_4(T) \pmod{16}$ 与 $\det(S(T)) \equiv 1 + 8c_3(T) + 16c_4(T) \pmod{32}$。对近正则竞赛图（$c_3(T) = 2\binom{k+1}{3} = k(k^2-1)/3$）特化为 $P^*(T) \equiv 1 + 8(\binom{k+1}{3} + c_4(T)) \pmod{16}$；并以 $n=6$ 显式见证对（`mask0=72` 与 `mask1=73`）证明模 16 与 $c_5(T)$ 严格无关。
3. **定理 3（斜倍增符号不变性与 4-圈奇偶律）**：对任意 $k$ 阶竞赛图 $A$，斜倍增竞赛图 $D(A)$ 恒满足 $\operatorname{Pf}(S(D(A))) = (-1)^{k(k-1)/2}$、$\operatorname{inv}(D(A)) = 2\operatorname{inv}(A) + k(k-1)/2$、$P^*(D(A)) = +1$ 以及普遍 4-圈奇偶律 $c_4(D(A)) \equiv \binom{k+1}{3} \pmod{2}$。

### 审计与衍生猜想
- **Doc Tavern v6 盲审**：5 位隔离盲审专家 + Stage 4 冷仲裁给出 `PASS_AFTER_P0_P1_PATCHES`；全部 P0/P1/P2 文本抄录修补已完成并重编译中英文 PDF（0 warning / 0 overfull `\hbox`），`audit_paper_preflight.py` 与 `aixiv publish --category math.CO --dry-run --no-sessions --json` 全部通过。
- **新增衍生猜想**：`SEED-29`（模 32 $P^*(T)$ 提升与 $c_5$ / 不交 $C_3$ 障碍）与 `SEED-30`（$c_4(D(A))$ 精确分解与斜倍增模 4 律），已写入 `.night-relay/PROBLEM_BACKLOG.md`。
