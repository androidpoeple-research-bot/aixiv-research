# Reproducibility & Verification Log: Bi-Distinct Directed Terraces in Finite Abelian Groups

**Branch**: `night/2026-12-24-bidistinct-abelian-terraces`
**Directory**: `papers/2026-12-bidistinct-abelian-terraces/`
**Category**: `math.CO` (`math.NT`, `math.GR`)
**Status**: `READY_FOR_REVIEW` (Doc Tavern v5 5-auditor + Cold Arbiter blind audit passed; all patches P1–P5 applied and re-verified)

---

## English Summary

### Main Results
1. **Universal Finite Abelian Obstruction (`thm:universal`)**: For any finite abelian group $G$ of order $n \ge 2$ admitting a bi-distinct directed terrace (both consecutive differences $d_i = a_{i+1} - a_i$ and consecutive sums $s_i = a_{i+1} + a_i$ pairwise distinct), normalization ($a_0 = 0$) forces $a_{n-1} = S(G) \neq 0$ (unique involution $t = S(G)$) and $\{d_i\} = \{s_i\} = G \setminus \{0\}$ (Zero-Missing-Sum Law). Lifting the modular parallelogram law through homomorphisms $\varphi : G \to \Z_m$ rules out equal-fiber quotients onto $\Z_{2^e}$ ($e \ge 2$, odd fiber, $\varphi(t) = 2^{e-1}$) and $\Z_{3^r}$ ($r \ge 1$, $3 \nmid F$, $\varphi(t) = 0$), forcing the Sylow $2$-subgroup to be $\Z_2$ ($|G| \equiv 2 \pmod{4}$) and forbidding non-trivial cyclic Sylow $3$-subgroups.
2. **Sharp Cyclic Mod-12 Necessary Condition (`thm:mod12`)**: For all $n \ge 2$, $\Z_n$ admits a bi-distinct directed terrace only if $n \equiv 2 \text{ or } 10 \pmod{12}$.
3. **Sharp Order-18 Group-Structure Separation (`thm:sep18`)**: $\Z_{18}$ admits no bi-distinct directed terrace, whereas $\Z_2 \times \Z_3 \times \Z_3$ admits the explicit kernel-verified witness `(0, 1, 3, 2, 6, 11, 5, 15, 10, 8, 14, 13, 16, 7, 17, 4, 12, 9)`.
4. **Unconditional Strong Complete Mapping (`thm:scm`, Theorem A)**: For all $k \ge 1$ with $\gcd(k,6) = 1$ ($n = 2k \equiv 2, 10 \pmod{12}$), $\pi_{k,a}$ with slope $a = k + 2$ is an unconditional SCM on $\Z_{2k} \setminus \{k\}$ (closing edge $k \mapsto 0$), and any valid slope forces $\gcd(k,6) = 1$.
5. **Surgery Obstructions & Algebraic Multi-Swaps (`thm:surgery`, Theorem B)**: 2-swaps, 3-cycles, and non-degenerate 2-edge sum-invariant reversal splices are impossible on any SCM, while Gaussian double-transposition 4-swaps ($p \equiv 1 \pmod 4$) and Eisenstein double-3-cycle reflection 6-swaps ($p \equiv 7 \pmod{12}$) preserve both difference and sum multisets.
6. **Coset-Shift Lifting & Family 3 Inner Path (`thm:coset_fam3`, Theorem C)**: Single-coset shifting mod $d \mid k$ preserves SCM properties on $\Z_k \setminus \{0\}$, and the index-2 cyclotomic `Fam3` construction unconditionally has inner path $f^{-1}(g(x)) \equiv x - 1 \pmod p$ from $p-1$ to $0$.

### Verification & Audit Record
- **Pure-Kernel Lean 4.37.1 (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`)**: 7 modules under `lean/AbTerrace/` (`Defs.lean`, `Structure.lean`, `QuotientObstruction.lean`, `CyclicMod12.lean`, `Witnesses.lean`, `StrongCompleteMapping.lean`, `SurgeryAndLift.lean`) + `lean/Verify.lean`; **23 build jobs**, 0 errors, 0 warnings; all **35/35** exported theorems (17 original + 18 new) depend only on `[propext, Classical.choice, Quot.sound]`.
- **Standalone Rust Verifier (`rust/verify_bidistinct_terraces.rs`, `0.54s` runtime)**: `#![forbid(unsafe_code)]`, zero floats, `-D warnings`; certifies 13/13 exhaustive cyclic counts ($2 \le n \le 14$: `1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 60`), 5/5 non-cyclic abelian groups of order $\le 12$ (`0`), 6/6 original witnesses, **167/167** admissible cyclic orders $n \le 1000$ (`n=2`: 1, direct $\pi_{k,a}$: 142, coset-shift: 23, `n=58`: 1 verified 3 ways), **301/301** prime-half orders $2p \le 4000$ (288 direct $\pi_{k,a}$ + 13 Evans `Fam3`), **5/5** Gaussian/Eisenstein surgery witnesses, and **9/9** live fault-injection tamper rejections.
- **Honest Scoping**: While universal SCM existence is proved unconditionally, Conjecture 1 (single-cycle Hamiltonian-path sufficiency for all $n \equiv 2, 10 \pmod{12}$) remains open.

---

## 中文复现与验收摘要

### 核心结论
1. **有限阿贝尔群普适障碍（定理 `thm:universal`）**：若 $n \ge 2$ 阶有限阿贝尔群 $G$ 存在双异有向梯列（相邻差与相邻和同时两两互异），归一化 $a_0 = 0$ 后必有 $a_{n-1} = S(G) \neq 0$（唯一对合 $t = S(G)$）且 $\{d_i\} = \{s_i\} = G \setminus \{0\}$（零缺失和定律）。经同态 $\varphi : G \to \Z_m$ 提升模平行四边形律，排除所有奇数纤维满射至 $\Z_{2^e}$（$e \ge 2$）与 $3 \nmid F$ 满射至 $\Z_{3^r}$（$r \ge 1$），从而强制 Sylow $2$-子群必为 $\Z_2$（$|G| \equiv 2 \pmod{4}$）且 Sylow $3$-子群不能为非平凡循环群。
2. **循环群模 12 尖锐必要条件（定理 `thm:mod12`）**：对任意 $n \ge 2$，$\Z_n$ 存在双异有向梯列仅当 $n \equiv 2 \text{ 或 } 10 \pmod{12}$。
3. **18 阶尖锐群结构分离（定理 `thm:sep18`）**：$\Z_{18}$ 无解，而同阶非循环阿贝尔群 $\Z_2 \times \Z_3 \times \Z_3$ 存在内核核验的显式构造见证。
4. **无条件强完全映射（定理 `thm:scm`，定理 A）**：对所有 $\gcd(k,6) = 1$（$n = 2k \equiv 2, 10 \pmod{12}$）的 $k \ge 1$，斜率 $a = k + 2$ 的 $\pi_{k,a}$ 无条件构成 $\Z_{2k} \setminus \{k\}$ 上的强完全映射（闭合边 $k \mapsto 0$），且任意合法斜率必迫使 $\gcd(k,6) = 1$。
5. **手术障碍与代数多交换（定理 `thm:surgery`，定理 B）**：2-交换、3-轮换与非退化 2-边保和反向拼接在任意 SCM 上均不可能；高斯双对换 4-交换（$p \equiv 1 \pmod 4$）与艾森斯坦双 3-轮换反射 6-交换（$p \equiv 7 \pmod{12}$）保持差集与和集多重集。
6. **陪集平移提升与指数 2 内路径（定理 `thm:coset_fam3`，定理 C）**：模 $d \mid k$ 平移单个非零陪集保持 $\Z_k \setminus \{0\}$ 上的 SCM 性质；指数 2 分圆族 `Fam3` 无条件具有从 $p-1$ 到 $0$ 的单条内路径 $f^{-1}(g(x)) \equiv x - 1 \pmod p$。

### 机器验证与盲审记录
- **纯内核 Lean 4.37.1**：7 个模块（新增 `StrongCompleteMapping.lean`、`SurgeryAndLift.lean`）+ `Verify.lean`，仅依赖 `Init`（零 Mathlib、零 `sorry`、零 `native_decide`），**23 个构建任务** 0 错误 0 警告，全部 **35/35** 个导出定理（原 17 个 + 新增 18 个）公理审计仅含 `[propext, Classical.choice, Quot.sound]`。
- **无 unsafe 零浮点 Rust 验证器（耗时 `0.54s`）**：`-D warnings` 编译，独立核验 13/13 组循环群穷举计数、5/5 组小阶非循环群、6/6 个原见证、**167/167** 个 $n \le 1000$ 容许循环阶数、**301/301** 个 $2p \le 4000$ 素半阶数、**5/5** 组高斯/艾森斯坦手术见证与 **9/9** 组实时故障注入篡改拒收。
- **诚实范围声明**：无条件 SCM 存在性已完整证明，但一般单哈密顿路充分性猜想（猜想 1）仍然开放。
