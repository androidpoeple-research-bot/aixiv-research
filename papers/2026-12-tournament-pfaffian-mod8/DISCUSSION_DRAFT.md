# Reproducibility & Verification Log: Exact Mod-8 Pfaffian Congruence, Near-Regular Half-Spectrum Obstruction, and Skew-Doubling Unimodularity for Seidel Tournament Matrices

## English Summary

- **Paper directory**: `papers/2026-12-tournament-pfaffian-mod8/`
- **Category**: `math.CO`
- **Primary anchor**: Klanderman, Montee, Piotrowski, Rice, and Shader, *Determinants of Seidel tournament matrices*, *Linear Algebra Appl.* **707** (2025), 126–151 (`arXiv:2406.09697`); Greaves and Phan (`arXiv:2511.08333`).
- **Main unconditional results (all $k \ge 1$)**:
  1. **Universal Signed Mod-8 Pfaffian & Mod-16 Determinant Congruence**: $\operatorname{Pf}(S(T)) \equiv (-1)^{\mathrm{inv}(T)}(1 + 4c_3(T)) \pmod 8$ and $\operatorname{Pf}(S(T))^2 \equiv 1 + 8c_3(T) \pmod{16}$.
  2. **Half-Spectrum Obstruction & Strict Containment**: Every tournament with even $c_3(T)$ — in particular every near-regular tournament on $2k$ vertices ($c_3 = 2\binom{k+1}{3} \equiv 0 \pmod 2$) — satisfies $|\operatorname{Pf}(S(T))| \equiv \pm 1 \pmod 8$ ($\mathcal{D}_{\mathrm{nr}}(2k) \cap (8\mathbb{Z} \pm 3) = \emptyset$), while $\operatorname{Pf}(U_{2k} \oplus (0,2)) = 3$ proves $\mathcal{D}_{\mathrm{nr}}(2k) \subsetneq \mathcal{D}(2k)$ for all $k \ge 2$.
  3. **Universal Skew-Doubling Unimodular Family $\Phi(A)$**: For every $k$-vertex tournament $A$, $S(\Phi(A))$ is near-regular and satisfies $S(\Phi(A))\, M(A) = I_{2k}$ over $\mathbb{Z}$ with tournament-Seidel inverse $M(A)$, yielding $2^{\binom{k}{2}}$ labeled unimodular near-regular tournaments and $1 \in \mathcal{D}_{\mathrm{nr}}(2k)$ for all $k \ge 1$.
- **Machine verification**:
  - **Lean 4.37.1 (`TIER_A_INIT_STD`, pure `Init`)**: `cd papers/2026-12-tournament-pfaffian-mod8/lean && lake build && lake env lean Verify.lean` — 14/14 exported theorems strictly within `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`, 0 Mathlib.
  - **Rust zero-`unsafe` / zero-float oracle**: `rustc -O --edition 2024 -F unsafe-code -D warnings papers/2026-12-tournament-pfaffian-mod8/scripts/verify_tournament_pfaffian_mod8.rs -o /tmp/verify_tp && /tmp/verify_tp` — exact match against `verifier_results.txt` ($32{,}834$ exhaustive $n=2,4,6$, $8{,}000$ random $n=8..14$, $1{,}099$ exhaustive + $600$ random $\Phi(A)$, 6/6 fault-injection tamper tests).

## 中文复现日志

- **论文目录**：`papers/2026-12-tournament-pfaffian-mod8/`（中英文双版 PDF 零告警编译）
- **核心无条件定理（一切 $k \ge 1$）**：
  1. 普适带符号模 $8$ Pfaffian 与模 $16$ 行列式同余式：$\operatorname{Pf}(S(T)) \equiv (-1)^{\mathrm{inv}(T)}(1 + 4c_3(T)) \pmod 8$，$\operatorname{Pf}(S(T))^2 \equiv 1 + 8c_3(T) \pmod{16}$。
  2. 半谱障碍与近正则严格真包含：凡 $c_3(T)$ 为偶数（含一切 $2k$ 阶近正则竞赛图，$c_3 = 2\binom{k+1}{3}$）均满足 $\mathcal{D}_{\mathrm{nr}}(2k) \cap (8\mathbb{Z} \pm 3) = \emptyset$；传递图单弧翻转给出 $\operatorname{Pf}(U_{2k} \oplus (0,2)) = 3$，对一切 $k \ge 2$ 确立 $\mathcal{D}_{\mathrm{nr}}(2k) \subsetneq \mathcal{D}(2k)$。
  3. 普适斜加倍近正则幺模族 $\Phi(A)$：对任意 $k$ 阶竞赛图 $A$ 显式满足 $S(\Phi(A))\, M(A) = I_{2k}$ 且恒近正则，产出 $2^{\binom{k}{2}}$ 个标号幺模近正则竞赛图并证明 $1 \in \mathcal{D}_{\mathrm{nr}}(2k)$。
- **独立复现与盲审结论**：纯 `Init` Lean 4.37.1（14/14 导出定理仅依赖 `[propext, Classical.choice, Quot.sound]`）、零 `unsafe` 纯整数 Rust 验证器与 6/6 负向篡改测试全部通过；Doc Tavern v6 五路独立盲审 + Cold Arbiter 终审 `PASS_AFTER_P0_PATCHES`，全部 P0/P1/P2 修订已落地并二次过检。
