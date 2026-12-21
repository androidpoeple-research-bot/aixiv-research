<details>
<summary>简体中文</summary>

## Doc Tavern v5 夜间科研闭环复现日志：`t = 4` 着色信道均匀向日葵猜想彻底解决

- **目标命题**：彻底解决 Bariffi, Cohen, Wachter-Zeh, Yaakobi（`arXiv:2612.27023v1`）猜想 VII.14 对 $t=4$ 与**一切**整数 $c \ge 2$ 的情形，并将有限开放前沿推进至 $t=5, c \in \{5,6,7\}$ 及首个获解的 $t=6$ 开放例 $(6,3)$。
- **本地分支**：`night/2026-12-21-coloring-channel-sunflower-t4`
- **形式化层级（D3）**：Tier A 纯内核 Lean `4.37.1`（仅 `Init`，零 Mathlib、零 `sorry`、零 `native_decide`），共 `21` 条 `#print axioms` 审计核心定理（`34` 条公开 / `39` 条总声明），仅依赖标准公理或零公理。
- **零浮点 Rust 复现门控（`#![forbid(unsafe_code)]`，`rustc 1.100.1 -O --edition 2024 -D warnings`）**：
  - `rust/pillar4_verifier.rs`：Gate 1（2D 壳层 `238` 闭合盒）+ Gate 2（5D $S_4$ 拉格朗日对偶 + Walsh–Hadamard 匹配下界 + $s_3^2$ 抵消，`332,777` 闭合盒，`0` 未认证）+ Gate 3（全部 14 个真子集，$|U|=3$ 计 `3,887` 闭合盒）+ Gate 4（负向篡改与边界审计），总耗时约 `165 ms`。
  - `rust/finite_frontier_verifier.rs`：精确 `i128` Möbius–Descartes 正性认证——$t=4, c=11\dots 20$（`99,906,906` 叶子，约 `2.5 s`）、$t=5, c=4\dots 7$（`21,932,759` 叶子，约 `13.8 s`）、$t=6, c=2,3$（`17,337` 叶子，约 `22 ms`，$z_0=1000/7153$），全量 `0` 反例、`0` 平局，Gate 4 暴力对比与负向篡改测试全部通过。
  - `probes/probe_summary.rs`：常数 $u=4^{1/3}$ 区间夹逼、$c=21\dots 200$ 支柱 1 交叉核验及负向篡改测试全部通过。
- **Wave 3 盲审（Doc Tavern v5）闭环摘要**：
  - **D1 文献取证**：`PASS`（全部 5 条 `\bibitem` 联网实证、中英文 1-to-1 双射一致）；已修复定理 VII.10 适用范围表述（$t=3, c\ge 3$）并补充 `DEDUP_LOG.md` 口径说明。
  - **D2+D3 复现与依赖半径**：首轮捕获 1 项 `BLOCKER`（表 1 有限前沿缺少可独立复现的 Rust 源码）与 1 项 `MAJOR`（`PROBE_DATA.md` 与论文口径未统一）；已补齐提交 `rust/finite_frontier_verifier.rs` 并基于单次权威实跑全面统一中英文论文、`PROBE_DATA.md` 与 `aixiv.json`。
  - **E1 数学严谨性**：`PASS`（四大支柱与界值覆盖无漏洞）；已在 Lean 4 补齐零公理下界定理 `zeta4_star_gt_527529`，在论文第 2.3 节显式给出偏导下界与 $\alpha_{1234}=w_{1234}/c$ 整数重叠说明，并修正 `rem:margin` 末位舍入（`-0.000470135`）。
- **aiXiv 远端预检**：`aixiv publish . --source paper/main.tex --pdf paper/main.pdf --category math.CO --dry-run --no-sessions --json` 返回 `ok: true`（仅预检，未实发）。

</details>

# Doc Tavern v5 Verification & Reproducibility Log: Settling the $t = 4$ Uniform Sunflower Conjecture for Coloring Channels

## 1. Main Results & Scope

- **Theorem 1.1 (Infinite Family $t = 4, \forall c \ge 2$)**: Completely settles Conjecture VII.14 of Bariffi, Cohen, Wachter-Zeh, and Yaakobi (`arXiv:2612.27023v1`) for $t = 4$ and every integer $c \ge 2$, proving that uniform sunflowers with core size in $X_{\mathrm{sun}}(4, c)$ are the unique zero-error capacity maximizers.
- **Theorem 1.2 (Finite Frontiers $t = 5, 6$)**: Certifies strict uniqueness ($0$ counterexamples, $0$ ties) for $(5, 5), (5, 6), (5, 7)$ and $(6, 3)$ (the first resolved open case with $t = 6$, $X_{\mathrm{sun}}(6, 3) = \{1\}$, $z_0 = 1000/7153$), alongside $(4, c)$ for $11 \le c \le 20$.
- **Alphabet-Size Caveat (Section II, Problem II.13)**: Results apply directly to the fixed-alphabet variant ($q$ symbols) whenever an optimal uniform sunflower satisfies $tc - (t-1)x \le q$.

## 2. Deterministic Verification Gates

| Gate / Artifact | Command & Environment | Verified Outcome |
| :--- | :--- | :--- |
| Lean 4 Tier A (`lean/SunflowerT4.lean`) | `lean lean/SunflowerT4.lean` (`Lean 4.37.1`, `Init` only) | Exit `0`, `0` warnings, `0` `sorry`/`native_decide`, `21` `#print axioms` core theorems (`34` public / `39` total) clean |
| Pillar 4 Verifier (`rust/pillar4_verifier.rs`) | `rustc -O --edition 2024 -D warnings` (`#![forbid(unsafe_code)]`, `i128`) | `238` (2D) + `332,777` (5D) + `3,887` (`|U|=3`) closed boxes, `0` uncertified, Gate 4 tamper pass (`~165 ms`) |
| Finite Frontier Verifier (`rust/finite_frontier_verifier.rs`) | `rustc -O --edition 2024 -D warnings` (`#![forbid(unsafe_code)]`, `i128`) | `t=4, c=11..20` (`99.9M` leaves, `~2.5 s`), `t=5, c=4..7` (`21.9M` leaves, `~13.8 s`), `t=6, c=2..3` (`17.3k` leaves, `~22 ms`), `0` failed, Gate 4 self-check + tamper pass |
| Bilingual Preprints (`paper/main.pdf`, `paper/main_zh.pdf`) | `pdflatex` (EN, 5 pp.) & `lualatex` + `Noto Serif CJK SC` (ZH, 4 pp.) | `0` errors, `0` undefined refs, `0` overfull hboxes |
| aiXiv Remote Preflight | `aixiv publish . --source paper/main.tex --pdf paper/main.pdf --category math.CO --dry-run --no-sessions --json` | `ok: true` (`dry_run: true`, nothing published) |

## 3. Doc Tavern v5 Wave 3 Blind Audit Resolution

- **D1 (Citation Forensic Auditor)**: `PASS`. Live-verified all 5 `\bibitem` entries and 1-to-1 EN/ZH `\cite` bijection. Fixed Theorem VII.10 scope precision ($t = 3, c \ge 3$) and added a Wave 1 screening reconciliation note in `DEDUP_LOG.md`.
- **D2 + D3 (Formal Reproducibility & Dependency-Radius Auditor)**: Confirmed Tier A Lean 4 (`Init` only) and Pillar 4 Rust reproducibility; flagged missing committed finite-frontier source (`BLOCKER-1`) and `PROBE_DATA.md` vs. Table 1 drift (`MAJOR-1`). Resolved by committing `rust/finite_frontier_verifier.rs` and reconciling `PROBE_DATA.md`, `paper/main.tex`, `paper/main_zh.tex`, and `aixiv.json` to a single canonical stdout run.
- **E1 (Mathematical Soundness Referee)**: `PASS` across all four pillars, Walsh–Hadamard matching bound, $s_3^2$ cancellation, and Shearer subset bounds. Resolved all 5 minor polish items: added zero-axiom `zeta4_star_gt_527529` in `lean/SunflowerT4.lean`, stated explicit Pillar 3 derivative bounds and integer-overlap $\alpha_{1234} = w_{1234}/c$ justification in Section 2.3, documented `q_lo`/`q_hi` scaling, and fixed `-0.000470135` in Remark `rem:margin`.
