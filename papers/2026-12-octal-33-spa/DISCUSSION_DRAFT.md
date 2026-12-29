# Discussion Draft: Unconditional One-Counter SPA Classification for `0.55:0.33` and `0.53:0.33`

## English Summary

We unconditionally resolve the last two open games (`0.55:0.33` and `0.53:0.33`) in the 6-game rectangular block `{0.53, 0.55, 0.57} × {0.31, 0.33}` of Liang's Problem 8.1 (`arXiv:2612.33204v1`), reducing the remaining open two-digit partizan octal games from 38 to 36.

- **`0.55:0.33` (Theorem 1):** Classified by a slope-$1/2$ integer counter $W$, parity bit $p$, and boolean-OR flag $c \in \{0,1\}$. In the game's outcome-equivalence quotient, $h=5$ is an invisible $\mathrm{P}$-heap ($[5]=0$), and $h=6$ is the unique single-heap $\mathrm{R}$-position ($[6] \equiv [1,2]$).
- **`0.53:0.33` (Theorem 2):** Classified by a slope-$1/2$ counter $W$, parity bit $p = n_1 \bmod 2$, and a 4-element absorbing commutative monoid $q \in \{0,1,2,\infty\}$ where any heap $h \ge 6$ absorbs to $\infty$, shifting $(-1,0): \mathrm{N} \to \mathrm{R}$ and $(0,0): \mathrm{P} \to \mathrm{R}$ while leaving every $p=1$ cell invariant. In the outcome-equivalence quotient, $[4]=0$, $[2,5]=0$ is an exact inverse pair, and no single-heap $\mathrm{R}$-position exists.
- **Non-regularity & Block Dichotomy (Theorem 3):** Formal Myhill–Nerode proofs rule out DFA classifiers for both games, and the completed 6-game block shows uniform slope doubling ($\alpha: 1/2 \to 1$) upon clearing Right's $b_1$ reduction bit.
- **Machine Verification:** 9 exported theorems in pure-`Init` Lean 4.37.1 (`0 sorry`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`), corroborated by a zero-`unsafe`, integer-only Rust verifier across all 18,460 partitions ($0 \le N \le 28$) with 0 mismatches and 6/6 fault-injection tamper tests.

## 中文讨论稿

本文无条件解决了 Liang 问题 8.1（`arXiv:2612.33204v1`）中 `{0.53, 0.55, 0.57} × {0.31, 0.33}` 六博弈矩形块的最后两个未解博弈（`0.55:0.33` 与 `0.53:0.33`），将未解两位偏党八进制博弈数量由 38 个进一步缩减至 36 个。

- **`0.55:0.33`（定理 1）：** 由斜率 $1/2$ 整数计数器 $W$、宇称位 $p$ 与布尔或标志 $c \in \{0,1\}$ 精确刻画；在结果等价商中 $h=5$ 为隐形 $\mathrm{P}$-堆（$[5]=0$），且 $h=6$ 为唯一单堆 $\mathrm{R}$-局面（$[6] \equiv [1,2]$）。
- **`0.53:0.33`（定理 2）：** 由斜率 $1/2$ 计数器 $W$、宇称位 $p = n_1 \bmod 2$ 与四元吸收交换幺半群 $q \in \{0,1,2,\infty\}$ 精确刻画；任意 $h \ge 6$ 吸收至 $\infty$ 后保持所有 $p=1$ 单元格不变，仅将 $p=0$ 边界 $(-1,0)$ 与 $(0,0)$ 非对称移向 $\mathrm{R}$；结果等价商中 $[4]=0$、$[2,5]=0$ 构成精确逆元对，且无单堆 $\mathrm{R}$-局面。
- **不可正则性与六博弈块二分法（定理 3）：** Myhill–Nerode 证明排除了两个博弈的 DFA 分类器，并揭示清除右方 $b_1$ 位使整个六博弈块的渐近斜率统一由 $1/2$ 倍增至 $1$。
- **机器核验：** 纯 `Init` Lean 4.37.1 形式化 9 个导出定理（`0 sorry`、`0 native_decide`、公理严格落于标准三公理），零 `unsafe` 纯整数 Rust 验证器在全部 18,460 个划分（$0 \le N \le 28$）上 0 偏差并通过 6/6 篡改测试。
