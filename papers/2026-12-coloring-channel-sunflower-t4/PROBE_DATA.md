# Wave 1 Zero-Float Rust Probe Data (`#![forbid(unsafe_code)]`, `rustc 1.100.1 -O --edition 2024 -D warnings`)

All probes were compiled with zero floating-point types (`f32`/`f64` forbidden), `#![forbid(unsafe_code)]`, and `-D warnings`.

## 1. Exhaustive Finite Open Frontier Certifications

### $t=4$ ($c=9 \dots 20$, Full 15-Subset Positivity; `FULL` vs `PRUNED` 0 discrepancy on $c=9,10,11$)

| $c$ | $X_{\mathrm{sun}}(4,c)$ & Threshold $T$ | Pruned Leaves / Gap / Time |
| :--- | :--- | :--- |
| 11 (open) | $X_{\mathrm{sun}}=[3]$, $T = 20833877/10^6$ | 226,652 leaves; gap $\ge 0.562645$; `0.093s`; 0 CE / 0 ties |
| 12–19 (open) | Exhaustively certified | 0 failed / 0 CE / 0 ties across all $c=12\dots 19$ |
| 20 (open) | $X_{\mathrm{sun}}=[6]$, $T = 37912463/10^6$ | 39,118,813 leaves; gap $\ge 1.123541$; `14.791s`; 0 CE / 0 ties |

Cumulative single-threaded time for open frontier $t=4, c=11\dots 20$: **`37.38s`**.

### $t=5$ and $t=6$ (100% Möbius–Descartes Unconditional Integer Positivity, `fallback=0`)

| $(t, c)$ | Exact Rational Threshold $L$ & $X_{\mathrm{sun}}$ | Certificates / Time / Outcome |
| :--- | :--- | :--- |
| $(5, 4)$ (val) | $L = 429/50$, $X_{\mathrm{sun}}=\{1\}$ | 865 Möbius–Descartes; `0.003s`; 0 CE / 0 ties |
| $(5, 5)$ (open) | $L = 531/50$, $X_{\mathrm{sun}}=\{1\}$ | 9,422 Möbius–Descartes; `0.023s`; 0 CE / 0 ties |
| $(5, 6)$ (open) | $L = 643/50$, $X_{\mathrm{sun}}=\{2\}$ | 432,086 leaves, 52,593 certs; `0.139s`; 0 CE / 0 ties |
| $(5, 7)$ (open) | $L = 301/20$, $X_{\mathrm{sun}}=\{2\}$ | 2,966,631 leaves, 285,918 certs; `0.838s`; 0 CE / 0 ties |
| $(6, 2)$ (val) | $L = 9/2$, $X_{\mathrm{sun}}=\{1\}$ | 34 Möbius–Descartes; `0.001s`; 0 CE / 0 ties |
| $(6, 3)$ (open) | $L = 143/20 = 7.15$, $X_{\mathrm{sun}}=\{1\}$ | 6,007 leaves, **1,074 certs**; `0.014s`; 0 CE / 0 ties |

## 2. $t=4, \forall c \ge 2$ Infinite-Family Pillar Verification Summary

| Pillar | Exact Verified Bounds | Status |
| :--- | :--- | :--- |
| Pillar 1 (`BigRat`) | $u = 4^{1/3} \in [1.587401051968, 1.587401051969]$, $\zeta^*_4 \in [0.527529606289, 0.527529606290]$; $K_1^{\mathrm{hi}} < 17/100 < 18/100 < \frac{1}{5} M_{\mathrm{lb}}$; $\zeta_4(c) < 66/125 = 0.528$ for all $c \ge 21$ | **PROVED** |
| Pillar 2 (Algebraic) | $P_{H'}(z)/P_H(z)$ positive & non-decreasing on $[0,\rho(H))$; boundary faces have $\zeta^*_3 \approx 0.61510 > 0.528$ | **PROVED** |
| Pillar 3 (`i128` Interval) | On $B_\epsilon = \{s_\perp \le 0.02, \alpha_{1234} \in [0.26, 0.34]\}$: $\partial_{\alpha_{ij}}N \ge 0.023487$, $\partial_{\alpha_{ijk}}N \ge 0.012938 = m_\perp$; $K \le 0.203331$, $c_0 = \lceil K/m_\perp \rceil = 16 \le 20$; $\min N_U \ge 0.215618$ ($|U|=3$) | **PROVED** |
| Pillar 4 (6D B&B) | Retaining 3 matching terms flips size-2 min from `-0.055054` to `+0.023792`; tightest non-sunflower face `+0.017238` (200k sample min `+0.007929`); 5M-box B&B closed `2,499,993` leaves in `20.75s` with `0` atomic failures, `0` CE (`Min N_lo = +1.863e-9`, `15` stack boxes left at 5M cap) | **WAVE 2 TARGET** |

## 3. Reproducible Wave 1 Anchor Probe (`probes/probe_summary.rs`)

`probes/probe_summary.rs` is committed alongside this log and verified with `rustc -O --edition 2024 -D warnings` (exit 0), reproducing Pillar 1 exact integer bounds (for $c=21 \dots 200$ and asymptotic constants) plus a negative tamper test.
