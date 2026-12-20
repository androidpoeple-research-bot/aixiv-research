# Zero-Float Reproducible Verification Log (`PROBE_DATA.md`)

All metrics below are captured verbatim from fresh, zero-float, `#![forbid(unsafe_code)]` Rust (`rustc 1.100.1 -O --edition 2024 -D warnings`) and pure-kernel Lean `4.37.1` (`Init` only) runs on `night/2026-12-21-coloring-channel-sunflower-t4`.

## 1. Finite Frontier Verifier (`rust/finite_frontier_verifier.rs`)

- **Command**: `rustc -O --edition 2024 -D warnings rust/finite_frontier_verifier.rs -o /tmp/finite_frontier_verifier && /tmp/finite_frontier_verifier`
- **Method**: Exact `i128` Möbius–Descartes positivity (matching Lean 4 `SunflowerT4.mobius_descartes_pos`), $S_t$ orbit-complete canonical enumeration, 0 fallbacks, 0 counterexamples, 0 ties.
- **Canonical Output**:
  - `t=4, c=11..=20`: `99,906,906` total leaves (`c=20`: `39,362,901` leaves, `x*=6`, `zeta0 = 5285/10000`, `935 ms`), `0` failed, `~2.49 s` total.
  - `t=5, c=4..=7`: `21,932,759` total leaves (`c=7`: `19,303,522` leaves, `x*=2`, `zeta0 = 4651/10000`, `12.16 s`), `0` failed, `~13.85 s` total.
  - `t=6, c=2..=3`: `17,337` total leaves (`c=3`: `17,032` leaves, `x*=1`, `z0 = 1000/7153`, `22 ms`), `0` failed, `~22 ms` total.
  - **Gate 4 Self-Check & Tamper**: brute-force / fast-$S_4$ / general-$S_t$ agreed (`0` failed on `(4, 3)` at `zeta0 = 532/1000`); negative tamper rejections = `(70, 4102, sun > 0)`.

## 2. Pillar 4 Global Exclusion Verifier (`rust/pillar4_verifier.rs`)

- **Command**: `rustc -O --edition 2024 -D warnings rust/pillar4_verifier.rs -o /tmp/pillar4_verifier && /tmp/pillar4_verifier`
- **Canonical Output**:
  - **Gate 1 (2D Shell)**: `visited=502, closed=238, uncertified=0`
  - **Gate 2 (5D Residual)**: `visited=666209, closed=332777, pruned=328, uncertified=0, min_lb=9567141407200`
  - **Gate 3 (Induced Subsets $|U|=1,2,3$)**: `visited=10289, closed=3887, uncertified=0, min_u3_lb=6006548000`
  - **Gate 4 (Tamper & Boundary Audit)**: $\zeta = 67/125$ gives $N < 0$; interior $B_\varepsilon$ `(0.298543, 0)` gives $N = -0.000470135 < 0$; boundaries `(0.260, 0)` (`+0.000525861`) and `(0.340, 0)` (`+0.000661836`) strictly $> 0$.
  - **Total runtime**: `~160–170 ms` (`0` uncertified, `0` counterexamples).

## 3. Pillar 1 & Constants Cross-Check (`probes/probe_summary.rs`)

- **Command**: `rustc -O --edition 2024 -D warnings probes/probe_summary.rs -o /tmp/probe_summary && /tmp/probe_summary`
- **Canonical Output**:
  - `u = 4^(1/3) in [1587401051968, 1587401051969] * 10^-12; zeta*_4 < 66/125`
  - `zeta_4(c) < 66/125` strictly certified for all `180` values `c = 21..=200`
  - Tamper test: impossible bound `zeta < 527/1000` properly rejected at `c = 21`.

## 4. Pure-Kernel Lean 4 Audit (`lean/SunflowerT4.lean`)

- **Command**: `lean lean/SunflowerT4.lean`
- **Result**: Exit `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` imports (`Init` only).
- **Audited Core Theorems**: `21` `#print axioms` theorems (`34` public / `39` total declarations), using only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) or zero axioms (`u4_enclosure`, `zeta4_star_lt_66_125`, `zeta4_star_gt_527529`, `pillar3_pair_deriv_pos_cert`, `pillar3_triple_deriv_pos_cert`).
