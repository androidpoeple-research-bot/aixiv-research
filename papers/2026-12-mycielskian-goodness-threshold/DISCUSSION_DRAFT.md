# Morning Owner Review Draft: `2026-12-mycielskian-goodness-threshold`

- **Branch**: `night/2026-12-28-mycielskian-goodness-threshold` (local-only, unpushed)
- **Status**: `READY_FOR_REVIEW` (Doc Tavern v6 Strict Blind: `PASS_AFTER_P0_P1_PATCHES` -> all P0/P1/P2 patched & re-verified)
- **Category**: `math.CO` | **Formalization Tier**: `TIER_A_INIT_STD` (12 pure-`Init` Lean 4.37.1 files, 0 Mathlib, 0 `sorry`, 0 `native_decide`)

## Main Results
1. **Universal Peak-Source Orientation Theorem (`peakSourceOrientation_is_good`, `critical_boundary_good`)**: For all $r \ge 2$, $M_r(M_{2r-1}(C_{2r+1}))$ has odd girth $2r + 1$ and is good (alternating shortest odd cycles), via modifying the 2D staircase-wedge orientation so the unique peak vertex $v_{\mathrm{peak}} = ((r-1, r), r-1)$ is a local source on its monochromatic edges. Hence $r_1^{\mathrm{good}}(r) \le 2r - 1$.
2. **Arbitrary Odd-Girth & Chromatic-Number Separation (`critical_boundary_separation`, `super_girth_sequence_separation`)**: For all $r \ge 2$ and every finite super-girth sequence $s_1, \dots, s_t > r$, $M_{s_t}(\cdots M_{s_1}(M_r(M_{2r-1}(C_{2r+1})))\cdots)$ has odd girth $2r + 1$, chromatic number $\ge t + 5$ (via Stiebitz's topological chromatic lower bound), is good, and is **not** $1$-mono-$2$-colorable.
3. **Exact Goodness Threshold for $r \in \{1, 2, 3\}$ (`m1_m1_c3_good`, `m2_m2_c5_not_good`, `m3_m3_c7_not_good`, `m3_m4_c7_not_good`, `exact_goodness_threshold_r1_r2_r3`)**: $r_1^{\mathrm{good}}(1) = 1$, $r_1^{\mathrm{good}}(2) = 3$, and $r_1^{\mathrm{good}}(3) = 5 = 2 \cdot 3 - 1$, proved via pure-kernel binary refutation trees (`317`, `1,508`, and `2,488` cited cycles) verified by `rfl` in Lean 4.37.1.

## Verification Ledger
- **Lean 4.37.1**: All 9 exported theorems strictly `[propext, Classical.choice, Quot.sound]`; `audit_lean_imports_and_axioms.py` PASS (12 files, 0 umbrella imports, 0 forbidden constructs).
- **Rust (`#![forbid(unsafe_code)]`, zero floats)**: `rustc -O -D warnings` clean; exhaustive simple cycle check through $r = 4$ (`257` vertices, `602,755` 9-cycles, `0` bad under both tie-breaker polarities); `6/6` live fault-injection tamper tests caught.
- **EN/ZH PDFs & Dry-Run**: `audit_paper_preflight.py --check-latex --max-overfull-pt 2.0` PASS (0 violations); `aixiv publish --dry-run --no-sessions --json --category math.CO` PASS.
