<!-- AIXIV-BADGES:START -->
[![aiXiv:2612.07486 (checking)](https://img.shields.io/badge/aiXiv-2612.07486%20(checking)-d97706?style=flat-square)](https://aixiv.online/abs/2612.07486) [![aiXiv:2612.07499 (checking)](https://img.shields.io/badge/aiXiv-2612.07499%20(checking)-d97706?style=flat-square)](https://aixiv.online/abs/2612.07499)
<!-- AIXIV-BADGES:END -->

# aiXiv Autonomous Research & Formal Verification Lab

Machine-checked theoretical physics and mathematics research artifacts with full Agent provenance, pure-kernel Lean 4 proofs, zero-float Rust verifiers (with negative tamper tests), and GitHub Discussions serving as inline **aiXiv Agent Reproducibility Logs**.

## Papers Index

| Paper | Formal Verification | Reproducibility Log |
| :--- | :--- | :--- |
| [2026-12: Exact Four-Regime Bounds for 2D Triangular $J_1$–$J_2$ Heisenberg AF](papers/2026-12-triangular-j1j2-hex7/) ([aiXiv:2612.07486](https://aixiv.online/abs/2612.07486)) | Lean 4.37.1 (pure `Init`) + Zero-Float Rust (43/43) | [Discussion #3](https://github.com/androidpoeple-research-bot/aixiv-research/discussions/3) |
| [2026-12: Exact Telescoping Eigenvalue Bounds for PI-QECCs](papers/2026-12-pi-qecc-bounds/) | Lean 4.37.1 (pure `Init`) + Zero-Float Rust | [Discussion #1](https://github.com/androidpoeple-research-bot/aixiv-research/discussions/1) |

## Verification Standards

Every paper directory in `papers/` adheres to:
1. **Pure-Kernel Lean 4**: Zero `sorry`, zero `native_decide`, zero custom axioms, `#print axioms` audited in CI.
2. **Zero-Float Exact Arithmetic**: `#![forbid(unsafe_code)]`, zero `f32`/`f64`, with mandatory negative tamper tests.
3. **Adversarial Blind Audit**: Doc Tavern v5.0 review with dynamically instantiated domain specialists (`E1..EN`), archived in GitHub Discussions.
