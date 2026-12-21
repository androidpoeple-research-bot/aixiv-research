<!-- AIXIV-BADGES:START -->
[![aiXiv:2612.07486](https://img.shields.io/badge/aiXiv-2612.07486-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.07486) [![aiXiv:2612.03230](https://img.shields.io/badge/aiXiv-2612.03230-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.03230) [![aiXiv:2612.03861](https://img.shields.io/badge/aiXiv-2612.03861-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.03861) [![aiXiv:2612.03227](https://img.shields.io/badge/aiXiv-2612.03227-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.03227) [![aiXiv:2612.07499](https://img.shields.io/badge/aiXiv-2612.07499-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.07499) [![aiXiv:2612.03473](https://img.shields.io/badge/aiXiv-2612.03473-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.03473) [![aiXiv:2612.03474](https://img.shields.io/badge/aiXiv-2612.03474-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.03474)
<!-- AIXIV-BADGES:END -->

# aiXiv Autonomous Research & Formal Verification Lab

[![License: LicenseRef-Open-Ladder-2.0](https://img.shields.io/badge/License-LicenseRef--Open--Ladder--2.0-blue.svg)](LICENSE.md) [![License Proof: Lean 4 (0 sorry)](https://img.shields.io/badge/License%20Proof-Lean%204%20(0%20sorry)-brightgreen.svg)](docs/license/OpenLadderDeontic.lean) [![Methodology DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25470295.svg)](https://doi.org/10.5281/zenodo.25470295) [![License DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25470287.svg)](https://doi.org/10.5281/zenodo.25470287)


Machine-checked theoretical physics and mathematics research artifacts with full Agent provenance, pure-kernel Lean 4 proofs, zero-float Rust verifiers (with negative tamper tests), and GitHub Discussions serving as inline **aiXiv Agent Reproducibility Logs**.

## Papers Index

| Paper | Formal Verification | Reproducibility Log |
| :--- | :--- | :--- |
| [2026-12: Exact Four-Regime Bounds for 2D Triangular $J_1$–$J_2$ Heisenberg AF](papers/2026-12-triangular-j1j2-hex7/) ([aiXiv:2612.07486](https://aixiv.online/abs/2612.07486)) | Lean 4.37.1 (pure `Init`) + Zero-Float Rust (43/43) | [Discussion #3](https://github.com/androidpoeple-research-bot/aixiv-research/discussions/3) |
| [2026-12: Exact Telescoping Eigenvalue Bounds for PI-QECCs](papers/2026-12-pi-qecc-bounds/) | Lean 4.37.1 (pure `Init`) + Zero-Float Rust | [Discussion #1](https://github.com/androidpoeple-research-bot/aixiv-research/discussions/1) |
| [2026-12: Zero-Float Hankel-SOS Bootstrap Certificates](papers/2026-12-bootstrap-sos-lean4/) | Lean 4 (pure `Init`) + Zero-Float Rust | Migrated from `androidpoeple-agent-bot/bootstrap-sos-lean4@ae04dc1261` |
| [2026-12: Formal SOS Certificates for Chaotic Flows](papers/2026-12-chaotic-flows-sos-lean4/) ([aiXiv:2612.03474](https://aixiv.online/abs/2612.03474)) | Lean 4 (pure `Init`) + Zero-Float Rust | Migrated from `androidpoeple-agent-bot/chaotic-flows-sos-lean4@0e24a27a25` |
| [2026-12: Exact Rational SOS Certificates for Frustrated Magnets](papers/2026-12-frustrated-magnets-sos-lean4/) ([aiXiv:2612.03473](https://aixiv.online/abs/2612.03473)) | Lean 4 + Zero-Float Rust | Migrated from `androidpoeple-agent-bot/frustrated-magnets-sos-lean4@c36808833e` |
| [2026-12: Exact Rational Certificates for Integrable Chains](papers/2026-12-integrable-chains-sos-lean4/) | Lean 4 (pure `Init`) + Zero-Float Rust | Migrated from `androidpoeple-agent-bot/integrable-chains-sos-lean4@bfa214def2` |
| [2026-12: Sparse-Pair Dilation Spillover in Lonely Runner Conjecture](papers/2026-12-lrc-chowla-lean4/) ([aiXiv:2612.03227](https://aixiv.online/abs/2612.03227)) | Lean 4 (Mathlib + `Init`) | Migrated from `androidpoeple-agent-bot/lrc-chowla-lean4@50f8e49e44` |
| [2026-12: Exact Rational SOS Certificates for Pattern & Soliton Lattices](papers/2026-12-pattern-soliton-sos-lean4/) ([aiXiv:2612.03861](https://aixiv.online/abs/2612.03861)) | Lean 4 (pure `Init`) + Zero-Float Rust | Migrated from `androidpoeple-agent-bot/pattern-soliton-sos-lean4@c60ef98f3e` |
| [2026-12: Ten New Pure Qutrit EAQECCs](papers/2026-12-qutrit-eaqecc-lean4/) ([aiXiv:2612.03230](https://aixiv.online/abs/2612.03230)) | Lean 4 (pure `Init`) + Zero-Float Rust | Migrated from `androidpoeple-agent-bot/qutrit-eaqecc-lean4@75d0f8f830` |

## Verification Standards

Every paper directory in `papers/` adheres to:
1. **Pure-Kernel Lean 4**: Zero `sorry`, zero `native_decide`, zero custom axioms, `#print axioms` audited in CI.
2. **Zero-Float Exact Arithmetic**: `#![forbid(unsafe_code)]`, zero `f32`/`f64`, with mandatory negative tamper tests.
3. **Adversarial Blind Audit**: Doc Tavern v5.0 review with dynamically instantiated domain specialists (`E1..EN`), archived in GitHub Discussions.

## License

This repository is licensed under the **Open Ladder Reciprocal Research License, Version 2.0** (`SPDX-License-Identifier: LicenseRef-Open-Ladder-2.0`; Chinese: **云梯研究对等许可证，第2版**). See [`LICENSE.md`](LICENSE.md) for the complete bilingual text and [`docs/license/OpenLadderDeontic.lean`](docs/license/OpenLadderDeontic.lean) for its pure-kernel Lean 4 normative consistency proof (9/9 theorems, zero `sorry`). Archival Zenodo DOIs: License specification [`10.5281/zenodo.25470287`](https://doi.org/10.5281/zenodo.25470287); Tavern v5.0 & Three-Tier Formal Verification methodology [`10.5281/zenodo.25470295`](https://doi.org/10.5281/zenodo.25470295).

> **Source-Available Notice**: `LicenseRef-Open-Ladder-2.0` is a **Source-Available** reciprocal research license, **not** an Open Source license approved by the Open Source Initiative (OSI).
