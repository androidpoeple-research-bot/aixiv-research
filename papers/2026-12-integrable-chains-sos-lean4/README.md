# integrable-chains-sos-lean4

Pure-Kernel Lean 4 and Zero-Float Exact Rational Certificates for Classical (Periodic Toda & Toda-FPUT) and Quantum (Spin-1 BLBQ / Yang-Baxter) Integrable Chains and Their Non-Integrable Deformations.

Author: MingKai Su

## Documents

- **English paper**: `main.pdf` (`main.tex`)
- **Chinese edition**: `main_zh.pdf` (`main_zh.tex`)

## Verification

- **Rust zero-float verifier**: `cd rust_verifier && cargo test --release`
- **Lean 4.36.0 pure-kernel proofs**: `cd lean && lake build`
