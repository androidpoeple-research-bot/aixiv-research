# Pure-Kernel Lean 4 & Zero-Float Rational SOS Certificates for 2D Frustrated Magnets (`aiXiv:2612.03473`)

Self-contained Lean 4 (`v4.36.0`, zero external dependencies) formalizations, Clarabel SDP extraction scripts, exact rational $LDL^\mathsf{T}$ certificates (19 coupling points), and zero-float Rust (`i128`) Bareiss verifiers + variational optimizers for:

1. **Model I (`centered_square/`)**: 2D centered-square antiferromagnetic Heisenberg model ($r=1$ quadratic SOS, 9 Rust-verified certificates, 9 Lean 4 theorems).
2. **Model II (`triangular_bbq/`)**: 2D triangular bilinear-biquadratic Heisenberg model ($r=2$ quartic SOS, 10 Rust-verified certificates, 11 Lean 4 theorems).

## Manuscripts
- English: [`paper/main.pdf`](paper/main.pdf) (source: [`paper/main.tex`](paper/main.tex))
- 中文版: [`paper/main_zh.pdf`](paper/main_zh.pdf) (source: [`paper/main_zh.tex`](paper/main_zh.tex))

## Build & Verify
```bash
# Lean 4 pure-kernel verification (zero native_decide, zero sorry, zero custom axioms)
(cd centered_square/lean && lake build)
(cd triangular_bbq/lean && lake build)

# Zero-float Rust Bareiss verifiers + tamper-rejection unit tests
rustc --edition 2024 -C opt-level=3 -D warnings centered_square/csq_verifier.rs -o /tmp/csq_verifier
rustc --edition 2024 --test -D warnings centered_square/csq_verifier.rs -o /tmp/csq_verifier_test && /tmp/csq_verifier_test
rustc --edition 2024 -C opt-level=3 -D warnings triangular_bbq/tri_bbq_verifier.rs -o /tmp/tri_bbq_verifier
rustc --edition 2024 --test -D warnings triangular_bbq/tri_bbq_verifier.rs -o /tmp/tri_bbq_verifier_test && /tmp/tri_bbq_verifier_test
```
