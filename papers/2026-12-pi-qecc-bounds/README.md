# Exact Telescoping Eigenvalue Bounds and Sharpened Blocklength Lower Bounds for Permutation-Invariant QECCs

Resolves the constant-optimization open problem in Section 6.4 of van Meer et al., *Optimal bounds on permutation-invariant quantum error-correcting codes* ([arXiv:2612.19024v1](https://arxiv.org/abs/2612.19024v1), Dec 11, 2026).

## One-Command Reproduction

### 1. Pure-Kernel Lean 4.37.1 Verification (zero Mathlib)
```bash
lean lean/PIQeccBounds.lean
```
Expected: exit code `0`, zero warnings, and `#print axioms` reporting only `[propext, Classical.choice, Quot.sound]` for all five theorems.

### 2. Zero-Float Rust Verification + Negative Tamper Tests
```bash
rustc -O --edition 2024 -D warnings rust/verify_pi_qecc.rs -o /tmp/verify_pi_qecc && /tmp/verify_pi_qecc
```
Expected: 80/80 telescoping identities, 57 exact `BigRat` recurrence checks, 8 exact packing lower bounds (94×–168× over Theorem 4.3), and 3/3 negative tamper tests caught.

### 3. Preprint Source & PDF
- English LaTeX source & PDF: [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf) (original filename preserved: `paper/pi_qecc_bounds.tex` / `paper/pi_qecc_bounds.pdf`)
- Chinese standalone edition (LuaLaTeX): [`paper/main_zh.tex`](paper/main_zh.tex) / [`paper/main_zh.pdf`](paper/main_zh.pdf)
