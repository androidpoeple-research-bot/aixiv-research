# Reproducibility Log: Sharp Structural Obstructions in December 2026 Subexponential ECDLP Algorithms

## Summary / 摘要
- **Paper Directory**: `papers/2026-12-ecdlp-structural-obstructions/`
- **Formalization Tier**: `TIER_A_INIT_STD` (Pure-kernel Lean 4.37.1, `Init` only, 0 Mathlib, 0 `sorry`, 0 `native_decide`, 0 custom axioms; 17/17 theorems verified)
- **Zero-Float Rust Verifier**: `rust/verify_ecdlp_obstructions.rs` (`#![forbid(unsafe_code)]`, `-D warnings`, 0 `f32`/`f64`, 3/3 theorem suites + 5/5 adversarial tamper tests rejected)
- **Manuscripts**: `paper/main.pdf` (EN, `pdflatex`) & `paper/main_zh.pdf` (ZH, `lualatex`)

## Local Verification Commands
```bash
lean papers/2026-12-ecdlp-structural-obstructions/lean/EcdlpStructuralObstructions.lean
rustc -O -D warnings papers/2026-12-ecdlp-structural-obstructions/rust/verify_ecdlp_obstructions.rs -o /tmp/verify_ecdlp_obstructions && /tmp/verify_ecdlp_obstructions
```
