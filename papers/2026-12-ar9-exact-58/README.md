# Exact Determination of the Anti-Ramsey Partition Number $\operatorname{ar}^*(9) = 58$

Unconditional proof of $\operatorname{ar}^*(9) = \binom{8}{5} + c(5) = 58$ (settling the $r = 9$ case of Question 6.1 of Janjić–Kamčev–Tukara, `arXiv:2612.30376v1`, and yielding $\operatorname{ar}(8s, 8, M_s) = \binom{8s-9}{8} + 59$ for all sufficiently large $s$).

## Artifacts
- `paper/main.tex` / `paper/main.pdf`: English manuscript.
- `paper/main_zh.tex` / `paper/main_zh.pdf`: Chinese manuscript.
- `lean/`: Pure-kernel Lean 4.37.1 (`Init`/`Std`-only, zero Mathlib, zero `sorry`, zero `native_decide`) formalizing 33 core structural, incidence, star-killing, propagation-soundness, $c(5)=2$, and 58-color witness theorems.
- `code/src/main.rs` & `code/src/n1_coupling.rs`: Standalone `#![forbid(unsafe_code)]` zero-float Rust verifiers (5/5 fault-injection tamper tests + all 30/30 partitions closed in `372,068,989` nodes).
- `n3_complete_certificate.json`: Machine-readable 30/30 closure certificate with GitHub Actions provenance (`52471468362`, `52497993632`).

## Reproduction
```bash
# 1. Verify all 33 pure-kernel Lean 4 theorems and axiom audit
(cd lean && lake build)
python3 ../../scripts/audit_lean_imports_and_axioms.py .

# 2. Verify positive control f_58 and 5/5 negative tamper tests in Rust
rustc --edition 2024 -O -o /tmp/ar9_verify code/src/main.rs
/tmp/ar9_verify --verify-controls
```
