# Qutrit EAQECC Pure-Kernel Lean 4 Certificates (`aiXiv:2612.03230`)

Self-contained pure-kernel Lean 4 (`v4.36.0`) formalization and independent Rust/Python/Magma verifiers for ten new pure zero-rate qutrit entanglement-assisted quantum error-correcting codes (EAQECCs) and four non-degenerate alternative constructions over $\mathbb{F}_9$.

## Structure
- `paper/main.pdf` (`paper/main.tex`): Standalone English manuscript (`pdflatex`).
- `paper/main_zh.pdf` (`paper/main_zh.tex`): Standalone Chinese manuscript (`lualatex`).
- `lean4/lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lean4/Statements.lean`: Field $\mathbb{F}_9$, Hermitian inner product, Hamming weight, and theorem specifications (no matrices, no proofs).
- `lean4/Certificates.lean`: Explicit generator matrices $G_{\mathcal{D}} \in \mathbb{F}_9^{r \times n}$.
- `lean4/Proofs.lean`: Field axioms, mathematical soundness bridge (`verified_eaqecc_of_check`), and pure-kernel (`by decide`) proofs for all 14 codes (`zero native_decide`, `zero sorry`, `zero custom axioms`).
- `verifiers/verify_eaqecc.py`: Independent exhaustive Python 3 verifier.
- `verifiers/eaqecc_search.rs`, `verifiers/eaqecc_phase_a.rs`: Rust searchers and verifiers.
- `verifiers/verify_14_qutrit_eaqecc.m`: Standalone Magma verification script.
- `verifiers/all_14_records.json`: Machine-readable record parameters and matrices.

## Verification
```bash
cd lean4
lean -o Statements.olean Statements.lean
LEAN_PATH=. lean -o Certificates.olean Certificates.lean
LEAN_PATH=. lean -o Proofs.olean Proofs.lean
LEAN_PATH=. leanchecker Proofs
```
