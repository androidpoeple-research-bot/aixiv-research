# Minimally Non-Cyclic Carmichael Numbers ($k \le 6$)

Complete classification of minimally non-cyclic Carmichael numbers ($\delta(n) = \varphi(n)/(2^{\omega(n)-1}\lambda(n)) = 1$) for $k \le 6$, all-even-$k$ Mod-4 + Mod-3 Parity Lock, pure-kernel Lean 4 verification, and dual Lucas–Carmichael symmetry breaking.

## Preprints

- English: [`paper/main.pdf`](paper/main.pdf) (source: [`paper/main.tex`](paper/main.tex))
- 中文: [`paper/main_zh.pdf`](paper/main_zh.pdf) (source: [`paper/main_zh.tex`](paper/main_zh.tex))

## Verification Boundary

### Lean 4 (`lean/`, Lake package with `Statement.lean` / `Verify.lean`, `Init`-only, Lean 4.37.1)
Zero `Mathlib`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`:
- `isPrimeBool_sound`, `terminal_linear_identity`, `prefix_strict_bound`, `m_gt_two_pow_k_sub_one`, `ratio_dec`
- `k3_carmichael_classification` (`{561, 6601}`), `witness_561`, `witness_6601`
- `k4_primality_free_empty` (no solution in $\mathbb{Z}_{\ge 1}$ even without primality)
- `even_k_all_odd`, `even_k_no_mod3_zero`, `even_k_gcd_six_eq_one`, `even_k_quotient_even`, `even_k_prime_mod6_five`, `even_k_quotient_mod6_gt1`, `even_k_quotient_mod6_eq1` (`lean/ParityLock.lean`)
- `k4_carmichael_empty_zero_search` (zero-search algebraic proof replacing the 3,145-node tree for prime factors)
- `witness_lucas_2015`, `witness_lucas_30222023`, `witness_lucas_193849487`

### Zero-Float Rust (`rust/verify_minimally_noncyclic.rs`, Rust 1.100.1)
`#![forbid(unsafe_code)]`, checked `u128` arithmetic, compiles cleanly with `rustc -O --edition 2024 -D warnings`:
- Re-verifies `k=3` Carmichael (`[561, 6601]`)
- Re-verifies `k=4` primality-free emptiness (`0` solutions across `3,145` coprime `d3`-nodes)
- Certifies `k=5` Carmichael emptiness (`0` solutions across `422,673` prime `d4`-nodes)
- Certifies `k=6` Carmichael emptiness via `rust/verify_k6_parity_lock.rs` (`0` solutions across `3,942,982` prime nodes; `0` solutions across `1,970,668,299` mod-6-locked nodes with `--full`)
- Certifies `k=3` Lucas–Carmichael uniqueness (`[2015]` across `2` prime coprime `e2`-nodes) and verifies `k=4` witnesses (`30222023`, `193849487`)
- Negative tamper tests: `4/4` rejected (`1105`, `1729`, `627`, and `561` as non-Lucas–Carmichael)

## Reproduction

```bash
# Lean 4 verification (from repo root)
lean papers/2026-12-minimally-noncyclic-carmichael/lean/MinimallyNonCyclicCarmichael.lean

# Lean import & axiom audit
python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-minimally-noncyclic-carmichael/lean

# Rust verification
rustc -O --edition 2024 -D warnings papers/2026-12-minimally-noncyclic-carmichael/rust/verify_minimally_noncyclic.rs -o /tmp/verify_mnc
/tmp/verify_mnc && rm -f /tmp/verify_mnc

# Preflight audit
python3 scripts/audit_paper_preflight.py papers/2026-12-minimally-noncyclic-carmichael

# Build PDFs (from papers/2026-12-minimally-noncyclic-carmichael/paper)
pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
lualatex -interaction=nonstopmode main_zh.tex && lualatex -interaction=nonstopmode main_zh.tex
rm -f *.aux *.log *.out *.toc
```

## Open Conjecture

Are `{561, 6601}` the only minimally non-cyclic Carmichael numbers across all $k \ge 3$? (Weaker form: does $\min\{\delta(n) : \omega(n)=k,\, n\text{ Carmichael}\} \to \infty$ as $k \to \infty$?)
