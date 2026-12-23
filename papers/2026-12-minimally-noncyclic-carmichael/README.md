# Minimally Non-Cyclic Carmichael Numbers ($k \le 6$, Parity Locks & Polynomial No-Go)

Complete classification of minimally non-cyclic Carmichael numbers ($\delta(n) = \varphi(n)/(2^{\omega(n)-1}\lambda(n)) = 1$) for $k \le 6$, unconditional Polynomial / Asymptotic Family No-Go Theorem, all-even-$k$ and all-odd-$k$ modular parity locks, $k = 7$ all-odd $3 \nmid D$ collapse & partial certification, complete $k \le 6$ dual Lucas–Carmichael classification, and pure-kernel Lean 4 verification.

## Preprints

- English: [`paper/main.pdf`](paper/main.pdf) (source: [`paper/main.tex`](paper/main.tex))
- 中文: [`paper/main_zh.pdf`](paper/main_zh.pdf) (source: [`paper/main_zh.tex`](paper/main_zh.tex))

## Verification Boundary

### Lean 4 (`lean/`, Lake package v0.3.0 with `Statement.lean` / `Verify.lean`, `Init`-only, Lean 4.37.1)
Zero `Mathlib`, zero `sorry`, zero `native_decide`, 30 verified theorems depending solely on `[propext, Classical.choice, Quot.sound]`:
- Core reductions & primality (`MinimallyNonCyclicCarmichael.lean`): `isPrimeBool_sound`, `terminal_linear_identity`, `prefix_strict_bound`, `m_gt_two_pow_k_sub_one`, `ratio_dec`, `k3_carmichael_classification`, `witness_561`, `witness_6601`, `k4_primality_free_empty`, `witness_lucas_2015`, `witness_lucas_30222023`, `witness_lucas_193849487`
- All-even-$k$ Parity Lock & zero-search $k = 4$ (`ParityLock.lean`): `even_k_all_odd`, `even_k_no_mod3_zero`, `even_k_gcd_six_eq_one`, `even_k_quotient_even`, `even_k_prime_mod6_five`, `even_k_quotient_mod6_gt1`, `even_k_quotient_mod6_eq1`, `k4_carmichael_empty_zero_search`
- Prefix $Q$-gap & Polynomial / Asymptotic Family No-Go (`PolynomialNoGo.lean`): `prefix_tail_gap_gt_one`, `strict_prefix_gap`, `fixed_k_prefix_upper_bound`, `asymptotic_family_no_go`
- Odd-$k$ Mod-8/3/12 Locks & $k = 7$ collapse (`OddParityLock.lean`): `odd_k_all_odd_m_mod4_one`, `odd_k_one_mod4_two_m_parity`, `odd_k_one_mod4_zero_count_even`, `odd_k_mod3_lock_all_mod2`, `odd_k_mod3_lock_d1_eq_1`, `odd_k_mod12_lock_all_mod2`, `odd_k_mod12_lock_d1_eq_1`, `k7_collapse_d1_ge_17_empty`, `k7_collapse_d1_ge_11_prime_empty`, `k7_collapse_d1_eq_5_forces_m_73`, `k7_collapse_d1_eq_1_forces_m_in` ($m \in \{97, 109\}$)

### Zero-Float Rust (`rust/`, Rust 1.100.1, `#![forbid(unsafe_code)]`, `rustc -O --edition 2024 -D warnings`)
- `rust/verify_minimally_noncyclic.rs`: Re-verifies `k=3` (`[561, 6601]`), `k=4` primality-free (`3,145` nodes), certifies `k=5` emptiness (`422,673` prime nodes), and rejects `4/4` negative tamper tests.
- `rust/verify_k6_parity_lock.rs`: Certifies `k=6` emptiness (`3,942,982` prime nodes; `1,970,668,299` mod-6-locked nodes with `--full`).
- `rust/verify_k7_mod12_lock.rs`: Certifies `k=7` all-odd, $3 \nmid D$ branches `(5, 73)` (`3,192,596` nodes, `0` solutions) and `(1, 109)` (`6,851` nodes, `0` solutions), honestly flags `(1, 97)` as `OPEN (u128/U256 overflow)`, and rejects `7/7` negative tamper tests.
- `rust/verify_lucas_carmichael_sibling.rs`: Exhaustively classifies $a = -1$ Lucas–Carmichael for $k \le 5$ (`k=3`: `[2015]`, `k=4`: `[30222023, 193849487]`, `k=5`: empty across `157,876` nodes), and rejects `9/9` negative tamper tests.
- `rust/search_lucas_k6_sharded.rs`: Multi-threaded sharded $k=6$ Lucas–Carmichael searcher (`Mont128`, strict 13-base MR below $\psi_{13}$, generalized Pocklington $n-1$ certification, optional zero-trust `pari-gp` worker, $e_4$ sub-chunking). Certifies complete range $1 \le m \le 31$: $m = 1\dots 28$ empty; $m = 29$ unique $18$-digit solution `662,804,262,147,478,373 = 13 * 53 * 313 * 421 * 13177 * 554017` ($e = [7, 27, 157, 211, 6589, 277009]$); $m = 30$ empty (`64/64` shards); $m = 31$ empty (`40/40` shards, `20,248/20,248` chunks, `58,148,821` hyperbola calls, `19,542,963` `pari-gp` calls, `0` overflows, `0` uncertified primes). `--self-test` passes `4/4` tamper checks.

## Reproduction

```bash
# Lean 4 package build & axiom audit (from repo root)
(cd papers/2026-12-minimally-noncyclic-carmichael/lean && lake build)
python3 scripts/audit_lean_imports_and_axioms.py papers/2026-12-minimally-noncyclic-carmichael/lean

# Rust verifiers
for f in verify_minimally_noncyclic verify_k6_parity_lock verify_k7_mod12_lock verify_lucas_carmichael_sibling; do
  rustc -O --edition 2024 -D warnings "papers/2026-12-minimally-noncyclic-carmichael/rust/${f}.rs" -o "/tmp/${f}"
  "/tmp/${f}" && rm -f "/tmp/${f}"
done
rustc -O --edition 2024 -D warnings "papers/2026-12-minimally-noncyclic-carmichael/rust/search_lucas_k6_sharded.rs" -o /tmp/search_lucas_k6_sharded
/tmp/search_lucas_k6_sharded --self-test && rm -f /tmp/search_lucas_k6_sharded

# Preflight audit
python3 scripts/audit_paper_preflight.py papers/2026-12-minimally-noncyclic-carmichael

# Build PDFs (from papers/2026-12-minimally-noncyclic-carmichael/paper)
pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex
lualatex -interaction=nonstopmode main_zh.tex && lualatex -interaction=nonstopmode main_zh.tex
rm -f *.aux *.log *.out *.toc
```

## Open Conjectures

- **Main Conjecture (OEIS A263350)**: Are `{561, 6601}` the only minimally non-cyclic Carmichael numbers across all $k \ge 3$ (equivalently, are $n = 1, 6$ the only indices with `A263350(n) = 1`)?
- **Strictly weaker targets**: (1) *Finiteness Conjecture* — only finitely many Carmichael numbers satisfy $\delta(n) = 1$ (equivalent to no solutions for $k \ge K_0$ by fixed-$k$ finiteness); (2) *Even-$k$ Emptiness Conjecture* — no minimally non-cyclic Carmichael number exists for any even $k \ge 4$.
- **Parallel asymptotic divergence question (logically incomparable with the Main Conjecture)**: Does $\min\{\delta(n) : \omega(n)=k,\, n\text{ Carmichael}\} \to \infty$ as $k \to \infty$?
