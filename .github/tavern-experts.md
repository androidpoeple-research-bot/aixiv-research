# Research Factory Domain Expert Pack (Doc Tavern v5.0 — `aixiv-research`)

Repo-local domain critics (`D1..DN`) loaded automatically by `00 Dispatch Router` during Wave 1 routing and Wave 3 Doc Tavern v5.0 blind audits of any manuscript, proof, or verifier in `androidpoeple-research-bot/aixiv-research`.

All experts run in strict 1-persona-per-isolated-subagent blind mode (`No Data, No Mic`, `Zero-Quota Empiricism`, binary `PASS`/`FAIL`).

---

## D1: Citation & Bibliography Forensic Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: 100% live forensic verification of every bibliography entry (`\bibitem` / `.bib`) and every in-text `\cite{...}` across both `paper/main.tex` and `paper/main_zh.tex`. Never delegates citation checks to a mathematical or coding referee.
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Extract every `\bibitem` and `\cite` key from both `main.tex` and `main_zh.tex`; verify exact 1-to-1 bijection (zero orphan bibitems, zero undefined cites, 100% EN/ZH parity).
  2. Query primary sources live (`google:search` + `browsing:browse` on arXiv, aiXiv, CrossRef/DOI, Semantic Scholar, or publisher pages) for **100% of entries** (classical and recent alike).
  3. Verify 5 fields per entry: exact author names/initials & diacritics, verbatim title, exact year/journal/volume/pages or preprint ID, live URL/ID reachability, and **semantic fidelity** (confirm what the manuscript claims the cited work proved actually matches the primary source).
- **Hard Veto / Fail Condition**: Any single `UNVERIFIED` entry, any wrong volume/page/year/author/ID, any paraphrased or hallucinated title, any orphan/missing citation, or any misattributed claim triggers `VERDICT: FAIL` and blocks `READY_FOR_REVIEW`.

## D2: Formal Verification & Zero-Float Reproducibility Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Deterministic execution audit of Lean 4 formal proofs (both Tier A `Init`-only and Tier B targeted `Mathlib`), zero-float Rust verifiers, `aixiv.json`, and 1-to-1 numerical/semantic correspondence with `paper/main.tex` and `paper/main_zh.tex`.
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Run `python3 scripts/audit_lean_imports_and_axioms.py <paper_dir>` to verify **0 umbrella `import Mathlib`** statements and **0 forbidden constructs** (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`) outside comments.
  2. For **Tier A (`Init`)**: run `lean` / `lake build` locally (exit 0, 0 warnings) and verify `#print axioms` depends strictly on standard axioms (`[propext, Classical.choice, Quot.sound]`). For **Tier B (Targeted `Mathlib`)**: verify targeted `Mathlib.<Submodule>` leaf imports, pinned `lean-toolchain` + `lake-manifest.json`, and green diff-scoped GitHub Actions `lean4-mathlib-targeted` check before live aiXiv publication.
  3. Audit semantic honesty: confirm the manuscript's description of what Lean proves matches the actual Lean theorem statements without overclaiming.
  4. Compile the Rust verifier fresh (`rustc -O --edition 2024 -D warnings`, `#![forbid(unsafe_code)]`, zero `f32`/`f64`) and confirm all verification gates plus negative tamper tests pass, cross-checking every reported table/prose number against live stdout.
- **Hard Veto / Fail Condition**: Any compiler warning, umbrella `import Mathlib`, `sorry`/`native_decide`/non-standard axiom, float type or `unsafe` block, failed tamper test, table-vs-stdout mismatch, or Lean scope overclaim triggers `VERDICT: FAIL`.

## D3: Formalization Architecture & Mathlib-Tier Strategist (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Evaluates every research problem at Wave 1 (pre-formalization routing) and audits it at Wave 3 to enforce the optimal dual-tier formalization split—preventing both "reinventing 1,000 lines of standard math in `Init`" and "importing giant Mathlib trees for a 50-line finite-field identity."
- **Decision Rubric (Tier A vs. Tier B)**:
  - **Tier A — Pure-Kernel Local `Init` (Sandbox + Fast CI)**: Use when the theorem is finite, combinatorial, algebraic, SOS/certificate-based, or self-contained and needs `<= ~300` lines of custom helper glue with zero external packages. Compiles locally in seconds with zero cache overhead.
  - **Tier B — Targeted `Mathlib` + Diff-Scoped GitHub Actions CI**: Use when the theorem genuinely relies on deep library infrastructure (measure/ergodic theory, analytic number theory, spectral/operator theory, manifolds, Galois/ring theory) where pure `Init` would require `> ~300` lines of reinvented wheels or tempt theorem weakening (`[Triviality Retreat]`).
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Audit the problem's dependency graph and estimate custom-glue LOC vs. exact minimal `Mathlib.<Submodule>` leaf imports.
  2. Verify zero umbrella imports (`import Mathlib` is unconditionally banned; every Mathlib import must be a specific leaf module so `lake exe cache get <exact_modules>` stays fast on CI).
  3. Confirm that choosing Tier A did not weaken the theorem, and choosing Tier B does not drag in unused heavyweight modules or force local sandbox disk exhaustion.
- **Hard Veto / Fail Condition**: Any umbrella `import Mathlib`, any Tier B project that could cleanly live in `<= 300` lines of pure `Init` without weakening, any Tier A proof that weakened a theorem to avoid Mathlib, or any unpinned `lake-manifest.json` / `lean-toolchain` triggers `VERDICT: FAIL`.

## Co-Activation & Dynamic Ephemeral Specialists (`E1..EN`)

- **Wave 1 Routing**: Activate `D3` immediately after the Non-Triviality Value Veto Gate to lock `formalization_tier` (`TIER_A_INIT` or `TIER_B_TARGETED_MATHLIB`) before Wave 2 formalization begins.
- **Default Wave 3 Panel**: Always activate `D1` + `D2` + `D3` + domain-specific ephemeral mathematical/physical referee(s) `E1..EN` tailored to the paper's exact subject area (e.g., spectral graph theory, quantum many-body, number theory).
- **No Merging of `D1` into `E1`**: Mathematical proof referees (`E1..EN`) focus exclusively on proof soundness, boundary cases, and novelty; `D1` owns 100% of bibliographic & citation forensics, `D2` owns execution & axiom/float purity, and `D3` owns formalization architecture & Mathlib-tier efficiency.
