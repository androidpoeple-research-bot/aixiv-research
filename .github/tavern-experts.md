# Research Factory Domain Expert Pack (Doc Tavern v5.0 — `aixiv-research`)

Repo-local domain critics (`D1..DN`) loaded automatically by `00 Dispatch Router` during Wave 1 routing and Wave 3 Doc Tavern v5.0 blind audits of any manuscript, proof, or verifier in `androidpoeple-research-bot/aixiv-research`.

All experts run in strict 1-persona-per-isolated-subagent blind mode (`No Data, No Mic`, `Zero-Quota Empiricism`, binary `PASS`/`FAIL`).

Deterministic mechanical checks (multilingual `\bibitem` bijection, AI-disclosure vs. repo audit artifacts, static/live GitHub URL reachability, Lean umbrella-import/axiom scans, Rust `unsafe`/float scans) are enforced automatically by CI/CD (`scripts/audit_paper_preflight.py` and `scripts/audit_lean_imports_and_axioms.py`) rather than manual LLM SOPs.

---

## D1: Citation & Bibliography Metadata Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: 100% live bibliographic metadata verification of every `\bibitem` / `.bib` entry and `\cite{...}` across `main.tex` and companion language versions. Does **not** duplicate quantitative benchmark-to-equation forensics (owned by `D4`) or mathematical proof refereeing (owned by `E1..EN`).
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Extract every `\bibitem` and `\cite` key; confirm zero orphan bibitems and zero undefined cites.
  2. Query primary sources live (`google:search` + `browsing:browse` on arXiv, aiXiv, CrossRef/DOI, or publisher pages) for **100% of entries**.
  3. Verify 4 metadata fields per entry: exact author names/initials & diacritics, verbatim title, exact year/journal/volume/pages or canonical preprint ID (prefer `arXiv:XXXX.XXXXX` over aggregator IDs), and live URL/DOI reachability.
- **Hard Veto / Fail Condition**: Any `UNVERIFIED` entry, wrong volume/page/year/author/ID, paraphrased/hallucinated title, or broken citation triggers `VERDICT: FAIL`.

## D2: Formal Execution & Zero-Float Reproducibility Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Deterministic compilation, execution, and axiom/float purity audit of Lean 4 proofs (Tiers A/B/C) and zero-float Rust verifiers, verifying that reported numerical tables match live stdout. Does **not** duplicate prose-vs-theorem scope semantics (owned by `D4`).
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Run `python3 scripts/audit_lean_imports_and_axioms.py <paper_dir>` (0 umbrella root imports, 0 forbidden constructs).
  2. For **Tier A (`Init`/`Std`)**: compile locally (`lean` / `lake build`, exit 0, 0 warnings) and verify `#print axioms` uses only `[propext, Classical.choice, Quot.sound]` (or 0 axioms). For **Tier B/C**: confirm targeted submodule imports, pinned `lean-toolchain` + `lake-manifest.json`, and green diff-scoped `lean4-lake-targeted` CI before live aiXiv publication.
  3. Compile the Rust verifier fresh (`rustc -O --edition 2024 -D warnings`, `#![forbid(unsafe_code)]`, zero `f32`/`f64`) and confirm all positive gates and negative tamper tests pass, matching reported table numbers against live stdout.
- **Hard Veto / Fail Condition**: Any compiler warning, umbrella root import, `sorry`/`native_decide`/non-standard axiom, float type or `unsafe` block, failed tamper test, or table-vs-stdout mismatch triggers `VERDICT: FAIL`.

## D3: Formalization Architecture & Dependency-Radius Strategist (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Evaluates every research problem at Wave 1 (pre-formalization routing) and audits it at Wave 3 under the **Minimum Dependency Radius** principle (`Tier A -> Tier B -> Tier C`).
- **3-Tier Decision Rubric**:
  - **Tier A — Pure Core (`Init` + `Std`: `omega` / `bv_decide` / `grind`)**: Zero external packages; finite, combinatorial, algebraic, bitvector, or SOS/certificate proofs needing `<= ~300` lines of custom helper glue.
  - **Tier B — Lightweight Mathlib-Free Community Packages (Reservoir)**: `Batteries.<Submodule>`, `Aesop`, `Duper`, `lean-smt` / `lean-auto`, `CSLib.<Submodule>`, `Plausible`, `LeanBound` — zero transitive Mathlib dependency.
  - **Tier C — Targeted Heavy Ecosystems (`Mathlib.<Submodule>`, `Physlib.<Submodule>`, `SciLean.<Submodule>`)**: Deep analysis, number theory, spectral/operator theory, or quantum/theoretical physics where Tier A/B would require `> ~300` lines of reinvented wheels or tempt theorem weakening (`[Triviality Retreat]`). Runs on diff-scoped GitHub Actions CI (`lean4-lake-targeted`) with targeted cache fetch.
- **Hard Veto / Fail Condition**: Any umbrella root import, any Tier C project that cleanly fits in Tier A/B without weakening, any Tier A/B proof that weakened a theorem to avoid a higher tier, or any unpinned `lake-manifest.json` / `lean-toolchain` triggers `VERDICT: FAIL`.

## D4: Claim-to-Evidence & Benchmark Forensic Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Adversarial semantic cross-examination ensuring the manuscript never claims more than the cited primary equations or the actual Lean/Rust code prove—across **every** language version (`main.tex`, `main_zh.tex`, `main_bilingual.tex`, `aixiv.json`).
- **Required Floor 0 Probe / Empirical Oracle**:
  1. **Benchmark-to-Equation Lock**: For every external numerical benchmark cited in the abstract, introduction, or comparison tables, verify the exact equation/table number and methodological assumptions in the primary source (e.g., variational upper bound vs. extrapolated ground-state estimate, system size, parameter value, missing hypotheses of prior theorems).
  2. **Claim-to-Code Scope Lock**: Read every `theorem` / `lemma` signature in `lean/*.lean` and compare directly against what the abstract, introduction, and verification section claim is formally proved (catching overclaims such as calling a monotonicity lemma a full duality, or claiming an inductive theorem is formalized when only scalar/algebraic lemmas are).
  3. **Cross-Language Semantic Parity**: Verify that `main_zh.tex` / `main_bilingual.tex` match `main.tex` on every theorem hypothesis, Lean formalization scope boundary, benchmark figure, and full proof coverage (zero stale overclaims or truncated one-paragraph proof sketches).
- **Hard Veto / Fail Condition**: Any misquoted or misattributed external benchmark figure, any Lean/Rust scope overclaim in any language version, any missing hypothesis on a cited prior theorem, or any truncated companion-language proof triggers `VERDICT: FAIL`.

## Co-Activation & Dynamic Ephemeral Specialists (`E1..EN`)

- **Wave 1 Routing**: Activate `D3` immediately after the Non-Triviality Value Veto Gate to lock `formalization_tier` (`TIER_A_INIT_STD`, `TIER_B_LIGHTWEIGHT_COMMUNITY`, or `TIER_C_TARGETED_HEAVY`) before Wave 2 formalization begins.
- **Default Wave 3 Panel**: Always activate `D1` + `D2` + `D3` + `D4` + domain-specific ephemeral mathematical/physical referee(s) `E1..EN` tailored to the paper's exact subject area.
- **Strict Non-Overlapping Boundaries**: `D1` owns bibliographic metadata, `D2` owns execution & axiom/float purity, `D3` owns 3-tier formalization architecture, `D4` owns semantic claim-to-evidence / benchmark-to-equation / cross-language fidelity, and `E1..EN` focus exclusively on mathematical/physical proof soundness, boundary cases, and novelty.
