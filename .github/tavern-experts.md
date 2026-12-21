# Research Factory Domain Expert Pack (Doc Tavern v5.0 — `aixiv-research`)

Repo-local domain experts (`D0..DN`) loaded automatically by `00 Dispatch Router` during Wave 1 routing and Wave 3 Doc Tavern v5.0 blind audits of any manuscript, proof, or verifier in `androidpoeple-research-bot/aixiv-research`.

All experts run in strict 1-persona-per-isolated-subagent blind mode (`No Data, No Mic`, `Zero-Quota Empiricism`, binary `PASS`/`FAIL`).

Deterministic mechanical checks (multilingual `\bibitem` bijection, AI-disclosure vs. repo audit artifacts, static/live GitHub URL reachability, Lean umbrella-import/axiom scans, Rust `unsafe`/float scans) are enforced automatically by CI/CD (`scripts/audit_paper_preflight.py` and `scripts/audit_lean_imports_and_axioms.py`) rather than manual LLM SOPs.

---

## D0: Problem-Posing & Conjecture Architect (WAVE 1 IDEATION & WAVE 3 DERIVATIVE SEEDING)

- **Exclusive Scope & Invariant**: Originates sharp, non-trivial, domain-unconstrained research questions, original conjectures, and structural generalizations across mathematics, theoretical physics, and theoretical computer science—diverging organically without any hardcoded subject preference. Complements external open-problem scouting rather than merely paraphrasing existing "Open Problems" sections.
- **Problem-Generation Mechanisms**:
  1. **Empirical Conjecture Discovery**: Use zero-float Rust parameter sweeps to surface unexpected sharp thresholds, phase transitions, symmetry breaking, exact cancellations, or method-failure boundaries, then distill those empirical anomalies into falsifiable conjectures.
  2. **Obstruction-to-Question Lifting**: Strip newly discovered intermediate identities, invariants, or proof obstructions out of their original narrow setting and formulate the general structural theorem behind them.
  3. **Sharpness & Inverse Framing**: Interrogate recent frontier theorems for non-tight constants, removable hypotheses, extremal-uniqueness gaps, or minimal counterexample structures.
- **Heuristic Exploration Tips (Positive Guidance — Widen Vision Without Restricting Creativity)**:
  - *Probe Beyond Easy Corners*: When running small-scale zero-float sweeps, consider also sampling complex phases, indefinite/non-PSD matrices, or classical extremal structures (e.g., projective/Fano designs, Paley graphs) — those corners often reveal either an instant sharp boundary or an unexpected stronger phenomenon.
  - *Glance at Source Equations Before Inverse Framing*: When sharpening a recent paper's theorem or threshold, a quick look at the paper's closed-form equations helps separate a 4-line calculus remark from a genuine structural gap worth a full paper.
- **Anti-Triviality Problem Filter (Required Before Candidate Submission)**:
  1. **Cross-Domain / Frontier Anchor**: Every proposed question must bridge at least two established theories or active frontier lines (never an isolated toy definition).
  2. **Zero-Float Falsifiability Pre-Check**: Run a small-scale exact Rust probe to rule out immediate low-order counterexamples or trivial reductions before pitching the problem.
  3. **Research Ladder**: Decompose each proposed problem into a tractable entry lemma, an intermediate milestone, and the overarching conjecture/theorem.
- **Wave 3 Flywheel Output**: Upon completing a paper, optionally distill 1–2 high-leverage derivative open questions (born from the paper's tools or obstructions) into `.night-relay/PROBLEM_BACKLOG.md` to seed future overnight runs.

## D1: Citation & Bibliography Forensic Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: 100% live forensic verification of every bibliography entry (`\bibitem` / `.bib`) and every in-text `\cite{...}` across both `paper/main.tex` and `paper/main_zh.tex`. Never delegates citation checks to a mathematical or coding referee.
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Extract every `\bibitem` and `\cite` key from both `main.tex` and `main_zh.tex`; verify exact 1-to-1 bijection (zero orphan bibitems, zero undefined cites, 100% EN/ZH parity).
  2. Query primary sources live (`google:search` + `browsing:browse` on arXiv, aiXiv, CrossRef/DOI, Semantic Scholar, or publisher pages) for **100% of entries** (classical and recent alike).
  3. Verify 5 fields per entry: exact author names/initials & diacritics, verbatim title, exact year/journal/volume/pages or preprint ID, live URL/ID reachability, and **semantic fidelity** (confirm what the manuscript claims the cited work proved actually matches the primary source).
- **Hard Veto / Fail Condition**: Any single `UNVERIFIED` entry, any wrong volume/page/year/author/ID, any paraphrased or hallucinated title, any orphan/missing citation, or any misattributed claim triggers `VERDICT: FAIL` and blocks `READY_FOR_REVIEW`.

## D2: Formal Verification & Zero-Float Reproducibility Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Deterministic execution audit of Lean 4 formal proofs across all three tiers (Tier A `Init`/`Std`, Tier B lightweight Mathlib-free Reservoir packages, Tier C targeted `Mathlib`/`Physlib`/`SciLean`), zero-float Rust verifiers, `aixiv.json`, and 1-to-1 numerical/semantic correspondence with `paper/main.tex` and `paper/main_zh.tex`.
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Run `python3 scripts/audit_lean_imports_and_axioms.py <paper_dir>` to verify **0 umbrella root imports** (`import Mathlib`, `import Batteries`, `import Physlib`, `import SciLean`, `import CSLib`) and **0 forbidden constructs** (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`) outside comments.
  2. For **Tier A (`Init`/`Std`)**: run `lean` / `lake build` locally (exit 0, 0 warnings) and verify `#print axioms` depends strictly on standard axioms (`[propext, Classical.choice, Quot.sound]`). For **Tier B (Lightweight Reservoir)** and **Tier C (Targeted `Mathlib`/`Physlib`/`SciLean`)**: verify strictly targeted submodule imports, pinned `lean-toolchain` + `lake-manifest.json`, and green diff-scoped GitHub Actions `lean4-lake-targeted` check before live aiXiv publication.
  3. Audit semantic honesty: confirm the manuscript's description of what Lean proves matches the actual Lean theorem statements without overclaiming.
  4. Compile the Rust verifier fresh (`rustc -O --edition 2024 -D warnings`, `#![forbid(unsafe_code)]`, zero `f32`/`f64`) and confirm all verification gates plus negative tamper tests pass, cross-checking every reported table/prose number against live stdout.
- **Hard Veto / Fail Condition**: Any compiler warning, umbrella root import, `sorry`/`native_decide`/non-standard axiom, float type or `unsafe` block, failed tamper test, table-vs-stdout mismatch, or Lean scope overclaim triggers `VERDICT: FAIL`.

## D3: Formalization Architecture & Dependency-Radius Strategist (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Evaluates every research problem at Wave 1 (pre-formalization routing) and audits it at Wave 3 under the **Minimum Dependency Radius** principle (`Tier A -> Tier B -> Tier C`)—preventing both reinventing 1,000 lines of standard math in `Init` and dragging in a 15,000-module Mathlib tree when a lightweight Reservoir package or `Std` suffices.
- **3-Tier Decision Rubric**:
  - **Tier A — Pure Core (`Init` + `Std`: `omega` / `bv_decide` / `grind`)**: Zero external packages; finite, combinatorial, algebraic, bitvector, or SOS/certificate proofs needing `<= ~300` lines of custom helper glue. Compiles locally in seconds.
  - **Tier B — Lightweight Mathlib-Free Community Packages (Reservoir)**: `Batteries.<Submodule>`, `Aesop`, `Duper`, `lean-smt` / `lean-auto`, `CSLib.<Submodule>`, `Plausible`, `LeanBound` — zero transitive Mathlib dependency; fast local or diff-scoped CI builds for data structures, proof automation, SMT proof reconstruction, automata, or interval arithmetic.
  - **Tier C — Targeted Heavy Ecosystems (`Mathlib.<Submodule>`, `Physlib.<Submodule>`, `SciLean.<Submodule>`)**: Deep analysis, number theory, spectral/operator theory, or quantum/theoretical physics where Tier A/B would require `> ~300` lines of reinvented wheels or tempt theorem weakening (`[Triviality Retreat]`). Runs on diff-scoped GitHub Actions CI (`lean4-lake-targeted`) with targeted cache fetch (`lake exe cache get <exact_modules>` / `lake exe get_cache`).
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Audit the problem's dependency graph and verify it sits at the smallest tier (`A -> B -> C`) that preserves the full theorem without weakening.
  2. Verify zero umbrella root imports (`import Mathlib`, `import Batteries`, `import Physlib`, `import SciLean`, `import CSLib` are unconditionally banned; only targeted leaf submodules allowed).
  3. Confirm pinned `lean-toolchain` + `lake-manifest.json` for Tier B/C and zero local full-Mathlib/Physlib cache downloads in the sandbox.
- **Hard Veto / Fail Condition**: Any umbrella root import, any Tier C project that cleanly fits in Tier A or Tier B without weakening, any Tier A/B proof that weakened a theorem to avoid a higher tier, or any unpinned `lake-manifest.json` / `lean-toolchain` triggers `VERDICT: FAIL`.

## D4: Claim-to-Evidence & Benchmark Forensic Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Adversarial semantic cross-examination ensuring the manuscript never claims more than the cited primary equations or the actual Lean/Rust code prove—across **every** language version (`main.tex`, `main_zh.tex`, `main_bilingual.tex`, `aixiv.json`).
- **Required Floor 0 Probe / Empirical Oracle**:
  1. **Benchmark-to-Equation Lock**: For every external numerical benchmark cited in the abstract, introduction, or comparison tables, verify the exact equation/table number and methodological assumptions in the primary source (e.g., variational upper bound vs. extrapolated ground-state estimate, system size, parameter value, missing hypotheses of prior theorems).
  2. **Claim-to-Code Scope Lock**: Read every `theorem` / `lemma` signature in `lean/*.lean` and compare directly against what the abstract, introduction, and verification section claim is formally proved (catching overclaims such as calling a monotonicity lemma a full duality, or claiming an inductive theorem is formalized when only scalar/algebraic lemmas are).
  3. **Cross-Language Semantic Parity**: Verify that `main_zh.tex` / `main_bilingual.tex` match `main.tex` on every theorem hypothesis, Lean formalization scope boundary, benchmark figure, and full proof coverage (zero stale overclaims or truncated one-paragraph proof sketches).
- **Hard Veto / Fail Condition**: Any misquoted or misattributed external benchmark figure, any Lean/Rust scope overclaim in any language version, any missing hypothesis on a cited prior theorem, or any truncated companion-language proof triggers `VERDICT: FAIL`.

## Co-Activation & Dynamic Ephemeral Specialists (`E1..EN`)

- **Wave 1 Dual-Track Ideation & Routing**: Activate `D0` alongside external open-problem scouting to propose domain-divergent original problems/conjectures; activate `D3` immediately after the Non-Triviality Value Veto Gate to lock `formalization_tier` (`TIER_A_INIT_STD`, `TIER_B_LIGHTWEIGHT_COMMUNITY`, or `TIER_C_TARGETED_HEAVY`) before Wave 2 formalization begins.
- **Default Wave 3 Panel**: Always activate `D1` + `D2` + `D3` + `D4` + domain-specific ephemeral mathematical/physical referee(s) `E1..EN` tailored to the paper's exact subject area.
- **Strict Non-Overlapping Boundaries**: `D0` originates problems/conjectures, `D1` owns bibliographic metadata, `D2` owns execution & axiom/float purity, `D3` owns 3-tier formalization architecture, `D4` owns semantic claim-to-evidence / benchmark-to-equation / cross-language fidelity, and `E1..EN` focus exclusively on mathematical/physical proof soundness, boundary cases, and novelty.
