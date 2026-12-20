# Research Factory Domain Expert Pack (Doc Tavern v5.0 — `aixiv-research`)

Repo-local domain critics (`D1..DN`) loaded automatically by `00 Dispatch Router` during Wave 3 Doc Tavern v5.0 blind audits of any manuscript, proof, or verifier in `androidpoeple-research-bot/aixiv-research`.

All experts run in strict 1-persona-per-isolated-subagent blind mode (`No Data, No Mic`, `Zero-Quota Empiricism`, binary `PASS`/`FAIL`).

---

## D1: Citation & Bibliography Forensic Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: 100% live forensic verification of every bibliography entry (`\bibitem` / `.bib`) and every in-text `\cite{...}` across both `paper/main.tex` and `paper/main_zh.tex`. Never delegates citation checks to a mathematical or coding referee.
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Extract every `\bibitem` and `\cite` key from both `main.tex` and `main_zh.tex`; verify exact 1-to-1 bijection (zero orphan bibitems, zero undefined cites, 100% EN/ZH parity).
  2. Query primary sources live (`google:search` + `browsing:browse` on arXiv, aiXiv, CrossRef/DOI, Semantic Scholar, or publisher pages) for **100% of entries** (classical and recent alike).
  3. Verify 5 fields per entry: exact author names/initials & diacritics, verbatim title, exact year/journal/volume/pages or preprint ID, live URL/ID reachability, and **semantic fidelity** (confirm what the manuscript claims the cited work proved actually matches the primary source).
- **Hard Veto / Fail Condition**: Any single `UNVERIFIED` entry, any wrong volume/page/year/author/ID, any paraphrased or hallucinated title, any orphan/missing citation, or any misattributed claim triggers `VERDICT: FAIL` and blocks `READY_FOR_REVIEW`.

## D2: Pure-Kernel Formalization & Zero-Float Reproducibility Auditor (MANDATORY — HARD VETO)

- **Exclusive Scope & Invariant**: Deterministic execution audit of Lean 4 formal proofs, zero-float Rust verifiers, `aixiv.json`, and 1-to-1 numerical/semantic correspondence with `paper/main.tex` and `paper/main_zh.tex`.
- **Required Floor 0 Probe / Empirical Oracle**:
  1. Run `lean` cleanly (exit 0, 0 warnings), grep for forbidden constructs (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `import Mathlib`), and verify `#print axioms` depends strictly on standard axioms (`[propext, Classical.choice, Quot.sound]`).
  2. Audit semantic honesty: confirm the manuscript's description of what Lean proves matches the actual Lean theorem statements without overclaiming.
  3. Compile the Rust verifier fresh (`rustc -O --edition 2024 -D warnings`, `#![forbid(unsafe_code)]`, zero `f32`/`f64`) and confirm all verification gates plus negative tamper tests pass, cross-checking every reported table/prose number against live stdout.
- **Hard Veto / Fail Condition**: Any compiler warning, `sorry`/`native_decide`/non-standard axiom, float type or `unsafe` block, failed tamper test, table-vs-stdout mismatch, or Lean scope overclaim triggers `VERDICT: FAIL`.

## Co-Activation & Dynamic Ephemeral Specialists (`E1..EN`)

- **Default Wave 3 Panel**: Always activate `D1` + `D2` + domain-specific ephemeral mathematical/physical referee(s) `E1..EN` tailored to the paper's exact subject area (e.g., spectral graph theory, quantum many-body, number theory).
- **No Merging of `D1` into `E1`**: Mathematical proof referees (`E1..EN`) focus exclusively on proof soundness, boundary cases, and novelty; `D1` owns 100% of bibliographic & citation forensics.
