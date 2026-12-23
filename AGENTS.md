# AGENTS.md — Research Factory Governance (`aixiv-research`)

This repository applies the mechanical-gate + Sans-I/O Domino auto-merge governance paradigm to autonomous theoretical physics and mathematics research.

## Core Invariants
1. **Mechanical Gates Before Merge**: Every paper under `papers/YYYY-MM-<slug>/` is automatically discovered and verified by `.github/workflows/verify-research-papers.yml`:
   - **Pure-Kernel Lean 4** (`papers/*/lean/*.lean`): `0 sorry`, `0 native_decide`, `0 custom axioms`.
   - **Zero-Float Rust** (`papers/*/rust/*.rs`): `#![forbid(unsafe_code)]`, zero `f32`/`f64`, `-D warnings`, plus adversarial negative tamper tests.
2. **Sans-I/O Auto-Merge (`pr-auto-merge.yml`)**:
   - Trusted research PRs (`androidpoeple-research-bot` / `androidpeople`) that pass all checks, are non-Draft, have no blocking labels (`human:architecture`, `status:blocked`, `do-not-merge`), and have no open `Blocked by #N` issues are automatically squash-merged.
   - Any PR touching `.github/` or `scripts/` is **fail-closed** and requires the explicit `governance:approved` label so a research PR can never silently weaken its own verification gates.
3. **Zero-Prompt Overnight Boundary**:
   - Unattended overnight waves stay strictly local-only; external pushes and live `aixiv publish` happen only via daytime owner-approved batch execution (or via auto-merge once pushed to a verified PR).
4. **Dual-Gauntlet Zenodo DOI Minting Gate & Reserved DOI Slot**:
   - Passing internal verification + Doc Tavern v5.0 blind audit (**Gate 1**) unlocks `aixiv publish`.
   - Passing aiXiv's external automated check (`listed: true`) **and** resolving all substantive aiXiv review/audit feedback (**Gate 2**) is the mandatory precondition to mint an archival Zenodo DOI via `zenodo-cli` (**Gate 3**).
   - Every `papers/<slug>/aixiv.json` must reserve `"zenodo_doi": null` until minted, and every `README.md` entry (inside the default-collapsed Papers Index `<details>` drawer) must include the dedicated **Zenodo DOI** column (`*Pending aiXiv review*` -> minted DOI badge/link).
