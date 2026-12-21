# Wave 1 Deduplication & 3-Candidate Screening Log

- **Date**: 2026-12-21 (`+08:00`)
- **Account**: `androidpeople` (`aixiv whoami` verified `can publish`, 9 published papers)
- **Repository Baseline**: `origin/main` (`2612.07499` published; `.night-relay/RELAY_STATE.json` on `origin/main` was `PUBLISHED`, so fresh Wave 1 scouting executed)

## 1. aiXiv Deduplication Check

| Query | Indexed Pool / Result | Overlap with Target |
| :--- | :--- | :--- |
| `aixiv search "sunflower"` | 17,445 indexed results scanned | **0 hits** on `arXiv:2612.27023v1` or Coloring Channel Uniform Sunflower |
| `aixiv search "coloring channel"` | Scanned live catalog | **0 hits** on Bariffi–Cohen–Wachter-Zeh–Yaakobi or Conjecture VII.14 |

## 2. Three-Candidate 3D Ideation & Rust-First Screening

| Candidate | Core Proposition & Source | Zero-Float Rust Probe Outcome & Decision |
| :--- | :--- | :--- |
| **Candidate 1 (WINNER)** | **Coloring Channel Uniform Sunflower Conjecture ($t=4, \forall c \ge 2$ + $t=5,6$ frontiers)** — `arXiv:2612.27023v1`, Conjecture VII.14 (`https://arxiv.org/html/2612.27023v1`) | Exhaustively certified $t=4, c=11\dots 20$ (`37.4s`), $t=5, c=5\dots 7$ (`<0.9s`), $t=6, c=3$ (`14ms`, 1,074 certs). Proved 3/4 pillars of $t=4, \forall c \ge 2$; Pillar 4 closed 2.5M leaves with 0 atomic failures. **Selected + Referee PASS**. |
| **Candidate 2 (RUNNER-UP / PARKED)** | **Half-Duplex Adversarial Communication Fooling-Set Obstructions** — `arXiv:2612.14026v1`, Open Question 2 (`https://arxiv.org/html/2612.14026v1`) | Proved 4 exact structural barriers ($M(2)=5$, $d=3$ non-adaptive ceiling 10, Prop 3 66/66 Horn collapse, $(\mathbb{Z}_2\times\mathbb{Z}_2)^2$ 2-round collapse). Saved to persistent memory as backup barrier paper; ranked #2 below Candidate 1's infinite-family resolution. |
| **Candidate 3 (REJECTED)** | **Erdős–Gyárfás (#64) Gadget Blow-Ups** — `https://erdosproblemaday.com/day/64-tusar-72-vertex-graph-no-4-8-16-cycles-checked` | Disproved gadget strategy via Contiguous-Interval Stretch $\ge 2$ pigeonhole obstruction in Rust probe. **Eliminated**. |

> Note (Wave 3 audit reconciliation): The timings and leaf counts above reflect initial Wave 1 screening probes prior to the final refactored Wave 3 zero-float certificates (`rust/pillar4_verifier.rs` and `rust/finite_frontier_verifier.rs`), which are recorded verbatim in `PROBE_DATA.md` and Table 1 of `paper/main.tex`.
