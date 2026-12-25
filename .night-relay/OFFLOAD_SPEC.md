# GitHub Actions Remote Compute Offload Spec — `campaign/2026-12-ar9-exact-58`

> **Overnight Guardrail (`GOV-02 §10`)**: This file was prepared locally overnight without running `git push` or `gh workflow run`. Approve and execute the commands below during daytime review.

## 1. Objective
Close the remaining **13 / 30** heavy singleton partitions of $[9]$ at `TARGET = 59` (proving $\operatorname{ar}^*(9) \le 58$, matching our pure-kernel Lean 4 verified witness `f_58` and settling Janjić–Kamčev–Tukara `arXiv:2612.30376v1` Question 6.1 at $r = 9$).

- **Already closed locally (17 / 30)**: Partitions `10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29` (`FOUND = 0`, `3,554,262` nodes total; see `papers/2026-12-ar9-exact-58/n3_local_results.txt`).
- **Remaining heavy partitions (13 / 30)**:
  - Indices: `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 18]`
  - Partitions: `[9]`, `[8,1]`, `[7,2]`, `[7,1,1]`, `[6,3]`, `[6,2,1]`, `[6,1,1,1]`, `[5,4]`, `[5,3,1]`, `[5,2,2]`, `[4,4,1]`, `[4,3,2]`, `[3,3,3]`.
- **Target Rust file**: `papers/2026-12-ar9-exact-58/code/src/main.rs` (`#![forbid(unsafe_code)]`, zero floats, zero external crates; locally verified via `python3 scripts/compute_offload_policy.py run-rust-shard`).

## 2. One-Shot Daytime Push & Dispatch Commands

Step 1 — Push the campaign branch so GitHub Actions can check it out:
```bash
git push -u origin campaign/2026-12-ar9-exact-58
```

Step 2 — Dispatch the 13-shard parallel matrix job on `compute-offload.yml` (1 shard per heavy partition, 55-minute solver budget inside a 60-minute runner timeout):
```bash
gh workflow run compute-offload.yml \
  --ref campaign/2026-12-ar9-exact-58 \
  -f mode=rust-shard \
  -f target_path=papers/2026-12-ar9-exact-58/code/src/main.rs \
  -f shards=13 \
  -f max_parallel=13 \
  -f extra_args="--target 59 --budget-secs 3300" \
  -f artifact_prefix=ar9-exact-58-n3 \
  -f timeout_minutes=60
```

Step 3 — Watch and download all shard JSON/log artifacts locally for verification and Node N4 / Wave 2 synthesis:
```bash
RUN_ID=$(gh run list --workflow compute-offload.yml --branch campaign/2026-12-ar9-exact-58 --limit 1 --json databaseId -q '.[0].databaseId')
gh run watch "$RUN_ID"
gh run download "$RUN_ID" -D "/tmp/ar9-offload-$RUN_ID"
```

## 3. Notes on Follow-Up Pruning (If Any Partition Still Exceeds 55 Minutes)
- Notice `ub_n1` currently uses the uniform `MAX_R4_EXACT_POS_R3 = 50` cap for all $|\mathcal{R}_3| \ge 1$. Plugging in an exact $k$-indexed `MAX_R4_BY_R3[k]` table (closing general non-star $|\mathcal{R}_3| \ge 2$ bounds and an exact Law-C $|\mathcal{R}_3| \le 29$ cap) will cut branch-and-bound depth by orders of magnitude if any of `[9]`, `[8,1]`, or `[7,2]` needs a second pass.
