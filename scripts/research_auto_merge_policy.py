#!/usr/bin/env python3
"""Sans-I/O pure-function auto-merge policy engine for aixiv-research.

Ported from the fermix-lang software-factory governance paradigm and tailored
for autonomous mathematical/physics research repositories:
  - Zero external dependencies (Python 3 stdlib only).
  - Fail-closed on drafts, cross-repo forks, untrusted authors, blocking labels,
    unresolved `Blocked by #N` issues, and unprotected modifications to
    `.github/` or `scripts/` (which require `governance:approved`).
  - Bidirectional reconciliation (`enable` / `disable` / `noop`) plus
    `--check-clean-ready` guard against merging with empty or non-green checks.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from typing import Any

TRUSTED_AUTHORS = frozenset({
    "androidpoeple-research-bot",
    "androidpeople",
})

BLOCKING_LABELS = frozenset({
    "human:architecture",
    "status:blocked",
    "do-not-merge",
})

PROTECTED_PREFIXES = (
    ".github/",
    "scripts/",
    "LICENSE.md",
    "docs/license/",
)

GOVERNANCE_OVERRIDE_LABEL = "governance:approved"
BLOCKER_RE = re.compile(r"(?i)\bblocked\s+by\s+#(\d+)\b")


def extract_blocker_refs(body: str) -> list[int]:
    """Extract sorted unique issue/PR numbers referenced by `Blocked by #N`."""
    if not body:
        return []
    return sorted({int(m.group(1)) for m in BLOCKER_RE.finditer(body)})


def touches_protected_paths(files: list[dict[str, Any]]) -> list[str]:
    """Return any modified file paths under protected governance prefixes."""
    touched: list[str] = []
    for entry in files:
        path = str(entry.get("path") or "")
        if any(path.startswith(prefix) for prefix in PROTECTED_PREFIXES):
            touched.append(path)
    return sorted(set(touched))


OPTIONAL_SKIPPABLE_CHECKS = frozenset({
    "Targeted Community & Mathlib Lean 4 Verification (Tier B/C Diff-Scoped)",
})


def _is_check_green(check: dict[str, Any]) -> bool:
    """Return True iff a single statusCheckRollup item is completed and green.

    Only explicitly allowlisted diff-scoped checks may pass with SKIPPED;
    all mandatory checks must finish with conclusion == SUCCESS.
    """
    typename = check.get("__typename", "")
    if typename == "StatusContext":
        return str(check.get("state") or "").upper() == "SUCCESS"
    status = str(check.get("status") or "").upper()
    conclusion = str(check.get("conclusion") or "").upper()
    name = str(check.get("name") or check.get("context") or "")
    if status != "COMPLETED":
        return False
    if conclusion == "SUCCESS":
        return True
    return conclusion == "SKIPPED" and name in OPTIONAL_SKIPPABLE_CHECKS


def is_clean_ready(pr: dict[str, Any], ignore_check_names: frozenset[str] = frozenset()) -> tuple[bool, str]:
    """Verify non-empty statusCheckRollup where every non-ignored check is green."""
    rollup = pr.get("statusCheckRollup") or []
    relevant = [
        c for c in rollup
        if str(c.get("name") or c.get("context") or "") not in ignore_check_names
    ]
    if not relevant:
        return False, "empty_status_checks"
    for chk in relevant:
        if not _is_check_green(chk):
            name = chk.get("name") or chk.get("context") or "unknown"
            return False, f"non_green_check:{name}"
    return True, "all_checks_green"


def evaluate_pr(
    pr: dict[str, Any],
    open_blockers: list[int] | None = None,
) -> dict[str, Any]:
    """Pure decision function returning {action: enable|disable|noop, reasons: [...]}."""
    open_blockers = open_blockers or []
    auto_enabled = pr.get("autoMergeRequest") is not None
    reasons: list[str] = []

    if pr.get("isDraft"):
        reasons.append("is_draft")
    if pr.get("isCrossRepository"):
        reasons.append("cross_repository_fork")

    author = str((pr.get("author") or {}).get("login") or "")
    if author not in TRUSTED_AUTHORS:
        reasons.append(f"untrusted_author:{author or 'missing'}")

    labels = {str(lbl.get("name") or "") for lbl in (pr.get("labels") or [])}
    blocking = sorted(labels & BLOCKING_LABELS)
    if blocking:
        reasons.append("blocking_labels:" + ",".join(blocking))

    if open_blockers:
        reasons.append("open_blockers:" + ",".join(str(b) for b in sorted(set(open_blockers))))

    files_list = pr.get("files") or []
    changed_files = pr.get("changedFiles")
    if isinstance(changed_files, int) and changed_files > len(files_list):
        reasons.append(f"truncated_files_list:{len(files_list)}_of_{changed_files}")

    protected = touches_protected_paths(files_list)
    if protected and GOVERNANCE_OVERRIDE_LABEL not in labels:
        reasons.append("protected_paths_without_governance_approval:" + ",".join(protected))

    if reasons:
        return {
            "action": "disable" if auto_enabled else "noop",
            "eligible": False,
            "reasons": reasons,
        }

    return {
        "action": "noop" if auto_enabled else "enable",
        "eligible": True,
        "reasons": ["eligible_for_auto_merge"],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Research Factory Sans-I/O Auto-Merge Policy")
    parser.add_argument("--pr-json", required=True, help="JSON output of `gh pr view --json ...`")
    parser.add_argument("--open-blockers", default="", help="Comma-separated open blocker numbers")
    parser.add_argument("--print-blockers-only", action="store_true")
    parser.add_argument("--check-clean-ready", action="store_true")
    parser.add_argument("--ignore-check", action="append", default=["Evaluate & Reconcile Auto-Merge"])
    args = parser.parse_args(argv)

    pr = json.loads(args.pr_json)

    if args.print_blockers_only:
        refs = extract_blocker_refs(str(pr.get("body") or ""))
        if refs:
            print(" ".join(str(r) for r in refs))
        return 0

    if args.check_clean_ready:
        ok, reason = is_clean_ready(pr, frozenset(args.ignore_check))
        print(json.dumps({"clean_ready": ok, "reason": reason}))
        return 0 if ok else 1

    open_blockers = [int(x) for x in args.open_blockers.split(",") if x.strip().isdigit()]
    decision = evaluate_pr(pr, open_blockers=open_blockers)
    print(json.dumps(decision))
    return 0


if __name__ == "__main__":
    sys.exit(main())
