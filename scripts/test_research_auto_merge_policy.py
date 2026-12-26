#!/usr/bin/env python3
"""Contract-driven unit tests for scripts/research_auto_merge_policy.py."""

from __future__ import annotations

import unittest

from research_auto_merge_policy import (
    evaluate_pr,
    extract_blocker_refs,
    is_clean_ready,
)


def make_pr(**overrides):
    base = {
        "number": 42,
        "isDraft": False,
        "isCrossRepository": False,
        "author": {"login": "androidpoeple-research-bot"},
        "labels": [],
        "files": [{"path": "papers/2026-12-demo/paper/main.tex"}],
        "autoMergeRequest": None,
        "body": "Summary of verified research paper.",
        "statusCheckRollup": [
            {"__typename": "CheckRun", "name": "Lean 4 Pure-Kernel", "status": "COMPLETED", "conclusion": "SUCCESS"},
            {"__typename": "CheckRun", "name": "Rust Zero-Float", "status": "COMPLETED", "conclusion": "SUCCESS"},
        ],
    }
    base.update(overrides)
    return base


class TestResearchAutoMergePolicy(unittest.TestCase):
    def test_eligible_research_pr_enables_auto_merge(self):
        res = evaluate_pr(make_pr())
        self.assertEqual(res["action"], "enable")
        self.assertTrue(res["eligible"])

    def test_already_enabled_pr_is_noop(self):
        res = evaluate_pr(make_pr(autoMergeRequest={"enabledAt": "2026-12-20T00:00:00Z"}))
        self.assertEqual(res["action"], "noop")
        self.assertTrue(res["eligible"])

    def test_draft_pr_disables_if_enabled(self):
        res = evaluate_pr(make_pr(isDraft=True, autoMergeRequest={"enabledAt": "2026-12-20T00:00:00Z"}))
        self.assertEqual(res["action"], "disable")
        self.assertIn("is_draft", res["reasons"])

    def test_cross_repo_fork_and_untrusted_author_rejected(self):
        res = evaluate_pr(make_pr(isCrossRepository=True, author={"login": "random-user"}))
        self.assertEqual(res["action"], "noop")
        self.assertFalse(res["eligible"])
        self.assertIn("cross_repository_fork", res["reasons"])
        self.assertTrue(any(r.startswith("untrusted_author:") for r in res["reasons"]))

    def test_blocking_labels_revoke_auto_merge(self):
        res = evaluate_pr(make_pr(
            labels=[{"name": "human:architecture"}],
            autoMergeRequest={"enabledAt": "2026-12-20T00:00:00Z"},
        ))
        self.assertEqual(res["action"], "disable")
        self.assertTrue(any("human:architecture" in r for r in res["reasons"]))

    def test_protected_governance_paths_require_approval_label(self):
        pr = make_pr(files=[{"path": ".github/workflows/verify-research-papers.yml"}])
        denied = evaluate_pr(pr)
        self.assertFalse(denied["eligible"])
        self.assertTrue(any(r.startswith("protected_paths_without_governance_approval:") for r in denied["reasons"]))

        approved = evaluate_pr(make_pr(
            files=[{"path": ".github/workflows/verify-research-papers.yml"}],
            labels=[{"name": "governance:approved"}],
        ))
        self.assertTrue(approved["eligible"])
        self.assertEqual(approved["action"], "enable")

    def test_blocker_extraction_and_open_blocker_gate(self):
        refs = extract_blocker_refs("Blocked by #12 and blocked by #7 (dup blocked by #12)")
        self.assertEqual(refs, [7, 12])
        res = evaluate_pr(make_pr(), open_blockers=[7])
        self.assertFalse(res["eligible"])
        self.assertIn("open_blockers:7", res["reasons"])

    def test_clean_ready_rejects_empty_or_pending_checks(self):
        ok, _ = is_clean_ready(make_pr())
        self.assertTrue(ok)

        empty_ok, reason = is_clean_ready(make_pr(statusCheckRollup=[]))
        self.assertFalse(empty_ok)
        self.assertEqual(reason, "empty_status_checks")

        pending_ok, reason2 = is_clean_ready(make_pr(statusCheckRollup=[
            {"__typename": "CheckRun", "name": "Lean 4 Pure-Kernel", "status": "IN_PROGRESS", "conclusion": ""},
        ]))
        self.assertFalse(pending_ok)
        self.assertEqual(reason2, "non_green_check:Lean 4 Pure-Kernel")



    def test_skipped_mandatory_check_rejected_and_truncated_files_fail_closed(self) -> None:
        pr = {
            "isDraft": False,
            "isCrossRepository": False,
            "author": {"login": "androidpoeple-research-bot"},
            "labels": [],
            "changedFiles": 105,
            "files": [{"path": "papers/demo/main.tex"}],
            "autoMergeRequest": None,
            "statusCheckRollup": [
                {"__typename": "CheckRun", "name": "Governance Policy & Lean Import Audit", "status": "COMPLETED", "conclusion": "SKIPPED"},
            ],
        }
        ok, reason = is_clean_ready(pr)
        self.assertFalse(ok)
        self.assertIn("non_green_check", reason)
        decision = evaluate_pr(pr)
        self.assertFalse(decision["eligible"])
        self.assertTrue(any("truncated_files_list" in r for r in decision["reasons"]))

if __name__ == "__main__":
    unittest.main()
