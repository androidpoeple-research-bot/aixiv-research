#!/usr/bin/env python3
"""Unit tests for bilingual PR governance, license consistency, and protected paths."""

from __future__ import annotations

import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import audit_license_consistency as lic_audit
import publish_license_release as lic_rel
import research_auto_merge_policy as policy
import verify_pr_governance as pr_gov


class TestBilingualPRGovernance(unittest.TestCase):
    VALID_BODY = (
        "<details>\n"
        "<summary>简体中文</summary>\n\n"
        "升级许可证并补全双语 PR 治理门禁。\n\n"
        "</details>\n\n"
        "## Summary\n\n"
        "- Add bilingual PR governance gate.\n\n"
        "## Verification\n\n"
        "- [x] `python3 -m unittest discover -s scripts -p 'test_*.py'`\n"
    )

    def test_valid_pr_passes(self) -> None:
        errs = pr_gov.validate_pr("chore(ci): add bilingual PR gate", self.VALID_BODY)
        self.assertEqual(errs, [])

    def test_non_conventional_title_rejected(self) -> None:
        errs = pr_gov.validate_pr("Update license", self.VALID_BODY)
        self.assertTrue(any("Conventional Commits" in e for e in errs))

    def test_missing_chinese_details_rejected(self) -> None:
        body = "## Summary\n\n- English only\n\n## Verification\n\n- [x] Done\n"
        errs = pr_gov.validate_pr("docs(readme): update links", body)
        self.assertTrue(any("简体中文" in e for e in errs))

    def test_comment_only_chinese_details_rejected(self) -> None:
        body = (
            "<details>\n<summary>简体中文</summary>\n<!-- 占位符 -->\n</details>\n\n"
            "## Summary\n\n- English\n\n## Verification\n\n- [x] Done\n"
        )
        errs = pr_gov.validate_pr("docs(readme): update links", body)
        self.assertTrue(any("non-empty Chinese summary" in e for e in errs))

    def test_missing_verification_rejected(self) -> None:
        body = (
            "<details>\n<summary>简体中文</summary>\n中文说明。\n</details>\n\n"
            "## Summary\n\n- English\n"
        )
        errs = pr_gov.validate_pr("fix(ci): patch workflow", body)
        self.assertTrue(any("Verification" in e for e in errs))

    def test_dependabot_bypassed(self) -> None:
        errs = pr_gov.validate_pr("Bump actions/checkout", "Auto bump", author="dependabot[bot]")
        self.assertEqual(errs, [])


class TestLicenseConsistencyAndProtectedPaths(unittest.TestCase):
    def test_live_repo_license_passes(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        version, errs = lic_audit.audit_repo(repo_root)
        self.assertEqual(errs, [])
        self.assertRegex(version, r"^\d{4}-\d{2}-\d{2}$")

    def test_detects_missing_anchor_and_version_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "docs" / "license").mkdir(parents=True)
            (root / "LICENSE.md").write_text(
                "SPDX-License-Identifier: LicenseRef-Open-Ladder-2026-12-26\n",
                encoding="utf-8",
            )
            (root / "README.md").write_text("LicenseRef-Open-Ladder-2.0\n", encoding="utf-8")
            (root / "docs" / "license" / "OpenLadderDeontic.lean").write_text(
                "namespace OpenLadderFormal20\n",
                encoding="utf-8",
            )
            _, errs = lic_audit.audit_repo(root)
            self.assertTrue(any("README.md" in e for e in errs))
            self.assertTrue(any("OpenLadderFormal20261226" in e for e in errs))
            self.assertTrue(any("condition precedent" in e for e in errs))

    def test_license_paths_are_protected_in_auto_merge_policy(self) -> None:
        touched = policy.touches_protected_paths([
            {"path": "LICENSE.md"},
            {"path": "docs/license/OpenLadderDeontic.lean"},
            {"path": "papers/2026-12-demo/aixiv.json"},
        ])
        self.assertEqual(touched, ["LICENSE.md", "docs/license/OpenLadderDeontic.lean"])

    def test_release_notes_are_bilingual(self) -> None:
        notes = lic_rel.render_release_notes("2026-12-26")
        self.assertIn("<summary>简体中文</summary>", notes)
        self.assertIn("LicenseRef-Open-Ladder-2026-12-26", notes)


if __name__ == "__main__":
    unittest.main()
