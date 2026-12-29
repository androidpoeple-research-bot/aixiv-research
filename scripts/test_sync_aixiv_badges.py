#!/usr/bin/env python3
"""Contract-driven unit tests for scripts/sync_aixiv_badges.py."""

from __future__ import annotations

import unittest

from sync_aixiv_badges import (
    END_MARKER,
    START_MARKER,
    format_badge,
    format_zenodo_badge,
    render_badges_block,
    update_readme_content,
)


class TestSyncAixivBadges(unittest.TestCase):
    def test_listed_badge_is_green(self):
        badge = format_badge("2612.07486", listed=True)
        self.assertIn("2ea44f", badge)
        self.assertIn("https://aixiv.online/abs/2612.07486", badge)
        self.assertNotIn("checking", badge)

    def test_checking_badge_is_amber_and_hidden_when_listed_only(self):
        badge = format_badge("2612.07486", listed=False, listed_only=False)
        self.assertIn("d97706", badge)
        self.assertIn("checking", badge)
        self.assertIsNone(format_badge("2612.07486", listed=False, listed_only=True))

    def test_zenodo_badge_formatting(self):
        self.assertIsNone(format_zenodo_badge(""))
        z_badge = format_zenodo_badge("10.5281/zenodo.25470295")
        self.assertIn("https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25470295-007ec6?style=flat-square", z_badge)
        self.assertIn("https://doi.org/10.5281/zenodo.25470295", z_badge)

    def test_badges_block_is_collapsed_by_default_and_counts_dois(self):
        block = render_badges_block([
            {"aixiv_id": "2612.07486", "listed": True, "zenodo_doi": "10.5281/zenodo.99999999"},
            {"aixiv_id": "2612.07499", "listed": False, "zenodo_doi": ""},
        ])
        self.assertIn("<details>", block)
        self.assertNotIn("<details open", block)
        self.assertIn("2 aiXiv · 1 listed · 1 DOIs", block)
        self.assertIn("https://doi.org/10.5281/zenodo.99999999", block)

    def test_update_readme_inserts_at_top_and_is_idempotent(self):
        original = "# Title\n\nBody text.\n"
        block1 = render_badges_block([{"aixiv_id": "2612.07486", "listed": False}])
        updated1 = update_readme_content(original, block1)
        self.assertTrue(updated1.startswith(START_MARKER))
        self.assertIn("# Title", updated1)

        # Idempotent re-application
        self.assertEqual(update_readme_content(updated1, block1), updated1)

        # Transition from checking -> listed replaces cleanly in place
        block2 = render_badges_block([{"aixiv_id": "2612.07486", "listed": True}])
        updated2 = update_readme_content(updated1, block2)
        self.assertEqual(updated2.count(START_MARKER), 1)
        self.assertEqual(updated2.count(END_MARKER), 1)
        self.assertIn("2ea44f", updated2)
        self.assertNotIn("checking", updated2)


if __name__ == "__main__":
    unittest.main()
