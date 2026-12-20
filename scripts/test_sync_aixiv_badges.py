#!/usr/bin/env python3
"""Contract-driven unit tests for scripts/sync_aixiv_badges.py."""

from __future__ import annotations

import unittest

from sync_aixiv_badges import (
    END_MARKER,
    START_MARKER,
    format_badge,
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
