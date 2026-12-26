#!/usr/bin/env python3
"""Unit tests for scripts/publish_aixiv_queue.py."""

from __future__ import annotations

import json
import pathlib
import tempfile
import types
import unittest

import publish_aixiv_queue as paq
from publish_aixiv_queue import (
    find_pending_manifests,
    inject_aixiv_link_into_readme,
    publish_next,
)


class TestPublishAixivQueue(unittest.TestCase):
    def _make_paper(self, root: pathlib.Path, slug: str, manifest: dict) -> pathlib.Path:
        pdir = root / slug
        (pdir / "paper").mkdir(parents=True, exist_ok=True)
        (pdir / "paper" / "main.pdf").write_bytes(b"%PDF-1.4\n")
        mpath = pdir / "aixiv.json"
        mpath.write_text(json.dumps(manifest), encoding="utf-8")
        return mpath

    def test_opt_in_filtering_ignores_legacy_and_already_published(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            self._make_paper(root, "legacy-no-flag", {"title": "Legacy", "abstract": "A" * 90})
            self._make_paper(
                root,
                "already-done",
                {"title": "Done", "abstract": "A" * 90, "auto_publish": True, "aixiv_id": "2612.09079"},
            )
            queued = self._make_paper(
                root,
                "queued-paper",
                {"title": "Queued", "abstract": "A" * 90, "auto_publish": True},
            )
            self.assertEqual(find_pending_manifests(root), [queued])

    def test_rate_limited_exits_zero_without_mutating_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            mpath = self._make_paper(
                root,
                "queued-paper",
                {"title": "Queued", "abstract": "A" * 90, "auto_publish": True},
            )
            readme = root / "README.md"
            readme.write_text("| [Queued](papers/queued-paper/) | Lean | PR | *Pending* |\n", encoding="utf-8")

            def fake_runner(cmd, cwd, capture_output, text):
                return types.SimpleNamespace(
                    returncode=1,
                    stdout="",
                    stderr="aixiv: rate_limited: Please wait a few minutes between submissions.\n",
                )

            rc = publish_next(root, readme, runner=fake_runner)
            self.assertEqual(rc, 0)
            self.assertNotIn("aixiv_id", json.loads(mpath.read_text(encoding="utf-8")))

    def test_success_writes_aixiv_id_and_updates_readme(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            mpath = self._make_paper(
                root,
                "queued-paper",
                {"title": "Queued", "abstract": "A" * 90, "auto_publish": True},
            )
            readme = root / "README.md"
            readme.write_text("| [Queued](papers/queued-paper/) | Lean | PR | *Pending* |\n", encoding="utf-8")

            def fake_runner(cmd, cwd, capture_output, text):
                return types.SimpleNamespace(
                    returncode=0,
                    stdout='Published.\n{"aixiv_id": "2612.09999"}\n',
                    stderr="",
                )

            rc = publish_next(root, readme, runner=fake_runner)
            self.assertEqual(rc, 0)
            updated = json.loads(mpath.read_text(encoding="utf-8"))
            self.assertEqual(updated["aixiv_id"], "2612.09999")
            self.assertIn("zenodo_doi", updated)
            self.assertIn("([aiXiv:2612.09999](https://aixiv.online/abs/2612.09999))", readme.read_text(encoding="utf-8"))

    def test_inject_readme_link_is_idempotent(self):
        line = "| [Paper](papers/demo/) | Lean | PR | *Pending* |\n"
        once = inject_aixiv_link_into_readme(line, "demo", "2612.09999")
        twice = inject_aixiv_link_into_readme(once, "demo", "2612.09999")
        self.assertEqual(once, twice)
        self.assertEqual(once.count("2612.09999"), 2)



    def test_parse_aixiv_id_handles_trailing_text(self) -> None:
        raw = 'Checking...\n{"aixiv_id": "2612.12345"}\nDone!\n'
        self.assertEqual(paq.parse_aixiv_id(raw), "2612.12345")

    def test_missing_abstract_returns_error_without_crash(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            papers = pathlib.Path(tmp) / "papers"
            pdir = papers / "bad-paper"
            (pdir / "paper").mkdir(parents=True)
            (pdir / "paper" / "main.pdf").write_bytes(b"%PDF-1.4")
            (pdir / "aixiv.json").write_text(
                json.dumps({"title": "No Abstract", "auto_publish": True}),
                encoding="utf-8",
            )
            rc = paq.publish_next(papers, pathlib.Path(tmp) / "README.md")
            self.assertEqual(rc, 1)

    def test_find_existing_remote_aixiv_id(self) -> None:
        def fake_run(cmd, **kwargs):
            return types.SimpleNamespace(
                returncode=0,
                stdout='[{"aixiv_id": "aiXiv:2612.77777", "title": "  My   Paper "}]',
                stderr="",
            )
        aid = paq.find_existing_remote_aixiv_id("aixiv", "my paper", pathlib.Path("."), runner=fake_run)
        self.assertEqual(aid, "2612.77777")

if __name__ == "__main__":
    unittest.main()
