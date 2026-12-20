#!/usr/bin/env python3
"""Sync aiXiv preprint badges into the top of README.md.

Zero external dependencies (Python 3 stdlib only).
Scans `papers/*/aixiv.json`, queries the public aiXiv API
(`https://aixiv.online/api/v1/papers/<id>`), and idempotently updates the
`<!-- AIXIV-BADGES:START --> ... <!-- AIXIV-BADGES:END -->` block at the top
of README.md:
  - Listed papers (`listed: true`) receive a bright-green badge:
      [![aiXiv:2612.07486](https://img.shields.io/badge/aiXiv-2612.07486-2ea44f?style=flat-square)](https://aixiv.online/abs/2612.07486)
  - Papers still under automated check (`listed: false`) receive an amber
    `checking` badge and automatically flip to green once listed.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
import urllib.error
import urllib.parse
import urllib.request
from typing import Any

START_MARKER = "<!-- AIXIV-BADGES:START -->"
END_MARKER = "<!-- AIXIV-BADGES:END -->"
USER_AGENT = "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"


def load_paper_manifests(papers_dir: pathlib.Path) -> list[dict[str, Any]]:
    """Discover all papers/*/aixiv.json manifests sorted newest-first."""
    manifests: list[dict[str, Any]] = []
    if not papers_dir.exists():
        return manifests
    for path in sorted(papers_dir.glob("*/aixiv.json"), reverse=True):
        data = json.loads(path.read_text(encoding="utf-8"))
        aixiv_id = str(data.get("aixiv_id") or "").strip()
        if aixiv_id:
            data["_manifest_path"] = str(path)
            manifests.append(data)
    return manifests


def fetch_aixiv_status(aixiv_id: str, timeout: int = 15) -> dict[str, Any]:
    """Query public aiXiv API for listing status (no secret token required)."""
    url = f"https://aixiv.online/api/v1/papers/{urllib.parse.quote(aixiv_id, safe='')}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError) as exc:
        return {"aixiv_id": aixiv_id, "listed": False, "error": str(exc)}


def format_badge(aixiv_id: str, listed: bool, listed_only: bool = False) -> str | None:
    """Format a shields.io markdown badge for a single aiXiv paper."""
    if listed_only and not listed:
        return None
    abs_url = f"https://aixiv.online/abs/{aixiv_id}"
    safe_id = urllib.parse.quote(aixiv_id.replace("-", "--"), safe="")
    if listed:
        badge_url = f"https://img.shields.io/badge/aiXiv-{safe_id}-2ea44f?style=flat-square"
        alt = f"aiXiv:{aixiv_id}"
    else:
        badge_url = f"https://img.shields.io/badge/aiXiv-{safe_id}%20(checking)-d97706?style=flat-square"
        alt = f"aiXiv:{aixiv_id} (checking)"
    return f"[![{alt}]({badge_url})]({abs_url})"


def render_badges_block(records: list[dict[str, Any]], listed_only: bool = False) -> str:
    """Render the full marker-bounded badge block for README.md."""
    badges: list[str] = []
    for rec in records:
        aixiv_id = str(rec.get("aixiv_id") or "").strip()
        if not aixiv_id:
            continue
        badge = format_badge(aixiv_id, bool(rec.get("listed")), listed_only=listed_only)
        if badge:
            badges.append(badge)
    if badges:
        return f"{START_MARKER}\n" + " ".join(badges) + f"\n{END_MARKER}"
    return f"{START_MARKER}\n{END_MARKER}"


def update_readme_content(readme_text: str, block: str) -> str:
    """Insert or replace the badge block right at the top of README.md."""
    if START_MARKER in readme_text and END_MARKER in readme_text:
        start_idx = readme_text.index(START_MARKER)
        end_idx = readme_text.index(END_MARKER) + len(END_MARKER)
        return readme_text[:start_idx] + block + readme_text[end_idx:]
    return block + "\n\n" + readme_text.lstrip("\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Sync aiXiv badges into README.md")
    parser.add_argument("--papers-dir", default="papers")
    parser.add_argument("--readme", default="README.md")
    parser.add_argument("--listed-only", action="store_true", help="Only render badges once listed=true")
    args = parser.parse_args(argv)

    manifests = load_paper_manifests(pathlib.Path(args.papers_dir))
    records: list[dict[str, Any]] = []
    for m in manifests:
        aid = str(m["aixiv_id"])
        status = fetch_aixiv_status(aid)
        records.append({
            "aixiv_id": aid,
            "listed": bool(status.get("listed")),
            "error": status.get("error"),
        })
        print(f"[aixiv-badge] {aid}: listed={bool(status.get('listed'))}")

    readme_path = pathlib.Path(args.readme)
    old_text = readme_path.read_text(encoding="utf-8")
    new_text = update_readme_content(old_text, render_badges_block(records, listed_only=args.listed_only))
    if new_text != old_text:
        readme_path.write_text(new_text, encoding="utf-8")
        print(f"Updated {readme_path}.")
    else:
        print(f"No changes needed in {readme_path}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
