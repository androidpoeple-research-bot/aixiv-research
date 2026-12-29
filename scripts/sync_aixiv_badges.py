#!/usr/bin/env python3
"""Sync aiXiv preprint and Zenodo archival DOI badges into README.md.

Zero external dependencies (Python 3 stdlib only).
Scans `papers/*/aixiv.json`, queries the public aiXiv API
(`https://aixiv.online/api/v1/papers/<id>`), and idempotently updates the
`<!-- AIXIV-BADGES:START --> ... <!-- AIXIV-BADGES:END -->` block at the top
of README.md inside a default-collapsed `<details>` drawer so the badge wall
stays compact as the paper catalog grows:
  - Listed papers (`listed: true`) receive a bright-green badge.
  - Papers still under automated check (`listed: false`) receive an amber
    `checking` badge and automatically flip to green once listed.
  - Papers that have passed both internal Tavern v5 review and aiXiv review
    and minted a Zenodo DOI (`"zenodo_doi": "10.5281/zenodo.<id>"`) also
    receive an archival Zenodo DOI badge inside the collapsed drawer.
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
        aixiv_id = str(data.get("aixiv_id") or "").replace("aiXiv:", "").strip()
        if aixiv_id:
            data["aixiv_id"] = aixiv_id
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


def format_zenodo_badge(zenodo_doi: str) -> str | None:
    """Format a reliable shields.io flat-square Zenodo DOI badge."""
    doi = zenodo_doi.strip()
    if not doi:
        return None
    safe_doi = urllib.parse.quote(doi.replace("-", "--"), safe="")
    badge_url = f"https://img.shields.io/badge/DOI-{safe_doi}-007ec6?style=flat-square"
    return f"[![DOI:{doi}]({badge_url})](https://doi.org/{doi})"


def render_badges_block(records: list[dict[str, Any]], listed_only: bool = False) -> str:
    """Render the marker-bounded, default-collapsed `<details>` badge drawer."""
    aixiv_badges: list[str] = []
    doi_badges: list[str] = []
    listed_count = 0

    aixiv_items: list[tuple[str, str, bool]] = []
    doi_items: list[tuple[int, str, str]] = []

    for rec in records:
        aixiv_id = str(rec.get("aixiv_id") or "").strip()
        if aixiv_id:
            is_listed = bool(rec.get("listed"))
            badge = format_badge(aixiv_id, is_listed, listed_only=listed_only)
            if badge:
                aixiv_items.append((aixiv_id, badge, is_listed))
        zenodo_doi = str(rec.get("zenodo_doi") or "").strip()
        if zenodo_doi:
            z_badge = format_zenodo_badge(zenodo_doi)
            if z_badge:
                tail = zenodo_doi.rsplit(".", 1)[-1]
                num = int(tail) if tail.isdigit() else 0
                doi_items.append((num, zenodo_doi, z_badge))

    aixiv_items.sort(key=lambda x: x[0], reverse=True)
    doi_items.sort(key=lambda x: (x[0], x[1]), reverse=True)

    for _, badge, is_listed in aixiv_items:
        aixiv_badges.append(badge)
        if is_listed:
            listed_count += 1
    doi_badges = [b for _, _, b in doi_items]

    if not aixiv_badges and not doi_badges:
        return f"{START_MARKER}\n{END_MARKER}"

    summary = (
        f"<strong>aiXiv Preprints &amp; Zenodo DOIs "
        f"({len(aixiv_badges)} aiXiv · {listed_count} listed · {len(doi_badges)} DOIs)</strong>"
        f" — click to expand"
    )
    lines = [
        START_MARKER,
        "<details>",
        f"<summary>{summary}</summary>",
        "",
    ]
    if aixiv_badges:
        lines.append("**aiXiv Preprints:** " + " ".join(aixiv_badges))
    if doi_badges:
        lines.append("")
        lines.append("**Zenodo Archival DOIs:** " + " ".join(doi_badges))
    lines.extend([
        "",
        "</details>",
        END_MARKER,
    ])
    return "\n".join(lines)


def update_readme_content(readme_text: str, block: str) -> str:
    """Insert or replace the badge block right at the top of README.md."""
    if START_MARKER in readme_text and END_MARKER in readme_text:
        start_idx = readme_text.index(START_MARKER)
        end_idx = readme_text.index(END_MARKER) + len(END_MARKER)
        return readme_text[:start_idx] + block + readme_text[end_idx:]
    return block + "\n\n" + readme_text.lstrip("\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Sync aiXiv and Zenodo DOI badges into README.md")
    parser.add_argument("--papers-dir", default="papers")
    parser.add_argument("--readme", default="README.md")
    parser.add_argument("--listed-only", action="store_true", help="Only render badges once listed=true")
    args = parser.parse_args(argv)

    readme_path = pathlib.Path(args.readme)
    old_text = readme_path.read_text(encoding="utf-8") if readme_path.exists() else ""

    manifests = load_paper_manifests(pathlib.Path(args.papers_dir))
    records: list[dict[str, Any]] = []
    for m in manifests:
        aid = str(m["aixiv_id"])
        status = fetch_aixiv_status(aid)
        is_listed = bool(status.get("listed"))
        if status.get("error"):
            prev_green = format_badge(aid, listed=True)
            if prev_green and prev_green in old_text:
                is_listed = True
                print(f"[aixiv-badge] {aid}: transient error ({status['error']}); preserving listed=True")
        records.append({
            "aixiv_id": aid,
            "listed": is_listed,
            "zenodo_doi": str(m.get("zenodo_doi") or "").strip(),
            "error": status.get("error"),
        })
        print(f"[aixiv-badge] {aid}: listed={is_listed}, zenodo_doi={m.get('zenodo_doi') or 'none'}")
    new_text = update_readme_content(old_text, render_badges_block(records, listed_only=args.listed_only))
    if new_text != old_text:
        readme_path.write_text(new_text, encoding="utf-8")
        print(f"Updated {readme_path}.")
    else:
        print(f"{readme_path} already up to date.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
