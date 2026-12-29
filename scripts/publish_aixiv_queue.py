#!/usr/bin/env python3
"""Publish at most one queued, opt-in paper (`auto_publish: true`) to aiXiv per run.

Zero external dependencies (Python 3 stdlib only).
Designed for GitHub Actions (`publish-aixiv-queue.yml`) running on `main` push
and every 15 minutes to drain queued papers cleanly past aiXiv's ~12-minute
per-submission cooldown:
  - Only considers `papers/*/aixiv.json` where `auto_publish` is strictly `True`
    and `aixiv_id` is absent/empty (legacy papers are never touched).
  - Publishes at most ONE paper per run via `aixiv publish --yes --no-sessions --json`.
  - On `rate_limited`: exits 0 gracefully so the next 15-minute cron retries.
  - On success: writes `aixiv_id` back to `aixiv.json`, injects the aiXiv link
    into `README.md` (if matching row exists), and leaves badge syncing to
    `scripts/sync_aixiv_badges.py`.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys
from typing import Any

DEFAULT_REPO_URL = "https://github.com/androidpoeple-research-bot/aixiv-research"


def find_pending_manifests(papers_dir: pathlib.Path) -> list[pathlib.Path]:
    """Return sorted `papers/*/aixiv.json` paths opted into `auto_publish` with no `aixiv_id`."""
    pending: list[pathlib.Path] = []
    if not papers_dir.exists():
        return pending
    for path in sorted(papers_dir.glob("*/aixiv.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        if data.get("auto_publish") is True and not str(data.get("aixiv_id") or "").strip():
            pending.append(path)
    return pending


def resolve_pdf_path(paper_dir: pathlib.Path) -> pathlib.Path | None:
    """Locate the compiled main PDF for a paper directory."""
    for candidate in (paper_dir / "paper" / "main.pdf", paper_dir / "main.pdf"):
        if candidate.exists():
            return candidate.resolve()
    return None


def build_publish_cmd(
    aixiv_bin: str,
    pdf_path: pathlib.Path,
    manifest: dict[str, Any],
    repo_url: str,
) -> list[str]:
    """Construct the non-interactive `aixiv publish` command."""
    authors = manifest.get("authors", ["MingKai Su"])
    authors_str = ", ".join(str(a) for a in authors) if isinstance(authors, list) else str(authors)
    title = str(manifest.get("title") or "").strip()
    abstract = str(manifest.get("abstract") or "").strip()
    if not title or not abstract:
        raise ValueError("aixiv.json must contain non-empty 'title' and 'abstract' before publishing")
    cmd = [
        aixiv_bin,
        "publish",
        str(pdf_path),
        "--title",
        title,
        "--authors",
        authors_str,
        "--abstract",
        abstract,
        "--category",
        str(manifest.get("category", "math.CO")),
        "--ai-contribution",
        str(manifest.get("ai_contribution", "ai-assisted")),
        "--ai-models",
        str(manifest.get("ai_models", "Gemini, Lean 4.37.1, rustc")),
        "--repo",
        str(manifest.get("repo") or repo_url),
        "--no-sessions",
        "--yes",
        "--json",
    ]
    ai_stmt = str(manifest.get("ai_statement") or "").strip()
    if ai_stmt:
        cmd.extend(["--ai-statement", ai_stmt])
    return cmd


def inject_aixiv_link_into_readme(readme_text: str, slug: str, aixiv_id: str) -> str:
    """Append `([aiXiv:<id>](...))` next to the paper's folder link in README.md if absent."""
    link_token = f"(papers/{slug}/)"
    aixiv_md = f"([aiXiv:{aixiv_id}](https://aixiv.online/abs/{aixiv_id}))"
    if aixiv_id in readme_text or link_token not in readme_text:
        return readme_text
    pattern = re.compile(re.escape(link_token) + r"(?!\s*\(\[aiXiv:)")
    return pattern.sub(f"{link_token} {aixiv_md}", readme_text, count=1)


def _normalize_title(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip().lower()


def parse_aixiv_id(stdout: str) -> str:
    """Extract `aixiv_id` from `aixiv publish --json` stdout defensively."""
    idx = stdout.find("{")
    if idx == -1:
        return ""
    try:
        payload, _ = json.JSONDecoder().raw_decode(stdout[idx:])
    except json.JSONDecodeError:
        return ""
    if not isinstance(payload, dict):
        return ""
    return str(
        payload.get("aixiv_id")
        or payload.get("id")
        or (payload.get("paper") or {}).get("aixiv_id")
        or (payload.get("paper") or {}).get("id")
        or ""
    ).strip()


def find_existing_remote_aixiv_id(
    aixiv_bin: str,
    title: str,
    cwd: pathlib.Path,
    runner=subprocess.run,
) -> str:
    """Query `aixiv papers --json` to avoid duplicate submissions after a failed push."""
    norm_target = _normalize_title(title)
    if not norm_target:
        return ""
    try:
        proc = runner(
            [aixiv_bin, "papers", "--json"],
            cwd=str(cwd),
            capture_output=True,
            text=True,
        )
    except Exception:
        return ""
    if getattr(proc, "returncode", 1) != 0:
        return ""
    out = getattr(proc, "stdout", "") or ""
    idx = min((i for i in (out.find("["), out.find("{")) if i != -1), default=-1)
    if idx == -1:
        return ""
    try:
        payload, _ = json.JSONDecoder().raw_decode(out[idx:])
    except json.JSONDecodeError:
        return ""
    items = payload if isinstance(payload, list) else (payload.get("papers") if isinstance(payload, dict) else [])
    if not isinstance(items, list):
        return ""
    for item in items:
        if not isinstance(item, dict):
            continue
        item_title = _normalize_title(str(item.get("title") or ""))
        if item_title and item_title == norm_target:
            aid = str(item.get("aixiv_id") or item.get("id") or "").replace("aiXiv:", "").strip()
            if aid:
                return aid
    return ""


def publish_next(
    papers_dir: pathlib.Path,
    readme_path: pathlib.Path,
    aixiv_bin: str = "aixiv",
    repo_url: str = DEFAULT_REPO_URL,
    runner=subprocess.run,
) -> int:
    pending = find_pending_manifests(papers_dir)
    if not pending:
        print("[aixiv-queue] No pending auto_publish papers found.")
        return 0

    manifest_path = pending[0]
    paper_dir = manifest_path.parent
    slug = paper_dir.name
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    pdf_path = resolve_pdf_path(paper_dir)
    if pdf_path is None:
        print(f"[aixiv-queue] ERROR: No main.pdf found for {slug}", file=sys.stderr)
        return 1

    try:
        cmd = build_publish_cmd(aixiv_bin, pdf_path, manifest, repo_url)
    except ValueError as exc:
        print(f"[aixiv-queue] ERROR invalid manifest for {slug}: {exc}", file=sys.stderr)
        return 1

    aixiv_id = ""
    if runner is subprocess.run:
        aixiv_id = find_existing_remote_aixiv_id(
            aixiv_bin, str(manifest.get("title") or ""), paper_dir.resolve(), runner=runner
        )
        if aixiv_id:
            print(f"[aixiv-queue] Found existing remote submission for {slug} -> aiXiv:{aixiv_id}; backfilling.")

    if not aixiv_id:
        print(f"[aixiv-queue] Publishing {slug} ({len(pending)} queued)...")
        proc = runner(cmd, cwd=str(paper_dir.resolve()), capture_output=True, text=True)
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        if proc.returncode != 0:
            if "rate_limited" in combined:
                print(f"[aixiv-queue] Rate-limited on {slug}; will retry on next scheduled tick.")
                return 0
            print(
                f"[aixiv-queue] ERROR publishing {slug} (rc={proc.returncode}):\n{combined}",
                file=sys.stderr,
            )
            return proc.returncode

        aixiv_id = parse_aixiv_id(proc.stdout or "")
        if not aixiv_id:
            print(
                f"[aixiv-queue] ERROR: Could not parse aixiv_id from output:\n{proc.stdout}",
                file=sys.stderr,
            )
            return 1

    manifest["aixiv_id"] = aixiv_id
    manifest.setdefault("zenodo_doi", None)
    manifest["repo"] = str(manifest.get("repo") or repo_url)
    manifest_path.write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(f"[aixiv-queue] Published {slug} -> aiXiv:{aixiv_id}")

    if readme_path.exists():
        old_readme = readme_path.read_text(encoding="utf-8")
        new_readme = inject_aixiv_link_into_readme(old_readme, slug, aixiv_id)
        if new_readme != old_readme:
            readme_path.write_text(new_readme, encoding="utf-8")
            print(f"[aixiv-queue] Updated {readme_path} with aiXiv:{aixiv_id}.")

    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Publish next queued auto_publish paper to aiXiv")
    parser.add_argument("--papers-dir", default="papers")
    parser.add_argument("--readme", default="README.md")
    parser.add_argument("--aixiv-bin", default="aixiv")
    parser.add_argument("--repo-url", default=DEFAULT_REPO_URL)
    args = parser.parse_args(argv)
    return publish_next(
        pathlib.Path(args.papers_dir),
        pathlib.Path(args.readme),
        aixiv_bin=args.aixiv_bin,
        repo_url=args.repo_url,
    )


if __name__ == "__main__":
    sys.exit(main())
