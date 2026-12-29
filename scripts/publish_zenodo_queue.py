#!/usr/bin/env python3
"""Auto-publish at most one aiXiv-listed paper per run to Zenodo and mint its Concept DOI.

Zero external dependencies (Python 3 stdlib only).
Designed for GitHub Actions (`publish-zenodo-queue.yml`) running on `main` push
and every 30 minutes:
  - Only considers `papers/*/aixiv.json` on `main` (already past CI formal checks)
    that have a non-empty `aixiv_id`, an empty/null `zenodo_doi`, and do not
    explicitly opt out via `"auto_zenodo": false`.
  - Queries the public aiXiv API (`https://aixiv.online/api/v1/papers/<id>`)
    and requires `listed: true` before touching Zenodo.
  - Checks existing Zenodo depositions first (matching aiXiv URL or title) to
    prevent duplicate minting: if a published record already exists, backfills
    its Concept DOI instead of creating a new record.
  - Uploads compiled PDF(s), verifies Zenodo's returned MD5 checksum against
    the local file MD5 before publishing, and aborts before publish on mismatch.
  - Permanently publishes the deposition (Zenodo Concept DOI supports future
    version appending), writes `zenodo_doi` back to `papers/<slug>/aixiv.json`,
    and updates the paper's Zenodo DOI cell in `README.md`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from typing import Any, Callable

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from sync_aixiv_badges import fetch_aixiv_status  # noqa: E402

USER_AGENT = (
    "Mozilla/5.0 (compatible; Google-Agent; "
    "+https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
)
DEFAULT_REPO_TREE_BASE = (
    "https://github.com/androidpoeple-research-bot/aixiv-research/tree/main/papers"
)
DEFAULT_AUTHOR_ORCID = {
    "mingkai su": "0009-0008-2312-6913",
}


def api_base(sandbox: bool = False) -> str:
    return "https://sandbox.zenodo.org/api" if sandbox else "https://zenodo.org/api"


def api_request(
    method: str,
    url: str,
    token: str,
    *,
    json_body: dict[str, Any] | None = None,
    raw_body: bytes | None = None,
    content_type: str | None = None,
    timeout: int = 120,
) -> tuple[int, Any]:
    headers = {
        "Authorization": f"Bearer {token}",
        "User-Agent": USER_AGENT,
    }
    data: bytes | None = None
    if json_body is not None:
        data = json.dumps(json_body, ensure_ascii=False).encode("utf-8")
        headers["Content-Type"] = "application/json"
    elif raw_body is not None:
        data = raw_body
        headers["Content-Type"] = content_type or "application/octet-stream"

    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = resp.read()
            if not body:
                return resp.status, {}
            try:
                return resp.status, json.loads(body.decode("utf-8"))
            except json.JSONDecodeError:
                return resp.status, body.decode("utf-8", errors="replace")
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"HTTP {exc.code} {method} {url}: {err_body}") from exc


def find_pending_zenodo_manifests(papers_dir: pathlib.Path) -> list[pathlib.Path]:
    """Return sorted `papers/*/aixiv.json` paths with an `aixiv_id` and no `zenodo_doi`."""
    pending: list[pathlib.Path] = []
    if not papers_dir.exists():
        return pending
    for path in sorted(papers_dir.glob("*/aixiv.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        aixiv_id = str(data.get("aixiv_id") or "").strip()
        zenodo_doi = str(data.get("zenodo_doi") or "").strip()
        if aixiv_id and not zenodo_doi and data.get("auto_zenodo") is not False:
            pending.append(path)
    return pending


def resolve_pdf_paths(paper_dir: pathlib.Path) -> list[pathlib.Path]:
    """Locate compiled English (and optional Chinese) PDFs for a paper directory."""
    candidates = (
        paper_dir / "paper" / "main.pdf",
        paper_dir / "main.pdf",
        paper_dir / "paper" / "main_zh.pdf",
        paper_dir / "main_zh.pdf",
    )
    pdfs: list[pathlib.Path] = []
    seen: set[pathlib.Path] = set()
    for candidate in candidates:
        if candidate.exists():
            resolved = candidate.resolve()
            if resolved not in seen:
                seen.add(resolved)
                pdfs.append(resolved)
    return pdfs


def is_valid_orcid(orcid: str) -> bool:
    """Validate ORCID format and ISO 7064 Mod 11-2 checksum."""
    cleaned = orcid.strip().upper()
    if not re.fullmatch(r"\d{4}-\d{4}-\d{4}-\d{3}[0-9X]", cleaned):
        return False
    digits = cleaned.replace("-", "")
    total = 0
    for ch in digits[:-1]:
        total = (total + int(ch)) * 2
    rem = total % 11
    res = (12 - rem) % 11
    expected = "X" if res == 10 else str(res)
    return digits[-1] == expected


def build_zenodo_metadata(
    manifest: dict[str, Any], paper_dir: pathlib.Path
) -> dict[str, Any]:
    """Construct Zenodo deposition metadata with ORCID and aiXiv/GitHub cross-links."""
    title = str(manifest.get("title") or paper_dir.name).strip()
    abstract = str(
        manifest.get("abstract") or manifest.get("description") or title
    ).strip()
    raw_authors = manifest.get("authors") or ["MingKai Su"]
    if isinstance(raw_authors, str):
        raw_authors = [a.strip() for a in raw_authors.split(",") if a.strip()]

    creators: list[dict[str, str]] = []
    for author in raw_authors:
        if isinstance(author, dict):
            name = str(author.get("name") or "MingKai Su").strip()
            entry: dict[str, str] = {"name": name}
            orcid = str(author.get("orcid") or "").strip()
        else:
            name = str(author).strip()
            entry = {"name": name}
            orcid = ""
        if orcid and not is_valid_orcid(orcid):
            orcid = ""
        if not orcid:
            orcid = DEFAULT_AUTHOR_ORCID.get(name.lower(), "")
        if orcid and is_valid_orcid(orcid):
            entry["orcid"] = orcid
        creators.append(entry)

    aixiv_id = str(manifest.get("aixiv_id") or "").replace("aiXiv:", "").strip()
    repo_url = str(
        manifest.get("repository_url")
        or manifest.get("repo_url")
        or manifest.get("repo")
        or manifest.get("github_url")
        or f"{DEFAULT_REPO_TREE_BASE}/{paper_dir.name}"
    ).strip()

    related: list[dict[str, str]] = []
    if aixiv_id:
        related.append(
            {
                "identifier": f"https://aixiv.online/abs/{aixiv_id}",
                "relation": "isIdenticalTo",
                "resource_type": "publication-preprint",
            }
        )
    if repo_url:
        related.append(
            {
                "identifier": repo_url,
                "relation": "isSupplementedBy",
                "resource_type": "software",
            }
        )

    metadata: dict[str, Any] = {
        "title": title,
        "upload_type": "publication",
        "publication_type": "preprint",
        "description": abstract,
        "creators": creators,
        "access_right": "open",
        "license": "cc-by-4.0",
    }
    keywords = manifest.get("keywords") or manifest.get("tags") or []
    if keywords:
        metadata["keywords"] = [str(k).strip() for k in keywords if str(k).strip()]
    if related:
        metadata["related_identifiers"] = related
    return metadata


def _normalize_title(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip().lower()


def _normalize_url(url: str) -> str:
    u = url.strip().lower().rstrip("/")
    if u.startswith("http://"):
        u = "https://" + u[len("http://"):]
    return u


def find_existing_deposition(
    depositions: list[dict[str, Any]], aixiv_id: str, title: str
) -> dict[str, Any] | None:
    """Detect an existing Zenodo deposition matching the aiXiv URL or exact title.

    Scans all depositions and prefers any `submitted: true` record over an
    unpublished draft so a stale draft can never shadow a published Concept DOI.
    """
    target_url = _normalize_url(f"https://aixiv.online/abs/{aixiv_id.replace('aiXiv:', '').strip()}")
    norm_title = _normalize_title(title)
    draft_match: dict[str, Any] | None = None

    for dep in depositions:
        meta = dep.get("metadata") or {}
        matched = False
        for rel in meta.get("related_identifiers") or []:
            ident = _normalize_url(str(rel.get("identifier") or ""))
            if ident == target_url:
                matched = True
                break
        if not matched:
            dep_title = _normalize_title(str(dep.get("title") or meta.get("title") or ""))
            if norm_title and dep_title == norm_title:
                matched = True
        if matched:
            if dep.get("submitted"):
                return dep
            if draft_match is None:
                draft_match = dep
    return draft_match


def extract_concept_doi(deposition: dict[str, Any]) -> str:
    """Prefer Zenodo Concept DOI (version-appendable) and fall back to version DOI."""
    concept = str(deposition.get("conceptdoi") or "").strip()
    if concept:
        return concept
    doi = str(deposition.get("doi") or "").strip()
    if doi:
        return doi
    meta = deposition.get("metadata") or {}
    return str(meta.get("doi") or "").strip()


def upload_and_verify_md5(
    bucket_url: str,
    pdfs: list[pathlib.Path],
    token: str,
    requester: Callable[..., tuple[int, Any]] = api_request,
) -> list[dict[str, Any]]:
    """Upload PDF(s) to Zenodo bucket and verify returned MD5 checksum matches local file."""
    uploaded: list[dict[str, Any]] = []
    for pdf in pdfs:
        raw = pdf.read_bytes()
        local_md5 = hashlib.md5(raw).hexdigest()
        target = f"{bucket_url}/{urllib.parse.quote(pdf.name)}"
        _, resp = requester(
            "PUT",
            target,
            token,
            raw_body=raw,
            content_type="application/octet-stream",
        )
        remote_checksum = str((resp or {}).get("checksum") or "").strip().lower()
        expected = f"md5:{local_md5}"
        if remote_checksum not in (expected, local_md5):
            raise RuntimeError(
                f"MD5 mismatch for {pdf.name}: local={expected}, remote={remote_checksum!r}"
            )
        uploaded.append({"file": pdf.name, "bytes": len(raw), "md5": local_md5})
    return uploaded


def update_readme_zenodo_doi(readme_text: str, slug: str, zenodo_doi: str) -> str:
    """Fill the Zenodo DOI column in README.md for the row matching `papers/<slug>/`."""
    doi = zenodo_doi.strip()
    if not doi or doi in readme_text:
        return readme_text
    folder_token = f"(papers/{slug}/)"
    doi_md = f"[`{doi}`](https://doi.org/{doi})"
    updated_lines: list[str] = []
    for line in readme_text.splitlines():
        if folder_token in line and line.lstrip().startswith("|"):
            if "*Pending aiXiv review*" in line:
                line = line.replace("*Pending aiXiv review*", doi_md, 1)
            elif "*Pending Zenodo*" in line:
                line = line.replace("*Pending Zenodo*", doi_md, 1)
        updated_lines.append(line)
    suffix = "\n" if readme_text.endswith("\n") else ""
    return "\n".join(updated_lines) + suffix


def publish_next_paper(
    papers_dir: pathlib.Path,
    readme_path: pathlib.Path,
    token: str,
    *,
    sandbox: bool = False,
    dry_run: bool = False,
    max_per_run: int = 1,
    status_fetcher: Callable[[str], dict[str, Any]] = fetch_aixiv_status,
    requester: Callable[..., tuple[int, Any]] = api_request,
) -> list[dict[str, Any]]:
    """Publish up to `max_per_run` aiXiv-listed papers lacking a Zenodo DOI."""
    pending = find_pending_zenodo_manifests(papers_dir)
    if not pending:
        print("No pending Zenodo manifests found.")
        return []

    base = api_base(sandbox)
    existing_depositions: list[dict[str, Any]] = []
    if not dry_run:
        page = 1
        while True:
            _, raw_list = requester("GET", f"{base}/deposit/depositions?size=100&page={page}", token)
            if not isinstance(raw_list, list):
                raise RuntimeError(
                    f"Unexpected non-list Zenodo depositions response on page {page}: {type(raw_list).__name__}"
                )
            existing_depositions.extend(raw_list)
            if len(raw_list) < 100:
                break
            page += 1

    results: list[dict[str, Any]] = []
    for manifest_path in pending:
        if len(results) >= max_per_run:
            break
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        slug = manifest_path.parent.name
        aixiv_id = str(manifest.get("aixiv_id") or "").strip()

        status_info = status_fetcher(aixiv_id)
        if not status_info.get("listed"):
            err = status_info.get("error")
            if err:
                print(f"Skipping {slug} (aiXiv:{aixiv_id} status check error: {err}).")
            else:
                print(f"Skipping {slug} (aiXiv:{aixiv_id} not yet listed).")
            continue

        pdfs = resolve_pdf_paths(manifest_path.parent)
        if not pdfs:
            print(f"Skipping {slug}: no compiled main.pdf found.")
            continue

        metadata = build_zenodo_metadata(manifest, manifest_path.parent)

        if dry_run:
            print(
                f"[DRY-RUN] Eligible for Zenodo publish: {slug} "
                f"(aiXiv:{aixiv_id}, pdfs={[p.name for p in pdfs]})"
            )
            results.append({"slug": slug, "aixiv_id": aixiv_id, "action": "dry_run"})
            continue

        existing = find_existing_deposition(
            existing_depositions, aixiv_id, metadata["title"]
        )
        backfilled = False
        if existing is not None:
            if existing.get("submitted"):
                concept_doi = extract_concept_doi(existing)
                if not concept_doi:
                    print(
                        f"Skipping {slug}: existing submitted deposition "
                        f"{existing.get('id')} has no DOI."
                    )
                    continue
                print(
                    f"Backfilling existing Zenodo Concept DOI {concept_doi} for {slug}."
                )
                action = "backfilled"
                backfilled = True
            else:
                stale_id = existing.get("id")
                print(
                    f"Deleting stale unpublished Zenodo draft {stale_id} for {slug} "
                    "before republishing."
                )
                requester(
                    "DELETE",
                    f"{base}/deposit/depositions/{stale_id}",
                    token,
                )

        if not backfilled:
            _, draft = requester(
                "POST",
                f"{base}/deposit/depositions",
                token,
                json_body={"metadata": metadata},
            )
            dep_id = draft["id"]
            bucket_url = (draft.get("links") or {}).get("bucket")
            try:
                if not bucket_url:
                    raise RuntimeError(f"Zenodo draft {dep_id} missing bucket URL.")
                upload_and_verify_md5(bucket_url, pdfs, token, requester=requester)
                _, published = requester(
                    "POST",
                    f"{base}/deposit/depositions/{dep_id}/actions/publish",
                    token,
                )
            except Exception:
                try:
                    requester("DELETE", f"{base}/deposit/depositions/{dep_id}", token)
                except Exception:
                    pass
                raise
            concept_doi = extract_concept_doi(published)
            if not concept_doi:
                raise RuntimeError(
                    f"Published Zenodo record {dep_id} returned no DOI."
                )
            print(f"Published {slug} (aiXiv:{aixiv_id}) -> Zenodo Concept DOI {concept_doi}")
            action = "published"

        manifest["zenodo_doi"] = concept_doi
        manifest_path.write_text(
            json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
        if readme_path.exists():
            readme_text = readme_path.read_text(encoding="utf-8")
            updated_readme = update_readme_zenodo_doi(readme_text, slug, concept_doi)
            if updated_readme != readme_text:
                readme_path.write_text(updated_readme, encoding="utf-8")

        results.append(
            {
                "slug": slug,
                "aixiv_id": aixiv_id,
                "zenodo_doi": concept_doi,
                "action": action,
            }
        )

    return results


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Auto-publish aiXiv-listed papers to Zenodo and write back Concept DOIs."
    )
    parser.add_argument("--papers-dir", type=pathlib.Path, default=pathlib.Path("papers"))
    parser.add_argument("--readme", type=pathlib.Path, default=pathlib.Path("README.md"))
    parser.add_argument("--max-per-run", type=int, default=1)
    parser.add_argument("--sandbox", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    token = os.environ.get("ZENODO_TOKEN", "").strip()
    if not token and not args.dry_run:
        print("ZENODO_TOKEN is not configured; skipping Zenodo auto-publish.")
        return 0

    publish_next_paper(
        args.papers_dir,
        args.readme,
        token,
        sandbox=args.sandbox,
        dry_run=args.dry_run,
        max_per_run=args.max_per_run,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
