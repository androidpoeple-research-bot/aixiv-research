#!/usr/bin/env python3
"""Helper for CD · Release Open Ladder License workflow.

Supports:
1. `--render-notes`: Generates bilingual (Fermix/Qedium-style) GitHub Release notes.
2. `--publish-zenodo`: Idempotently mints a new version under the Open Ladder License
   Zenodo Concept DOI (`10.5281/zenodo.25470287`, concept record `25470287`) when
   explicitly enabled. Zero external dependencies (Python 3 stdlib only).
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import sys
import urllib.error
import urllib.request
from typing import Any

ZENODO_API_BASE = "https://zenodo.org/api"
LICENSE_CONCEPT_RECID = "25470287"


def render_release_notes(version: str) -> str:
    spdx = f"LicenseRef-Open-Ladder-{version}"
    return (
        "<details>\n"
        "<summary>简体中文</summary>\n\n"
        f"**云梯研究对等许可证（{version} 版）**（`{spdx}`）已通过纯内核 Lean 4 形式化证明"
        "与一致性审计并打包发布。\n\n"
        "- 随附文件：`LICENSE.md`、`docs/license/OpenLadderDeontic.lean`、"
        f"`open-ladder-{version}.tar.gz` 与 SHA-256 校验文件。\n"
        "- 许可证类型：源码可用研究对等许可证（允许商用，非 OSI 开源许可证）。\n\n"
        "</details>\n\n"
        f"## Open Ladder Reciprocal Research License ({version})\n\n"
        f"- **SPDX Identifier**: `{spdx}`\n"
        "- **Included Artifacts**: `LICENSE.md`, `docs/license/OpenLadderDeontic.lean`, "
        f"`open-ladder-{version}.tar.gz`, and `open-ladder-{version}.sha256`.\n"
        "- **Verification**: Pure-kernel Lean 4 (`0` warnings, `0` `sorry`, standard axioms only) "
        "and deterministic anchor consistency checks passed before release.\n"
    )


def _zenodo_request(
    method: str,
    url: str,
    token: str,
    *,
    json_body: dict[str, Any] | None = None,
    raw_bytes: bytes | None = None,
    content_type: str = "application/json",
) -> dict[str, Any]:
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/json",
    }
    data: bytes | None = None
    if json_body is not None:
        data = json.dumps(json_body).encode("utf-8")
        headers["Content-Type"] = "application/json"
    elif raw_bytes is not None:
        data = raw_bytes
        headers["Content-Type"] = content_type

    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=60) as resp:
        payload = resp.read().decode("utf-8")
        return json.loads(payload) if payload else {}


def publish_zenodo_license_version(
    version: str,
    tarball: pathlib.Path,
    token: str,
    *,
    concept_recid: str = LICENSE_CONCEPT_RECID,
    api_base: str = ZENODO_API_BASE,
) -> dict[str, Any]:
    """Idempotently mint a new Zenodo version under the license Concept DOI."""
    if not token:
        raise RuntimeError("ZENODO_TOKEN is required when --publish-zenodo is enabled.")
    if not tarball.is_file():
        raise FileNotFoundError(f"License tarball not found: {tarball}")

    # 1. Inspect latest published record via public records endpoint (paginated/direct).
    latest = _zenodo_request("GET", f"{api_base}/records/{concept_recid}", token)
    latest_id = latest.get("id")
    current_version = str((latest.get("metadata") or {}).get("version") or "").strip()
    if current_version == version:
        print(
            f"[zenodo-license] Version {version} is already published on Zenodo "
            f"(record {latest_id}); skipping duplicate mint."
        )
        return latest

    if not latest_id:
        raise RuntimeError(f"Could not resolve latest Zenodo record id for concept {concept_recid}.")

    # 2. Create a new version draft from the latest published record.
    draft = _zenodo_request(
        "POST", f"{api_base}/deposit/depositions/{latest_id}/actions/newversion", token
    )
    latest_draft_url = (draft.get("links") or {}).get("latest_draft")
    if not latest_draft_url:
        raise RuntimeError("Zenodo newversion response missing links.latest_draft.")
    draft = _zenodo_request("GET", latest_draft_url, token)
    draft_id = draft["id"]
    bucket_url = (draft.get("links") or {}).get("bucket")
    if not bucket_url:
        raise RuntimeError(f"Zenodo draft {draft_id} missing bucket upload URL.")

    # 3. Clear inherited files and upload the new verified tarball.
    for old_file in draft.get("files") or []:
        file_id = old_file.get("id")
        if file_id:
            _zenodo_request(
                "DELETE",
                f"{api_base}/deposit/depositions/{draft_id}/files/{file_id}",
                token,
            )

    _zenodo_request(
        "PUT",
        f"{bucket_url}/{tarball.name}",
        token,
        raw_bytes=tarball.read_bytes(),
        content_type="application/gzip",
    )

    # 4. Update metadata version & publication date, then publish.
    meta = dict(draft.get("metadata") or {})
    meta["version"] = version
    meta["publication_date"] = version
    meta["title"] = f"Open Ladder Reciprocal Research License ({version})"
    _zenodo_request(
        "PUT",
        f"{api_base}/deposit/depositions/{draft_id}",
        token,
        json_body={"metadata": meta},
    )
    published = _zenodo_request(
        "POST",
        f"{api_base}/deposit/depositions/{draft_id}/actions/publish",
        token,
    )
    print(
        f"[zenodo-license] Published version {version} -> DOI {published.get('doi')} "
        f"(concept DOI {published.get('conceptdoi')})."
    )
    return published


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Open Ladder License CD helper.")
    parser.add_argument("--version", required=True, help="CalVer license version (YYYY-MM-DD).")
    parser.add_argument("--render-notes", action="store_true", help="Render bilingual release notes.")
    parser.add_argument("--output", type=pathlib.Path, help="Output file path for release notes.")
    parser.add_argument(
        "--publish-zenodo",
        action="store_true",
        help="Mint a new Zenodo version under Concept DOI 10.5281/zenodo.25470287.",
    )
    parser.add_argument("--tarball", type=pathlib.Path, help="Path to packaged license tarball.")
    args = parser.parse_args(argv)

    if args.render_notes:
        notes = render_release_notes(args.version)
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(notes, encoding="utf-8")
        else:
            print(notes)

    if args.publish_zenodo:
        if not args.tarball:
            parser.error("--tarball is required with --publish-zenodo")
        token = os.environ.get("ZENODO_TOKEN", "").strip()
        publish_zenodo_license_version(args.version, args.tarball, token)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
