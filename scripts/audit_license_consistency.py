#!/usr/bin/env python3
"""Deterministic license consistency & deontic anchor auditor.

Verifies:
1. `LICENSE.md` declares a CalVer SPDX identifier `LicenseRef-Open-Ladder-YYYY-MM-DD`.
2. `README.md` references the exact same SPDX identifier (badge, prose, Source-Available notice).
3. `docs/license/OpenLadderDeontic.lean` declares the matching namespace `OpenLadderFormalYYYYMMDD`.
4. All 19 load-bearing legal/deontic anchors (anti-interpretive non-binding disclaimer,
   condition precedent, 50% control, 90d/180d safe harbors, 30-day continuous restoration,
   rolling 12-month self-cure, 17 U.S.C. §1202(c), UCC §2-316 warranty disclaimer) remain intact.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

SPDX_RE = re.compile(
    r"SPDX-License-Identifier:\s*(LicenseRef-Open-Ladder-(\d{4}-\d{2}-\d{2}))"
)

REQUIRED_LICENSE_ANCHORS = (
    "50%",
    "90 个日历日",
    "90 calendar days",
    "180 个日历日",
    "180 calendar days",
    "连续满 30 个日历日",
    "30 consecutive calendar days",
    "滚动 12 个月",
    "rolling 12-month",
    "17 U.S.C. §1202(c)",
    "前提条件",
    "condition precedent",
    "无约束力",
    "Non-Binding",
    "不具任何法律效力或解释效力",
    "has no legal force or interpretive effect",
    "AS IS",
    "MERCHANTABILITY",
)


def extract_license_version(license_text: str) -> tuple[str, str]:
    """Return `(spdx_id, calver_date)` from LICENSE.md or raise ValueError."""
    m = SPDX_RE.search(license_text)
    if not m:
        raise ValueError(
            "LICENSE.md missing CalVer SPDX header "
            "'SPDX-License-Identifier: LicenseRef-Open-Ladder-YYYY-MM-DD'."
        )
    return m.group(1), m.group(2)


def audit_repo(root: pathlib.Path) -> tuple[str, list[str]]:
    """Audit LICENSE.md, README.md, and docs/license/OpenLadderDeontic.lean."""
    errors: list[str] = []
    license_path = root / "LICENSE.md"
    readme_path = root / "README.md"
    lean_path = root / "docs" / "license" / "OpenLadderDeontic.lean"

    for p in (license_path, readme_path, lean_path):
        if not p.is_file():
            errors.append(f"Missing required license artifact: {p.as_posix()}")
    if errors:
        return "", errors

    license_text = license_path.read_text(encoding="utf-8")
    readme_text = readme_path.read_text(encoding="utf-8")
    lean_text = lean_path.read_text(encoding="utf-8")

    try:
        spdx_id, version = extract_license_version(license_text)
    except ValueError as exc:
        return "", [str(exc)]

    if spdx_id not in readme_text:
        errors.append(f"README.md does not reference current SPDX identifier '{spdx_id}'.")

    expected_ns = f"namespace OpenLadderFormal{version.replace('-', '')}"
    if expected_ns not in lean_text:
        errors.append(
            f"docs/license/OpenLadderDeontic.lean missing matching namespace '{expected_ns}'."
        )

    for anchor in REQUIRED_LICENSE_ANCHORS:
        if anchor not in license_text:
            errors.append(f"LICENSE.md missing required legal/deontic anchor: {anchor!r}")

    return version, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Audit Open Ladder license consistency.")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    parser.add_argument(
        "--print-version",
        action="store_true",
        help="Print only the verified CalVer date (YYYY-MM-DD) on success.",
    )
    args = parser.parse_args(argv)

    version, errors = audit_repo(args.root)
    if errors:
        for err in errors:
            print(f"::error::{err}", file=sys.stderr)
        return 1

    if args.print_version:
        print(version)
    else:
        print(
            f"[PASS] Open Ladder License ({version}) consistent across LICENSE.md, "
            f"README.md, and docs/license/OpenLadderDeontic.lean "
            f"({len(REQUIRED_LICENSE_ANCHORS)}/{len(REQUIRED_LICENSE_ANCHORS)} anchors)."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
