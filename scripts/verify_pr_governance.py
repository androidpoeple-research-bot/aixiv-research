#!/usr/bin/env python3
"""Sans-I/O bilingual PR governance validator (Fermix / Qedium convention).

Checks:
1. PR title follows English Conventional Commits (`type(scope): subject` or `type: subject`).
2. PR body contains a non-empty `<details><summary>简体中文</summary>...</details>` block
   with actual Simplified Chinese characters (not just HTML comments).
3. PR body contains non-empty `## Summary` and `## Verification` sections.
Dependabot PRs are bypassed automatically.
"""

from __future__ import annotations

import os
import re
import sys

CONVENTIONAL_TITLE_RE = re.compile(
    r"^(feat|fix|docs|chore|refactor|test|ci|build|perf|style|revert)(\([a-z0-9._/-]+\))?!?: .+"
)
ZH_DETAILS_RE = re.compile(
    r"<details>\s*<summary>\s*简体中文\s*</summary>(.*?)</details>",
    re.DOTALL,
)
HTML_COMMENT_RE = re.compile(r"<!--.*?-->", re.DOTALL)
CJK_RE = re.compile(r"[\u4e00-\u9fff]")
BYPASS_AUTHORS = frozenset({"dependabot[bot]", "dependabot"})


def _strip_comments(text: str) -> str:
    return HTML_COMMENT_RE.sub("", text).strip()


def _extract_section(body: str, heading: str) -> str | None:
    pattern = re.compile(
        rf"^##\s+{re.escape(heading)}\s*$(.*?)(?=^##\s+|\Z)",
        re.MULTILINE | re.DOTALL,
    )
    m = pattern.search(body)
    return _strip_comments(m.group(1)) if m else None


def validate_pr(title: str, body: str, author: str = "") -> list[str]:
    """Return a list of governance error messages (empty list == PASS)."""
    if author.strip() in BYPASS_AUTHORS:
        return []

    errors: list[str] = []
    clean_title = (title or "").strip()
    clean_body = body or ""

    if not CONVENTIONAL_TITLE_RE.match(clean_title):
        errors.append(
            "PR title must follow English Conventional Commits "
            "(e.g. 'feat(paper): ...' or 'chore(license): ...')."
        )

    zh_match = ZH_DETAILS_RE.search(clean_body)
    if not zh_match:
        errors.append(
            "PR body must include a '<details><summary>简体中文</summary>...</details>' block."
        )
    else:
        zh_content = _strip_comments(zh_match.group(1))
        if not zh_content or not CJK_RE.search(zh_content):
            errors.append(
                "The '<details><summary>简体中文</summary>' block must contain a non-empty Chinese summary."
            )

    summary = _extract_section(clean_body, "Summary")
    if not summary:
        errors.append("PR body must include a non-empty '## Summary' section in English.")

    verification = _extract_section(clean_body, "Verification")
    if not verification:
        errors.append("PR body must include a non-empty '## Verification' section.")

    return errors


def main() -> int:
    title = os.environ.get("PR_TITLE", "")
    body = os.environ.get("PR_BODY", "")
    author = os.environ.get("PR_AUTHOR", "")
    errors = validate_pr(title, body, author)
    if errors:
        for err in errors:
            print(f"::error::{err}", file=sys.stderr)
        return 1
    print("[PASS] Bilingual PR governance gate passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
