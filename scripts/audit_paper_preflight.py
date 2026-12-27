#!/usr/bin/env python3
"""Deterministic preflight auditor for research papers under papers/.

Enforces three deterministic CI/CD gates without burdening LLMs with manual SOPs:
1. Multilingual bibliography parity: if main_zh.tex / main_bilingual.tex exist
   alongside main.tex, their \\bibitem key sets must match 1-to-1.
2. AI disclosure consistency: if a paper directory contains agent audit artifacts
   (e.g. WAVE1_REFEREE_AUDIT.md, OWNER_REVIEW_HANDOFF.md, TAVERN_AUDIT.md),
   aixiv.json must declare a non-empty ai_contribution (not "none"/"human-only")
   and a non-empty ai_statement.
3. Repository URL reachability:
   - Static check (always on): any GitHub tree/main/papers/<slug> link inside
     *.tex or aixiv.json must reference a papers/<slug> directory that exists
     in the current repository tree.
   - Live HTTP check (--check-urls): verifies extracted GitHub URLs return HTTP 200.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from typing import Iterable

AUDIT_ARTIFACT_NAMES = {
    "WAVE1_REFEREE_AUDIT.md",
    "OWNER_REVIEW_HANDOFF.md",
    "TAVERN_AUDIT.md",
    "TAVERN_REVIEW.md",
}

BIBITEM_RE = re.compile(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}")
GITHUB_URL_RE = re.compile(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_./%-]*)?")
MAIN_PAPER_PATH_RE = re.compile(r"https://github\.com/[^/]+/[^/]+/tree/main/(papers/[A-Za-z0-9_.-]+)")
XURL_PKG_RE = re.compile(r"^[^%]*\\usepackage(?:\[[^\]]*\])?\{[^}]*\bxurl\b[^}]*\}", re.MULTILINE)
OVERFULL_H_RE = re.compile(r"Overfull \\hbox \(([0-9.]+)pt too wide\)")
MISSING_CHAR_RE = re.compile(r"Missing character:.*")
LATEX_ERR_RE = re.compile(r"Undefined control sequence|LaTeX Error:")
UNDEF_REF_RE = re.compile(r"(?:Reference|Citation) `.*?' on page .* undefined")

USER_AGENT = "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"


def extract_bibitems(tex_content: str) -> set[str]:
    """Extract all \\bibitem keys outside LaTeX % comments."""
    keys: set[str] = set()
    for line in tex_content.splitlines():
        code = line.split("%", 1)[0]
        for m in BIBITEM_RE.finditer(code):
            keys.add(m.group(1).strip())
    return keys


def extract_github_urls(text: str) -> set[str]:
    """Extract GitHub URLs, trimming trailing LaTeX/Markdown punctuation."""
    urls: set[str] = set()
    for m in GITHUB_URL_RE.finditer(text):
        u = m.group(0).rstrip(".,;:)}>]\"'")
        urls.add(u)
    return urls


def find_tex_files(paper_dir: pathlib.Path) -> dict[str, pathlib.Path]:
    """Locate main.tex, main_zh.tex, main_bilingual.tex (either root or paper/)."""
    found: dict[str, pathlib.Path] = {}
    for name in ("main.tex", "main_zh.tex", "main_bilingual.tex"):
        for candidate in (paper_dir / name, paper_dir / "paper" / name):
            if candidate.is_file():
                found[name] = candidate
                break
    return found


def check_live_url(url: str, timeout: float = 10.0) -> tuple[bool, str]:
    """Perform a live HTTP HEAD (fallback GET) check on a URL."""
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return (200 <= resp.status < 400), f"HTTP {resp.status}"
    except urllib.error.HTTPError as e:
        if e.code == 405:
            req_get = urllib.request.Request(url, method="GET", headers={"User-Agent": USER_AGENT})
            try:
                with urllib.request.urlopen(req_get, timeout=timeout) as resp:
                    return (200 <= resp.status < 400), f"HTTP {resp.status}"
            except Exception as e2:
                return False, str(e2)
        return False, f"HTTP {e.code}"
    except Exception as e:
        return False, str(e)


def audit_latex_log_text(log_text: str, label: str, max_overfull_pt: float = 2.0) -> list[str]:
    r"""Check a LaTeX compilation log for Overfull \hbox, Missing character, and errors."""
    issues: list[str] = []
    ov = [float(m.group(1)) for m in OVERFULL_H_RE.finditer(log_text)]
    ov_bad = [x for x in ov if x >= max_overfull_pt]
    if ov_bad:
        issues.append(
            f"{label}: {len(ov_bad)} Overfull \\hbox >= {max_overfull_pt:.1f}pt (max={max(ov_bad):.1f}pt)"
        )
    mc = MISSING_CHAR_RE.findall(log_text)
    if mc:
        issues.append(f"{label}: {len(mc)} Missing character warning(s)")
    if LATEX_ERR_RE.search(log_text):
        issues.append(f"{label}: LaTeX error or undefined control sequence in log")
    if UNDEF_REF_RE.search(log_text):
        issues.append(f"{label}: undefined reference or citation in log")
    return issues


def check_latex_compile(
    tex_path: pathlib.Path,
    engine: str,
    max_overfull_pt: float = 2.0,
    timeout: int = 120,
) -> list[str]:
    """Compile a TeX file twice sequentially in a temp copy and audit log + PDF text."""
    label = str(tex_path)
    issues: list[str] = []
    with tempfile.TemporaryDirectory(prefix="preflight_tex_") as td:
        work = pathlib.Path(td) / "src"
        shutil.copytree(tex_path.parent, work)
        cmd = [engine, "-interaction=nonstopmode", tex_path.name]
        rc = 0
        for _ in range(2):
            res = subprocess.run(cmd, cwd=work, capture_output=True, text=True, errors="replace", timeout=timeout)
            rc = res.returncode
        log_path = work / tex_path.with_suffix(".log").name
        pdf_path = work / tex_path.with_suffix(".pdf").name
        if rc != 0:
            issues.append(f"{label}: {engine} exited with code {rc}")
        if not pdf_path.is_file():
            issues.append(f"{label}: {engine} did not produce {pdf_path.name}")
            return issues
        if log_path.is_file():
            log_text = log_path.read_text(encoding="utf-8", errors="replace")
            issues.extend(audit_latex_log_text(log_text, label, max_overfull_pt=max_overfull_pt))
        pdftotext = subprocess.run(["pdftotext", str(pdf_path), "-"], capture_output=True, text=True, errors="replace")
        if "\ufffd" in pdftotext.stdout:
            issues.append(f"{label}: U+FFFD replacement character detected in compiled PDF text")
    return issues


def audit_paper_dir(
    paper_dir: pathlib.Path,
    repo_root: pathlib.Path,
    check_urls: bool = False,
    url_checker=check_live_url,
    check_latex: bool = False,
    max_overfull_pt: float = 2.0,
) -> list[str]:
    """Return a list of deterministic violation messages for a single paper directory."""
    errors: list[str] = []
    tex_files = find_tex_files(paper_dir)

    # Gate 1: Multilingual bibliography key parity
    if "main.tex" in tex_files:
        en_keys = extract_bibitems(tex_files["main.tex"].read_text(encoding="utf-8", errors="ignore"))
        for companion in ("main_zh.tex", "main_bilingual.tex"):
            if companion in tex_files:
                comp_keys = extract_bibitems(tex_files[companion].read_text(encoding="utf-8", errors="ignore"))
                missing = sorted(en_keys - comp_keys)
                extra = sorted(comp_keys - en_keys)
                if missing or extra:
                    errors.append(
                        f"{paper_dir.name}: bibliography mismatch between main.tex and {companion} "
                        f"(missing={missing}, extra={extra})"
                    )

    # Gate 2: AI disclosure consistency against repository audit artifacts
    audit_files = [
        p.name for p in paper_dir.rglob("*.md")
        if p.name in AUDIT_ARTIFACT_NAMES
    ]
    aixiv_json = paper_dir / "aixiv.json"
    if audit_files and aixiv_json.is_file():
        try:
            meta = json.loads(aixiv_json.read_text(encoding="utf-8"))
        except Exception as e:
            errors.append(f"{paper_dir.name}: invalid aixiv.json ({e})")
            meta = {}
        ai_contrib = str(meta.get("ai_contribution", "")).strip().lower()
        ai_stmt = str(meta.get("ai_statement", "")).strip()
        if not ai_contrib or ai_contrib in {"none", "human", "human-only", "no-ai"}:
            errors.append(
                f"{paper_dir.name}: found agent audit artifact(s) {sorted(set(audit_files))} "
                f"but aixiv.json has ai_contribution={ai_contrib!r}"
            )
        if not ai_stmt:
            errors.append(
                f"{paper_dir.name}: found agent audit artifact(s) {sorted(set(audit_files))} "
                f"but aixiv.json is missing a non-empty ai_statement"
            )

    # Gate 3: Repository URL static existence & optional live HTTP 200 check
    all_urls: set[str] = set()
    for tf in tex_files.values():
        all_urls |= extract_github_urls(tf.read_text(encoding="utf-8", errors="ignore"))
    if aixiv_json.is_file():
        all_urls |= extract_github_urls(aixiv_json.read_text(encoding="utf-8", errors="ignore"))

    for url in sorted(all_urls):
        m = MAIN_PAPER_PATH_RE.match(url)
        if m:
            rel_path = m.group(1)
            if not (repo_root / rel_path).exists():
                errors.append(
                    f"{paper_dir.name}: referenced main-branch path '{rel_path}' does not exist in repo ({url})"
                )
        if check_urls:
            ok, detail = url_checker(url)
            if not ok:
                errors.append(f"{paper_dir.name}: URL check failed ({detail}) for {url}")

    # Gate 4: auto_publish manifest & PDF readiness
    if aixiv_json.is_file():
        try:
            meta_pub = json.loads(aixiv_json.read_text(encoding="utf-8"))
        except Exception:
            meta_pub = {}
        if meta_pub.get("auto_publish") is True:
            for req_key in ("title", "abstract", "ai_contribution", "ai_statement"):
                if not str(meta_pub.get(req_key) or "").strip():
                    errors.append(
                        f"{paper_dir.name}: auto_publish=true requires non-empty '{req_key}' in aixiv.json"
                    )
            if not any((paper_dir / cand).is_file() for cand in ("paper/main.pdf", "main.pdf")):
                errors.append(
                    f"{paper_dir.name}: auto_publish=true requires compiled paper/main.pdf or main.pdf"
                )

    # Gate 5: Static TeX package check (always on) & optional compile/typography check (--check-latex)
    for name, tf in tex_files.items():
        tex_content = tf.read_text(encoding="utf-8", errors="ignore")
        if XURL_PKG_RE.search(tex_content):
            errors.append(
                f"{paper_dir.name}/{name}: uses \\usepackage{{xurl}} (absent in minimal TeX Live); "
                f"use \\usepackage{{url}} + \\def\\UrlBreaks instead"
            )
    if check_latex:
        for name, engine in (("main.tex", "pdflatex"), ("main_zh.tex", "lualatex")):
            if name in tex_files:
                errors.extend(check_latex_compile(tex_files[name], engine, max_overfull_pt=max_overfull_pt))

    return errors


def iter_paper_dirs(root: pathlib.Path) -> Iterable[pathlib.Path]:
    if (root / "aixiv.json").is_file() or find_tex_files(root):
        yield root
        return
    for child in sorted(root.iterdir()):
        if child.is_dir() and not child.name.startswith("."):
            if (child / "aixiv.json").is_file() or find_tex_files(child):
                yield child


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic preflight audit for research papers.")
    parser.add_argument("target", nargs="?", default="papers", help="Paper directory or papers/ root")
    parser.add_argument("--repo-root", default=".", help="Repository root for static path checks")
    parser.add_argument("--check-urls", action="store_true", help="Perform live HTTP 200 checks on GitHub URLs")
    parser.add_argument("--check-latex", action="store_true", help="Compile EN/ZH TeX sequentially and reject Overfull \\hbox / Missing character / U+FFFD")
    parser.add_argument("--max-overfull-pt", type=float, default=2.0, help="Overfull \\hbox threshold in pt for --check-latex (default: 2.0)")
    args = parser.parse_args(argv)

    target = pathlib.Path(args.target)
    repo_root = pathlib.Path(args.repo_root)
    if not target.exists():
        print(f"[ERROR] Target path does not exist: {target}", file=sys.stderr)
        return 2

    paper_dirs = list(iter_paper_dirs(target))
    all_errors: list[str] = []
    for pdir in paper_dirs:
        all_errors.extend(
            audit_paper_dir(
                pdir,
                repo_root=repo_root,
                check_urls=args.check_urls,
                check_latex=args.check_latex,
                max_overfull_pt=args.max_overfull_pt,
            )
        )

    if all_errors:
        for err in all_errors:
            print(f"[FAIL] {err}", file=sys.stderr)
        return 1

    print(f"[PASS] Preflight audited {len(paper_dirs)} paper(s): 0 multilingual/AI-disclosure/URL violations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
