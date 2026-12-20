#!/usr/bin/env python3
"""Static Lean 4 hygiene & import gate for Research Factory CI.

Enforces:
1. Zero forbidden constructs in non-comment Lean code:
   sorry, admit, native_decide, unsafe, implemented_by, extern.
2. Hard ban on umbrella root imports for large multi-module libraries
   (Mathlib, Batteries, Physlib, SciLean, CSLib) — only targeted submodule
   imports like `import Mathlib.<Submodule>` or `import Batteries.<Submodule>`
   are allowed.
3. Helpers to extract targeted `Mathlib.*` modules for fast `lake exe cache get`
   and to detect Lake projects with external dependencies (Tier B / Tier C).
"""
from __future__ import annotations

import argparse
import pathlib
import re
import sys

FORBIDDEN_RE = re.compile(r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b")
BANNED_UMBRELLA_ROOTS = ("Mathlib", "Batteries", "Physlib", "SciLean", "CSLib")
UMBRELLA_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?import\s+(" + "|".join(BANNED_UMBRELLA_ROOTS) + r")\s*(?:$|--)",
    re.MULTILINE,
)
TARGETED_MATHLIB_RE = re.compile(r"^\s*(?:public\s+)?import\s+(Mathlib\.[A-Za-z0-9_.]+)", re.MULTILINE)
LAKE_REQUIRE_RE = re.compile(r"(?:^\s*require\s+|\[\[require\]\])", re.MULTILINE)


def strip_lean_comments(src: str) -> str:
    """Remove Lean 4 line (`--`) and nested block (`/- ... -/`) comments, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_str:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
                continue
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
                continue
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
                continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_lean_file(path: pathlib.Path) -> list[str]:
    """Return a list of violation messages for a single .lean file."""
    text = path.read_text(encoding="utf-8", errors="replace")
    code = strip_lean_comments(text)
    violations: list[str] = []
    for lineno, line in enumerate(code.splitlines(), 1):
        um = UMBRELLA_IMPORT_RE.match(line)
        if um:
            pkg = um.group(1)
            violations.append(
                f"{path}:{lineno}: Umbrella `import {pkg}` is banned; use targeted `import {pkg}.<Submodule>`"
            )
        m = FORBIDDEN_RE.search(line)
        if m:
            violations.append(f"{path}:{lineno}: Forbidden construct `{m.group(1)}`")
    return violations


def collect_mathlib_imports(root: pathlib.Path) -> list[str]:
    """Return sorted unique targeted `Mathlib.*` modules imported under `root`."""
    mods: set[str] = set()
    for p in sorted(root.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        code = strip_lean_comments(p.read_text(encoding="utf-8", errors="replace"))
        for m in TARGETED_MATHLIB_RE.finditer(code):
            mods.add(m.group(1))
    return sorted(mods)


def lakefile_has_external_deps(lakefile_path: pathlib.Path) -> bool:
    """Return True if a lakefile.lean or lakefile.toml declares any external `require` dependency."""
    raw = lakefile_path.read_text(encoding="utf-8", errors="replace")
    text = strip_lean_comments(raw) if lakefile_path.suffix == ".lean" else raw
    return bool(LAKE_REQUIRE_RE.search(text))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Audit Lean 4 files for forbidden constructs and umbrella root imports."
    )
    parser.add_argument("paths", nargs="+", help="Directories or .lean files to audit")
    parser.add_argument(
        "--print-mathlib-imports",
        action="store_true",
        help="Print targeted Mathlib.* imports (space-separated) and exit",
    )
    args = parser.parse_args(argv)

    if args.print_mathlib_imports:
        mods: set[str] = set()
        for p in args.paths:
            mods.update(collect_mathlib_imports(pathlib.Path(p)))
        print(" ".join(sorted(mods)))
        return 0

    violations: list[str] = []
    checked = 0
    for raw in args.paths:
        p = pathlib.Path(raw)
        files = [p] if p.is_file() else sorted(p.rglob("*.lean"))
        for f in files:
            if ".lake" in f.parts:
                continue
            checked += 1
            violations.extend(audit_lean_file(f))

    if violations:
        for v in violations:
            print(f"::error::{v}", file=sys.stderr)
        return 1
    print(f"[PASS] Audited {checked} Lean 4 files: 0 umbrella root imports, 0 forbidden constructs.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
