#!/usr/bin/env python3
"""Sans-I/O policy, validation, and runner helpers for compute-offload.yml.

Validates GitHub Actions workflow_dispatch inputs strictly against command
injection, path traversal, and unsafe/floating-point Rust code before running
matrix-sharded Rust searches or Tier-B/C Lean 4 builds.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shlex
import subprocess
import sys
from dataclasses import dataclass

ALLOWED_MODES = frozenset({"rust-shard", "lean-check"})
ALLOWED_ROOT_PREFIXES = ("papers/", "offload/")
SAFE_PATH_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_./-]{0,200}$")
SAFE_ARG_TOKEN_RE = re.compile(r"^[A-Za-z0-9_./:=,+-]{1,128}$")
SAFE_PREFIX_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,47}$")
FORBIDDEN_FLOAT_RE = re.compile(r"\b(f32|f64)\b")
MIN_SHARDS = 1
MAX_SHARDS = 128
MIN_MAX_PARALLEL = 1
MAX_MAX_PARALLEL = 20
MIN_TIMEOUT_MINUTES = 5
MAX_TIMEOUT_MINUTES = 360


@dataclass(frozen=True)
class OffloadPlan:
    mode: str
    target_path: str
    shards: int
    max_parallel: int
    extra_args: tuple[str, ...]
    artifact_prefix: str
    timeout_minutes: int

    def shards_json(self) -> str:
        return json.dumps(list(range(self.shards)))

    def extra_args_json(self) -> str:
        return json.dumps(list(self.extra_args))

    def to_github_outputs(self) -> dict[str, str]:
        return {
            "mode": self.mode,
            "target_path": self.target_path,
            "shards": str(self.shards),
            "shards_json": self.shards_json(),
            "max_parallel": str(self.max_parallel),
            "extra_args_json": self.extra_args_json(),
            "artifact_prefix": self.artifact_prefix,
            "timeout_minutes": str(self.timeout_minutes),
        }


def _validate_target_path(target_path: str, mode: str) -> str:
    cleaned = target_path.strip()
    if not cleaned:
        raise ValueError("target_path must not be empty")
    if cleaned.startswith("/") or "\\" in cleaned:
        raise ValueError(f"target_path must be a relative POSIX path: {cleaned!r}")
    if not SAFE_PATH_RE.match(cleaned):
        raise ValueError(f"target_path contains disallowed characters: {cleaned!r}")
    parts = pathlib.PurePosixPath(cleaned).parts
    if ".." in parts or "." in parts:
        raise ValueError(f"target_path must not contain dot segments: {cleaned!r}")
    normalized = "/".join(parts)
    if not any(normalized.startswith(prefix) for prefix in ALLOWED_ROOT_PREFIXES):
        raise ValueError(
            f"target_path must stay under {ALLOWED_ROOT_PREFIXES}: {normalized!r}"
        )
    if mode == "lean-check" and normalized.endswith(".rs"):
        raise ValueError("lean-check target_path must be a Lean directory, not a .rs file")
    return normalized


def _validate_extra_args(extra_args: str) -> tuple[str, ...]:
    raw = extra_args.strip()
    if not raw:
        return ()
    if "\n" in raw or "\r" in raw:
        raise ValueError("extra_args must be single-line")
    tokens = shlex.split(raw)
    for token in tokens:
        if not SAFE_ARG_TOKEN_RE.match(token):
            raise ValueError(f"extra_args token contains disallowed characters: {token!r}")
    return tuple(tokens)


def validate_offload_request(
    *,
    mode: str,
    target_path: str,
    shards: str | int = 4,
    max_parallel: str | int = 16,
    extra_args: str = "",
    artifact_prefix: str = "offload",
    timeout_minutes: str | int = 60,
) -> OffloadPlan:
    mode_clean = mode.strip()
    if mode_clean not in ALLOWED_MODES:
        raise ValueError(f"Unsupported mode {mode_clean!r}; expected one of {sorted(ALLOWED_MODES)}")

    normalized_path = _validate_target_path(target_path, mode_clean)

    try:
        shard_count = int(str(shards).strip())
    except ValueError as exc:
        raise ValueError(f"shards must be an integer: {shards!r}") from exc
    if not (MIN_SHARDS <= shard_count <= MAX_SHARDS):
        raise ValueError(f"shards must be between {MIN_SHARDS} and {MAX_SHARDS}: {shard_count}")
    if mode_clean == "lean-check":
        shard_count = 1

    try:
        max_par_val = int(str(max_parallel).strip())
    except ValueError as exc:
        raise ValueError(f"max_parallel must be an integer: {max_parallel!r}") from exc
    if not (MIN_MAX_PARALLEL <= max_par_val <= MAX_MAX_PARALLEL):
        raise ValueError(
            f"max_parallel must be between {MIN_MAX_PARALLEL} and {MAX_MAX_PARALLEL}: {max_par_val}"
        )
    if max_par_val > shard_count:
        max_par_val = shard_count

    try:
        timeout_val = int(str(timeout_minutes).strip())
    except ValueError as exc:
        raise ValueError(f"timeout_minutes must be an integer: {timeout_minutes!r}") from exc
    if not (MIN_TIMEOUT_MINUTES <= timeout_val <= MAX_TIMEOUT_MINUTES):
        raise ValueError(
            f"timeout_minutes must be between {MIN_TIMEOUT_MINUTES} and {MAX_TIMEOUT_MINUTES}: {timeout_val}"
        )

    prefix_clean = artifact_prefix.strip()
    if not SAFE_PREFIX_RE.match(prefix_clean):
        raise ValueError(f"artifact_prefix contains disallowed characters: {prefix_clean!r}")

    parsed_args = _validate_extra_args(extra_args)

    return OffloadPlan(
        mode=mode_clean,
        target_path=normalized_path,
        shards=shard_count,
        max_parallel=max_par_val,
        extra_args=parsed_args,
        artifact_prefix=prefix_clean,
        timeout_minutes=timeout_val,
    )


def audit_rust_source_zero_float(source_text: str) -> list[str]:
    errors: list[str] = []
    if "#![forbid(unsafe_code)]" not in source_text:
        errors.append("Missing #![forbid(unsafe_code)] attribute")
    for lineno, line in enumerate(source_text.splitlines(), start=1):
        stripped = line.lstrip()
        if stripped.startswith("//") or stripped.startswith("/*") or stripped.startswith("*"):
            continue
        code_part = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
        code_part = code_part.split("//", 1)[0]
        if FORBIDDEN_FLOAT_RE.search(code_part):
            errors.append(f"Line {lineno}: forbidden floating-point type (f32/f64) detected")
    return errors


def _audit_rust_target(target: pathlib.Path) -> None:
    if target.is_file():
        files = [target]
    elif target.is_dir():
        files = sorted(target.rglob("*.rs"))
    else:
        raise FileNotFoundError(f"Rust target does not exist: {target}")
    if not files:
        raise FileNotFoundError(f"No .rs files found under {target}")
    all_errors: list[str] = []
    for path in files:
        errs = audit_rust_source_zero_float(path.read_text(encoding="utf-8"))
        for err in errs:
            all_errors.append(f"{path}: {err}")
    if all_errors:
        raise ValueError("Zero-float Rust audit failed:\n" + "\n".join(all_errors))


def _cmd_plan(args: argparse.Namespace) -> int:
    plan = validate_offload_request(
        mode=os.environ.get("INPUT_MODE", args.mode),
        target_path=os.environ.get("INPUT_TARGET_PATH", args.target_path),
        shards=os.environ.get("INPUT_SHARDS", args.shards),
        max_parallel=os.environ.get("INPUT_MAX_PARALLEL", args.max_parallel),
        extra_args=os.environ.get("INPUT_EXTRA_ARGS", args.extra_args),
        artifact_prefix=os.environ.get("INPUT_ARTIFACT_PREFIX", args.artifact_prefix),
        timeout_minutes=os.environ.get("INPUT_TIMEOUT_MINUTES", args.timeout_minutes),
    )
    target = pathlib.Path(plan.target_path)
    if not target.exists():
        raise FileNotFoundError(f"target_path does not exist in checkout: {plan.target_path}")
    if plan.mode == "rust-shard":
        _audit_rust_target(target)
    elif not target.is_dir():
        raise ValueError(f"lean-check target_path must be an existing directory: {plan.target_path}")

    outputs = plan.to_github_outputs()
    gh_output = os.environ.get("GITHUB_OUTPUT")
    if gh_output:
        with open(gh_output, "a", encoding="utf-8") as fh:
            for key, value in outputs.items():
                fh.write(f"{key}={value}\n")
    print(json.dumps(outputs, indent=2, sort_keys=True))
    return 0


def _cmd_run_rust_shard(args: argparse.Namespace) -> int:
    target = pathlib.Path(args.target_path)
    _audit_rust_target(target)
    extra_args = json.loads(args.extra_args_json)
    if not isinstance(extra_args, list) or not all(isinstance(x, str) for x in extra_args):
        raise ValueError("extra_args_json must be a JSON array of strings")

    out_dir = pathlib.Path(args.output_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    result_path = out_dir / f"shard_{args.shard_index}.json"
    log_path = out_dir / f"shard_{args.shard_index}.log"

    if target.is_file():
        binary = pathlib.Path("/tmp/compute_offload_bin")
        compile_cmd = [
            "rustc",
            "-O",
            "--edition",
            "2024",
            "-D",
            "warnings",
            str(target),
            "-o",
            str(binary),
        ]
        subprocess.run(compile_cmd, check=True)
        run_cmd = [
            str(binary),
            "--shard-index",
            str(args.shard_index),
            "--shard-count",
            str(args.shard_count),
            *extra_args,
        ]
    else:
        manifest = target / "Cargo.toml"
        if not manifest.exists():
            raise FileNotFoundError(f"Directory target missing Cargo.toml: {target}")
        subprocess.run(
            ["cargo", "build", "--release", "--manifest-path", str(manifest)],
            check=True,
        )
        run_cmd = [
            "cargo",
            "run",
            "--release",
            "--manifest-path",
            str(manifest),
            "--",
            "--shard-index",
            str(args.shard_index),
            "--shard-count",
            str(args.shard_count),
            *extra_args,
        ]

    env = dict(os.environ)
    env["OFFLOAD_SHARD_INDEX"] = str(args.shard_index)
    env["OFFLOAD_SHARD_COUNT"] = str(args.shard_count)
    env["OFFLOAD_RESULT_PATH"] = str(result_path)

    proc = subprocess.run(run_cmd, env=env, capture_output=True, text=True, check=False)
    combined = proc.stdout + ("\n--- STDERR ---\n" + proc.stderr if proc.stderr else "")
    log_path.write_text(combined, encoding="utf-8")
    sys.stdout.write(proc.stdout)
    sys.stderr.write(proc.stderr)

    meta = {
        "shard_index": args.shard_index,
        "shard_count": args.shard_count,
        "returncode": proc.returncode,
        "target_path": args.target_path,
        "extra_args": extra_args,
        "has_result_json": result_path.exists(),
    }
    (out_dir / f"shard_{args.shard_index}_meta.json").write_text(
        json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    return proc.returncode


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Compute-offload policy and shard runner")
    sub = parser.add_subparsers(dest="command", required=True)

    p_plan = sub.add_parser("plan", help="Validate offload inputs and emit GitHub outputs")
    p_plan.add_argument("--mode", default="rust-shard")
    p_plan.add_argument("--target-path", default="")
    p_plan.add_argument("--shards", default="4")
    p_plan.add_argument("--max-parallel", default="16")
    p_plan.add_argument("--extra-args", default="")
    p_plan.add_argument("--artifact-prefix", default="offload")
    p_plan.add_argument("--timeout-minutes", default="60")
    p_plan.set_defaults(func=_cmd_plan)

    p_run = sub.add_parser("run-rust-shard", help="Audit, compile, and run one Rust shard")
    p_run.add_argument("--target-path", required=True)
    p_run.add_argument("--shard-index", type=int, required=True)
    p_run.add_argument("--shard-count", type=int, required=True)
    p_run.add_argument("--extra-args-json", default="[]")
    p_run.add_argument("--output-dir", required=True)
    p_run.set_defaults(func=_cmd_run_rust_shard)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
