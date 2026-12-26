#!/usr/bin/env python3
"""Contract unit tests for scripts/compute_offload_policy.py."""

from __future__ import annotations

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import compute_offload_policy as policy


class ComputeOffloadPolicyTests(unittest.TestCase):
    def test_valid_rust_shard_plan(self) -> None:
        plan = policy.validate_offload_request(
            mode="rust-shard",
            target_path="papers/2026-12-minimally-noncyclic-carmichael/rust/verify_seed02.rs",
            shards="8",
            extra_args="--mode=lucas-k6 --limit 1000000",
            artifact_prefix="seed02-k6",
            timeout_minutes="120",
        )
        self.assertEqual(plan.mode, "rust-shard")
        self.assertEqual(plan.shards, 8)
        self.assertEqual(plan.shards_json(), "[0, 1, 2, 3, 4, 5, 6, 7]")
        self.assertEqual(plan.extra_args, ("--mode=lucas-k6", "--limit", "1000000"))
        self.assertEqual(plan.artifact_prefix, "seed02-k6")
        self.assertEqual(plan.timeout_minutes, 120)

    def test_valid_lean_check_clamps_shards_to_one(self) -> None:
        plan = policy.validate_offload_request(
            mode="lean-check",
            target_path="papers/2026-12-demo/lean",
            shards="4",
            artifact_prefix="demo-lean",
        )
        self.assertEqual(plan.mode, "lean-check")
        self.assertEqual(plan.shards, 1)
        self.assertEqual(plan.shards_json(), "[0]")

    def test_rejects_path_traversal_and_outside_roots(self) -> None:
        bad_paths = [
            "",
            "/etc/passwd",
            "papers/../scripts/evil.py",
            "scripts/sync_aixiv_badges.py",
            "papers/foo;rm -rf /",
        ]
        for bad in bad_paths:
            with self.assertRaises(ValueError, msg=f"Should reject {bad!r}"):
                policy.validate_offload_request(mode="rust-shard", target_path=bad)

    def test_rejects_lean_check_on_rs_file(self) -> None:
        with self.assertRaises(ValueError):
            policy.validate_offload_request(
                mode="lean-check",
                target_path="papers/demo/rust/main.rs",
            )

    def test_rejects_shell_injection_in_extra_args(self) -> None:
        for bad_args in [
            "--limit 10; whoami",
            "--tag $(id)",
            "--a `uname`",
            "--a | cat /etc/passwd",
            "--a\n--b",
        ]:
            with self.assertRaises(ValueError, msg=f"Should reject {bad_args!r}"):
                policy.validate_offload_request(
                    mode="rust-shard",
                    target_path="papers/demo/rust/probe.rs",
                    extra_args=bad_args,
                )

    def test_rejects_out_of_range_shards_and_timeout(self) -> None:
        for bad_shards in ["0", "-1", "129", "abc"]:
            with self.assertRaises(ValueError):
                policy.validate_offload_request(
                    mode="rust-shard",
                    target_path="papers/demo/rust/probe.rs",
                    shards=bad_shards,
                )
        for bad_timeout in ["4", "361", "NaN"]:
            with self.assertRaises(ValueError):
                policy.validate_offload_request(
                    mode="rust-shard",
                    target_path="papers/demo/rust/probe.rs",
                    timeout_minutes=bad_timeout,
                )

    def test_rejects_invalid_artifact_prefix(self) -> None:
        for bad_prefix in ["", "../bad", "bad/slash", "bad space"]:
            with self.assertRaises(ValueError):
                policy.validate_offload_request(
                    mode="rust-shard",
                    target_path="papers/demo/rust/probe.rs",
                    artifact_prefix=bad_prefix,
                )

    def test_zero_float_rust_audit(self) -> None:
        clean = "#![forbid(unsafe_code)]\n// note: no f64 used\nfn main() { let x: u128 = 1; println!(\"zero f32/f64: {x}\"); }\n"
        self.assertEqual(policy.audit_rust_source_zero_float(clean), [])

        missing_forbid = "fn main() {}\n"
        self.assertTrue(policy.audit_rust_source_zero_float(missing_forbid))

        has_float = "#![forbid(unsafe_code)]\nfn main() { let x: f64 = 1.0; println!(\"{x}\"); }\n"
        errs = policy.audit_rust_source_zero_float(has_float)
        self.assertEqual(len(errs), 1)
        self.assertIn("Line 2", errs[0])


    def test_over_partitioning_with_max_parallel(self) -> None:
        plan = policy.validate_offload_request(
            mode="rust-shard",
            target_path="papers/demo/rust/probe.rs",
            shards="64",
            max_parallel="16",
        )
        self.assertEqual(plan.shards, 64)
        self.assertEqual(plan.max_parallel, 16)
        # Clamps max_parallel to shard count when shards < max_parallel
        small = policy.validate_offload_request(
            mode="rust-shard",
            target_path="papers/demo/rust/probe.rs",
            shards="4",
            max_parallel="16",
        )
        self.assertEqual(small.max_parallel, 4)
        for bad_par in ["0", "-2", "21", "bad"]:
            with self.assertRaises(ValueError):
                policy.validate_offload_request(
                    mode="rust-shard",
                    target_path="papers/demo/rust/probe.rs",
                    shards="32",
                    max_parallel=bad_par,
                )

if __name__ == "__main__":
    unittest.main()
