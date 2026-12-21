#!/usr/bin/env python3
"""Unit tests for scripts/audit_lean_imports_and_axioms.py."""
from __future__ import annotations

import pathlib
import tempfile
import unittest

import audit_lean_imports_and_axioms as audit


class TestAuditLeanImportsAndAxioms(unittest.TestCase):
    def _audit_src(self, src: str) -> list[str]:
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Test.lean"
            p.write_text(src, encoding="utf-8")
            return audit.audit_lean_file(p)

    def test_clean_targeted_imports_pass(self) -> None:
        src = (
            "-- Zero sorry, zero native_decide\n"
            "/- Nested /- sorry -/ block comment -/\n"
            "import Mathlib.Data.Nat.Prime.Basic\n"
            "import Batteries.Data.List.Basic\n"
            "import Physlib.QuantumMechanics.Basic\n"
            "import SciLean.Core.Functions\n"
            "import CSLib.Automata.DFA\n"
            "import Aesop\n"
            "import Duper\n"
            "theorem ok : 1 + 1 = 2 := rfl\n"
        )
        self.assertEqual(self._audit_src(src), [])

    def test_umbrella_mathlib_banned(self) -> None:
        v = self._audit_src("import Mathlib\ntheorem t : True := trivial\n")
        self.assertEqual(len(v), 1)
        self.assertIn("Umbrella `import Mathlib`", v[0])

    def test_umbrella_public_mathlib_banned(self) -> None:
        v = self._audit_src("public import Mathlib\ntheorem t : True := trivial\n")
        self.assertEqual(len(v), 1)
        self.assertIn("Umbrella `import Mathlib`", v[0])

    def test_umbrella_batteries_physlib_scilean_cslib_banned(self) -> None:
        for pkg in ("Batteries", "Physlib", "SciLean", "CSLib"):
            with self.subTest(pkg=pkg):
                v = self._audit_src(f"import {pkg}\ntheorem t : True := trivial\n")
                self.assertEqual(len(v), 1)
                self.assertIn(f"Umbrella `import {pkg}`", v[0])

    def test_umbrella_in_comment_allowed(self) -> None:
        src = "-- never use import Mathlib or import Batteries\n/- import Physlib -/\ntheorem t : True := trivial\n"
        self.assertEqual(self._audit_src(src), [])

    def test_forbidden_constructs_rejected(self) -> None:
        for bad in ("sorry", "admit", "native_decide", "unsafe", "implemented_by", "extern"):
            with self.subTest(bad=bad):
                v = self._audit_src(f"theorem t : True := by {bad}\n")
                self.assertEqual(len(v), 1)
                self.assertIn(bad, v[0])

    def test_collect_mathlib_imports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "A.lean").write_text(
                "import Mathlib.Data.ZMod.Basic\n-- import Mathlib.Fake\nimport Mathlib.Algebra.Ring.Basic\n",
                encoding="utf-8",
            )
            mods = audit.collect_mathlib_imports(root)
            self.assertEqual(mods, ["Mathlib.Algebra.Ring.Basic", "Mathlib.Data.ZMod.Basic"])

    def test_lakefile_has_external_deps(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            p_pure = root / "pure.toml"
            p_pure.write_text('name = "pure"\n[[lean_lib]]\nname = "Pure"\n', encoding="utf-8")
            self.assertFalse(audit.lakefile_has_external_deps(p_pure))

            p_toml = root / "ext.toml"
            p_toml.write_text('name = "ext"\n[[require]]\nname = "batteries"\n', encoding="utf-8")
            self.assertTrue(audit.lakefile_has_external_deps(p_toml))

            p_lean = root / "ext.lean"
            p_lean.write_text('import Lake\nopen Lake DSL\nrequire mathlib from git "https://example.com"\n', encoding="utf-8")
            self.assertTrue(audit.lakefile_has_external_deps(p_lean))

            p_lean_comment = root / "comment.lean"
            p_lean_comment.write_text('-- require mathlib\npackage pure\n', encoding="utf-8")
            self.assertFalse(audit.lakefile_has_external_deps(p_lean_comment))


if __name__ == "__main__":
    unittest.main()
