import pathlib
import tempfile
import unittest

import audit_lean_imports_and_axioms as mod


class TestLeanAudit(unittest.TestCase):
    def test_ignores_comments_and_nested_block_comments(self):
        src = """
        /-! Zero sorry, zero native_decide, /- nested import Mathlib -/ still comment -/
        -- sorry admit native_decide
        import Mathlib.Data.Nat.Prime.Basic
        theorem ok : 1 + 1 = 2 := rfl
        """
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Ok.lean"
            p.write_text(src, encoding="utf-8")
            self.assertEqual(mod.audit_lean_file(p), [])
            self.assertEqual(mod.collect_mathlib_imports(pathlib.Path(td)), ["Mathlib.Data.Nat.Prime.Basic"])

    def test_bans_umbrella_mathlib_and_sorry(self):
        src = "import Mathlib\ntheorem bad : True := by sorry\n"
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Bad.lean"
            p.write_text(src, encoding="utf-8")
            v = mod.audit_lean_file(p)
            self.assertEqual(len(v), 2)
            self.assertIn("Umbrella", v[0])
            self.assertIn("sorry", v[1])


if __name__ == "__main__":
    unittest.main()
