import json
import pathlib
import tempfile
import unittest

import audit_paper_preflight as preflight


class TestAuditPaperPreflight(unittest.TestCase):
    def _make_paper(self, root: pathlib.Path, slug: str) -> pathlib.Path:
        p = root / "papers" / slug
        p.mkdir(parents=True, exist_ok=True)
        return p

    def test_clean_paper_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            p = self._make_paper(root, "2026-12-demo")
            (p / "main.tex").write_text(
                r"\bibitem{A2020} Foo. \url{https://github.com/org/repo/tree/main/papers/2026-12-demo}",
                encoding="utf-8",
            )
            (p / "main_zh.tex").write_text(r"\bibitem{A2020} 某文献。", encoding="utf-8")
            (p / "aixiv.json").write_text(
                json.dumps({"ai_contribution": "ai-assisted", "ai_statement": "Verified in Lean."}),
                encoding="utf-8",
            )
            (p / "WAVE1_REFEREE_AUDIT.md").write_text("# Audit\n", encoding="utf-8")
            errs = preflight.audit_paper_dir(p, repo_root=root, check_urls=False)
            self.assertEqual(errs, [])

    def test_multilingual_bibitem_mismatch_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            p = self._make_paper(root, "2026-12-demo")
            (p / "main.tex").write_text(r"\bibitem{A2020} A \bibitem{B2021} B", encoding="utf-8")
            (p / "main_zh.tex").write_text(r"\bibitem{A2020} A", encoding="utf-8")
            errs = preflight.audit_paper_dir(p, repo_root=root)
            self.assertTrue(any("bibliography mismatch" in e and "B2021" in e for e in errs))

    def test_ai_disclosure_conflict_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            p = self._make_paper(root, "2026-12-demo")
            (p / "WAVE1_REFEREE_AUDIT.md").write_text("# Audit\n", encoding="utf-8")
            (p / "aixiv.json").write_text(json.dumps({"ai_contribution": "none"}), encoding="utf-8")
            errs = preflight.audit_paper_dir(p, repo_root=root)
            self.assertEqual(len(errs), 2)

    def test_missing_main_branch_paper_path_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            p = self._make_paper(root, "2026-12-demo")
            (p / "main.tex").write_text(
                r"\url{https://github.com/org/repo/tree/main/papers/2026-12-nonexistent}",
                encoding="utf-8",
            )
            errs = preflight.audit_paper_dir(p, repo_root=root)
            self.assertTrue(any("does not exist in repo" in e for e in errs))

    def test_live_url_404_fails_when_enabled(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            p = self._make_paper(root, "2026-12-demo")
            (p / "main.tex").write_text(
                r"\url{https://github.com/org/repo/tree/main/papers/2026-12-demo}",
                encoding="utf-8",
            )
            errs = preflight.audit_paper_dir(
                p,
                repo_root=root,
                check_urls=True,
                url_checker=lambda u: (False, "HTTP 404"),
            )
            self.assertTrue(any("HTTP 404" in e for e in errs))



    def test_auto_publish_requires_abstract_and_pdf(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            pdir = root / "papers" / "2026-12-demo"
            (pdir / "paper").mkdir(parents=True)
            (pdir / "aixiv.json").write_text(
                json.dumps({
                    "title": "Demo",
                    "ai_contribution": "ai-assisted",
                    "ai_statement": "Verified.",
                    "auto_publish": True,
                }),
                encoding="utf-8",
            )
            errs = preflight.audit_paper_dir(pdir, repo_root=root)
            self.assertTrue(any("abstract" in e for e in errs), errs)
            self.assertTrue(any("main.pdf" in e for e in errs), errs)


    def test_xurl_package_forbidden(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            p = self._make_paper(root, "2026-12-demo")
            (p / "main.tex").write_text(r"\usepackage{xurl}", encoding="utf-8")
            errs = preflight.audit_paper_dir(p, repo_root=root)
            self.assertTrue(any("xurl" in e for e in errs), errs)

    def test_audit_latex_log_catches_overfull_and_missing_char(self) -> None:
        log = (
            "Overfull \\hbox (1.5pt too wide) in paragraph at lines 10--11\n"
            "Overfull \\hbox (12.4pt too wide) in paragraph at lines 20--21\n"
            "Missing character: There is no ß in font cmr10!\n"
            "LaTeX Warning: Reference `sec:missing' on page 2 undefined on input line 30.\n"
        )
        errs = preflight.audit_latex_log_text(log, "demo.tex", max_overfull_pt=2.0)
        self.assertEqual(len(errs), 3, errs)
        self.assertTrue(any("1 Overfull" in e and "12.4pt" in e for e in errs), errs)
        self.assertTrue(any("Missing character" in e for e in errs), errs)
        self.assertTrue(any("undefined reference" in e for e in errs), errs)

    def test_audit_latex_log_clean_below_threshold(self) -> None:
        log = "Overfull \\hbox (1.83pt too wide) in paragraph at lines 10--11\n"
        errs = preflight.audit_latex_log_text(log, "demo.tex", max_overfull_pt=2.0)
        self.assertEqual(errs, [])

if __name__ == "__main__":
    unittest.main()
