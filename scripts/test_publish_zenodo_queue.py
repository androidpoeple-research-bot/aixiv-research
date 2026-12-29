#!/usr/bin/env python3
"""Unit tests for scripts/publish_zenodo_queue.py."""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import tempfile
import unittest

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import publish_zenodo_queue as pzq  # noqa: E402


class TestPublishZenodoQueue(unittest.TestCase):
    def test_find_pending_zenodo_manifests_filters_correctly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            papers = pathlib.Path(tmp) / "papers"
            # Eligible
            p1 = papers / "2026-12-eligible"
            p1.mkdir(parents=True)
            (p1 / "aixiv.json").write_text(
                json.dumps({"aixiv_id": "2612.09094", "zenodo_doi": None}),
                encoding="utf-8",
            )
            # Already minted
            p2 = papers / "2026-12-minted"
            p2.mkdir(parents=True)
            (p2 / "aixiv.json").write_text(
                json.dumps(
                    {"aixiv_id": "2612.09079", "zenodo_doi": "10.5281/zenodo.25550061"}
                ),
                encoding="utf-8",
            )
            # Missing aixiv_id
            p3 = papers / "2026-12-no-aixiv"
            p3.mkdir(parents=True)
            (p3 / "aixiv.json").write_text(
                json.dumps({"zenodo_doi": None}), encoding="utf-8"
            )
            # Opted out
            p4 = papers / "2026-12-opt-out"
            p4.mkdir(parents=True)
            (p4 / "aixiv.json").write_text(
                json.dumps(
                    {"aixiv_id": "2612.09999", "zenodo_doi": None, "auto_zenodo": False}
                ),
                encoding="utf-8",
            )

            found = pzq.find_pending_zenodo_manifests(papers)
            self.assertEqual([p.parent.name for p in found], ["2026-12-eligible"])

    def test_build_zenodo_metadata_injects_orcid_and_links(self) -> None:
        manifest = {
            "title": "Sample Theorem",
            "abstract": "Proof abstract.",
            "authors": ["MingKai Su"],
            "aixiv_id": "2612.09094",
            "repository_url": "https://github.com/androidpoeple-research-bot/aixiv-research/tree/main/papers/sample",
        }
        meta = pzq.build_zenodo_metadata(manifest, pathlib.Path("papers/sample"))
        self.assertEqual(meta["creators"][0]["orcid"], "0009-0008-2312-6913")
        self.assertEqual(meta["license"], "cc-by-4.0")
        idents = {r["relation"]: r["identifier"] for r in meta["related_identifiers"]}
        self.assertEqual(idents["isIdenticalTo"], "https://aixiv.online/abs/2612.09094")
        self.assertIn("papers/sample", idents["isSupplementedBy"])

    def test_find_existing_deposition_by_aixiv_or_title(self) -> None:
        deps = [
            {
                "id": 100,
                "submitted": True,
                "conceptdoi": "10.5281/zenodo.99",
                "title": "Exact Paper Title",
                "metadata": {
                    "related_identifiers": [
                        {"identifier": "https://aixiv.online/abs/2612.09094"}
                    ]
                },
            }
        ]
        self.assertEqual(
            pzq.find_existing_deposition(deps, "2612.09094", "Other Title")["id"],
            100,
        )
        self.assertEqual(
            pzq.find_existing_deposition(deps, "2612.00000", "exact   paper title")["id"],
            100,
        )
        self.assertIsNone(
            pzq.find_existing_deposition(deps, "2612.00000", "Unrelated Title")
        )

    def test_upload_and_verify_md5_detects_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = pathlib.Path(tmp) / "main.pdf"
            content = b"%PDF-1.4 mock content"
            pdf.write_bytes(content)
            good_md5 = hashlib.md5(content).hexdigest()

            def ok_req(method, url, token, **kwargs):
                return 200, {"checksum": f"md5:{good_md5}"}

            uploaded = pzq.upload_and_verify_md5(
                "https://zenodo.org/api/files/b1", [pdf], "tok", requester=ok_req
            )
            self.assertEqual(uploaded[0]["md5"], good_md5)

            def bad_req(method, url, token, **kwargs):
                return 200, {"checksum": "md5:00000000000000000000000000000000"}

            with self.assertRaises(RuntimeError):
                pzq.upload_and_verify_md5(
                    "https://zenodo.org/api/files/b1", [pdf], "tok", requester=bad_req
                )

    def test_update_readme_zenodo_doi_idempotent(self) -> None:
        readme = (
            "| Paper | Verification | Log | Zenodo DOI |\n"
            "| [Title](papers/2026-12-foo/) ([aiXiv:2612.09094](https://aixiv.online/abs/2612.09094)) | Lean | PR #1 | *Pending aiXiv review* |\n"
        )
        out = pzq.update_readme_zenodo_doi(
            readme, "2026-12-foo", "10.5281/zenodo.25559999"
        )
        self.assertIn(
            "[`10.5281/zenodo.25559999`](https://doi.org/10.5281/zenodo.25559999)", out
        )
        self.assertNotIn("*Pending aiXiv review*", out)
        self.assertEqual(
            pzq.update_readme_zenodo_doi(out, "2026-12-foo", "10.5281/zenodo.25559999"),
            out,
        )

    def test_publish_next_paper_skips_unlisted_and_publishes_listed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            papers = root / "papers"
            readme = root / "README.md"

            p_checking = papers / "2026-12-a-checking"
            (p_checking / "paper").mkdir(parents=True)
            (p_checking / "paper" / "main.pdf").write_bytes(b"%PDF-checking")
            (p_checking / "aixiv.json").write_text(
                json.dumps(
                    {
                        "title": "Checking Paper",
                        "abstract": "Abs A",
                        "aixiv_id": "2612.09082",
                        "zenodo_doi": None,
                    }
                ),
                encoding="utf-8",
            )

            p_listed = papers / "2026-12-b-listed"
            (p_listed / "paper").mkdir(parents=True)
            pdf_bytes = b"%PDF-listed"
            (p_listed / "paper" / "main.pdf").write_bytes(pdf_bytes)
            (p_listed / "aixiv.json").write_text(
                json.dumps(
                    {
                        "title": "Listed Paper",
                        "abstract": "Abs B",
                        "aixiv_id": "2612.09094",
                        "zenodo_doi": None,
                    }
                ),
                encoding="utf-8",
            )
            readme.write_text(
                "| [Listed](papers/2026-12-b-listed/) | Lean | PR #36 | *Pending aiXiv review* |\n",
                encoding="utf-8",
            )

            def fake_status(aid: str) -> dict:
                return {"aixiv_id": aid, "listed": aid == "2612.09094"}

            calls: list[tuple[str, str]] = []

            def fake_req(method: str, url: str, token: str, **kwargs):
                calls.append((method, url))
                if method == "GET" and "/deposit/depositions?size=100" in url:
                    return 200, []
                if method == "POST" and url.endswith("/deposit/depositions"):
                    return 201, {
                        "id": 777,
                        "links": {"bucket": "https://zenodo.org/api/files/bucket777"},
                    }
                if method == "PUT" and "bucket777/" in url:
                    md5 = hashlib.md5(kwargs["raw_body"]).hexdigest()
                    return 200, {"checksum": f"md5:{md5}"}
                if method == "POST" and url.endswith("/deposit/depositions/777/actions/publish"):
                    return 202, {
                        "id": 777,
                        "doi": "10.5281/zenodo.777",
                        "conceptdoi": "10.5281/zenodo.776",
                    }
                raise AssertionError(f"Unexpected call: {method} {url}")

            res = pzq.publish_next_paper(
                papers,
                readme,
                "secret-token",
                status_fetcher=fake_status,
                requester=fake_req,
            )
            self.assertEqual(len(res), 1)
            self.assertEqual(res[0]["slug"], "2026-12-b-listed")
            self.assertEqual(res[0]["zenodo_doi"], "10.5281/zenodo.776")
            self.assertEqual(res[0]["action"], "published")

            updated_manifest = json.loads(
                (p_listed / "aixiv.json").read_text(encoding="utf-8")
            )
            self.assertEqual(updated_manifest["zenodo_doi"], "10.5281/zenodo.776")
            self.assertIn("10.5281/zenodo.776", readme.read_text(encoding="utf-8"))



    def test_find_existing_deposition_prefers_submitted_over_draft(self) -> None:
        deps = [
            {
                "id": 10,
                "submitted": False,
                "title": "Demo Paper",
                "metadata": {"related_identifiers": [{"identifier": "https://aixiv.online/abs/2612.99999/"}]},
            },
            {
                "id": 11,
                "submitted": True,
                "conceptdoi": "10.5281/zenodo.99999",
                "title": "Demo Paper",
                "metadata": {"related_identifiers": [{"identifier": "http://aixiv.online/abs/2612.99999"}]},
            },
        ]
        found = pzq.find_existing_deposition(deps, "2612.99999", "Demo Paper")
        self.assertIsNotNone(found)
        self.assertEqual(found["id"], 11)
        self.assertTrue(found["submitted"])

    def test_pagination_and_non_list_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            papers = pathlib.Path(tmp) / "papers"
            readme = pathlib.Path(tmp) / "README.md"
            readme.write_text("# Demo\n", encoding="utf-8")
            pdir = papers / "2026-12-paged"
            (pdir / "paper").mkdir(parents=True)
            (pdir / "paper" / "main.pdf").write_bytes(b"%PDF-1.4 paged")
            (pdir / "aixiv.json").write_text(
                json.dumps({"title": "Paged Paper", "aixiv_id": "2612.88888", "zenodo_doi": None}),
                encoding="utf-8",
            )
            pages_seen = []

            def paged_req(method, url, token, **kwargs):
                if method == "GET" and "page=1" in url:
                    pages_seen.append(1)
                    return 200, [{"id": i, "submitted": True, "title": f"Other {i}"} for i in range(100)]
                if method == "GET" and "page=2" in url:
                    pages_seen.append(2)
                    return 200, [{
                        "id": 200,
                        "submitted": True,
                        "conceptdoi": "10.5281/zenodo.200",
                        "title": "Paged Paper",
                        "metadata": {"related_identifiers": [{"identifier": "https://aixiv.online/abs/2612.88888"}]},
                    }]
                raise AssertionError(f"Unexpected call: {method} {url}")

            res = pzq.publish_next_paper(
                papers,
                readme,
                token="fake",
                status_fetcher=lambda aid: {"aixiv_id": aid, "listed": True},
                requester=paged_req,
            )
            self.assertEqual(pages_seen, [1, 2])
            self.assertEqual(res[0]["action"], "backfilled")
            self.assertEqual(res[0]["zenodo_doi"], "10.5281/zenodo.200")

            def bad_req(method, url, token, **kwargs):
                return 200, {"error": "not-a-list"}

            (pdir / "aixiv.json").write_text(
                json.dumps({"title": "Paged Paper", "aixiv_id": "2612.88888", "zenodo_doi": None}),
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                pzq.publish_next_paper(
                    papers,
                    readme,
                    token="fake",
                    status_fetcher=lambda aid: {"aixiv_id": aid, "listed": True},
                    requester=bad_req,
                )


    def test_invalid_orcid_falls_back_to_canonical_orcid(self) -> None:
        self.assertTrue(pzq.is_valid_orcid("0009-0008-2312-6913"))
        self.assertFalse(pzq.is_valid_orcid("0009-0006-7494-9943"))
        manifest = {
            "title": "Bad ORCID Paper",
            "abstract": "Abs.",
            "authors": [{"name": "MingKai Su", "orcid": "0009-0006-7494-9943"}],
            "aixiv_id": "2612.10639",
        }
        meta = pzq.build_zenodo_metadata(manifest, pathlib.Path("papers/sample"))
        self.assertEqual(meta["creators"][0]["orcid"], "0009-0008-2312-6913")

    def test_publish_failure_deletes_orphan_draft(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            papers = root / "papers"
            readme = root / "README.md"
            readme.write_text("# Demo\n", encoding="utf-8")
            pdir = papers / "2026-12-fail-pub"
            (pdir / "paper").mkdir(parents=True)
            (pdir / "paper" / "main.pdf").write_bytes(b"%PDF-1.4 fail")
            (pdir / "aixiv.json").write_text(
                json.dumps({"title": "Fail Pub", "abstract": "Abs", "aixiv_id": "2612.55555", "zenodo_doi": None}),
                encoding="utf-8",
            )
            deleted: list[str] = []

            def fail_pub_req(method, url, token, **kwargs):
                if method == "GET" and "/deposit/depositions?size=100" in url:
                    return 200, []
                if method == "POST" and url.endswith("/deposit/depositions"):
                    return 201, {"id": 901, "links": {"bucket": "https://zenodo.org/api/files/b901"}}
                if method == "PUT" and "b901/" in url:
                    md5 = hashlib.md5(kwargs["raw_body"]).hexdigest()
                    return 200, {"checksum": f"md5:{md5}"}
                if method == "POST" and url.endswith("/deposit/depositions/901/actions/publish"):
                    raise RuntimeError("Zenodo HTTP 400")
                if method == "DELETE" and url.endswith("/deposit/depositions/901"):
                    deleted.append(url)
                    return 204, None
                raise AssertionError(f"Unexpected call: {method} {url}")

            with self.assertRaises(RuntimeError):
                pzq.publish_next_paper(
                    papers,
                    readme,
                    "tok",
                    status_fetcher=lambda aid: {"aixiv_id": aid, "listed": True},
                    requester=fail_pub_req,
                )
            self.assertEqual(len(deleted), 1)

    def test_stale_unpublished_draft_is_deleted_and_republished(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            papers = root / "papers"
            readme = root / "README.md"
            readme.write_text("# Demo\n", encoding="utf-8")
            pdir = papers / "2026-12-stale"
            (pdir / "paper").mkdir(parents=True)
            (pdir / "paper" / "main.pdf").write_bytes(b"%PDF-1.4 stale")
            (pdir / "aixiv.json").write_text(
                json.dumps({"title": "Stale Draft Paper", "abstract": "Abs", "aixiv_id": "2612.10639", "zenodo_doi": None}),
                encoding="utf-8",
            )
            calls: list[tuple[str, str]] = []

            def stale_req(method, url, token, **kwargs):
                calls.append((method, url))
                if method == "GET" and "/deposit/depositions?size=100" in url:
                    return 200, [{
                        "id": 25719897,
                        "submitted": False,
                        "title": "Stale Draft Paper",
                        "metadata": {"related_identifiers": [{"identifier": "https://aixiv.online/abs/2612.10639"}]},
                    }]
                if method == "DELETE" and url.endswith("/deposit/depositions/25719897"):
                    return 204, None
                if method == "POST" and url.endswith("/deposit/depositions"):
                    return 201, {"id": 25720001, "links": {"bucket": "https://zenodo.org/api/files/b25720001"}}
                if method == "PUT" and "b25720001/" in url:
                    md5 = hashlib.md5(kwargs["raw_body"]).hexdigest()
                    return 200, {"checksum": f"md5:{md5}"}
                if method == "POST" and url.endswith("/deposit/depositions/25720001/actions/publish"):
                    return 202, {"id": 25720001, "conceptdoi": "10.5281/zenodo.25720000"}
                raise AssertionError(f"Unexpected call: {method} {url}")

            res = pzq.publish_next_paper(
                papers,
                readme,
                "tok",
                status_fetcher=lambda aid: {"aixiv_id": aid, "listed": True},
                requester=stale_req,
            )
            self.assertEqual(len(res), 1)
            self.assertEqual(res[0]["action"], "published")
            self.assertEqual(res[0]["zenodo_doi"], "10.5281/zenodo.25720000")
            self.assertTrue(any(m == "DELETE" and u.endswith("/25719897") for m, u in calls))


    def test_build_artifact_bundle_is_deterministic_and_excludes_caches_and_pdfs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            pdir = pathlib.Path(tmp) / "2026-12-demo"
            (pdir / "lean").mkdir(parents=True)
            (pdir / ".lake" / "build").mkdir(parents=True)
            (pdir / "paper").mkdir(parents=True)
            pdf = pdir / "paper" / "main.pdf"
            pdf.write_bytes(b"%PDF-1.4")
            (pdir / "paper" / "main.tex").write_text("\\documentclass{article}\n", encoding="utf-8")
            (pdir / "paper" / "main.aux").write_text("aux", encoding="utf-8")
            (pdir / "lean" / "Proof.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            (pdir / ".lake" / "build" / "cache.olean").write_bytes(b"cache")

            b1 = pzq.build_artifact_bundle(pdir, exclude_paths={pdf})
            b2 = pzq.build_artifact_bundle(pdir, exclude_paths={pdf})
            self.assertIsNotNone(b1)
            assert b1 is not None and b2 is not None
            self.assertEqual(b1[0], "2026-12-demo-artifacts.tar.gz")
            self.assertEqual(b1[1], b2[1])

            import io, tarfile
            with tarfile.open(fileobj=io.BytesIO(b1[1]), mode="r:gz") as tf:
                names = tf.getnames()
            self.assertIn("2026-12-demo/lean/Proof.lean", names)
            self.assertIn("2026-12-demo/paper/main.tex", names)
            self.assertFalse(any("main.pdf" in n for n in names))
            self.assertFalse(any(".lake" in n for n in names))
            self.assertFalse(any("main.aux" in n for n in names))

    def test_backfill_artifact_bundles_creates_newversion_and_skips_already_bundled(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            p1 = root / "papers" / "2026-12-needs-bundle"
            (p1 / "lean").mkdir(parents=True)
            (p1 / "main.pdf").write_bytes(b"%PDF-1.4")
            (p1 / "lean" / "Main.lean").write_text("theorem x : True := trivial\n", encoding="utf-8")
            (p1 / "aixiv.json").write_text(
                json.dumps(
                    {
                        "title": "Needs Bundle",
                        "abstract": "Has Lean proof.",
                        "aixiv_id": "2612.11111",
                        "zenodo_doi": "10.5281/zenodo.1000",
                    }
                ),
                encoding="utf-8",
            )

            p2 = root / "papers" / "2026-12-already-bundled"
            p2.mkdir(parents=True)
            (p2 / "main.pdf").write_bytes(b"%PDF-1.4")
            (p2 / "aixiv.json").write_text(
                json.dumps(
                    {
                        "title": "Already Bundled",
                        "abstract": "Already done.",
                        "aixiv_id": "2612.22222",
                        "zenodo_doi": "10.5281/zenodo.2000",
                    }
                ),
                encoding="utf-8",
            )

            calls: list[tuple[str, str]] = []

            def fake_requester(method, url, token, **kwargs):
                calls.append((method, url))
                if method == "GET" and "/deposit/depositions?size=100" in url:
                    return 200, [
                        {
                            "id": 1001,
                            "conceptrecid": "1000",
                            "submitted": True,
                            "conceptdoi": "10.5281/zenodo.1000",
                            "doi": "10.5281/zenodo.1001",
                            "files": [{"filename": "main.pdf"}],
                        },
                        {
                            "id": 2001,
                            "conceptrecid": "2000",
                            "submitted": True,
                            "conceptdoi": "10.5281/zenodo.2000",
                            "doi": "10.5281/zenodo.2001",
                            "files": [
                                {"filename": "main.pdf"},
                                {"filename": "2026-12-already-bundled-artifacts.tar.gz"},
                            ],
                        },
                    ]
                if method == "POST" and url.endswith("/deposit/depositions/1001/actions/newversion"):
                    return 201, {
                        "links": {"latest_draft": "https://zenodo.org/api/deposit/depositions/1002"}
                    }
                if method == "GET" and url.endswith("/deposit/depositions/1002"):
                    return 200, {
                        "id": 1002,
                        "links": {"bucket": "https://zenodo.org/api/files/b1002"},
                        "metadata": {"publication_date": "2026-12-25"},
                    }
                if method == "PUT" and "files/b1002/" in url:
                    raw = kwargs["raw_body"]
                    return 200, {"checksum": f"md5:{hashlib.md5(raw).hexdigest()}"}
                if method == "PUT" and url.endswith("/deposit/depositions/1002"):
                    return 200, {"id": 1002}
                if method == "POST" and url.endswith("/deposit/depositions/1002/actions/publish"):
                    return 202, {
                        "id": 1002,
                        "conceptdoi": "10.5281/zenodo.1000",
                        "doi": "10.5281/zenodo.1002",
                    }
                raise AssertionError(f"Unexpected call: {method} {url}")

            results = pzq.backfill_artifact_bundles(
                root / "papers",
                token="fake-token",
                max_per_run=5,
                requester=fake_requester,
            )
            self.assertEqual(len(results), 1)
            self.assertEqual(results[0]["slug"], "2026-12-needs-bundle")
            self.assertEqual(results[0]["version_doi"], "10.5281/zenodo.1002")
            self.assertTrue(
                any(m == "PUT" and u.endswith("2026-12-needs-bundle-artifacts.tar.gz") for m, u in calls)
            )



    def test_api_request_retries_transient_504(self) -> None:
        import io
        import urllib.error
        from unittest import mock

        class FakeResp:
            status = 200
            def __enter__(self):
                return self
            def __exit__(self, *args):
                return False
            def read(self):
                return b'{"ok": true}'

        attempts = {"n": 0}
        sleeps: list[float] = []

        def fake_urlopen(req, timeout=120):
            attempts["n"] += 1
            if attempts["n"] < 3:
                raise urllib.error.HTTPError(
                    req.full_url, 504, "Gateway Time-out", {}, io.BytesIO(b"timeout")
                )
            return FakeResp()

        with mock.patch("urllib.request.urlopen", side_effect=fake_urlopen):
            status, body = pzq.api_request(
                "PUT",
                "https://zenodo.org/api/files/b1/demo.tar.gz",
                "tok",
                raw_body=b"abc",
                max_attempts=4,
                sleeper=sleeps.append,
            )
        self.assertEqual(status, 200)
        self.assertEqual(body, {"ok": True})
        self.assertEqual(attempts["n"], 3)
        self.assertEqual(sleeps, [2.0, 4.0])


if __name__ == "__main__":
    unittest.main()
