#!/usr/bin/env python3
"""Unit tests for tools/ (math_bench, smart_search, triage_smart, cost_tracker,
cleanup_work, worktree_swarm, publish_check, dashboard)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

from tools import (  # noqa: E402
    cleanup_work,
    cost_tracker,
    dashboard,
    math_bench,
    publish_check,
    smart_search,
    triage_smart,
    worktree_swarm,
)


class TestNewTools(unittest.TestCase):
    def test_math_bench_status(self) -> None:
        info = math_bench.collect_status()
        self.assertIn("solvers", info)
        self.assertIn("python_packages", info)
        self.assertGreaterEqual(info["total_solvers"], 4)

    def test_smart_search_incremental_and_shape(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lake-manifest.json").write_text('{"packages": []}\n', encoding="utf-8")
            lib_dir = root / "OpenProofs" / "Lib"
            lib_dir.mkdir(parents=True)
            (lib_dir / "SamplePrime.lean").write_text(
                "namespace OpenProofs.Lib\n"
                "/-- Custom prime divisibility bound. -/\n"
                "theorem prime_divisor_bound (p n : Nat) (hp : Nat.Prime p) : p <= n + 1 := by\n"
                "  sorry\n"
                "end OpenProofs.Lib\n",
                encoding="utf-8",
            )
            db = root / "work" / "decl_search.sqlite"
            res = smart_search.ensure_index(root=root, db_path=db)
            self.assertEqual(res["total_decls"], 1)

            # Second call with no edits should update 0 files
            res2 = smart_search.ensure_index(root=root, db_path=db)
            self.assertEqual(res2["local"]["updated_files"], 0)

            hits = smart_search.search_find("prime divisibility", root=root, db_path=db)
            self.assertTrue(hits)
            self.assertEqual(hits[0]["tier"], "lib")
            self.assertIn("prime_divisor_bound", hits[0]["full_name"])

            shape_hits = smart_search.search_shape(["Nat.Prime"], conclusion="<=", root=root, db_path=db)
            self.assertEqual(len(shape_hits), 1)

    def test_triage_smart_report_and_clusters(self) -> None:
        rep = triage_smart.analyze_queue(ROOT)
        self.assertGreater(rep["total_targets"], 100)
        self.assertIn("feasibility_breakdown", rep)
        self.assertIsInstance(rep["top_clusters"], list)
        self.assertGreater(rep["blocked_family_pending"], 0)

    def test_worktree_swarm_routing(self) -> None:
        cfg = worktree_swarm.load_config(ROOT)
        easy = worktree_swarm.choose_route({"id": "X", "tier": "a", "difficulty": 1}, cfg)
        hard = worktree_swarm.choose_route({"id": "Y", "tier": "c", "difficulty": 4}, cfg)
        self.assertEqual(easy["profile"], "fast")
        self.assertEqual(hard["profile"], "hard")
        self.assertLessEqual(easy["max_budget_usd"], hard["max_budget_usd"])

    def test_cost_tracker(self) -> None:
        rep = cost_tracker.analyze_telemetry(ROOT)
        self.assertGreater(rep["verified_results"], 0)
        self.assertIn("agent_groups", rep)

    def test_cleanup_work_dry_run(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            w = root / "work"
            w.mkdir()
            old = w / "stale.log"
            old.write_text("old log\n", encoding="utf-8")
            import os
            past = 1_000_000_000
            os.utime(old, (past, past))
            protected = w / "dashboard.html"
            protected.write_text("<html/>", encoding="utf-8")
            os.utime(protected, (past, past))

            rep = cleanup_work.analyze_work(root, older_than_days=1.0)
            self.assertEqual(rep["prunable_count"], 1)
            self.assertTrue(old.exists())  # dry run never deletes
            self.assertTrue(protected.exists())

    def test_publish_check_and_dashboard_generation(self) -> None:
        rep = publish_check.run_publish_check(ROOT, fast=True)
        self.assertTrue(rep["checks"]["pins_and_lakefile"]["ok"])
        self.assertTrue(rep["checks"]["privacy"]["ok"])
        self.assertTrue(rep["checks"]["outbox_audit"]["ok"], msg=rep["checks"]["outbox_audit"])
        self.assertTrue(rep["checks"]["readme_sync"]["ok"], msg=rep["checks"]["readme_sync"])

        with tempfile.TemporaryDirectory() as td:
            out_html = Path(td) / "dashboard.html"
            written = dashboard.generate_dashboard(ROOT, out_html)
            self.assertTrue(written.exists())
            text = written.read_text(encoding="utf-8")
            self.assertIn("Open Proofs — Founder Dashboard", text)
            self.assertIn("Review Inbox", text)
            # Ensure embedded JSON parses cleanly
            marker = "const DATA = "
            start = text.index(marker) + len(marker)
            end = text.index(";\n\nconst esc", start)
            parsed = json.loads(text[start:end].replace("<\\/", "</"))
            self.assertGreater(parsed["kpis"]["verified_total"], 0)


if __name__ == "__main__":
    unittest.main()
