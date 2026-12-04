#!/usr/bin/env python3
"""Unit tests for op.py, check.py, op.config.json, and .claude/settings.json guardrails."""

from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import check  # noqa: E402
import op  # noqa: E402


class SettingsAndConfigTests(unittest.TestCase):
    def test_claude_settings_restores_deny_guardrails(self) -> None:
        settings = json.loads((ROOT / ".claude" / "settings.json").read_text())
        deny = set(settings["permissions"]["deny"])
        for rule in (
            "Edit(OpenProofsChecker/**)",
            "Edit(scripts/**)",
            "Edit(tests/**)",
            "Edit(op.config.json)",
            "Edit(.claude/**)",
            "Edit(.mcp.json)",
            "Edit(AGENTS.md)",
            "Edit(.lake/**)",
            "Bash(git push*)",
            "Bash(git reset --hard*)",
            "Bash(gh)",
            "Bash(gh *)",
            "Bash(curl *)",
            "Bash(wget *)",
            "Bash(ssh *)",
            "Bash(lake update*)",
            "Bash(rm -rf *)",
        ):
            self.assertIn(rule, deny)

    def test_op_config_defaults_to_opus_and_bounded_budget(self) -> None:
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("OP_PROVER_MODEL", None)
            os.environ.pop("OP_MAX_BUDGET_USD", None)
            c = op.config()
        self.assertEqual(c["prover_model"], "opus")
        self.assertGreater(float(c["max_budget_usd"]), 0.0)
        self.assertIn("{budget_flag}", c["cli"]["claude"])
        self.assertEqual(c["budget_flag"]["claude"], ["--max-budget-usd", "{max_budget_usd}"])

    def test_swarm_command_respects_model_and_budget_defaults_and_overrides(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            queue = tmp / "queue.json"
            locks = tmp / "locks"
            target_locks = locks / "targets"
            queue.write_text(json.dumps({
                "targets": [{
                    "id": "Test.thm",
                    "tier": "a",
                    "difficulty": 1,
                    "priority": 100,
                    "ref_kind": "upstream",
                    "ref_module": "FormalConjectures.Test",
                    "ref_theorem": "Test.thm",
                    "status": "pending",
                    "attempts": [],
                }]
            }))
            captured: list[list[str]] = []

            def fake_fill(tmpl, values):
                res = op.fill.__wrapped__(tmpl, values) if hasattr(op.fill, "__wrapped__") else orig_fill(tmpl, values)
                captured.append(res)
                return res

            orig_fill = op.fill
            with mock.patch.object(op, "QUEUE", queue), \
                 mock.patch.object(op, "LOCKS", locks), \
                 mock.patch.object(op, "TARGET_LOCKS", target_locks), \
                 mock.patch.object(op, "NOTES", tmp / "notes"), \
                 mock.patch.object(op, "fill", side_effect=fake_fill), \
                 mock.patch.dict(os.environ, {}, clear=False):
                os.environ.pop("OP_PROVER_MODEL", None)
                os.environ.pop("OP_MAX_BUDGET_USD", None)
                rc = op.cmd_swarm(argparse.Namespace(
                    provers=1, cli=None, model=None, budget=1, max_budget_usd=None, dry_run=True
                ))
                self.assertEqual(rc, 0)
                self.assertEqual(len(captured), 1)
                self.assertIn("--model", captured[0])
                self.assertIn("opus", captured[0])
                self.assertIn("--max-budget-usd", captured[0])
                self.assertIn("25", captured[0])

                captured.clear()
                rc = op.cmd_swarm(argparse.Namespace(
                    provers=1, cli="codex", model=None, budget=1, max_budget_usd=None, dry_run=True
                ))
                self.assertEqual(rc, 0)
                self.assertNotIn("opus", captured[0])


class ClaimVerificationTests(unittest.TestCase):
    def test_ensure_claim_blocks_unverified_proved_and_promotes_after_pass(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            claims_path = tmp / "claims.json"
            results_path = tmp / "results.json"
            ledger_md = tmp / "ledger" / "LEDGER.md"
            ledger_md.parent.mkdir(parents=True)
            results_in_ledger = tmp / "ledger" / "results.json"
            queue_path = tmp / "queue.json"
            locks_dir = tmp / "locks"

            claims_path.write_text(json.dumps({"claims": []}))
            queue_path.write_text(json.dumps({
                "targets": [{
                    "id": "Erdos999.thm",
                    "tier": "a",
                    "ref_kind": "upstream",
                    "ref_module": "FormalConjectures.ErdosProblems.«999»",
                    "ref_theorem": "Erdos999.thm",
                    "scaffold": {
                        "file": "OpenProofs/Results/Erdos/P999_thm.lean",
                        "module": "OpenProofs.Results.Erdos.P999_thm",
                        "theorem": "OpenProofs.Erdos999.thm",
                    },
                    "status": "in-progress",
                }]
            }))
            args = argparse.Namespace(assessment=None, summary="", notes="", module=None, theorem=None)
            with mock.patch.object(op, "CLAIMS", claims_path), \
                 mock.patch.object(op, "RESULTS", results_in_ledger), \
                 mock.patch.object(op, "QUEUE", queue_path), \
                 mock.patch.object(op, "LOCKS", locks_dir), \
                 mock.patch.object(op, "ROOT", tmp), \
                 mock.patch.object(check, "trusted_base_hash", return_value="tb-hash"), \
                 mock.patch.object(check, "render_ledger"):
                cid = op.ensure_claim("Erdos999.thm", args)
                self.assertEqual(cid, "Erdos999.thm")
                saved = json.loads(claims_path.read_text())["claims"]
                self.assertEqual(len(saved), 1)
                self.assertEqual(saved[0]["assessment"], "unverified")

                # Failed check removes newly created unverified claim from both claims.json and results.json
                results_in_ledger.write_text(json.dumps({
                    "results": {
                        cid: {
                            "claim": json.loads(claims_path.read_text())["claims"][0],
                            "reference_source": {},
                            "check": {
                                "verdict": "FAIL",
                                "trusted_base_sha256": "tb-hash",
                                "layers": [],
                                "upstream_commit": "0" * 40,
                                "checked_at": "2026-11-10T00:00:00Z",
                            },
                        }
                    }
                }))
                op.finalize_claim_check(cid, args, passed=False, preexisting=False)
                self.assertEqual(json.loads(claims_path.read_text())["claims"], [])
                self.assertEqual(json.loads(results_in_ledger.read_text())["results"], {})

                # Re-add, record verified PASS, and promote to proved
                cid = op.ensure_claim("Erdos999.thm", args)
                results_in_ledger.write_text(json.dumps({
                    "results": {
                        cid: {
                            "claim": json.loads(claims_path.read_text())["claims"][0],
                            "reference_source": {},
                            "check": {
                                "verdict": "PASS",
                                "trusted_base_sha256": "tb-hash",
                                "layers": [],
                                "upstream_commit": "0" * 40,
                                "checked_at": "2026-11-10T00:00:00Z",
                            },
                        }
                    }
                }))
                op.finalize_claim_check(cid, args, passed=True, preexisting=False)
                promoted = json.loads(claims_path.read_text())["claims"][0]
                self.assertEqual(promoted["assessment"], "proved")
                res_claim = json.loads(results_in_ledger.read_text())["results"][cid]["claim"]
                self.assertEqual(res_claim["assessment"], "proved")

    def test_finish_rejects_mismatched_claim_for_proved_but_allows_misformalization_link(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            claims_path = tmp / "claims.json"
            results_in_ledger = tmp / "ledger" / "results.json"
            results_in_ledger.parent.mkdir(parents=True)
            queue_path = tmp / "queue.json"
            locks_dir = tmp / "locks"
            target_locks = locks_dir / "targets"
            notes_dir = tmp / "notes"

            other_claim = {
                "id": "Other.variant",
                "module": "OpenProofs.Results.Other",
                "theorem": "OpenProofs.Other.variant",
                "ref_kind": "variant",
                "ref_module": "OpenProofs.Statements.Other",
                "ref_theorem": "OpenProofs.Statements.Other.variant",
                "tier": "b",
                "assessment": "possible-misformalization",
                "summary": "",
                "notes": "",
            }
            claims_path.write_text(json.dumps({"claims": [other_claim]}))
            results_in_ledger.write_text(json.dumps({
                "results": {
                    "Other.variant": {
                        "claim": other_claim,
                        "reference_source": {},
                        "check": {
                            "verdict": "PASS",
                            "trusted_base_sha256": "tb-hash",
                            "layers": [],
                            "upstream_commit": "0" * 40,
                            "checked_at": "2026-11-25T00:00:00Z",
                        },
                    }
                }
            }))
            queue_path.write_text(json.dumps({
                "targets": [{
                    "id": "Target.thm",
                    "tier": "a",
                    "ref_kind": "upstream",
                    "ref_module": "FormalConjectures.Target",
                    "ref_theorem": "Target.thm",
                    "status": "in-progress",
                    "attempts": [{"started": "2026-11-25T00:00:00Z"}],
                }]
            }))
            with mock.patch.object(op, "CLAIMS", claims_path), \
                 mock.patch.object(op, "RESULTS", results_in_ledger), \
                 mock.patch.object(op, "QUEUE", queue_path), \
                 mock.patch.object(op, "LOCKS", locks_dir), \
                 mock.patch.object(op, "TARGET_LOCKS", target_locks), \
                 mock.patch.object(op, "NOTES", notes_dir), \
                 mock.patch.object(op, "ROOT", tmp), \
                 mock.patch.object(check, "trusted_base_hash", return_value="tb-hash"):
                with self.assertRaises(SystemExit) as cm:
                    op.cmd_finish(argparse.Namespace(
                        target="Target.thm", outcome="proved", notes="wrong link",
                        claim="Other.variant", retry=False
                    ))
                self.assertEqual(cm.exception.code, 3)

                rc = op.cmd_finish(argparse.Namespace(
                    target="Target.thm", outcome="possible-misformalization", notes="variant link",
                    claim="Other.variant", retry=False
                ))
                self.assertEqual(rc, 0)
                q = json.loads(queue_path.read_text())
                self.assertEqual(q["targets"][0]["status"], "possible-misformalization")

    def test_status_reports_stale_checker_passes_separately(self) -> None:
        import io
        from contextlib import redirect_stdout

        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            results_in_ledger = tmp / "ledger" / "results.json"
            results_in_ledger.parent.mkdir(parents=True)
            queue_path = tmp / "queue.json"
            queue_path.write_text(json.dumps({"targets": []}))
            results_in_ledger.write_text(json.dumps({
                "results": {
                    "A": {"claim": {"assessment": "proved"}, "check": {"verdict": "PASS", "trusted_base_sha256": "cur", "checked_at": "2026-11-25T00:00:00Z"}},
                    "B": {"claim": {"assessment": "proved"}, "check": {"verdict": "PASS", "trusted_base_sha256": "old", "checked_at": "2026-11-24T00:00:00Z"}},
                }
            }))
            buf = io.StringIO()
            with mock.patch.object(op, "RESULTS", results_in_ledger), \
                 mock.patch.object(op, "QUEUE", queue_path), \
                 mock.patch.object(op, "ROOT", tmp), \
                 mock.patch.object(op, "current_branch", return_value="test-branch"), \
                 mock.patch.object(check, "trusted_base_hash", return_value="cur"), \
                 redirect_stdout(buf):
                op.cmd_status(argparse.Namespace(brief=True))
            self.assertIn("claims: 2/2 PASS (1 current checker)", buf.getvalue())

    def test_reconciled_claims_json_has_no_unrecorded_proved_entries(self) -> None:
        claims = json.loads((ROOT / "claims.json").read_text())["claims"]
        results = json.loads((ROOT / "ledger" / "results.json").read_text())["results"]
        claim_ids = {c["id"] for c in claims}
        result_ids = set(results.keys())
        self.assertEqual(claim_ids, result_ids)
        unpassed_proved = [
            c["id"] for c in claims
            if c.get("assessment") == "proved" and results[c["id"]]["check"]["verdict"] != "PASS"
        ]
        self.assertEqual(unpassed_proved, [])


class SubprocessTimeoutTests(unittest.TestCase):
    def _grandchild_script(self, pid_file: Path) -> list[str]:
        code = (
            "import subprocess, sys, time\n"
            f"g = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])\n"
            f"open({str(pid_file)!r}, 'w').write(str(g.pid))\n"
            "print('spawned', flush=True)\n"
            "time.sleep(30)\n"
        )
        return [sys.executable, "-c", code]

    def _assert_pid_dead(self, pid: int) -> None:
        deadline = time.time() + 2.0
        while time.time() < deadline:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                return
            time.sleep(0.05)
        self.fail(f"grandchild pid {pid} survived process-group kill")

    def test_check_run_kills_process_group_and_never_hangs_pipes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            pid_file = Path(td) / "grandchild.pid"
            t0 = time.time()
            rc, out = check.run(self._grandchild_script(pid_file), Path(td), timeout=1)
            elapsed = time.time() - t0
            self.assertEqual(rc, 124)
            self.assertIn("timeout after 1s", out)
            self.assertLess(elapsed, 4.0)
            self.assertTrue(pid_file.exists())
            self._assert_pid_dead(int(pid_file.read_text().strip()))

    def test_op_run_proc_group_kills_process_group_and_never_hangs_pipes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            pid_file = Path(td) / "grandchild.pid"
            t0 = time.time()
            rc, out, timed_out = op.run_proc_group(
                self._grandchild_script(pid_file), Path(td), dict(os.environ), timeout=1
            )
            elapsed = time.time() - t0
            self.assertTrue(timed_out)
            self.assertEqual(rc, 124)
            self.assertIn("spawned", out)
            self.assertLess(elapsed, 4.0)
            self.assertTrue(pid_file.exists())
            self._assert_pid_dead(int(pid_file.read_text().strip()))


if __name__ == "__main__":
    unittest.main()
