#!/usr/bin/env python3
"""Cost, throughput, and model-efficiency tracker for open-proofs.

Inspects ledger/queue.json attempt logs, ledger/results.json verdicts, and
work/swarm + work/workers telemetry logs to compute pass rates, durations,
and recorded or estimated API cost per verified proof.
"""

from __future__ import annotations

import argparse
import collections
import datetime as dt
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

COST_RE = re.compile(r"(?:total[_\s-]*cost[_\s-]*usd|cost_usd|total cost)[\s:=]+\$?([0-9]+(?:\.[0-9]+)?)", re.I)


def parse_iso(ts: str | None) -> dt.datetime | None:
    if not ts:
        return None
    try:
        return dt.datetime.fromisoformat(ts.replace("Z", "+00:00"))
    except ValueError:
        return None


def scan_swarm_logs(root: Path) -> dict:
    """Extract per-run cost/duration metrics from work/swarm and work/workers."""
    records = []
    # Structured telemetry files from worktree_swarm.py
    wdir = root / "work" / "workers" / "runs"
    if wdir.exists():
        for p in sorted(wdir.glob("*.json")):
            try:
                records.append(json.loads(p.read_text(encoding="utf-8")))
            except (OSError, json.JSONDecodeError):
                pass
    # Legacy swarm logs
    sdir = root / "work" / "swarm"
    log_costs = []
    if sdir.exists():
        for p in sorted(sdir.glob("*.log")):
            try:
                text = p.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            m = COST_RE.search(text[-4000:])
            if m:
                log_costs.append({"file": p.name, "cost_usd": float(m.group(1))})
    return {"structured_runs": records, "legacy_log_costs": log_costs}


def analyze_telemetry(root: Path = ROOT) -> dict:
    qf = root / "ledger" / "queue.json"
    rf = root / "ledger" / "results.json"
    targets = json.loads(qf.read_text(encoding="utf-8")).get("targets", []) if qf.exists() else []
    results = json.loads(rf.read_text(encoding="utf-8")).get("results", {}) if rf.exists() else {}

    by_agent: dict[str, dict] = collections.defaultdict(
        lambda: {"attempts": 0, "proved": 0, "failed": 0, "blocked": 0, "misformalization": 0, "total_minutes": 0.0, "timed_attempts": 0}
    )
    by_day = collections.Counter()
    by_tier = collections.Counter()
    total_attempts = 0
    total_minutes = 0.0
    timed_attempts = 0

    for t in targets:
        tier = t.get("tier") or "unknown"
        if t.get("status") == "proved":
            by_tier[tier] += 1
        for a in t.get("attempts", []):
            total_attempts += 1
            agent = a.get("agent") or "unknown"
            # Normalize worker slot names (swarm-w0 -> swarm, prover-1 -> prover)
            group = re.sub(r"[-_](?:w?\d+)$", "", agent)
            rec = by_agent[group]
            rec["attempts"] += 1
            out = (a.get("outcome") or "").lower()
            if out == "proved":
                rec["proved"] += 1
            elif out == "blocked":
                rec["blocked"] += 1
            elif "misformalization" in out:
                rec["misformalization"] += 1
            else:
                rec["failed"] += 1
            t0 = parse_iso(a.get("started"))
            t1 = parse_iso(a.get("finished"))
            if t0 and t1 and t1 >= t0:
                mins = (t1 - t0).total_seconds() / 60.0
                if mins <= 360:  # ignore stale multi-day locks
                    rec["total_minutes"] += mins
                    rec["timed_attempts"] += 1
                    total_minutes += mins
                    timed_attempts += 1

    for cid, entry in results.items():
        chk = entry.get("check", {})
        ts = chk.get("checked_at") or ""
        if len(ts) >= 10:
            by_day[ts[:10]] += 1

    agent_summary = []
    for grp, st in sorted(by_agent.items(), key=lambda kv: (-kv[1]["proved"], -kv[1]["attempts"])):
        avg_m = round(st["total_minutes"] / st["timed_attempts"], 1) if st["timed_attempts"] else None
        rate = round(100.0 * st["proved"] / st["attempts"], 1) if st["attempts"] else 0.0
        agent_summary.append({
            "agent_group": grp,
            "attempts": st["attempts"],
            "proved": st["proved"],
            "blocked": st["blocked"],
            "failed": st["failed"],
            "misformalization": st["misformalization"],
            "pass_rate_pct": rate,
            "avg_minutes": avg_m,
        })

    swarm_data = scan_swarm_logs(root)
    structured = swarm_data["structured_runs"]
    recorded_spend = sum(float(r.get("cost_usd") or 0.0) for r in structured) + sum(
        float(c.get("cost_usd") or 0.0) for c in swarm_data["legacy_log_costs"]
    )
    by_model: dict[str, dict] = collections.defaultdict(lambda: {"runs": 0, "proved": 0, "cost_usd": 0.0, "minutes": 0.0})
    for r in structured:
        m = f"{r.get('cli', 'unknown')}/{r.get('model') or 'default'}"
        by_model[m]["runs"] += 1
        if r.get("outcome") == "proved":
            by_model[m]["proved"] += 1
        by_model[m]["cost_usd"] += float(r.get("cost_usd") or 0.0)
        by_model[m]["minutes"] += float(r.get("seconds") or 0.0) / 60.0

    model_rows = []
    for m, st in sorted(by_model.items()):
        cpp = round(st["cost_usd"] / st["proved"], 2) if st["proved"] and st["cost_usd"] > 0 else None
        model_rows.append({
            "model": m,
            "runs": st["runs"],
            "proved": st["proved"],
            "pass_rate_pct": round(100.0 * st["proved"] / st["runs"], 1) if st["runs"] else 0.0,
            "cost_usd": round(st["cost_usd"], 2),
            "cost_per_proof_usd": cpp,
            "avg_minutes": round(st["minutes"] / st["runs"], 1) if st["runs"] else None,
        })

    return {
        "generated_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "verified_results": len(results),
        "queue_attempts": total_attempts,
        "avg_attempt_minutes": round(total_minutes / timed_attempts, 1) if timed_attempts else None,
        "proved_by_tier": dict(by_tier),
        "results_by_day": dict(sorted(by_day.items())[-14:]),
        "agent_groups": agent_summary,
        "recorded_spend_usd": round(recorded_spend, 2),
        "model_breakdown": model_rows,
        "structured_run_count": len(structured),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="op costs", description="Track proof throughput, pass rates, and API spend.")
    ap.add_argument("--write", action="store_true", help="Save report to work/telemetry.json")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    rep = analyze_telemetry(ROOT)
    if args.write:
        out = ROOT / "work" / "telemetry.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    if args.json:
        print(json.dumps(rep, indent=2))
        return 0
    print(f"Efficiency & Cost Summary ({rep['verified_results']} verified results, {rep['queue_attempts']} logged queue attempts)")
    if rep["avg_attempt_minutes"] is not None:
        print(f"Average logged attempt time: {rep['avg_attempt_minutes']} min")
    if rep["recorded_spend_usd"] > 0:
        print(f"Recorded API spend in worker logs: ${rep['recorded_spend_usd']:.2f}")
    else:
        print("Recorded API spend: $0.00 yet (future `./op isolated-swarm` runs log exact spend automatically)")
    if rep["agent_groups"]:
        print("\nBy worker group:")
        for g in rep["agent_groups"][:10]:
            avg = f", avg {g['avg_minutes']}m" if g["avg_minutes"] is not None else ""
            print(f"  {g['agent_group']:<20} {g['proved']:>4}/{g['attempts']:<4} proved ({g['pass_rate_pct']:>5.1f}%{avg})")
    if rep["model_breakdown"]:
        print("\nBy model (structured runs):")
        for m in rep["model_breakdown"]:
            cpp = f", ${m['cost_per_proof_usd']:.2f}/proof" if m["cost_per_proof_usd"] is not None else ""
            print(f"  {m['model']:<28} {m['proved']}/{m['runs']} ({m['pass_rate_pct']}%, ${m['cost_usd']:.2f}{cpp})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
