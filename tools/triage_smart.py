#!/usr/bin/env python3
"""Smarter problem-picking, cluster discovery, feasibility scoring & full quick-scan.

Analyzes ledger/queue.json, OpenProofs/Lib/, and blocked sibling patterns to:
1. Flag pending problems in blocked/missing-machinery families before agents waste turns.
2. Group related pending problems into high-ROI clusters (3-in-1 / 9-in-1 opportunities).
3. Highlight pending targets that overlap with already-built OpenProofs/Lib/ helpers.
4. Safely run scripts/quickkill.py across subdirectories beyond ErdosProblems.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UP_FC = ROOT / ".lake" / "packages" / "formal_conjectures" / "FormalConjectures"

MISSING_MACHINERY_KEYWORDS = (
    "h-cobordism",
    "casson",
    "moise",
    "kummer criterion",
    "analytic class number",
    "hilbert class field",
    "matomaki-radziwill",
    "perelman",
    "ricci flow",
    "manifold homology",
    "singular homology of manifolds",
    "dead end",
    "not a time-boxed target",
    "do not retry",
)

KNOWN_UPSTREAM_SORRY_IN_DEF = {
    "FormalConjectures.ErdosProblems.«1055»",
    "FormalConjectures.Paper.HartshorneConjecture",
}


def load_lib_stems(root: Path = ROOT) -> dict[str, list[str]]:
    """Map normalized keywords from OpenProofs/Lib filenames to their module names."""
    lib_dir = root / "OpenProofs" / "Lib"
    by_key: dict[str, list[str]] = collections.defaultdict(list)
    if not lib_dir.exists():
        return {}
    for p in lib_dir.rglob("*.lean"):
        stem = p.stem
        # Normalize CamelCase and digits into searchable keys
        low = stem.lower()
        by_key[low].append(stem)
        # Extract ErdosNNN / OeisANNN / base prefix
        m = re.match(r"^(erdos\d+|p\d+|a\d+|collatz|hadamard|koethe|fuglede|monochromaticquantumgraph|vcdim|ramsey|sidon|agohgiuga|bbfour)", low)
        if m:
            by_key[m.group(1)].append(stem)
    return dict(by_key)


def blocked_families(targets: list[dict]) -> dict[str, dict]:
    """Identify files/prefixes where siblings were blocked for missing library machinery."""
    fam: dict[str, dict] = {}
    for t in targets:
        if t.get("status") != "blocked":
            continue
        mod = t.get("ref_module") or t.get("module") or ""
        prefix = (t.get("id") or "").split(".")[0]
        notes = " ".join(a.get("notes", "") for a in t.get("attempts", [])).lower()
        is_machinery = any(k in notes for k in MISSING_MACHINERY_KEYWORDS)
        for key in (mod, prefix):
            if not key:
                continue
            entry = fam.setdefault(key, {"count": 0, "missing_machinery": 0, "sample_reason": ""})
            entry["count"] += 1
            if is_machinery:
                entry["missing_machinery"] += 1
            if not entry["sample_reason"] and notes:
                entry["sample_reason"] = notes[:200]
    return fam


def lib_overlap_for(target: dict, lib_index: dict[str, list[str]]) -> list[str]:
    tid = (target.get("id") or "").lower()
    mod = (target.get("ref_module") or target.get("module") or "").lower()
    prefix = tid.split(".")[0]
    hits: set[str] = set()
    for key in (prefix, mod.rsplit(".", 1)[-1].strip("«»")):
        if key in lib_index:
            hits.update(lib_index[key])
    # Match numeric Erdos or OEIS ids (e.g. erdos283 -> Erdos283*, P283*)
    m = re.match(r"^erdos(\d+)$", prefix)
    if m:
        num = m.group(1)
        for k in (f"erdos{num}", f"p{num}"):
            if k in lib_index:
                hits.update(lib_index[k])
    m = re.match(r"^oeis(a\d+)$", prefix)
    if m:
        num = m.group(1)
        if num in lib_index:
            hits.update(lib_index[num])
    return sorted(hits)[:6]


def score_pending(target: dict, blocked_fam: dict[str, dict], lib_index: dict[str, list[str]]) -> dict:
    mod = target.get("ref_module") or target.get("module") or ""
    prefix = (target.get("id") or "").split(".")[0]
    stmt = target.get("statement") or ""
    tier = target.get("tier") or "a"
    diff = int(target.get("difficulty") or 3)
    cat = target.get("upstream_category") or target.get("category") or ""
    reasons: list[str] = []
    lib_hits = lib_overlap_for(target, lib_index)

    # Start with base score (higher = better next target)
    score = (6 - min(diff, 5)) * 20
    if tier == "a":
        score += 25
    elif tier == "b":
        score += 15
    if cat in ("test", "textbook", "API"):
        score += 18
    elif cat == "research solved":
        score += 8

    # Check red flags
    feasibility = "high"
    if mod in KNOWN_UPSTREAM_SORRY_IN_DEF:
        feasibility = "blocked-upstream"
        score -= 100
        reasons.append("upstream definition contains sorry")
    if "answer(" in stmt:
        feasibility = "needs-care"
        score -= 40
        reasons.append("value-question using answer(sorry) — check for misformalization or variant")
    b_info = blocked_fam.get(mod) or blocked_fam.get(prefix)
    if b_info and b_info["missing_machinery"] > 0:
        feasibility = "blocked-family"
        score -= 70
        reasons.append(f"{b_info['count']} sibling(s) blocked on missing math machinery")
    elif b_info and b_info["count"] >= 2:
        feasibility = "low"
        score -= 35
        reasons.append(f"{b_info['count']} sibling(s) previously blocked")

    if lib_hits:
        score += 22
        reasons.append(f"existing helper library match ({len(lib_hits)} file(s))")
    if target.get("upstream_formal_proof") or target.get("formal_proof"):
        score += 10
        reasons.append("external formal proof referenced upstream")

    if feasibility == "high" and diff >= 4 and not lib_hits:
        feasibility = "medium"

    return {
        "id": target["id"],
        "module": mod,
        "dir": target.get("dir") or (mod.split(".")[1] if len(mod.split(".")) > 1 else "Other"),
        "tier": tier,
        "difficulty": diff,
        "category": cat,
        "feasibility": feasibility,
        "priority_score": score,
        "lib_helpers": lib_hits,
        "reasons": reasons,
    }


def analyze_queue(root: Path = ROOT) -> dict:
    qf = root / "ledger" / "queue.json"
    q = json.loads(qf.read_text(encoding="utf-8"))
    targets = q.get("targets", [])
    rf = root / "ledger" / "results.json"
    proved_refs: set[str] = set()
    if rf.exists():
        rdata = json.loads(rf.read_text(encoding="utf-8")).get("results", {})
        for cid, e in rdata.items():
            if e.get("check", {}).get("verdict") == "PASS":
                proved_refs.add(cid)
                rt = e.get("claim", {}).get("ref_theorem")
                if rt:
                    proved_refs.add(rt)
    lib_index = load_lib_stems(root)
    b_fam = blocked_families(targets)

    scored = []
    already_proved_in_results = 0
    by_mod: dict[str, list[dict]] = collections.defaultdict(list)
    by_dir: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    feas_counts = collections.Counter()

    for t in targets:
        mod = t.get("ref_module") or t.get("module") or ""
        subdir = t.get("dir") or (mod.split(".")[1] if len(mod.split(".")) > 1 else "Other")
        by_dir[subdir][t.get("status", "unknown")] += 1
        if t.get("status") != "pending":
            continue
        if t.get("id") in proved_refs or t.get("ref_theorem") in proved_refs:
            already_proved_in_results += 1
            continue
        item = score_pending(t, b_fam, lib_index)
        scored.append(item)
        if mod:
            by_mod[mod].append(item)
        feas_counts[item["feasibility"]] += 1

    scored.sort(key=lambda x: (-x["priority_score"], x["difficulty"], x["id"]))

    # Build multi-problem clusters (2+ pending targets in the same upstream module)
    clusters = []
    for mod, items in by_mod.items():
        if len(items) < 2:
            continue
        avg_score = sum(i["priority_score"] for i in items) / len(items)
        has_blocked = any(i["feasibility"] in ("blocked-family", "blocked-upstream") for i in items)
        lib_matches = sorted({h for i in items for h in i["lib_helpers"]})
        tier_a = sum(1 for i in items if i["tier"] == "a")
        tier_c = sum(1 for i in items if i["tier"] == "c")
        cluster_score = round(avg_score + min(len(items), 10) * 3.5 + (15 if lib_matches else 0) - (50 if has_blocked else 0), 1)
        clusters.append({
            "module": mod,
            "count": len(items),
            "tier_a": tier_a,
            "tier_c": tier_c,
            "cluster_score": cluster_score,
            "blocked_family": has_blocked,
            "lib_helpers": lib_matches[:6],
            "sample_targets": [i["id"] for i in items[:5]],
        })
    clusters.sort(key=lambda c: (-c["cluster_score"], -c["count"], c["module"]))

    # Quickkill coverage check
    qk_file = root / "work" / "quickkill" / "results.jsonl"
    qk_scanned_dirs = collections.Counter()
    qk_hits = 0
    if qk_file.exists():
        for line in qk_file.read_text(encoding="utf-8", errors="ignore").splitlines():
            if not line.strip():
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            f = rec.get("file", "")
            parts = f.split("/")
            sd = parts[1] if len(parts) > 1 else "Other"
            qk_scanned_dirs[sd] += 1
            if rec.get("ok"):
                qk_hits += 1

    return {
        "total_targets": len(targets),
        "pending_count": len(scored),
        "feasibility_breakdown": dict(feas_counts),
        "by_subdir": {k: dict(v) for k, v in sorted(by_dir.items())},
        "lib_assisted_pending": sum(1 for s in scored if s["lib_helpers"]),
        "blocked_family_pending": feas_counts.get("blocked-family", 0) + feas_counts.get("blocked-upstream", 0),
        "top_targets": scored[:25],
        "top_clusters": clusters[:25],
        "quickscan_status": {
            "scanned_by_subdir": dict(qk_scanned_dirs),
            "total_hits_recorded": qk_hits,
            "unscanned_subdirs": sorted(d for d in by_dir if d not in qk_scanned_dirs and by_dir[d].get("pending", 0) > 0),
        },
    }


def cmd_report(args: argparse.Namespace) -> int:
    rep = analyze_queue(ROOT)
    if args.write:
        out_path = ROOT / "work" / "triage_report.json"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
    if args.json:
        print(json.dumps(rep, indent=2))
        return 0
    print(f"Smart Triage Report ({rep['pending_count']:,} pending / {rep['total_targets']:,} total)")
    print("Feasibility breakdown:", ", ".join(f"{k}={v}" for k, v in sorted(rep["feasibility_breakdown"].items())))
    print(f"Pending targets with existing OpenProofs/Lib helpers: {rep['lib_assisted_pending']}")
    print(f"Pending targets flagged in blocked families / sorry-in-def: {rep['blocked_family_pending']}")
    unscanned = rep["quickscan_status"]["unscanned_subdirs"]
    print(f"Quick-scan unscanned subdirs ({len(unscanned)}): {', '.join(unscanned[:10]) or 'none'}")
    print(f"\nTop {args.top} recommended single targets:")
    for item in rep["top_targets"][: args.top]:
        why = "; ".join(item["reasons"]) or f"tier {item['tier']} d{item['difficulty']} ({item['category']})"
        print(f"  [{item['priority_score']:>3}] {item['id']}  ({item['feasibility']}) — {why}")
    print(f"\nTop {min(args.top, 10)} multi-problem clusters (knock out siblings together):")
    for cl in rep["top_clusters"][: min(args.top, 10)]:
        lib_note = f" | Lib: {', '.join(cl['lib_helpers'][:2])}" if cl["lib_helpers"] else ""
        print(f"  [{cl['cluster_score']:>5.1f}] {cl['module']} ({cl['count']} pending: {cl['tier_a']} solved, {cl['tier_c']} open){lib_note}")
    return 0


def cmd_clusters(args: argparse.Namespace) -> int:
    rep = analyze_queue(ROOT)
    clusters = rep["top_clusters"]
    if args.tier == "a":
        clusters = [c for c in clusters if c["tier_a"] > 0]
    elif args.tier == "c":
        clusters = [c for c in clusters if c["tier_c"] > 0]
    clusters = clusters[: args.limit]
    if args.json:
        print(json.dumps(clusters, indent=2))
        return 0
    for c in clusters:
        print(f"[{c['cluster_score']:>5.1f}] {c['module']} ({c['count']} pending)")
        print(f"        samples: {', '.join(c['sample_targets'])}")
    return 0


def cmd_quickscan(args: argparse.Namespace) -> int:
    if not UP_FC.exists():
        print(f"quickscan: upstream directory missing: {UP_FC}", file=sys.stderr)
        return 2
    if args.subdirs == "all":
        subdirs = sorted(p.name for p in UP_FC.iterdir() if p.is_dir())
    else:
        subdirs = [s.strip() for s in args.subdirs.split(",") if s.strip()]
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env["PATH"] = f"{Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"
    for sd in subdirs:
        if not (UP_FC / sd).is_dir():
            print(f"quickscan: skipping unknown subdir {sd}", file=sys.stderr)
            continue
        cmd = [
            sys.executable,
            str(ROOT / "scripts" / "quickkill.py"),
            "--subdir", sd,
            "--workers", str(args.workers),
            "--timeout", str(args.timeout),
            "--resume",
        ]
        if args.limit:
            cmd += ["--limit", str(args.limit)]
        print(f"=== quickscan: {sd} ===", flush=True)
        rc = subprocess.call(cmd, cwd=str(ROOT), env=env)
        if rc != 0:
            print(f"quickscan: {sd} exited with {rc}", file=sys.stderr)
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="op smart-triage", description="Feasibility scoring, clusters, and full quick-scan.")
    sub = ap.add_subparsers(dest="subcmd", required=True)

    p = sub.add_parser("report", help="Score all pending targets and find high-ROI clusters.")
    p.add_argument("--top", type=int, default=12)
    p.add_argument("--write", action="store_true", help="Write work/triage_report.json")
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("clusters", help="List top multi-problem clusters.")
    p.add_argument("--tier", choices=["a", "c", "all"], default="all")
    p.add_argument("--limit", type=int, default=15)
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("quickscan", help="Run capped quickkill sweep across upstream subdirectories.")
    p.add_argument("--subdirs", default="all", help="Comma-separated subdirs or 'all'")
    p.add_argument("--limit", type=int, default=20, help="Max files per subdir (0 = unlimited)")
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--timeout", type=int, default=180)

    args = ap.parse_args(argv)
    return {"report": cmd_report, "clusters": cmd_clusters, "quickscan": cmd_quickscan}[args.subcmd](args)


if __name__ == "__main__":
    sys.exit(main())
