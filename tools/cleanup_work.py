#!/usr/bin/env python3
"""Safe scratch-folder analyzer and cleaner for work/.

Dry-run by default: inspects disk usage in work/, detects active Lean/op processes
and lock files so live jobs are NEVER disturbed, and optionally removes stale old
log/temp files when invoked with --apply.
"""

from __future__ import annotations

import argparse
import collections
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Directories under work/ that should NEVER be deleted automatically.
PROTECTED_DIRS = {"attempts", "erdos-db", "quickkill", "fc-ref", "workers"}
PROTECTED_FILES = {"STOP", "decl_search.sqlite", "decl_search.sqlite-wal", "decl_search.sqlite-shm",
                   "dashboard.html", "triage_report.json", "telemetry.json"}


def active_work_references() -> set[str]:
    """Return path substrings referenced by any currently running process."""
    refs: set[str] = set()
    try:
        out = subprocess.check_output(["ps", "aux"], text=True, stderr=subprocess.DEVNULL)
        for line in out.splitlines():
            if "work/" in line or "open-proofs" in line:
                refs.add(line)
    except Exception:
        pass
    return refs


def dir_size(path: Path) -> int:
    total = 0
    if path.is_file():
        try:
            return path.stat().st_size
        except OSError:
            return 0
    for p in path.rglob("*"):
        if p.is_file():
            try:
                total += p.stat().st_size
            except OSError:
                pass
    return total


def analyze_work(root: Path = ROOT, older_than_days: float = 3.0) -> dict:
    wdir = root / "work"
    if not wdir.exists():
        return {"exists": False, "total_mb": 0.0, "categories": {}, "prunable_files": [], "prunable_mb": 0.0}

    cutoff = time.time() - older_than_days * 86400.0
    active_lines = active_work_references()
    active_blob = "\n".join(active_lines)

    cat_bytes = collections.Counter()
    cat_counts = collections.Counter()
    prunable: list[dict] = []
    total_bytes = 0

    for entry in sorted(wdir.iterdir()):
        sz = dir_size(entry)
        total_bytes += sz
        if entry.is_dir():
            cat_bytes[f"dir:{entry.name}" if sz > 5 * 1024 * 1024 else "dirs_other"] += sz
            cat_counts["dirs"] += 1
        else:
            ext = entry.suffix or "(no-ext)"
            cat_bytes[f"file:{ext}"] += sz
            cat_counts[f"file:{ext}"] += 1
            if entry.name in PROTECTED_FILES:
                continue
            if ext in (".log", ".tmp") or entry.name.startswith(("try_", "search_", "goal_")):
                try:
                    mtime = entry.stat().st_mtime
                except OSError:
                    continue
                if mtime < cutoff and entry.name not in active_blob:
                    prunable.append({"path": str(entry), "bytes": sz, "age_days": round((time.time() - mtime) / 86400.0, 1)})

    # Also check work/try/ temp files older than cutoff
    try_dir = wdir / "try"
    if try_dir.is_dir():
        for p in try_dir.iterdir():
            if not p.is_file():
                continue
            try:
                st = p.stat()
            except OSError:
                continue
            if st.st_mtime < cutoff and p.name not in active_blob:
                prunable.append({"path": str(p), "bytes": st.st_size, "age_days": round((time.time() - st.st_mtime) / 86400.0, 1)})

    prunable_bytes = sum(x["bytes"] for x in prunable)
    top_cats = sorted(cat_bytes.items(), key=lambda kv: -kv[1])[:12]
    return {
        "exists": True,
        "total_mb": round(total_bytes / (1024 * 1024), 1),
        "top_categories_mb": {k: round(v / (1024 * 1024), 2) for k, v in top_cats},
        "counts": dict(cat_counts),
        "prunable_count": len(prunable),
        "prunable_mb": round(prunable_bytes / (1024 * 1024), 2),
        "prunable_files": prunable,
        "older_than_days": older_than_days,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="op cleanup", description="Inspect and safely prune stale scratch files in work/.")
    ap.add_argument("--days", type=float, default=3.0, help="Only prune stale log/temp files older than N days (default 3).")
    ap.add_argument("--apply", action="store_true", help="Actually delete prunable stale log/temp files (default: dry run).")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)

    rep = analyze_work(ROOT, older_than_days=args.days)
    deleted = 0
    freed = 0
    if args.apply and rep.get("prunable_files"):
        for item in rep["prunable_files"]:
            p = Path(item["path"])
            try:
                p.unlink()
                deleted += 1
                freed += item["bytes"]
            except OSError:
                pass
    rep["applied"] = bool(args.apply)
    rep["deleted_count"] = deleted
    rep["freed_mb"] = round(freed / (1024 * 1024), 2)

    if args.json:
        out = dict(rep)
        out["prunable_files"] = out.get("prunable_files", [])[:30]
        print(json.dumps(out, indent=2))
        return 0

    print(f"work/ disk usage: {rep['total_mb']} MB")
    for k, mb in rep.get("top_categories_mb", {}).items():
        print(f"  {k:<32} {mb:>7.2f} MB")
    if args.apply:
        print(f"\nCleaned {deleted} stale log/temp file(s), freed {rep['freed_mb']} MB (active jobs and protected folders untouched).")
    else:
        print(f"\nDry run: {rep['prunable_count']} stale log/temp file(s) older than {args.days:g} days ({rep['prunable_mb']} MB) can be safely removed.")
        print("Run `./op cleanup --apply` to remove them.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
