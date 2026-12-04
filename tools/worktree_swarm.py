#!/usr/bin/env python3
"""Isolated-worktree multi-model swarm runner for open-proofs.

Improvements over the shared-folder `./op swarm`:
1. Each worker runs in its own isolated Git worktree under work/workers/w<k>
   with instant APFS copy-on-write .lake cloning (or read-only symlink fallback),
   so parallel provers never collide on files or git staging.
2. Multi-model routing: picks fast/economical models for easy targets (d1-d2)
   and flagship models for hard or open targets (d3-d5, tier c), configured via
   op.config.json (`routing`).
3. Structured per-run telemetry written to work/workers/runs/<run_id>.json for
   cost-per-proof tracking in `./op costs` and `./op dashboard`.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

COST_RE = re.compile(r"(?:total[_\s-]*cost[_\s-]*usd|cost_usd|total cost)[\s:=]+\$?([0-9]+(?:\.[0-9]+)?)", re.I)


def load_config(root: Path = ROOT) -> dict:
    cfg_path = root / "op.config.json"
    if not cfg_path.exists():
        return {}
    return json.loads(cfg_path.read_text(encoding="utf-8"))


def choose_route(target: dict, cfg: dict, cli_override: str | None = None, model_override: str | None = None) -> dict:
    """Pick (cli, model, max_budget_usd, max_turns, tier_label) for a target."""
    routing = cfg.get("routing", {})
    tier = target.get("tier") or "a"
    diff = int(target.get("difficulty") or 3)
    if tier == "c" or diff >= 4:
        profile_name = "hard"
    elif diff <= 2 and tier == "a":
        profile_name = "fast"
    else:
        profile_name = "standard"
    prof = routing.get(profile_name, {})
    cli = cli_override or prof.get("cli") or cfg.get("prover_cli", "claude")
    model = model_override if model_override is not None else prof.get("model", cfg.get("prover_model", ""))
    budget_usd = float(prof.get("max_budget_usd", cfg.get("max_budget_usd", 25.0)))
    max_turns = int(prof.get("max_turns", cfg.get("max_turns", 150)))
    return {
        "profile": profile_name,
        "cli": cli,
        "model": model,
        "max_budget_usd": budget_usd,
        "max_turns": max_turns,
    }


def prepare_worktree(root: Path, slot_name: str, base_ref: str = "HEAD") -> Path:
    wt_root = root / "work" / "workers" / slot_name
    wt_root.parent.mkdir(parents=True, exist_ok=True)
    if wt_root.exists():
        subprocess.run(["git", "worktree", "remove", "--force", str(wt_root)], cwd=str(root), capture_output=True)
        shutil.rmtree(wt_root, ignore_errors=True)
    subprocess.run(["git", "worktree", "add", "--detach", str(wt_root), base_ref], cwd=str(root), check=True, capture_output=True)

    # Share .lake cleanly: APFS copy-on-write clone on macOS, symlink fallback otherwise
    src_lake = root / ".lake"
    dst_lake = wt_root / ".lake"
    if src_lake.exists() and not dst_lake.exists():
        cp = subprocess.run(["cp", "-cR", str(src_lake), str(dst_lake)], capture_output=True)
        if cp.returncode != 0:
            dst_lake.mkdir(parents=True, exist_ok=True)
            if (src_lake / "packages").exists():
                os.symlink(src_lake / "packages", dst_lake / "packages")
            if (src_lake / "build").exists():
                shutil.copytree(src_lake / "build", dst_lake / "build", symlinks=True)
    return wt_root


def cleanup_worktree(root: Path, wt_root: Path) -> None:
    subprocess.run(["git", "worktree", "remove", "--force", str(wt_root)], cwd=str(root), capture_output=True)
    shutil.rmtree(wt_root, ignore_errors=True)


def build_cli_cmd(cfg: dict, route: dict, prompt: str, wt_root: Path) -> list[str]:
    cli = route["cli"]
    tmpl = cfg["cli"][cli]
    mflag = [x.format(model=route["model"]) for x in cfg.get("model_flag", {}).get(cli, [])] if route["model"] else []
    bmap = cfg.get("budget_flag", {})
    bflag = (
        [x.format(max_budget_usd=f"{route['max_budget_usd']:g}") for x in bmap.get(cli, [])]
        if route["max_budget_usd"] > 0
        else []
    )
    out = []
    for part in tmpl:
        if part == "{model_flag}":
            out.extend(mflag)
        elif part == "{budget_flag}":
            out.extend(bflag)
        else:
            out.append(part.format(prompt=prompt, max_turns=route["max_turns"], root=str(wt_root)))
    return [x for x in out if x]


def record_run(root: Path, payload: dict) -> Path:
    runs_dir = root / "work" / "workers" / "runs"
    runs_dir.mkdir(parents=True, exist_ok=True)
    ts = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    slug = re.sub(r"[^A-Za-z0-9._-]+", "_", payload.get("target", "run"))[:60]
    p = runs_dir / f"{ts}-{payload.get('slot', 'w0')}-{slug}.json"
    p.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return p


def main(argv: list[str] | None = None) -> int:
    import op as opmod

    ap = argparse.ArgumentParser(prog="op isolated-swarm", description="Isolated-worktree multi-model swarm runner.")
    ap.add_argument("--provers", type=int, help="Parallel isolated workers (default from op.config.json).")
    ap.add_argument("--budget", type=int, default=1, help="Number of targets to attempt (default 1).")
    ap.add_argument("--cli", help="Override CLI for all targets (e.g. claude, codex).")
    ap.add_argument("--model", help="Override model for all targets.")
    ap.add_argument("--dry-run", action="store_true", help="Show routing plan without launching workers.")
    args = ap.parse_args(argv)

    cfg = load_config(ROOT)
    n = args.provers or int(cfg.get("provers", 2))
    timeout = 60 * int(cfg.get("worker_timeout_minutes", 120))

    if args.dry_run:
        q = opmod.load_queue()
        pending = [t for t in q.get("targets", []) if t.get("status") == "pending"]
        pending.sort(key=opmod.sort_key)
        sample = pending[: max(1, min(args.budget or n, 5))]
        print(f"isolated-swarm dry run: {n} worker slot(s), budget={args.budget}, showing next {len(sample)} route(s):")
        for t in sample:
            r = choose_route(t, cfg, args.cli, args.model)
            print(f"  {t['id']} (tier {t.get('tier')} d{t.get('difficulty')}) -> "
                  f"profile={r['profile']} cli={r['cli']} model={r['model'] or 'default'} budget=${r['max_budget_usd']:g}")
        return 0

    running: dict = {}
    started = 0
    logdir = ROOT / "work" / "workers" / "logs"
    logdir.mkdir(parents=True, exist_ok=True)
    print(f"isolated-swarm: {n} isolated worker(s), budget={args.budget or 'unlimited'}")

    try:
        while True:
            for slot in list(running):
                info = running[slot]
                proc = info["proc"]
                if proc.poll() is None and (time.time() - info["t0"]) < timeout:
                    continue
                with contextlib.suppress(ProcessLookupError, PermissionError):
                    os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                info["fh"].close()
                elapsed = round(time.time() - info["t0"], 1)
                log_txt = info["log_path"].read_text(encoding="utf-8", errors="ignore")
                m = COST_RE.search(log_txt[-4000:])
                cost = float(m.group(1)) if m else 0.0

                # Harvest any committed proof files back from the isolated worktree if it passed
                wt = info["wt"]
                wt_res = wt / "ledger" / "results.json"
                outcome = "failed"
                if wt_res.exists():
                    try:
                        rdata = json.loads(wt_res.read_text()).get("results", {})
                        if info["target"] in rdata and rdata[info["target"]].get("check", {}).get("verdict") == "PASS":
                            outcome = "proved"
                    except Exception:
                        pass
                if outcome == "proved":
                    # Copy newly created OpenProofs files back to root and run root check to record cleanly
                    diff_files = subprocess.check_output(
                        ["git", "diff", "--name-only", "HEAD~1..HEAD"], cwd=str(wt), text=True
                    ).splitlines()
                    for rel in diff_files:
                        if rel.startswith(("OpenProofs/", "outbox/")):
                            src = wt / rel
                            dst = ROOT / rel
                            if src.exists():
                                dst.parent.mkdir(parents=True, exist_ok=True)
                                shutil.copy2(src, dst)
                    subprocess.run([sys.executable, str(ROOT / "scripts" / "op.py"), "done", info["target"]], cwd=str(ROOT))
                else:
                    q = opmod.load_queue()
                    t = opmod.find_target(q, info["target"])
                    if t.get("status") == "in-progress":
                        opmod.cmd_giveup(argparse.Namespace(
                            target=info["target"], outcome="failed", no_commit=False,
                            notes=f"isolated worker {slot} ({info['route']['cli']}/{info['route']['model']}) exited code {proc.returncode}"
                        ))
                record_run(ROOT, {
                    "target": info["target"],
                    "slot": slot,
                    "cli": info["route"]["cli"],
                    "model": info["route"]["model"],
                    "profile": info["route"]["profile"],
                    "outcome": outcome,
                    "returncode": proc.returncode,
                    "seconds": elapsed,
                    "cost_usd": cost,
                    "log": str(info["log_path"].relative_to(ROOT)),
                })
                cleanup_worktree(ROOT, wt)
                del running[slot]
                print(f"isolated-swarm: {slot} finished {info['target']} -> {outcome} ({elapsed}s, ${cost:.2f})", flush=True)

            can_start = (not opmod.stop_requested()) and (not args.budget or started < args.budget)
            while can_start and len(running) < n:
                idx = next(i for i in range(n) if f"w{i}" not in running)
                slot = f"w{idx}"
                agent = f"iswarm-{slot}"
                t = opmod.claim(None, agent)
                if t is None:
                    can_start = False
                    break
                route = choose_route(t, cfg, args.cli, args.model)
                wt = prepare_worktree(ROOT, slot)
                prompt = opmod.PROVER_PROMPT.format(target=t["id"], agent=agent)
                cmd = build_cli_cmd(cfg, route, prompt, wt)
                log_path = logdir / f"{slot}-{opmod.slug(t['id'])}.log"
                fh = open(log_path, "w", encoding="utf-8")
                env = opmod.lean_env()
                env["OP_AGENT"] = agent
                proc = subprocess.Popen(cmd, cwd=str(wt), env=env, stdin=subprocess.DEVNULL,
                                        stdout=fh, stderr=subprocess.STDOUT, start_new_session=True)
                running[slot] = {"proc": proc, "target": t["id"], "t0": time.time(), "fh": fh,
                                 "wt": wt, "route": route, "log_path": log_path}
                started += 1
                print(f"isolated-swarm: {slot} started {t['id']} via {route['cli']}/{route['model'] or 'default'} (pid {proc.pid})", flush=True)
                can_start = (not opmod.stop_requested()) and (not args.budget or started < args.budget)

            if not running:
                break
            time.sleep(10)
    finally:
        for slot, info in list(running.items()):
            with contextlib.suppress(Exception):
                os.killpg(info["proc"].pid, signal.SIGKILL)
            with contextlib.suppress(Exception):
                info["fh"].close()
            cleanup_worktree(ROOT, info["wt"])

    print(f"isolated-swarm: done ({started} target(s) attempted)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
