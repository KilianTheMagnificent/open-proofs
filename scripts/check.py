#!/usr/bin/env python3
"""open-proofs checker driver. The checker is the review: nothing else vouches for a result.

For each claim it runs five layers and passes only if all pass:

  1. integrity    pinned upstream commit, toolchain, clean dependency checkouts, and a
                  lakefile without options that could weaken checking.
  2. lint         source-level bans (sorry, axioms, native_decide, implemented_by/extern/
                  opaque, metaprogramming, notation, ...) and an import allowlist.
  3. build        `lake build` of the result module (and of a variant's statement module),
                  after deleting the candidate modules' build outputs so the .olean files
                  come from the current source.
  4. opcheck      Lean-level checks on the compiled environment (see
                  OpenProofsChecker/Main.lean): statement identical (as an `Expr`) to the
                  pinned reference, axioms in {propext, Classical.choice, Quot.sound} by a full
                  body walk, no axiom/opaque/unsafe/partial/implemented_by/extern/export/init
                  declarations, no shadowing, everything under `OpenProofs.`, kernel replay.
  5. leanchecker  an independent kernel replay of every candidate module with the
                  toolchain's own `leanchecker`.

Usage:
  python3 scripts/check.py --claim ID [--record]     check one claim from claims.json
  python3 scripts/check.py --all [--record]          check every claim
  python3 scripts/check.py --stale [--record]        check only claims missing/failing/stale vs trusted_base
  python3 scripts/check.py --adhoc --module M --theorem T --ref-module RM --ref-theorem R
                           [--ref-kind upstream|variant]
  python3 scripts/check.py --integrity               only the integrity layer

`--record` writes the verdicts to ledger/results.json and regenerates ledger/LEDGER.md.
Exit code 0 iff every checked claim passes.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import datetime as dt
import errno
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

try:
    import fcntl
except ImportError:  # pragma: no cover
    fcntl = None  # type: ignore[assignment]

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lint as lintmod  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
ELAN_BIN = Path.home() / ".elan" / "bin"
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TRUSTED_BASE = [
    "lakefile.toml",
    "lean-toolchain",
    "lake-manifest.json",
    "upstream.json",
    "OpenProofsChecker",
    "scripts/check.py",
    "scripts/lint.py",
]
FORBIDDEN_LAKEFILE_KEYS = [
    "moreLeanArgs", "weakLeanArgs", "moreServerArgs", "moreServerOptions", "moreGlobalServerArgs",
    "plugins", "dynlibs", "loadDynlibPaths", "precompileModules", "moreLinkArgs", "moreLinkObjs",
    "extraDepTargets", "moreLeancArgs", "weakLeancArgs", "nativeFacets",
]


def total_memory_mb() -> int:
    try:
        if sys.platform == "darwin":
            out = subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True, stderr=subprocess.DEVNULL).strip()
            return max(1024, int(out) // (1024 * 1024))
        pages = os.sysconf("SC_PHYS_PAGES")
        page_size = os.sysconf("SC_PAGE_SIZE")
        if pages > 0 and page_size > 0:
            return max(1024, (pages * page_size) // (1024 * 1024))
    except Exception:
        pass
    return 16384


def ram_safe_max_procs() -> int:
    """Hard ceiling on concurrent heavy Lean checker processes (~5-6 GB each).
    On a 48 GB Mac this allows at most 2 concurrent processes (~10-12 GB total)."""
    return max(1, (total_memory_mb() // 1024) // 20)


def max_check_procs(requested: int | None = None) -> int:
    if requested is None:
        raw = os.environ.get("OP_MAX_CHECK_PROCS", "1")
        try:
            requested = int(raw)
        except ValueError:
            requested = 1
    requested = max(1, requested)
    if os.environ.get("OP_ALLOW_UNSAFE_PROCS") == "1":
        return requested
    return min(requested, ram_safe_max_procs())


def default_max_rss_mb() -> int:
    raw = os.environ.get("OP_CHECK_MAX_RSS_MB")
    if raw:
        try:
            val = int(raw)
            if val > 0:
                return val
        except ValueError:
            pass
    # Default cap: 30% of system RAM, bounded between 8 GB and 14 GB (14 GB on a 48 GB Mac).
    return min(14336, max(8192, int(total_memory_mb() * 0.30)))


@contextlib.contextmanager
def check_slot(root: Path = ROOT, max_slots: int | None = None):
    """Global file-lock semaphore bounding concurrent heavy Lean verifier processes
    across all scripts and agents, so ad-hoc parallel loops cannot exhaust system RAM."""
    if fcntl is None:
        yield 0
        return
    slots = max_check_procs(max_slots)
    lock_dir = root / "work" / "locks"
    lock_dir.mkdir(parents=True, exist_ok=True)
    while True:
        for k in range(slots):
            fh = open(lock_dir / f"check.slot.{k}", "a+")
            try:
                fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError as e:
                fh.close()
                if e.errno not in (errno.EAGAIN, errno.EACCES):
                    raise
                continue
            try:
                yield k
            finally:
                fcntl.flock(fh, fcntl.LOCK_UN)
                fh.close()
            return
        time.sleep(0.5)


def env() -> dict:
    e = dict(os.environ)
    e["PATH"] = f"{ELAN_BIN}:{e.get('PATH', '')}"
    # Cap Lake's job pool and Lean's threads unless the caller set a value (see `op`).
    e.setdefault("LEAN_NUM_THREADS", os.environ.get("OP_LEAN_THREADS", "2"))
    return e


def _pgid_rss_mb(pgid: int) -> float:
    try:
        out = subprocess.check_output(["ps", "-axo", "pgid=,rss="], text=True, stderr=subprocess.DEVNULL)
    except Exception:
        return 0.0
    total_kb = 0
    target = str(pgid)
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == target:
            try:
                total_kb += int(parts[1])
            except ValueError:
                pass
    return total_kb / 1024.0


def run(cmd: list[str], cwd: Path, timeout: int = 3600, max_rss_mb: int | None = None) -> tuple[int, str]:
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env(),
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    if not max_rss_mb:
        try:
            out, err = proc.communicate(timeout=timeout)
            return proc.returncode, (out or "") + (err or "")
        except subprocess.TimeoutExpired as e:
            with contextlib.suppress(ProcessLookupError, PermissionError):
                os.killpg(proc.pid, signal.SIGKILL)
            out, err = proc.communicate()
            partial = ((out or "") + (err or "")).strip()
            msg = f"timeout after {timeout}s: {e}"
            return 124, f"{msg}\n{partial[-2000:]}" if partial else msg

    out_chunks: list[str] = []
    err_chunks: list[str] = []

    def _drain(stream, buf: list[str]) -> None:
        if stream is None:
            return
        try:
            buf.append(stream.read())
        except Exception:
            pass

    t_out = threading.Thread(target=_drain, args=(proc.stdout, out_chunks), daemon=True)
    t_err = threading.Thread(target=_drain, args=(proc.stderr, err_chunks), daemon=True)
    t_out.start()
    t_err.start()

    t0 = time.monotonic()
    last_mem = t0
    killed_reason: str | None = None
    kill_rc = 0
    while proc.poll() is None:
        now_t = time.monotonic()
        if now_t - t0 > timeout:
            killed_reason = f"timeout after {timeout}s"
            kill_rc = 124
            with contextlib.suppress(ProcessLookupError, PermissionError):
                os.killpg(proc.pid, signal.SIGKILL)
            break
        if now_t - last_mem >= 1.0:
            last_mem = now_t
            rss_mb = _pgid_rss_mb(proc.pid)
            if rss_mb > max_rss_mb:
                killed_reason = (
                    f"memory cap exceeded: process group used {rss_mb:.0f} MB > limit {max_rss_mb} MB "
                    f"(set OP_CHECK_MAX_RSS_MB to adjust)"
                )
                kill_rc = 137
                with contextlib.suppress(ProcessLookupError, PermissionError):
                    os.killpg(proc.pid, signal.SIGKILL)
                break
        time.sleep(0.25)

    proc.wait()
    t_out.join(timeout=5)
    t_err.join(timeout=5)
    combined = "".join(out_chunks) + "".join(err_chunks)
    if killed_reason is not None:
        partial = combined.strip()
        return kill_rc, f"{killed_reason}\n{partial[-2000:]}" if partial else killed_reason
    return proc.returncode, combined


def layer(name: str, ok: bool, detail, **extra) -> dict:
    d = {"layer": name, "ok": bool(ok), "detail": detail}
    d.update(extra)
    return d


# ---------------------------------------------------------------------------- integrity


def lakefile_problems(text: str) -> list[str]:
    probs = []
    for key in FORBIDDEN_LAKEFILE_KEYS:
        if re.search(rf"^\s*{key}\s*=", text, re.MULTILINE):
            probs.append(f"lakefile sets forbidden key `{key}`")
    for pat in (r"debug\.", r"skipKernelTC", r"trustLevel", r"\btrust\b"):
        if re.search(pat, text):
            probs.append(f"lakefile mentions `{pat}`")
    return probs


def integrity(root: Path = ROOT, pkgs_dir: Path | None = None) -> dict:
    probs: list[str] = []
    up = json.loads((root / "upstream.json").read_text())
    pinned = up["formal_conjectures"]["commit"]
    toolchain = (root / "lean-toolchain").read_text().strip()
    if toolchain != up["lean_toolchain"]:
        probs.append(f"lean-toolchain {toolchain!r} != upstream.json {up['lean_toolchain']!r}")
    if (root / "lakefile.lean").exists():
        probs.append("lakefile.lean exists (Lean-code lakefiles can run arbitrary code)")
    lakefile = (root / "lakefile.toml").read_text()
    probs += lakefile_problems(lakefile)
    m = re.search(r'name\s*=\s*"formal_conjectures"[^\[]*?rev\s*=\s*"([0-9a-f]+)"', lakefile, re.S)
    if not m or m.group(1) != pinned:
        probs.append(f"lakefile formal_conjectures rev {m.group(1) if m else None} != pinned {pinned}")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    pkgs_dir = pkgs_dir or (root / ".lake" / "packages")
    by_name = {p["name"]: p for p in manifest["packages"]}
    fc = by_name.get("formal_conjectures")
    if not fc or fc["rev"] != pinned:
        probs.append(f"manifest formal_conjectures rev {fc and fc['rev']} != pinned {pinned}")
    if "mathlib" in by_name and by_name["mathlib"]["rev"] != up.get("mathlib_rev"):
        probs.append(f"manifest mathlib rev {by_name['mathlib']['rev']} != upstream.json {up.get('mathlib_rev')}")
    pkg_states = {}
    for name, p in by_name.items():
        d = pkgs_dir / name
        if not d.is_dir():
            probs.append(f"package {name} missing at {d}")
            continue
        rc, head = run(["git", "-C", str(d), "rev-parse", "HEAD"], root)
        head = head.strip()
        if rc != 0 or head != p["rev"]:
            probs.append(f"package {name} HEAD {head} != manifest {p['rev']}")
        rc, st = run(["git", "-C", str(d), "status", "--porcelain", "--untracked-files=all"], root)
        if rc != 0 or st.strip():
            probs.append(f"package {name} working tree not clean: {st.strip()[:300]}")
        pkg_states[name] = head
    if fc:
        up_tc = (pkgs_dir / "formal_conjectures" / "lean-toolchain")
        if up_tc.exists() and up_tc.read_text().strip() != toolchain:
            probs.append(f"upstream lean-toolchain {up_tc.read_text().strip()} != ours {toolchain}")
    return layer("integrity", not probs, probs or "pinned upstream, clean packages, safe lakefile",
                 upstream_commit=pinned, toolchain=toolchain, packages=pkg_states)


def trusted_base_hash(root: Path = ROOT) -> str:
    h = hashlib.sha256()
    for item in TRUSTED_BASE:
        p = root / item
        files = sorted(p.rglob("*")) if p.is_dir() else [p]
        for f in files:
            if f.is_file() and "__pycache__" not in f.parts:
                h.update(str(f.relative_to(root)).encode() + b"\0" + f.read_bytes() + b"\0")
    return h.hexdigest()


def repo_state(root: Path = ROOT) -> dict:
    _, head = run(["git", "rev-parse", "HEAD"], root)
    _, st = run(["git", "status", "--porcelain"], root)
    return {"commit": head.strip(), "dirty": bool(st.strip())}


# ---------------------------------------------------------------------------- layers


def lint_layer(root: Path, module: str, ref_module: str | None, ref_kind: str) -> dict:
    findings = []
    files = lintmod.source_closure(root, module)
    missing = [str(p) for p in files if not p.exists()]
    for p in files:
        if p.exists():
            findings += [f.to_json() for f in lintmod.lint_file(p, lintmod.role_of(p, root), root)]
    if ref_kind == "variant" and ref_module:
        sp = lintmod.module_path(root, ref_module)
        if sp.exists():
            findings += [f.to_json() for f in lintmod.lint_file(sp, "statement", root)]
        else:
            missing.append(str(sp))
    probs = findings + [{"rule": "missing source", "file": m} for m in missing]
    return layer("lint", not probs, probs or f"{len(files)} file(s) clean")


def clean_outputs(root: Path, modules: list[str]) -> None:
    """Delete build outputs of candidate modules so they are rebuilt from source."""
    for m in modules:
        rel = Path(*[c.strip("«»") for c in m.split(".")])
        for base in (root / ".lake" / "build" / "lib" / "lean", root / ".lake" / "build" / "ir"):
            d = (base / rel).parent
            if d.is_dir():
                for f in d.glob(rel.name + ".*"):
                    f.unlink()


def olean_sha256(root: Path, module: str) -> str | None:
    rel = Path(*[c.strip("«»") for c in module.split(".")])
    p = root / ".lake" / "build" / "lib" / "lean" / rel.with_suffix(".olean")
    if not p.is_file():
        return None
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def build_layer(root: Path, targets: list[str]) -> dict:
    with check_slot(root, max_slots=1):
        rc, out = run(["lake", "build", *targets], root, max_rss_mb=default_max_rss_mb())
    tail = "\n".join(l for l in out.splitlines() if not l.startswith(("✔", "⣿", "info: ")))[-4000:]
    warn_sorry = "declaration uses 'sorry'" in out or "declaration uses `sorry`" in out
    return layer("build", rc == 0, tail.strip() or "ok", exit_code=rc, sorry_warning=warn_sorry)


def opcheck_layer(root: Path, claim: dict, replay: bool = True, max_slots: int | None = None) -> dict:
    cmd = ["lake", "exe", "opcheck", "--module", claim["module"], "--theorem", claim["theorem"],
           "--ref-module", claim["ref_module"], "--ref-theorem", claim["ref_theorem"],
           "--ref-kind", claim.get("ref_kind", "upstream")]
    if not replay:
        cmd.append("--no-replay")
    with check_slot(root, max_slots=max_slots):
        rc, out = run(cmd, root, max_rss_mb=default_max_rss_mb())
    js = None
    for line in out.splitlines()[::-1]:
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            try:
                js = json.loads(line)
                break
            except json.JSONDecodeError:
                pass
    if js is None:
        return layer("opcheck", False, f"no JSON from opcheck (exit {rc}): {out[-2000:]}", checks=[])
    ok = rc == 0 and js.get("verdict") == "PASS"
    failed = [c["name"] for c in js.get("checks", []) if not c["ok"]]
    return layer("opcheck", ok, "all Lean-level checks passed" if ok else f"failed: {failed}",
                 checks=js.get("checks", []), axioms=js.get("axioms", []),
                 candidate_modules=js.get("candidate_modules", []), lean_version=js.get("lean_version"),
                 statement_identity=js.get("statement_identity"), ref_axioms=js.get("ref_axioms"))


def leanchecker_layer(
    root: Path,
    modules: list[str],
    verified_cache: dict[str, tuple[str, str | None]] | None = None,
    cache_lock: threading.Lock | None = None,
    in_flight: dict[str, threading.Event] | None = None,
    max_slots: int | None = None,
) -> dict:
    if not modules:
        return layer("leanchecker", False, "no candidate modules to replay")
    errs = []
    reused = 0
    for m in modules:
        sha = olean_sha256(root, m) if verified_cache is not None else None
        wait_ev: threading.Event | None = None
        own_ev: threading.Event | None = None
        if verified_cache is not None and cache_lock is not None and sha is not None:
            while True:
                with cache_lock:
                    cached = verified_cache.get(m)
                    if cached is not None and cached[0] == sha:
                        if cached[1] is not None:
                            errs.append(cached[1])
                        else:
                            reused += 1
                        wait_ev = None
                        own_ev = None
                        break
                    if in_flight is not None and m in in_flight:
                        wait_ev = in_flight[m]
                    else:
                        if in_flight is not None:
                            own_ev = threading.Event()
                            in_flight[m] = own_ev
                        wait_ev = None
                        break
                if wait_ev is not None:
                    wait_ev.wait()
            if own_ev is None and (verified_cache.get(m) or (None, None))[0] == sha:
                continue
        try:
            with check_slot(root, max_slots=max_slots):
                rc, out = run(["lake", "env", "leanchecker", m], root, max_rss_mb=default_max_rss_mb())
            err_msg = None if rc == 0 else f"{m}: exit {rc}: {out.strip()[-1500:]}"
            if err_msg is not None:
                errs.append(err_msg)
            if verified_cache is not None and cache_lock is not None and sha is not None:
                with cache_lock:
                    verified_cache[m] = (sha, err_msg)
        finally:
            if own_ev is not None and cache_lock is not None and in_flight is not None:
                with cache_lock:
                    in_flight.pop(m, None)
                own_ev.set()
    detail = f"replayed {len(modules)} module(s)" + (f" ({reused} cached in batch)" if reused else "")
    return layer("leanchecker", not errs, errs or detail)


# ---------------------------------------------------------------------------- statement text


def decl_source(root: Path, module: str, decl: str, upstream: bool) -> dict:
    """Best-effort source text of a declaration's statement, for the human-readable ledger."""
    import triage  # local import; triage is not part of the trusted base

    base = root / ".lake" / "packages" / "formal_conjectures" if upstream else root
    path = lintmod.module_path(base, module)
    if not path.exists():
        return {}
    for d in triage.parse_file(path):
        if d["decl"] == decl:
            return {"file": str(path.relative_to(base)), "line": d["line"], "statement": d["statement"],
                    "category": d["category"], "formal_proof": d["formal_proof"], "sorry": d["sorry"]}
    return {"file": str(path.relative_to(base))}


# ---------------------------------------------------------------------------- driver


def _finalize_report(claim: dict, layers: list[dict], root: Path,
                     up: dict | None = None, tb_hash: str | None = None,
                     rstate: dict | None = None) -> dict:
    verdict = "PASS" if all(l["ok"] for l in layers) else "FAIL"
    up = up or json.loads((root / "upstream.json").read_text())
    return {
        "id": claim.get("id", "adhoc"),
        "verdict": verdict,
        "checked_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "upstream_commit": up["formal_conjectures"]["commit"],
        "toolchain": up["lean_toolchain"],
        "trusted_base_sha256": tb_hash or trusted_base_hash(root),
        "repo": rstate or repo_state(root),
        "axioms": next((l.get("axioms") for l in layers if l["layer"] == "opcheck"), None),
        "statement_identity": next((l.get("statement_identity") for l in layers if l["layer"] == "opcheck"), None),
        "ref_axioms": next((l.get("ref_axioms") for l in layers if l["layer"] == "opcheck"), None),
        "layers": layers,
    }


def check_claim(claim: dict, root: Path = ROOT, clean: bool = True, replay: bool = True,
                skip_integrity: bool = False, build_after_lint_fail: bool = False,
                prebuilt_layer: dict | None = None, integrity_layer_cached: dict | None = None,
                verified_cache: dict[str, tuple[str, str | None]] | None = None,
                cache_lock: threading.Lock | None = None,
                in_flight: dict[str, threading.Event] | None = None,
                max_slots: int | None = None,
                up: dict | None = None, tb_hash: str | None = None,
                rstate: dict | None = None) -> dict:
    kind = claim.get("ref_kind", "upstream")
    layers = []
    if not skip_integrity:
        layers.append(integrity_layer_cached if integrity_layer_cached is not None else integrity(root))
    layers.append(lint_layer(root, claim["module"], claim["ref_module"], kind))
    integrity_ok = all(l["ok"] for l in layers if l["layer"] == "integrity")
    allow_after_lint = build_after_lint_fail or os.environ.get("OP_BUILD_AFTER_LINT_FAIL") == "1"
    if all(l["ok"] for l in layers) or (integrity_ok and allow_after_lint):
        if prebuilt_layer is not None:
            b = prebuilt_layer
        else:
            # Candidate modules reachable through source imports: their outputs are rebuilt.
            src_mods = [".".join(p.relative_to(root).with_suffix("").parts)
                        for p in lintmod.source_closure(root, claim["module"]) if p.exists()]
            targets = [claim["module"], claim["ref_module"]]
            if kind == "variant":
                src_mods.append(claim["ref_module"])
            if clean:
                clean_outputs(root, sorted(set(src_mods)))
            b = build_layer(root, targets + ["opcheck"])
        layers.append(b)
        if b["ok"]:
            oc = opcheck_layer(root, claim, replay=replay, max_slots=max_slots)
            layers.append(oc)
            layers.append(leanchecker_layer(
                root,
                oc.get("candidate_modules") or [claim["module"]],
                verified_cache=verified_cache,
                cache_lock=cache_lock,
                in_flight=in_flight,
                max_slots=max_slots,
            ))
        else:
            layers.append(layer("opcheck", False, "skipped: build failed", checks=[]))
            layers.append(layer("leanchecker", False, "skipped: build failed"))
    else:
        layers.append(layer("build", False, "skipped: integrity or lint failed", exit_code=None, sorry_warning=False))
        layers.append(layer("opcheck", False, "skipped: integrity or lint failed", checks=[]))
        layers.append(layer("leanchecker", False, "skipped: integrity or lint failed"))
    return _finalize_report(claim, layers, root, up=up, tb_hash=tb_hash, rstate=rstate)


def load_claims(root: Path = ROOT) -> list[dict]:
    return json.loads((root / "claims.json").read_text())["claims"]


def record(reports: list[dict], root: Path = ROOT, render: bool = True) -> None:
    path = root / "ledger" / "results.json"
    data = json.loads(path.read_text()) if path.exists() else {"results": {}}
    claims = {c["id"]: c for c in load_claims(root)}
    for r in reports:
        c = claims.get(r["id"], {})
        upstream = c.get("ref_kind", "upstream") == "upstream"
        entry = {
            "claim": c,
            "reference_source": decl_source(root, c.get("ref_module", ""), c.get("ref_theorem", ""), upstream)
            if c else {},
            "check": r,
        }
        data["results"][r["id"]] = entry
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(data, indent=1, ensure_ascii=False, sort_keys=True) + "\n")
    tmp.replace(path)
    if render:
        render_ledger(root)


def render_ledger(root: Path = ROOT) -> None:
    data = json.loads((root / "ledger" / "results.json").read_text())
    rows = []
    for rid, e in sorted(data["results"].items()):
        c, r, src = e["claim"], e["check"], e.get("reference_source", {})
        failed = [l["layer"] for l in r["layers"] if not l["ok"]]
        rows.append(
            f"| `{rid}` | {c.get('tier', '?')} | {c.get('assessment', '?')} | **{r['verdict']}**"
            f"{' (' + ', '.join(failed) + ')' if failed else ''} | `{c.get('ref_theorem')}` "
            f"({c.get('ref_kind', 'upstream')}; upstream category: {src.get('category')}; "
            f"identity: {r.get('statement_identity')}) | "
            f"{', '.join(r.get('axioms') or [])} | {r['upstream_commit'][:12]} | {r['checked_at'][:10]} |"
        )
    md = [
        "# Results ledger",
        "",
        "Generated by `python3 scripts/check.py --all --record` from `ledger/results.json`. Do not edit by hand.",
        "",
        "Verdict PASS means all five checker layers passed (integrity, lint, build, opcheck, leanchecker).",
        "The assessment column is the claim's own classification (see `claims.json`); a PASS on a",
        "`possible-misformalization` claim means the *formal* statement is proved, not the informal problem.",
        "",
        "| id | tier | assessment | verdict | reference | axioms | upstream | checked |",
        "|---|---|---|---|---|---|---|---|",
        *rows,
        "",
    ]
    out_path = root / "ledger" / "LEDGER.md"
    tmp = out_path.with_suffix(".md.tmp")
    tmp.write_text("\n".join(md))
    tmp.replace(out_path)


def run_batch(claims: list[dict], root: Path, *, clean: bool, record_results: bool,
              workers: int, build_after_lint_fail: bool, show_json: bool) -> list[dict]:
    """Low-memory, resumable batch checker: single integrity check, single build pass,
    RAM-capped concurrency (<=2 on 48 GB), deduplicated leanchecker, incremental saves."""
    effective_workers = max_check_procs(workers)
    up = json.loads((root / "upstream.json").read_text())
    tb_hash = trusted_base_hash(root)
    rstate = repo_state(root)
    integ = integrity(root)
    print(
        f"check: batch of {len(claims)} claim(s) | workers={effective_workers} "
        f"(RAM cap={ram_safe_max_procs()}) | max_rss={default_max_rss_mb()} MB | "
        f"trusted_base={tb_hash[:12]}",
        flush=True,
    )
    if not integ["ok"]:
        print(f"check: INTEGRITY FAILED: {integ['detail']}", flush=True)
        reports = [_finalize_report(c, [integ], root, up=up, tb_hash=tb_hash, rstate=rstate) for c in claims]
        if record_results:
            record(reports, root)
        return reports

    # Pre-lint all claims and collect build targets for a single clean+build pass.
    lint_ok_claims: list[dict] = []
    all_src_mods: set[str] = set()
    all_targets: set[str] = {"opcheck"}
    for c in claims:
        kind = c.get("ref_kind", "upstream")
        ll = lint_layer(root, c["module"], c["ref_module"], kind)
        if ll["ok"] or build_after_lint_fail:
            lint_ok_claims.append(c)
            for p in lintmod.source_closure(root, c["module"]):
                if p.exists():
                    all_src_mods.add(".".join(p.relative_to(root).with_suffix("").parts))
            all_targets.add(c["module"])
            all_targets.add(c["ref_module"])
            if kind == "variant":
                all_src_mods.add(c["ref_module"])

    batch_build: dict | None = None
    if lint_ok_claims:
        if clean:
            clean_outputs(root, sorted(all_src_mods))
        t_b = time.monotonic()
        b = build_layer(root, sorted(all_targets))
        print(f"check: batch build of {len(all_targets)} target(s): ok={b['ok']} ({time.monotonic() - t_b:.1f}s)", flush=True)
        if b["ok"]:
            batch_build = b
        else:
            print("check: batch build failed; falling back to per-claim builds", flush=True)

    verified_cache: dict[str, tuple[str, str | None]] = {}
    cache_lock = threading.Lock()
    in_flight: dict[str, threading.Event] = {}
    rec_lock = threading.Lock()
    reports: list[dict] = []
    done_count = 0
    total = len(claims)

    def _check_one(c: dict) -> dict:
        return check_claim(
            c,
            root,
            clean=False if batch_build is not None else clean,
            build_after_lint_fail=build_after_lint_fail,
            prebuilt_layer=batch_build,
            integrity_layer_cached=integ,
            verified_cache=verified_cache,
            cache_lock=cache_lock,
            in_flight=in_flight,
            max_slots=effective_workers,
            up=up,
            tb_hash=tb_hash,
            rstate=rstate,
        )

    with concurrent.futures.ThreadPoolExecutor(max_workers=effective_workers) as pool:
        futs = {pool.submit(_check_one, c): c for c in claims}
        for fut in concurrent.futures.as_completed(futs):
            c = futs[fut]
            r = fut.result()
            with rec_lock:
                done_count += 1
                reports.append(r)
                failed = [l["layer"] for l in r["layers"] if not l["ok"]]
                print(
                    f"[{done_count}/{total}] {r['verdict']}  {c['id']}  axioms={r['axioms']}  "
                    f"identity={r['statement_identity']}" + (f"  failed={failed}" if failed else ""),
                    flush=True,
                )
                if show_json or r["verdict"] != "PASS":
                    for l in r["layers"]:
                        if not l["ok"] or show_json:
                            print(json.dumps(l, indent=1, ensure_ascii=False)[:6000], flush=True)
                if record_results:
                    record([r], root, render=(done_count % 10 == 0 or done_count == total))
    if record_results and reports:
        render_ledger(root)
    return reports


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--claim")
    g.add_argument("--all", action="store_true")
    g.add_argument("--stale", action="store_true",
                   help="check only claims missing, non-PASS, or stale vs current trusted_base_sha256")
    g.add_argument("--adhoc", action="store_true")
    g.add_argument("--integrity", action="store_true")
    ap.add_argument("--module")
    ap.add_argument("--theorem")
    ap.add_argument("--ref-module")
    ap.add_argument("--ref-theorem")
    ap.add_argument("--ref-kind", default="upstream", choices=["upstream", "variant"])
    ap.add_argument("--record", action="store_true")
    ap.add_argument("--no-clean", action="store_true")
    ap.add_argument("--workers", type=int, default=1,
                    help="max concurrent workers in --all/--stale mode (RAM-capped; default 1)")
    ap.add_argument("--build-after-lint-fail", action="store_true",
                    help="run build/opcheck/leanchecker even when source lint fails (adversarial defense-in-depth testing)")
    ap.add_argument("--json", action="store_true", help="print full JSON reports")
    args = ap.parse_args()

    if args.integrity:
        r = integrity(ROOT)
        print(json.dumps(r, indent=1, ensure_ascii=False))
        return 0 if r["ok"] else 1
    if args.adhoc:
        claims = [{"id": "adhoc", "module": args.module, "theorem": args.theorem,
                   "ref_module": args.ref_module, "ref_theorem": args.ref_theorem,
                   "ref_kind": args.ref_kind}]
    else:
        claims = load_claims(ROOT)
        if args.claim:
            claims = [c for c in claims if c["id"] == args.claim]
            if not claims:
                print(f"no claim {args.claim!r} in claims.json", file=sys.stderr)
                return 2
        elif args.stale:
            tb = trusted_base_hash(ROOT)
            res_path = ROOT / "ledger" / "results.json"
            existing = json.loads(res_path.read_text()).get("results", {}) if res_path.exists() else {}
            claims = [
                c for c in claims
                if existing.get(c["id"], {}).get("check", {}).get("verdict") != "PASS"
                or existing.get(c["id"], {}).get("check", {}).get("trusted_base_sha256") != tb
            ]
            if not claims:
                print(f"all claims already PASS under trusted_base {tb[:12]}")
                return 0

    if args.all or args.stale:
        reports = run_batch(
            claims,
            ROOT,
            clean=not args.no_clean,
            record_results=args.record,
            workers=args.workers,
            build_after_lint_fail=args.build_after_lint_fail,
            show_json=args.json,
        )
        return 0 if all(r["verdict"] == "PASS" for r in reports) else 1

    reports = []
    for c in claims:
        r = check_claim(c, ROOT, clean=not args.no_clean, build_after_lint_fail=args.build_after_lint_fail)
        reports.append(r)
        failed = [l["layer"] for l in r["layers"] if not l["ok"]]
        print(f"{r['verdict']}  {c['id']}  axioms={r['axioms']}  identity={r['statement_identity']}"
              + (f"  failed={failed}" if failed else ""))
        if args.json or r["verdict"] != "PASS":
            for l in r["layers"]:
                if not l["ok"] or args.json:
                    print(json.dumps(l, indent=1, ensure_ascii=False)[:6000])
    if args.record and not args.adhoc:
        record(reports, ROOT)
    return 0 if all(r["verdict"] == "PASS" for r in reports) else 1


if __name__ == "__main__":
    sys.exit(main())
