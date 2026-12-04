#!/usr/bin/env python3
"""Math & counterexample workbench for open-proofs provers.

Wraps fast local math/logic solvers (Z3, PARI/GP, CaDiCaL, Kissat) and a
dedicated solver Python environment (z3-solver, python-sat, sympy, numpy,
scipy, networkx, mpmath) with strict timeouts and clean process cleanup.
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MATH_VENV = Path.home() / ".local" / "share" / "open-proofs-math"


def find_math_python() -> str:
    env_py = os.environ.get("OP_MATH_PYTHON")
    if env_py and Path(env_py).exists():
        return env_py
    venv_py = DEFAULT_MATH_VENV / "bin" / "python"
    if venv_py.exists():
        return str(venv_py)
    for candidate in ("/opt/anaconda3/bin/python3", shutil.which("python3") or sys.executable):
        if candidate and Path(candidate).exists():
            return candidate
    return sys.executable


def find_binary(name: str) -> str | None:
    found = shutil.which(name)
    if found:
        return found
    for prefix in ("/opt/homebrew/bin", "/usr/local/bin", str(Path.home() / ".local" / "bin")):
        p = Path(prefix) / name
        if p.exists() and os.access(p, os.X_OK):
            return str(p)
    return None


def run_capped(
    cmd: list[str],
    *,
    timeout: int = 60,
    stdin_text: str | None = None,
    cwd: Path | None = None,
) -> dict:
    t0 = time.monotonic()
    env = dict(os.environ)
    env["PATH"] = f"/opt/homebrew/bin:/usr/local/bin:{Path.home() / '.local' / 'bin'}:{env.get('PATH', '')}"
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd or ROOT),
        env=env,
        stdin=subprocess.PIPE if stdin_text is not None else subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    timed_out = False
    try:
        out, err = proc.communicate(input=stdin_text, timeout=timeout)
        rc = proc.returncode
    except subprocess.TimeoutExpired:
        timed_out = True
        with contextlib.suppress(ProcessLookupError, PermissionError):
            os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        rc = 124
    return {
        "ok": (rc == 0) and not timed_out,
        "returncode": rc,
        "timed_out": timed_out,
        "seconds": round(time.monotonic() - t0, 3),
        "stdout": out or "",
        "stderr": err or "",
    }


def tool_version(binary: str | None, args: list[str]) -> str | None:
    if not binary:
        return None
    res = run_capped([binary] + args, timeout=10)
    text = (res["stdout"] + "\n" + res["stderr"]).strip()
    for line in text.splitlines():
        s = line.strip()
        if s:
            return s[:100]
    return None


def python_packages(py_bin: str) -> dict[str, str | None]:
    code = (
        "import json, importlib\n"
        "pkgs = ['z3', 'pysat', 'sympy', 'numpy', 'scipy', 'networkx', 'mpmath']\n"
        "out = {}\n"
        "for name in pkgs:\n"
        "  try:\n"
        "    mod = importlib.import_module(name)\n"
        "    ver = getattr(mod, '__version__', None)\n"
        "    if name == 'z3' and hasattr(mod, 'get_version_string'): ver = mod.get_version_string()\n"
        "    out[name] = str(ver or 'installed')\n"
        "  except Exception:\n"
        "    out[name] = None\n"
        "print(json.dumps(out))\n"
    )
    res = run_capped([py_bin, "-c", code], timeout=15)
    if res["ok"]:
        try:
            return json.loads(res["stdout"].strip())
        except json.JSONDecodeError:
            pass
    return {}


def collect_status() -> dict:
    py_bin = find_math_python()
    binaries = {
        "z3": {"path": find_binary("z3"), "version": tool_version(find_binary("z3"), ["--version"]),
               "role": "Constraint & counterexample solver (SMT)"},
        "pari_gp": {"path": find_binary("gp"), "version": tool_version(find_binary("gp"), ["--version-short"]),
                    "role": "Fast number theory, factoring, primes & polynomials"},
        "cadical": {"path": find_binary("cadical"), "version": tool_version(find_binary("cadical"), ["--version"]),
                    "role": "High-speed SAT solver with DRAT proof output"},
        "kissat": {"path": find_binary("kissat"), "version": tool_version(find_binary("kissat"), ["--version"]),
                   "role": "Competition-grade SAT solver for large finite cases"},
    }
    pkgs = python_packages(py_bin)
    ready_bins = sum(1 for v in binaries.values() if v["path"])
    ready_pkgs = sum(1 for v in pkgs.values() if v)
    return {
        "math_python": py_bin,
        "solvers": binaries,
        "python_packages": pkgs,
        "ready_solvers": ready_bins,
        "total_solvers": len(binaries),
        "ready_packages": ready_pkgs,
        "total_packages": len(pkgs),
    }


def cmd_status(args: argparse.Namespace) -> int:
    info = collect_status()
    if args.json:
        print(json.dumps(info, indent=2))
        return 0
    print(f"Math Workbench ({info['ready_solvers']}/{info['total_solvers']} native solvers, "
          f"{info['ready_packages']}/{info['total_packages']} Python math libraries)")
    print(f"Python env: {info['math_python']}")
    print("\nNative solvers:")
    for name, s in info["solvers"].items():
        mark = "OK  " if s["path"] else "MISS"
        ver = f" ({s['version']})" if s["version"] else ""
        print(f"  [{mark}] {name:<9} {s['role']}{ver}")
    print("\nPython packages:")
    for name, ver in info["python_packages"].items():
        mark = "OK  " if ver else "MISS"
        print(f"  [{mark}] {name:<9} {ver or 'not installed'}")
    return 0


def cmd_test(args: argparse.Namespace) -> int:
    checks = []

    # 1. Z3 CLI
    z3_bin = find_binary("z3")
    if z3_bin:
        with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as tf:
            tf.write("(declare-const x Int)(declare-const y Int)\n"
                     "(assert (= (+ (* x x) (* y y)) 25))(assert (> x 0))(assert (> y x))\n"
                     "(check-sat)(get-model)\n")
            smt_path = Path(tf.name)
        try:
            r = run_capped([z3_bin, str(smt_path)], timeout=15)
            checks.append({"name": "z3_cli", "ok": r["ok"] and "sat" in r["stdout"], "seconds": r["seconds"]})
        finally:
            smt_path.unlink(missing_ok=True)
    else:
        checks.append({"name": "z3_cli", "ok": False, "detail": "not installed"})

    # 2. PARI/GP
    gp_bin = find_binary("gp")
    if gp_bin:
        r = run_capped([gp_bin, "-q", "-f"], timeout=15, stdin_text="print(isprime(2^61-1)); quit;\n")
        checks.append({"name": "pari_gp", "ok": r["ok"] and r["stdout"].strip() == "1", "seconds": r["seconds"]})
    else:
        checks.append({"name": "pari_gp", "ok": False, "detail": "not installed"})

    # 3. CaDiCaL & Kissat
    cnf = "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"
    for name in ("cadical", "kissat"):
        b = find_binary(name)
        if b:
            with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
                tf.write(cnf)
                cnf_path = Path(tf.name)
            try:
                r = run_capped([b, str(cnf_path)], timeout=15)
                # SAT solvers return exit code 10 for SAT, 20 for UNSAT
                ok = (not r["timed_out"]) and r["returncode"] == 10 and "SATISFIABLE" in r["stdout"]
                checks.append({"name": name, "ok": ok, "seconds": r["seconds"]})
            finally:
                cnf_path.unlink(missing_ok=True)
        else:
            checks.append({"name": name, "ok": False, "detail": "not installed"})

    # 4. Python solver stack
    py_bin = find_math_python()
    smoke = (
        "import z3, sympy, numpy, scipy, networkx, mpmath\n"
        "from pysat.solvers import Cadical195\n"
        "s = z3.Solver(); x = z3.Int('x'); s.add(x * x == 49, x > 0)\n"
        "assert s.check() == z3.sat and s.model()[x].as_long() == 7\n"
        "with Cadical195(bootstrap_with=[[1, 2], [-1, 2], [-2]]) as sat:\n"
        "  assert not sat.solve()\n"
        "assert sympy.isprime(1000003)\n"
        "print('PY_MATH_OK')\n"
    )
    r = run_capped([py_bin, "-c", smoke], timeout=30)
    checks.append({"name": "python_math_stack", "ok": r["ok"] and "PY_MATH_OK" in r["stdout"],
                   "seconds": r["seconds"], "stderr": r["stderr"][:300] if not r["ok"] else ""})

    all_ok = all(c["ok"] for c in checks)
    if args.json:
        print(json.dumps({"ok": all_ok, "checks": checks}, indent=2))
    else:
        for c in checks:
            mark = "PASS" if c["ok"] else "FAIL"
            extra = f" ({c['seconds']}s)" if "seconds" in c else f" ({c.get('detail', '')})"
            print(f"  [{mark}] {c['name']}{extra}")
        print(f"== {'ALL PASS' if all_ok else 'FAIL'} ({sum(c['ok'] for c in checks)}/{len(checks)})")
    return 0 if all_ok else 1


def cmd_run(args: argparse.Namespace) -> int:
    py_bin = find_math_python()
    script = Path(args.script)
    if not script.exists():
        print(f"bench: script not found: {script}", file=sys.stderr)
        return 2
    res = run_capped([py_bin, str(script)] + list(args.script_args), timeout=args.timeout)
    if res["stdout"]:
        sys.stdout.write(res["stdout"])
    if res["stderr"]:
        sys.stderr.write(res["stderr"])
    if res["timed_out"]:
        print(f"bench: timed out after {args.timeout}s", file=sys.stderr)
    return res["returncode"]


def cmd_pari(args: argparse.Namespace) -> int:
    gp = find_binary("gp")
    if not gp:
        print("bench: PARI/GP (`gp`) not installed", file=sys.stderr)
        return 2
    expr = args.expr.strip()
    if not expr.endswith(";"):
        expr = f"print({expr});"
    res = run_capped([gp, "-q", "-f"], timeout=args.timeout, stdin_text=expr + "\nquit;\n")
    if res["stdout"]:
        sys.stdout.write(res["stdout"])
    if res["stderr"]:
        sys.stderr.write(res["stderr"])
    return res["returncode"]


def cmd_sat(args: argparse.Namespace) -> int:
    b = find_binary(args.solver)
    if not b:
        print(f"bench: solver `{args.solver}` not installed", file=sys.stderr)
        return 2
    cmd = [b, args.cnf]
    if args.proof:
        cmd.append(args.proof)
    res = run_capped(cmd, timeout=args.timeout)
    if res["stdout"]:
        sys.stdout.write(res["stdout"])
    if res["stderr"]:
        sys.stderr.write(res["stderr"])
    # Return 0 on SAT (10) or UNSAT (20) so shell pipelines know solver succeeded cleanly
    if res["returncode"] in (10, 20):
        return 0
    return res["returncode"]


def cmd_z3(args: argparse.Namespace) -> int:
    b = find_binary("z3")
    if not b:
        print("bench: `z3` not installed", file=sys.stderr)
        return 2
    res = run_capped([b, f"-T:{args.timeout}", args.smt_file], timeout=args.timeout + 10)
    if res["stdout"]:
        sys.stdout.write(res["stdout"])
    if res["stderr"]:
        sys.stderr.write(res["stderr"])
    return res["returncode"]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="op bench", description="Fast math & counterexample solver workbench.")
    sub = ap.add_subparsers(dest="subcmd", required=True)

    p = sub.add_parser("status", help="Show installed math solvers and Python libraries.")
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("test", help="Run self-tests on all installed solvers.")
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("run", help="Run a Python exploration script in the solver environment.")
    p.add_argument("script")
    p.add_argument("--timeout", type=int, default=60)
    p.add_argument("script_args", nargs=argparse.REMAINDER)

    p = sub.add_parser("pari", help="Evaluate a PARI/GP number-theory expression.")
    p.add_argument("expr")
    p.add_argument("--timeout", type=int, default=30)

    p = sub.add_parser("sat", help="Solve a DIMACS CNF file with CaDiCaL or Kissat.")
    p.add_argument("cnf")
    p.add_argument("--solver", choices=["cadical", "kissat"], default="cadical")
    p.add_argument("--proof", help="Optional path for DRAT proof certificate.")
    p.add_argument("--timeout", type=int, default=60)

    p = sub.add_parser("z3", help="Run Z3 on an SMT-LIB2 problem file.")
    p.add_argument("smt_file")
    p.add_argument("--timeout", type=int, default=60)

    args = ap.parse_args(argv)
    return {
        "status": cmd_status,
        "test": cmd_test,
        "run": cmd_run,
        "pari": cmd_pari,
        "sat": cmd_sat,
        "z3": cmd_z3,
    }[args.subcmd](args)


if __name__ == "__main__":
    sys.exit(main())
