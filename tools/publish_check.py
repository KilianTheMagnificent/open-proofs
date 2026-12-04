#!/usr/bin/env python3
"""One-button 'Ready to Publish' health check, outbox reviewer & README sync.

Runs every invariant checked by GitHub CI plus founder-facing checks:
1. Pin & lakefile tamper checks (no trusted-base edits).
2. Claims <-> results 1-to-1 match, 100% PASS, 100% current trusted_base_sha256.
3. Source-level lint across every claim closure.
4. Privacy scan for accidental local user paths or personal emails.
5. Full outbox/ audit (categorization, broken file links, HOLD/superseded/filed flags).
6. README.md result-count consistency check (optional --fix-readme).
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

# Known upstream issue mappings verified against google-deepmind/formal-conjectures
KNOWN_UPSTREAM_ISSUES = {
    "issue-value-answers-ignore-parameter.md": ("filed-by-us", "#7590"),
    "misformalization-Erdos142-erdos_142.md": ("filed-by-us", "#7590"),
    "misformalization-Erdos319-erdos_319.md": ("filed-by-us", "#7590"),
    "misformalization-Erdos321-erdos_321.md": ("filed-by-us", "#7590"),
    "misformalization-Erdos361-erdos_361.md": ("filed-by-us", "#7590"),
    "misformalization-Erdos503-erdos_503.md": ("filed-by-us", "#7590"),
    "misformalization-Erdos692-erdos_692.parts.ii.md": ("filed-by-us", "#7590"),
    "misformalization-Erdos409-erdos_409.md": ("already-reported-upstream", "#7434"),
    "misformalization-Erdos450-erdos_450.md": ("already-reported-upstream", "#7493"),
    "misformalization-Erdos552-erdos_552.parts.i.md": ("already-reported-upstream", "#7493"),
    "misformalization-Erdos785-sarkozy_szemeredi.md": ("already-reported-upstream", "#6551"),
    "misformalization-RudinsConjecture-rudins_conjecture_unique.md": ("already-reported-upstream", "#4568"),
    "misformalization-RudinsConjecture-unique.md": ("superseded", "duplicate of rudins_conjecture_unique (#4568)"),
    "misformalization-Green44-green_44.md": ("superseded", "superseded by disproof-Green44.md"),
    "misformalization-erdos150-erdos-nesetril.md": ("already-reported-upstream", "#8272"),
    "upstream-sorry-in-definitions-Erdos1055-Hartshorne.md": ("already-reported-upstream", "#8549"),
}


def classify_outbox(root: Path, results: dict) -> list[dict]:
    outbox_dir = root / "outbox"
    items = []
    if not outbox_dir.exists():
        return items
    for p in sorted(outbox_dir.glob("*.md")):
        if p.name == "README.md":
            continue
        text = p.read_text(encoding="utf-8", errors="ignore")
        lines = text.splitlines()
        title = next((l.lstrip("# ").strip() for l in lines if l.strip()), p.stem)
        # Plain-English first body paragraph
        summary_lines = []
        started = False
        for l in lines[1:]:
            s = l.strip()
            if not s:
                if started and summary_lines:
                    break
                continue
            if s.startswith(("#", "```", "|", "---")):
                if started and summary_lines:
                    break
                continue
            started = True
            summary_lines.append(s)
            if len(" ".join(summary_lines)) > 240:
                break
        summary = re.sub(r"\s+", " ", " ".join(summary_lines))[:260]

        name = p.name
        if name.startswith("disproof-"):
            kind = "disproof"
        elif name.startswith("proof-"):
            kind = "proof"
        elif name.startswith("misformalization-") or name.startswith("upstream-") or name.startswith("issue-"):
            kind = "bug-report"
        elif name.startswith("collatz-"):
            kind = "partial-result"
        else:
            kind = "note"

        # Status classification
        known = KNOWN_UPSTREAM_ISSUES.get(name)
        has_hold = bool(re.search(r"\bHOLD\b|DO NOT SEND", text[:1200]))
        has_superseded = bool(re.search(r"SUPERSEDED|superseded by", text[:1200], re.I))
        if known:
            bucket, upstream_ref = known
        elif has_hold:
            bucket, upstream_ref = "hold", "marked HOLD"
        elif has_superseded:
            bucket, upstream_ref = "superseded", "superseded"
        elif kind == "note":
            bucket, upstream_ref = "internal-note", ""
        elif kind == "bug-report":
            bucket, upstream_ref = "upstream-bug-new", ""
        else:
            bucket, upstream_ref = "ready-to-share", ""

        # Check broken OpenProofs/... file links (ignore glob-style shorthand like Block0..3 or ErdosN.lean)
        mentioned = re.findall(r"OpenProofs/[A-Za-z0-9_./-]+\.lean", text)
        missing_files = [
            f for f in sorted(set(mentioned))
            if ".." not in f and "ErdosN.lean" not in f and not (root / f).exists()
        ]

        # Match linked verified claims in results
        matched_claims = [cid for cid in results if cid in text]
        items.append({
            "file": f"outbox/{name}",
            "name": name,
            "title": title,
            "kind": kind,
            "bucket": bucket,
            "upstream_ref": upstream_ref,
            "summary": summary,
            "lines": len(lines),
            "missing_files": missing_files,
            "matched_claims": matched_claims[:10],
            "verified_count": sum(1 for c in matched_claims if results.get(c, {}).get("check", {}).get("verdict") == "PASS"),
        })
    return items


def check_readme_count(root: Path, expected_total: int) -> dict:
    rd = root / "README.md"
    if not rd.exists():
        return {"ok": False, "detail": "README.md missing"}
    txt = rd.read_text(encoding="utf-8")
    m = re.search(r"(\d+)\s+results pass the checker", txt)
    found = int(m.group(1)) if m else None
    return {"ok": found == expected_total, "found": found, "expected": expected_total}


def privacy_scan(root: Path) -> list[str]:
    hits = []
    try:
        files = subprocess.check_output(["git", "ls-files"], cwd=str(root), text=True).splitlines()
    except Exception:
        return hits
    # Any macOS home-folder path, plus this machine's own account name. The name is read at
    # run time so that no username is ever written into the repository itself.
    parts = [r"/Users/[A-Za-z0-9._-]+/"]
    user = Path.home().name
    if len(user) >= 3:
        parts.append(re.escape(user) + "@")
    pat = re.compile("|".join(parts))
    for rel in files:
        if not rel.endswith((".lean", ".md", ".json", ".py", ".yml", ".toml", ".txt")):
            continue
        p = root / rel
        if not p.is_file():
            continue
        try:
            if pat.search(p.read_text(encoding="utf-8", errors="ignore")):
                hits.append(rel)
        except OSError:
            pass
    return hits


def run_publish_check(root: Path = ROOT, *, fast: bool = False) -> dict:
    import check

    checks_out = {}

    # 1. Static pins & lakefile
    up = json.loads((root / "upstream.json").read_text(encoding="utf-8"))
    pinned = up["formal_conjectures"]["commit"]
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    by_name = {p["name"]: p for p in manifest["packages"]}
    pin_probs = []
    if toolchain != up["lean_toolchain"]:
        pin_probs.append("lean-toolchain mismatch")
    if (root / "lakefile.lean").exists():
        pin_probs.append("lakefile.lean must not exist")
    pin_probs.extend(check.lakefile_problems(lakefile))
    m = re.search(r'name\s*=\s*"formal_conjectures"[^\[]*?rev\s*=\s*"([0-9a-f]+)"', lakefile, re.S)
    if not m or m.group(1) != pinned:
        pin_probs.append("lakefile.toml formal_conjectures rev mismatch")
    if by_name.get("formal_conjectures", {}).get("rev") != pinned:
        pin_probs.append("lake-manifest formal_conjectures rev mismatch")
    if by_name.get("mathlib", {}).get("rev") != up.get("mathlib_rev"):
        pin_probs.append("lake-manifest mathlib rev mismatch")
    checks_out["pins_and_lakefile"] = {"ok": not pin_probs, "problems": pin_probs}

    # 2. Claims <-> Results & trusted base hash
    claims = check.load_claims(root)
    results = json.loads((root / "ledger" / "results.json").read_text(encoding="utf-8")).get("results", {})
    claim_ids = {c["id"] for c in claims}
    result_ids = set(results.keys())
    only_claims = sorted(claim_ids - result_ids)
    only_results = sorted(result_ids - claim_ids)
    non_pass = sorted(cid for cid, e in results.items() if e.get("check", {}).get("verdict") != "PASS")
    tb_hash = check.trusted_base_hash(root)
    stale = sorted(cid for cid, e in results.items() if e.get("check", {}).get("trusted_base_sha256") != tb_hash)
    checks_out["claims_and_ledger"] = {
        "ok": not only_claims and not only_results and not non_pass and not stale,
        "claims_count": len(claims),
        "results_count": len(results),
        "only_in_claims": only_claims,
        "only_in_results": only_results,
        "non_pass": non_pass,
        "stale_count": len(stale),
        "stale_sample": stale[:10],
        "trusted_base_sha256": tb_hash[:12],
    }

    # 3. Source lint on every claim (full source scan by default; fast mode reads recorded lint layers for dashboard speed)
    if fast:
        lint_fails = []
        for c in claims:
            entry = results.get(c["id"], {})
            layers = entry.get("check", {}).get("layers", [])
            lint_l = next((l for l in layers if l.get("layer") == "lint"), None)
            if not lint_l or not lint_l.get("ok"):
                lint_fails.append({"id": c["id"], "detail": "recorded lint missing or failed"})
        checks_out["claim_lint"] = {"ok": not lint_fails, "checked": len(claims), "failures": lint_fails[:10], "mode": "recorded"}
    else:
        import lint as lintmod

        file_lint_cache: dict[tuple[str, str], list[dict]] = {}

        def cached_lint_file(path: Path, role: str) -> list[dict]:
            key = (str(path), role)
            if key not in file_lint_cache:
                file_lint_cache[key] = [f.to_json() for f in lintmod.lint_file(path, role, root)]
            return file_lint_cache[key]

        lint_fails = []
        for c in claims:
            findings = []
            files = lintmod.source_closure(root, c["module"])
            missing = [str(p) for p in files if not p.exists()]
            for p in files:
                if p.exists():
                    findings.extend(cached_lint_file(p, lintmod.role_of(p, root)))
            if c.get("ref_kind", "upstream") == "variant" and c.get("ref_module"):
                sp = lintmod.module_path(root, c["ref_module"])
                if sp.exists():
                    findings.extend(cached_lint_file(sp, "statement"))
                else:
                    missing.append(str(sp))
            probs = findings + [{"rule": "missing source", "file": m} for m in missing]
            if probs:
                lint_fails.append({"id": c["id"], "detail": str(probs)[:200]})
        checks_out["claim_lint"] = {"ok": not lint_fails, "checked": len(claims), "failures": lint_fails[:10], "mode": "source"}

    # 4. Privacy scan
    priv_hits = privacy_scan(root)
    checks_out["privacy"] = {"ok": not priv_hits, "hits": priv_hits[:10]}

    # 5. README count check
    readme_chk = check_readme_count(root, len(results))
    checks_out["readme_sync"] = readme_chk

    # 6. Outbox audit
    outbox_items = classify_outbox(root, results)
    broken_outbox = [x["file"] for x in outbox_items if x["missing_files"]]
    bucket_counts = dict(collections.Counter(x["bucket"] for x in outbox_items))
    checks_out["outbox_audit"] = {
        "ok": not broken_outbox,
        "total": len(outbox_items),
        "buckets": bucket_counts,
        "broken_links": broken_outbox,
    }

    ci_ready = (
        checks_out["pins_and_lakefile"]["ok"]
        and checks_out["claims_and_ledger"]["ok"]
        and checks_out["claim_lint"]["ok"]
    )
    all_ready = ci_ready and checks_out["privacy"]["ok"] and checks_out["readme_sync"]["ok"] and checks_out["outbox_audit"]["ok"]
    return {
        "ci_ready": ci_ready,
        "all_ready": all_ready,
        "checks": checks_out,
        "outbox_items": outbox_items,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="op publish-check", description="Run all publish & CI health checks locally.")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    rep = run_publish_check(ROOT)
    if args.json:
        print(json.dumps(rep, indent=2))
        return 0 if rep["all_ready"] else 1

    print(f"Publish Readiness: {'ALL GREEN' if rep['all_ready'] else ('CI READY (minor docs/outbox items)' if rep['ci_ready'] else 'NOT READY')}")
    for name, c in rep["checks"].items():
        mark = "PASS" if c["ok"] else "FAIL"
        print(f"  [{mark}] {name}")
        if not c["ok"]:
            summary = {k: v for k, v in c.items() if k != "ok" and v}
            print(f"         {json.dumps(summary)[:220]}")
    ob = rep["checks"]["outbox_audit"]
    print(f"\nOutbox ({ob['total']} drafts): " + ", ".join(f"{k}={v}" for k, v in sorted(ob["buckets"].items())))
    return 0 if rep["all_ready"] else 1


if __name__ == "__main__":
    sys.exit(main())
