#!/usr/bin/env python3
"""Smart local search over Mathlib, formal-conjectures, and OpenProofs/Lib.

Uses SQLite FTS5 with split incremental indexing:
- Pinned packages (Mathlib, formal-conjectures) are indexed ONCE per lake-manifest.json hash.
- Local OpenProofs/ files (Lib, Statements, Results) are incrementally updated in <0.5s
  whenever files change, and OpenProofs.Lib helpers are boosted in search rankings.

Supports:
  find    Ranked full-text + name + docstring + signature search
  shape   Loogle-style type-shape matching (all required tokens + optional conclusion)
  similar Given a Lean file or target ID, suggest relevant OpenProofs/Lib helpers & Mathlib lemmas
  build   Build or refresh the local SQLite index
  stats   Show index statistics
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sqlite3
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DB_PATH = ROOT / "work" / "decl_search.sqlite"
UP = ROOT / ".lake" / "packages" / "formal_conjectures"
MATHLIB = ROOT / ".lake" / "packages" / "mathlib" / "Mathlib"

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s:({\[]+)(.*)$"
)
NS_RE = re.compile(r"^(namespace|end|section)\b\s*(\S*)")
STOP_TOKENS = {
    "by", "in", "of", "to", "for", "the", "and", "with", "from", "where", "let", "have",
    "fun", "if", "then", "else", "match", "do", "return", "true", "false", "Prop", "Type",
    "Sort", "sorry", "theorem", "lemma", "def", "import", "open", "namespace", "end",
    "section", "variable", "noncomputable", "private", "protected", "set_option", "OpenProofs",
    "FormalConjectures", "Mathlib", "Nat", "Int", "Real", "Fin", "Set", "Finset", "List",
}
TIER_BOOST = {
    "lib": 4.5,
    "statement": 2.5,
    "fc_mathlib": 2.0,
    "fc": 1.2,
    "result": 1.0,
    "mathlib": 1.0,
}


def manifest_hash(root: Path = ROOT) -> str:
    mf = root / "lake-manifest.json"
    if not mf.exists():
        return "none"
    return hashlib.sha1(mf.read_bytes()).hexdigest()


def tier_for(rel_path: str) -> str:
    if rel_path.startswith("OpenProofs/Lib/"):
        return "lib"
    if rel_path.startswith("OpenProofs/Statements/"):
        return "statement"
    if rel_path.startswith("OpenProofs/Results/"):
        return "result"
    if "FormalConjecturesForMathlib" in rel_path:
        return "fc_mathlib"
    if "FormalConjectures" in rel_path:
        return "fc"
    return "mathlib"


def parse_lean_file(path: Path, root: Path = ROOT) -> list[tuple]:
    """Extract (full_name, short_name, kind, tier, rel_path, line, sig, conclusion, doc)."""
    try:
        lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
    except OSError:
        return []
    rel = str(path.relative_to(root)) if root in path.parents else str(path)
    tier = tier_for(rel)
    stack: list[tuple[str, str]] = []
    out: list[tuple] = []
    n = len(lines)
    for i, line in enumerate(lines):
        m = NS_RE.match(line)
        if m:
            kw, arg = m.group(1), m.group(2)
            if kw in ("namespace", "section"):
                stack.append((kw, arg))
            elif stack:
                stack.pop()
            continue
        m = DECL_RE.match(line)
        if not m:
            continue
        kind, raw_name, rest = m.group(1), m.group(2), m.group(3)
        ns = ".".join(a for k, a in stack if k == "namespace" and a)
        if raw_name.startswith("_root_."):
            full = raw_name[len("_root_."):]
        elif ns:
            full = f"{ns}.{raw_name}"
        else:
            full = raw_name
        short = full.rsplit(".", 1)[-1]

        # Collect multi-line signature up to ':=' or 'where' (max 8 lines / 600 chars)
        sig_parts = [rest]
        j = i + 1
        while j < n and j <= i + 7 and ":=" not in " ".join(sig_parts):
            nxt = lines[j].strip()
            if not nxt or nxt.startswith(("--", "/-", "@[", "theorem ", "lemma ", "def ", "end ", "namespace ")):
                break
            sig_parts.append(nxt)
            j += 1
        sig = " ".join(sig_parts)
        if ":=" in sig:
            sig = sig.split(":=", 1)[0]
        if " where" in sig:
            sig = sig.split(" where", 1)[0]
        sig = re.sub(r"\s+", " ", sig).strip()[:600]

        # Rough conclusion extraction: part after last top-level ':' or '→'
        conclusion = sig
        if "→" in sig:
            conclusion = sig.rsplit("→", 1)[-1].strip()
        elif " : " in sig:
            conclusion = sig.rsplit(" : ", 1)[-1].strip()
        conclusion = conclusion[:260]

        # Look backward up to 8 lines for a docstring /-- ... -/
        doc = ""
        k = i - 1
        while k >= max(0, i - 4) and (not lines[k].strip() or lines[k].strip().startswith("@[")):
            k -= 1
        if k >= 0 and lines[k].rstrip().endswith("-/"):
            doc_lines = []
            while k >= max(0, i - 18):
                doc_lines.append(lines[k])
                if "/--" in lines[k]:
                    raw_doc = "\n".join(reversed(doc_lines))
                    s_idx = raw_doc.find("/--")
                    e_idx = raw_doc.rfind("-/")
                    if s_idx != -1 and e_idx > s_idx:
                        doc = re.sub(r"\s+", " ", raw_doc[s_idx + 3 : e_idx]).strip()[:400]
                    break
                k -= 1

        out.append((full, short, kind, tier, rel, i + 1, sig, conclusion, doc))
    return out


def init_db(conn: sqlite3.Connection) -> None:
    conn.executescript(
        """
        PRAGMA journal_mode = WAL;
        PRAGMA synchronous = NORMAL;
        CREATE TABLE IF NOT EXISTS meta (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        );
        CREATE TABLE IF NOT EXISTS files (
            rel_path TEXT PRIMARY KEY,
            scope TEXT NOT NULL,
            mtime_ns INTEGER NOT NULL,
            size INTEGER NOT NULL
        );
        CREATE TABLE IF NOT EXISTS decls (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            full_name TEXT NOT NULL,
            short_name TEXT NOT NULL,
            kind TEXT NOT NULL,
            tier TEXT NOT NULL,
            rel_path TEXT NOT NULL,
            line INTEGER NOT NULL,
            sig TEXT NOT NULL,
            conclusion TEXT NOT NULL,
            doc TEXT NOT NULL
        );
        CREATE INDEX IF NOT EXISTS idx_decls_rel ON decls(rel_path);
        CREATE INDEX IF NOT EXISTS idx_decls_tier ON decls(tier);
        CREATE INDEX IF NOT EXISTS idx_decls_short ON decls(short_name);
        CREATE VIRTUAL TABLE IF NOT EXISTS decls_fts USING fts5(
            full_name, short_name, sig, doc,
            content='decls', content_rowid='id',
            tokenize="unicode61 tokenchars '_'"
        );
        CREATE TRIGGER IF NOT EXISTS decls_ai AFTER INSERT ON decls BEGIN
            INSERT INTO decls_fts(rowid, full_name, short_name, sig, doc)
            VALUES (new.id, new.full_name, new.short_name, new.sig, new.doc);
        END;
        CREATE TRIGGER IF NOT EXISTS decls_ad AFTER DELETE ON decls BEGIN
            INSERT INTO decls_fts(decls_fts, rowid, full_name, short_name, sig, doc)
            VALUES ('delete', old.id, old.full_name, old.short_name, old.sig, old.doc);
        END;
        """
    )


def get_meta(conn: sqlite3.Connection, key: str) -> str | None:
    row = conn.execute("SELECT value FROM meta WHERE key = ?", (key,)).fetchone()
    return row[0] if row else None


def set_meta(conn: sqlite3.Connection, key: str, value: str) -> None:
    conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)", (key, value))


def index_scope(conn: sqlite3.Connection, scope: str, roots: list[Path], root: Path = ROOT, force: bool = False) -> dict:
    existing = {}
    if not force:
        for rel, mtime_ns, size in conn.execute("SELECT rel_path, mtime_ns, size FROM files WHERE scope = ?", (scope,)):
            existing[rel] = (mtime_ns, size)
    else:
        conn.execute("DELETE FROM decls WHERE rel_path IN (SELECT rel_path FROM files WHERE scope = ?)", (scope,))
        conn.execute("DELETE FROM files WHERE scope = ?", (scope,))

    seen: set[str] = set()
    updated_files = 0
    added_decls = 0
    for base in roots:
        if not base.exists():
            continue
        for f in base.rglob("*.lean"):
            rel = str(f.relative_to(root))
            seen.add(rel)
            try:
                st = f.stat()
            except OSError:
                continue
            prev = existing.get(rel)
            if prev and prev == (st.st_mtime_ns, st.st_size):
                continue
            if prev:
                conn.execute("DELETE FROM decls WHERE rel_path = ?", (rel,))
            rows = parse_lean_file(f, root)
            if rows:
                conn.executemany(
                    "INSERT INTO decls(full_name, short_name, kind, tier, rel_path, line, sig, conclusion, doc) "
                    "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    rows,
                )
                added_decls += len(rows)
            conn.execute(
                "INSERT OR REPLACE INTO files(rel_path, scope, mtime_ns, size) VALUES (?, ?, ?, ?)",
                (rel, scope, st.st_mtime_ns, st.st_size),
            )
            updated_files += 1

    removed = set(existing.keys()) - seen
    for rel in removed:
        conn.execute("DELETE FROM decls WHERE rel_path = ?", (rel,))
        conn.execute("DELETE FROM files WHERE rel_path = ?", (rel,))

    return {"updated_files": updated_files, "removed_files": len(removed), "added_decls": added_decls}


def ensure_index(root: Path = ROOT, db_path: Path | None = None, force: bool = False, quiet: bool = False) -> dict:
    db = db_path or (root / "work" / "decl_search.sqlite")
    db.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    conn = sqlite3.connect(str(db))
    try:
        init_db(conn)
        cur_manifest = manifest_hash(root)
        prev_manifest = get_meta(conn, "manifest_hash")
        ext_stats = {"updated_files": 0, "removed_files": 0, "added_decls": 0}
        if force or prev_manifest != cur_manifest:
            if not quiet:
                print("smart-search: indexing pinned Mathlib & formal-conjectures (one-time per manifest)...", file=sys.stderr)
            ext_roots = [
                root / ".lake" / "packages" / "mathlib" / "Mathlib",
                root / ".lake" / "packages" / "formal_conjectures" / "FormalConjecturesForMathlib",
                root / ".lake" / "packages" / "formal_conjectures" / "FormalConjectures",
            ]
            ext_stats = index_scope(conn, "external", ext_roots, root=root, force=force)
            set_meta(conn, "manifest_hash", cur_manifest)
        loc_stats = index_scope(conn, "local", [root / "OpenProofs"], root=root, force=force)
        set_meta(conn, "updated_at", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
        conn.commit()
        total = conn.execute("SELECT COUNT(*) FROM decls").fetchone()[0]
        return {
            "db": str(db),
            "seconds": round(time.monotonic() - t0, 2),
            "total_decls": total,
            "external": ext_stats,
            "local": loc_stats,
        }
    finally:
        conn.close()


def sanitize_fts_terms(query: str) -> list[str]:
    raw = re.findall(r"[A-Za-z0-9_']+", query)
    return [t for t in raw if len(t) >= 2]


def search_find(
    query: str,
    *,
    root: Path = ROOT,
    db_path: Path | None = None,
    lib_only: bool = False,
    tier: str | None = None,
    limit: int = 20,
) -> list[dict]:
    ensure_index(root=root, db_path=db_path, quiet=True)
    db = db_path or (root / "work" / "decl_search.sqlite")
    terms = sanitize_fts_terms(query)
    if not terms:
        return []
    conn = sqlite3.connect(str(db))
    conn.row_factory = sqlite3.Row
    try:
        # Prefix-capable FTS query; try AND first, fall back to OR if too strict
        and_expr = " AND ".join(f'"{t}"*' for t in terms)
        or_expr = " OR ".join(f'"{t}"*' for t in terms)

        def run_fts(expr: str) -> list[sqlite3.Row]:
            where_extra = ""
            params: list = [expr]
            if lib_only:
                where_extra = " AND d.tier = 'lib'"
            elif tier:
                where_extra = " AND d.tier = ?"
                params.append(tier)
            params.append(max(limit * 8, 80))
            sql = f"""
                SELECT d.full_name, d.short_name, d.kind, d.tier, d.rel_path, d.line, d.sig, d.conclusion, d.doc,
                       bm25(decls_fts, 4.0, 5.0, 2.0, 1.5) AS rank
                FROM decls_fts
                JOIN decls d ON d.id = decls_fts.rowid
                WHERE decls_fts MATCH ? {where_extra}
                ORDER BY rank
                LIMIT ?
            """
            return conn.execute(sql, params).fetchall()

        rows = run_fts(and_expr)
        if len(rows) < min(limit, 5) and len(terms) > 1:
            seen_keys = {(r["full_name"], r["rel_path"], r["line"]) for r in rows}
            for r in run_fts(or_expr):
                k = (r["full_name"], r["rel_path"], r["line"])
                if k not in seen_keys:
                    rows.append(r)
                    seen_keys.add(k)

        q_low = query.lower().strip()
        scored = []
        for r in rows:
            # bm25 returns negative values (more negative = better match)
            base = -float(r["rank"])
            boost = TIER_BOOST.get(r["tier"], 1.0)
            name_l = r["full_name"].lower()
            short_l = r["short_name"].lower()
            if short_l == q_low or name_l == q_low:
                boost *= 5.0
            elif q_low in short_l:
                boost *= 2.5
            elif all(t.lower() in name_l for t in terms):
                boost *= 1.8
            score = base * boost
            scored.append((score, dict(r)))
        scored.sort(key=lambda x: (-x[0], len(x[1]["full_name"])))
        out = []
        for sc, item in scored[:limit]:
            item["score"] = round(sc, 3)
            out.append(item)
        return out
    finally:
        conn.close()


def search_shape(
    tokens: list[str],
    *,
    conclusion: str | None = None,
    root: Path = ROOT,
    db_path: Path | None = None,
    lib_only: bool = False,
    limit: int = 20,
) -> list[dict]:
    ensure_index(root=root, db_path=db_path, quiet=True)
    db = db_path or (root / "work" / "decl_search.sqlite")
    clean_tokens = [t.strip() for t in tokens if t.strip()]
    if not clean_tokens and not conclusion:
        return []
    conn = sqlite3.connect(str(db))
    conn.row_factory = sqlite3.Row
    try:
        fts_terms = []
        for tok in clean_tokens + ([conclusion] if conclusion else []):
            fts_terms.extend(sanitize_fts_terms(tok))
        fts_terms = list(dict.fromkeys(fts_terms))

        params: list = []
        if fts_terms:
            expr = " AND ".join(f'"{t}"*' for t in fts_terms[:6])
            sql = """
                SELECT d.full_name, d.short_name, d.kind, d.tier, d.rel_path, d.line, d.sig, d.conclusion, d.doc
                FROM decls_fts
                JOIN decls d ON d.id = decls_fts.rowid
                WHERE decls_fts MATCH ?
            """
            params.append(expr)
        else:
            sql = "SELECT full_name, short_name, kind, tier, rel_path, line, sig, conclusion, doc FROM decls d WHERE 1=1"

        if lib_only:
            sql += " AND d.tier = 'lib'"
        for tok in clean_tokens:
            sql += " AND (instr(lower(d.sig), ?) > 0 OR instr(lower(d.full_name), ?) > 0)"
            params.extend([tok.lower(), tok.lower()])
        if conclusion:
            sql += " AND instr(lower(d.conclusion), ?) > 0"
            params.append(conclusion.lower())
        sql += " LIMIT ?"
        params.append(max(limit * 10, 200))

        rows = [dict(r) for r in conn.execute(sql, params).fetchall()]
        rows.sort(key=lambda r: (-TIER_BOOST.get(r["tier"], 1.0), len(r["sig"]), len(r["full_name"])))
        return rows[:limit]
    finally:
        conn.close()


def extract_math_keywords(text: str, max_terms: int = 10) -> list[str]:
    counts: dict[str, int] = {}
    for tok in re.findall(r"[A-Za-z][A-Za-z0-9_']{2,}", text):
        if tok in STOP_TOKENS or tok.lower() in STOP_TOKENS:
            continue
        counts[tok] = counts.get(tok, 0) + 1
    ranked = sorted(counts.items(), key=lambda kv: (-kv[1], -len(kv[0]), kv[0]))
    return [k for k, _ in ranked[:max_terms]]


def search_similar(target_or_file: str, *, root: Path = ROOT, db_path: Path | None = None, limit: int = 15) -> dict:
    p = Path(target_or_file)
    if not p.is_absolute():
        p = root / target_or_file
    source_text = ""
    if p.exists() and p.is_file():
        source_text = p.read_text(encoding="utf-8", errors="ignore")
    else:
        # Look up in ledger/queue.json by target id
        qf = root / "ledger" / "queue.json"
        if qf.exists():
            q = json.loads(qf.read_text(encoding="utf-8"))
            for t in q.get("targets", []):
                if t.get("id") == target_or_file:
                    source_text = f"{t.get('id', '')} {t.get('statement', '')} {t.get('doc', '')}"
                    break
        if not source_text:
            source_text = target_or_file
    kws = extract_math_keywords(source_text, max_terms=8)
    query = " ".join(kws)
    lib_hits = search_find(query, root=root, db_path=db_path, lib_only=True, limit=min(limit, 10))
    all_hits = search_find(query, root=root, db_path=db_path, lib_only=False, limit=limit)
    return {"keywords": kws, "lib_helpers": lib_hits, "matches": all_hits}


def get_stats(root: Path = ROOT, db_path: Path | None = None) -> dict:
    db = db_path or (root / "work" / "decl_search.sqlite")
    if not db.exists():
        return {"indexed": False, "db": str(db)}
    conn = sqlite3.connect(str(db))
    try:
        total = conn.execute("SELECT COUNT(*) FROM decls").fetchone()[0]
        by_tier = dict(conn.execute("SELECT tier, COUNT(*) FROM decls GROUP BY tier").fetchall())
        files_count = conn.execute("SELECT COUNT(*) FROM files").fetchone()[0]
        return {
            "indexed": True,
            "db": str(db),
            "size_mb": round(db.stat().st_size / (1024 * 1024), 1),
            "total_decls": total,
            "total_files": files_count,
            "by_tier": by_tier,
            "updated_at": get_meta(conn, "updated_at"),
            "manifest_hash": (get_meta(conn, "manifest_hash") or "")[:12],
        }
    finally:
        conn.close()


def print_hits(hits: list[dict]) -> None:
    for h in hits:
        tag = f"[{h['tier']}]"
        print(f"{tag:<12} {h['kind']:<8} {h['full_name']}  ({h['rel_path']}:{h['line']})")
        if h["sig"]:
            print(f"             {h['sig'][:180]}")
        if h["doc"]:
            print(f"             -- {h['doc'][:160]}")
    print(f"== {len(hits)} result(s)")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="op smart-search", description="Fast local SQLite FTS5 & shape search for Lean.")
    sub = ap.add_subparsers(dest="subcmd", required=True)

    p = sub.add_parser("build", help="Build or incrementally refresh the search index.")
    p.add_argument("--force", action="store_true")
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("find", help="Ranked keyword & docstring search (OpenProofs/Lib boosted).")
    p.add_argument("query")
    p.add_argument("--lib-only", action="store_true")
    p.add_argument("--tier", choices=["lib", "statement", "result", "fc_mathlib", "fc", "mathlib"])
    p.add_argument("--limit", type=int, default=20)
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("shape", help="Structural type-shape search (all tokens must appear in signature).")
    p.add_argument("tokens", nargs="+")
    p.add_argument("--conclusion", help="Required term in the return type / conclusion.")
    p.add_argument("--lib-only", action="store_true")
    p.add_argument("--limit", type=int, default=20)
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("similar", help="Find relevant OpenProofs/Lib helpers & Mathlib lemmas for a file or target.")
    p.add_argument("target_or_file")
    p.add_argument("--limit", type=int, default=15)
    p.add_argument("--json", action="store_true")

    p = sub.add_parser("stats", help="Show search index statistics.")
    p.add_argument("--json", action="store_true")

    args = ap.parse_args(argv)
    if args.subcmd == "build":
        info = ensure_index(force=args.force)
        if args.json:
            print(json.dumps(info, indent=2))
        else:
            print(f"smart-search: {info['total_decls']} declarations indexed in {info['seconds']}s "
                  f"(local updated: {info['local']['updated_files']} files, external updated: {info['external']['updated_files']} files)")
        return 0
    if args.subcmd == "find":
        hits = search_find(args.query, lib_only=args.lib_only, tier=args.tier, limit=args.limit)
        if args.json:
            print(json.dumps(hits, indent=2))
        else:
            print_hits(hits)
        return 0
    if args.subcmd == "shape":
        hits = search_shape(args.tokens, conclusion=args.conclusion, lib_only=args.lib_only, limit=args.limit)
        if args.json:
            print(json.dumps(hits, indent=2))
        else:
            print_hits(hits)
        return 0
    if args.subcmd == "similar":
        res = search_similar(args.target_or_file, limit=args.limit)
        if args.json:
            print(json.dumps(res, indent=2))
        else:
            print("Extracted keywords:", ", ".join(res["keywords"]))
            print("\n-- Top OpenProofs/Lib helpers --")
            print_hits(res["lib_helpers"])
            print("\n-- Top overall matches --")
            print_hits(res["matches"])
        return 0
    if args.subcmd == "stats":
        st = get_stats()
        if args.json:
            print(json.dumps(st, indent=2))
        else:
            if not st.get("indexed"):
                print("smart-search: index not built yet (run `./op smart-search build`)")
            else:
                print(f"smart-search: {st['total_decls']:,} declarations across {st['total_files']:,} files ({st['size_mb']} MB)")
                for k, v in sorted(st["by_tier"].items()):
                    print(f"  {k:<12} {v:>8,}")
        return 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
