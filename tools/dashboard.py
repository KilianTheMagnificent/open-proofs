#!/usr/bin/env python3
"""Plain-English Founder Dashboard & Review Inbox for open-proofs.

Generates a single self-contained HTML file (work/dashboard.html) showing:
  - Live verified scoreboard, queue progress, and publish-readiness check
  - Review Inbox for every write-up in outbox/ (with full reader & copy button)
  - Searchable browser of all verified results
  - AI Toolkit & Efficiency panel (math solvers, smart search, top clusters, cost/speed)

Usage:
  ./op dashboard                  # generate work/dashboard.html
  ./op dashboard --open           # generate and open in default browser
  ./op dashboard --serve          # serve locally on http://127.0.0.1:8765
"""

from __future__ import annotations

import argparse
import collections
import datetime as dt
import functools
import http.server
import json
import sys
import webbrowser
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

from tools import cost_tracker, math_bench, publish_check, smart_search, triage_smart  # noqa: E402


def build_payload(root: Path = ROOT) -> dict:
    claims_data = json.loads((root / "claims.json").read_text(encoding="utf-8")).get("claims", [])
    results_data = json.loads((root / "ledger" / "results.json").read_text(encoding="utf-8")).get("results", {})
    queue_data = json.loads((root / "ledger" / "queue.json").read_text(encoding="utf-8")).get("targets", [])

    pub = publish_check.run_publish_check(root, fast=True)
    triage = triage_smart.analyze_queue(root)
    costs = cost_tracker.analyze_telemetry(root)
    bench = math_bench.collect_status()
    sstats = smart_search.get_stats(root)

    # Active locks
    locks_dir = root / "work" / "locks"
    active_locks = []
    if locks_dir.exists():
        for lp in sorted(locks_dir.glob("*.json")):
            try:
                active_locks.append(json.loads(lp.read_text(encoding="utf-8")))
            except Exception:
                pass

    # Merge claim + result rows for browser
    results_list = []
    kind_counts = collections.Counter()
    for c in claims_data:
        cid = c["id"]
        res = results_data.get(cid, {})
        chk = res.get("check", {})
        verdict = chk.get("verdict", "UNVERIFIED")
        checked_at = (chk.get("checked_at") or "")[:10]
        assess = c.get("assessment") or "proved"
        ref_kind = c.get("ref_kind") or "upstream"
        if "misformalization" in assess:
            badge = "Bug Certificate"
        elif "false" in cid.lower() or "disproof" in assess or "neg" in (c.get("module") or "").lower():
            badge = "Disproof"
        elif ref_kind == "variant":
            badge = "Partial / Variant"
        else:
            badge = "Proved Theorem"
        kind_counts[badge] += 1
        results_list.append({
            "id": cid,
            "badge": badge,
            "tier": c.get("tier") or "a",
            "verdict": verdict,
            "checked_at": checked_at,
            "summary": (c.get("summary") or "")[:240],
            "module": c.get("module") or "",
        })
    results_list.sort(key=lambda r: (r["checked_at"] or "0000", r["id"]), reverse=True)

    # Enrich outbox items with full markdown body for reader modal
    outbox_full = []
    for item in pub["outbox_items"]:
        fp = root / item["file"]
        body = fp.read_text(encoding="utf-8", errors="ignore") if fp.exists() else ""
        rec = dict(item)
        rec["body"] = body
        outbox_full.append(rec)

    q_status = collections.Counter(t.get("status", "unknown") for t in queue_data)

    # Lib file count
    lib_files = len(list((root / "OpenProofs" / "Lib").rglob("*.lean"))) if (root / "OpenProofs" / "Lib").exists() else 0

    return {
        "generated_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "kpis": {
            "verified_total": len(results_data),
            "verified_pass": sum(1 for v in results_data.values() if v.get("check", {}).get("verdict") == "PASS"),
            "ready_writeups": sum(1 for x in outbox_full if x["bucket"] == "ready-to-share"),
            "new_bug_reports": sum(1 for x in outbox_full if x["bucket"] == "upstream-bug-new"),
            "queue_pending": q_status.get("pending", 0),
            "queue_proved": q_status.get("proved", 0),
            "queue_blocked": q_status.get("blocked", 0),
            "queue_misform": q_status.get("possible-misformalization", 0),
            "queue_total": len(queue_data),
            "lib_files": lib_files,
            "ci_ready": pub["ci_ready"],
            "all_ready": pub["all_ready"],
        },
        "kind_counts": dict(kind_counts),
        "publish_checks": pub["checks"],
        "outbox": outbox_full,
        "results": results_list,
        "triage": {
            "feasibility": triage["feasibility_breakdown"],
            "lib_assisted_pending": triage["lib_assisted_pending"],
            "blocked_family_pending": triage["blocked_family_pending"],
            "top_clusters": triage["top_clusters"][:12],
            "top_targets": triage["top_targets"][:12],
            "unscanned_subdirs": triage["quickscan_status"]["unscanned_subdirs"],
        },
        "bench": bench,
        "search_stats": sstats,
        "costs": costs,
        "active_locks": active_locks,
    }


HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>Open Proofs — Founder Dashboard &amp; Review Inbox</title>
<style>
  :root {
    --bg: #f6f7f9;
    --card: #ffffff;
    --ink: #111827;
    --muted: #6b7280;
    --border: #e5e7eb;
    --green: #047857;
    --green-bg: #ecfdf5;
    --amber: #b45309;
    --amber-bg: #fffbeb;
    --red: #b91c1c;
    --red-bg: #fef2f2;
    --indigo: #4338ca;
    --indigo-bg: #eef2ff;
    --slate-bg: #f1f5f9;
  }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Inter, Roboto, sans-serif;
    background: var(--bg);
    color: var(--ink);
    line-height: 1.5;
  }
  header {
    background: #0f172a;
    color: #fff;
    padding: 20px 28px;
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 12px;
  }
  header h1 { margin: 0; font-size: 20px; font-weight: 700; letter-spacing: -0.01em; }
  header .sub { font-size: 13px; color: #94a3b8; margin-top: 2px; }
  .pill {
    display: inline-flex; align-items: center; gap: 6px;
    padding: 4px 10px; border-radius: 999px; font-size: 12px; font-weight: 600;
  }
  .pill.green { background: var(--green-bg); color: var(--green); }
  .pill.amber { background: var(--amber-bg); color: var(--amber); }
  .pill.red { background: var(--red-bg); color: var(--red); }
  .pill.indigo { background: var(--indigo-bg); color: var(--indigo); }
  .pill.slate { background: var(--slate-bg); color: #334155; }
  nav {
    background: var(--card);
    border-bottom: 1px solid var(--border);
    padding: 0 28px;
    display: flex; gap: 6px; overflow-x: auto;
  }
  nav button {
    border: none; background: transparent; cursor: pointer;
    padding: 13px 16px; font-size: 14px; font-weight: 600; color: var(--muted);
    border-bottom: 2px solid transparent; white-space: nowrap;
  }
  nav button.active { color: var(--indigo); border-bottom-color: var(--indigo); }
  main { max-width: 1220px; margin: 0 auto; padding: 24px 28px 64px; }
  .panel { display: none; }
  .panel.active { display: block; }
  .grid { display: grid; gap: 16px; }
  .grid-4 { grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); }
  .grid-2 { grid-template-columns: repeat(auto-fit, minmax(360px, 1fr)); }
  .card {
    background: var(--card); border: 1px solid var(--border);
    border-radius: 12px; padding: 18px 20px;
    box-shadow: 0 1px 2px rgba(0,0,0,0.03);
  }
  .kpi-label { font-size: 12px; font-weight: 600; text-transform: uppercase; letter-spacing: 0.04em; color: var(--muted); }
  .kpi-num { font-size: 32px; font-weight: 800; margin: 6px 0 4px; letter-spacing: -0.02em; }
  .kpi-sub { font-size: 13px; color: var(--muted); }
  h2 { font-size: 16px; margin: 0 0 12px; font-weight: 700; }
  .bar-track { height: 12px; background: #e5e7eb; border-radius: 999px; overflow: hidden; display: flex; margin: 10px 0; }
  .bar-seg { height: 100%; }
  .legend { display: flex; flex-wrap: wrap; gap: 16px; font-size: 13px; color: var(--muted); }
  .dot { display: inline-block; width: 10px; height: 10px; border-radius: 3px; margin-right: 6px; vertical-align: middle; }
  .check-row {
    display: flex; justify-content: space-between; align-items: center;
    padding: 9px 0; border-bottom: 1px solid var(--border); font-size: 14px;
  }
  .check-row:last-child { border-bottom: none; }
  .filters { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 16px; align-items: center; }
  .filter-btn {
    border: 1px solid var(--border); background: var(--card); color: var(--ink);
    padding: 7px 13px; border-radius: 999px; font-size: 13px; font-weight: 600; cursor: pointer;
  }
  .filter-btn.active { background: var(--indigo); color: #fff; border-color: var(--indigo); }
  input[type="search"] {
    padding: 8px 13px; border: 1px solid var(--border); border-radius: 8px;
    font-size: 14px; min-width: 260px; background: #fff;
  }
  .draft-card {
    background: var(--card); border: 1px solid var(--border); border-radius: 12px;
    padding: 16px 18px; display: flex; flex-direction: column; gap: 8px;
  }
  .draft-head { display: flex; justify-content: space-between; align-items: flex-start; gap: 10px; }
  .draft-title { font-weight: 700; font-size: 15px; }
  .draft-meta { font-size: 12px; color: var(--muted); }
  .draft-summary { font-size: 13.5px; color: #374151; }
  .btn-row { display: flex; gap: 8px; flex-wrap: wrap; margin-top: 4px; }
  .btn {
    border: 1px solid var(--border); background: #fff; color: var(--ink);
    padding: 6px 12px; border-radius: 8px; font-size: 13px; font-weight: 600; cursor: pointer;
  }
  .btn.primary { background: var(--indigo); color: #fff; border-color: var(--indigo); }
  .btn:hover { opacity: 0.9; }
  table { width: 100%; border-collapse: collapse; font-size: 13.5px; }
  th { text-align: left; padding: 10px 12px; border-bottom: 2px solid var(--border); color: var(--muted); font-size: 12px; text-transform: uppercase; }
  td { padding: 10px 12px; border-bottom: 1px solid var(--border); vertical-align: top; }
  tr:hover td { background: #fafafa; }
  .modal-bg {
    display: none; position: fixed; inset: 0; background: rgba(15, 23, 42, 0.55);
    z-index: 50; align-items: center; justify-content: center; padding: 24px;
  }
  .modal-bg.open { display: flex; }
  .modal {
    background: #fff; border-radius: 14px; max-width: 820px; width: 100%;
    max-height: 86vh; display: flex; flex-direction: column; overflow: hidden;
    box-shadow: 0 20px 60px rgba(0,0,0,0.25);
  }
  .modal-header {
    padding: 16px 20px; border-bottom: 1px solid var(--border);
    display: flex; justify-content: space-between; align-items: center; gap: 12px;
  }
  .modal-body {
    padding: 18px 22px; overflow-y: auto; white-space: pre-wrap;
    font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 13px; line-height: 1.55;
    background: #f8fafc;
  }
  .mt { margin-top: 18px; }
</style>
</head>
<body>
<header>
  <div>
    <h1>Open Proofs — Founder Dashboard</h1>
    <div class="sub" id="gen-time">Updated …</div>
  </div>
  <div id="top-health"></div>
</header>
<nav>
  <button class="active" data-tab="overview">Overview</button>
  <button data-tab="inbox" id="tab-btn-inbox">Review Inbox</button>
  <button data-tab="results" id="tab-btn-results">Verified Results</button>
  <button data-tab="toolkit">AI Toolkit &amp; Efficiency</button>
</nav>
<main>
  <!-- OVERVIEW -->
  <section id="tab-overview" class="panel active">
    <div class="grid grid-4" id="kpi-cards"></div>
    <div class="grid grid-2 mt">
      <div class="card">
        <h2>Problem Queue Progress</h2>
        <div id="queue-progress"></div>
        <h2 class="mt">Breakdown of Verified Results</h2>
        <div id="kind-breakdown"></div>
      </div>
      <div class="card">
        <h2>Publish Readiness Check</h2>
        <div id="health-rows"></div>
      </div>
    </div>
    <div class="card mt">
      <h2>Latest Verified Results</h2>
      <table>
        <thead><tr><th>Date</th><th>Type</th><th>Problem</th><th>Plain-English Summary</th></tr></thead>
        <tbody id="recent-body"></tbody>
      </table>
    </div>
  </section>

  <!-- REVIEW INBOX -->
  <section id="tab-inbox" class="panel">
    <div class="filters" id="inbox-filters"></div>
    <div class="grid grid-2" id="inbox-list"></div>
  </section>

  <!-- ALL VERIFIED RESULTS -->
  <section id="tab-results" class="panel">
    <div class="filters">
      <input type="search" id="res-search" placeholder="Search problem name or summary…" />
      <button class="filter-btn active" data-kind="ALL">All</button>
      <button class="filter-btn" data-kind="Proved Theorem">Proved Theorems</button>
      <button class="filter-btn" data-kind="Disproof">Disproofs</button>
      <button class="filter-btn" data-kind="Partial / Variant">Partial / Variants</button>
      <button class="filter-btn" data-kind="Bug Certificate">Bug Certificates</button>
    </div>
    <div class="card">
      <div class="draft-meta" id="res-count" style="margin-bottom:8px;"></div>
      <table>
        <thead><tr><th>Date</th><th>Type</th><th>Problem</th><th>Summary</th></tr></thead>
        <tbody id="res-body"></tbody>
      </table>
    </div>
  </section>

  <!-- TOOLKIT & EFFICIENCY -->
  <section id="tab-toolkit" class="panel">
    <div class="grid grid-2">
      <div class="card">
        <h2>Fast Math &amp; Counterexample Workbench</h2>
        <div id="bench-box"></div>
      </div>
      <div class="card">
        <h2>Smart Library Search Coverage</h2>
        <div id="search-box"></div>
      </div>
    </div>
    <div class="grid grid-2 mt">
      <div class="card">
        <h2>Top Multi-Problem Clusters to Tackle Next</h2>
        <p class="draft-meta" style="margin-top:0;">Related problems grouped together so one AI run can solve several at once.</p>
        <table>
          <thead><tr><th>Problem Group</th><th>Pending</th><th>Helpers Ready</th></tr></thead>
          <tbody id="cluster-body"></tbody>
        </table>
      </div>
      <div class="card">
        <h2>Worker Efficiency &amp; Cost</h2>
        <div id="cost-box"></div>
      </div>
    </div>
  </section>
</main>

<div class="modal-bg" id="modal">
  <div class="modal">
    <div class="modal-header">
      <div>
        <div class="draft-title" id="modal-title"></div>
        <div class="draft-meta" id="modal-file"></div>
      </div>
      <div class="btn-row" style="margin:0;">
        <button class="btn primary" id="modal-copy">Copy Markdown</button>
        <button class="btn" id="modal-close">Close</button>
      </div>
    </div>
    <div class="modal-body" id="modal-body"></div>
  </div>
</div>

<script>
const DATA = __PAYLOAD_JSON__;

const esc = s => String(s ?? "").replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));

// Header & Tab counts
document.getElementById("gen-time").textContent = "Snapshot generated " + DATA.generated_at;
document.getElementById("top-health").innerHTML = DATA.kpis.all_ready
  ? '<span class="pill green">Ready to Publish (All Checks Green)</span>'
  : (DATA.kpis.ci_ready
      ? '<span class="pill amber">Core Checks Green (Minor Doc Items)</span>'
      : '<span class="pill red">Needs Attention Before Publishing</span>');
document.getElementById("tab-btn-inbox").textContent = `Review Inbox (${DATA.outbox.length})`;
document.getElementById("tab-btn-results").textContent = `Verified Results (${DATA.kpis.verified_total})`;

// Tabs
document.querySelectorAll("nav button").forEach(btn => {
  btn.addEventListener("click", () => {
    document.querySelectorAll("nav button").forEach(b => b.classList.remove("active"));
    document.querySelectorAll(".panel").forEach(p => p.classList.remove("active"));
    btn.classList.add("active");
    document.getElementById("tab-" + btn.dataset.tab).classList.add("active");
  });
});

// KPI cards
const kpis = [
  { label: "Verified Results", num: DATA.kpis.verified_pass, sub: `${DATA.kpis.verified_total} total checked by the independent verifier` },
  { label: "Write-ups Ready to Share", num: DATA.kpis.ready_writeups, sub: `Major proofs & disproofs reviewed in outbox/` },
  { label: "New Upstream Bug Reports", num: DATA.kpis.new_bug_reports, sub: `Fresh issues not yet filed on DeepMind's repo` },
  { label: "Reusable Helper Libraries", num: DATA.kpis.lib_files, sub: `${DATA.triage.lib_assisted_pending} pending problems match existing helpers` },
];
document.getElementById("kpi-cards").innerHTML = kpis.map(k => `
  <div class="card">
    <div class="kpi-label">${esc(k.label)}</div>
    <div class="kpi-num">${Number(k.num).toLocaleString()}</div>
    <div class="kpi-sub">${esc(k.sub)}</div>
  </div>
`).join("");

// Queue progress
const qt = Math.max(1, DATA.kpis.queue_total);
const pct = n => (100 * n / qt).toFixed(1);
document.getElementById("queue-progress").innerHTML = `
  <div class="bar-track">
    <div class="bar-seg" style="width:${pct(DATA.kpis.queue_proved)}%;background:#059669;" title="Proved"></div>
    <div class="bar-seg" style="width:${pct(DATA.kpis.queue_misform)}%;background:#f59e0b;" title="Flagged bad statement"></div>
    <div class="bar-seg" style="width:${pct(DATA.kpis.queue_blocked)}%;background:#ef4444;" title="Blocked"></div>
  </div>
  <div class="legend">
    <span><span class="dot" style="background:#059669"></span>Proved: <b>${DATA.kpis.queue_proved.toLocaleString()}</b></span>
    <span><span class="dot" style="background:#e5e7eb"></span>Pending: <b>${DATA.kpis.queue_pending.toLocaleString()}</b></span>
    <span><span class="dot" style="background:#ef4444"></span>Blocked: <b>${DATA.kpis.queue_blocked}</b></span>
    <span><span class="dot" style="background:#f59e0b"></span>Flagged Bugs: <b>${DATA.kpis.queue_misform}</b></span>
  </div>
`;
document.getElementById("kind-breakdown").innerHTML = Object.entries(DATA.kind_counts).map(([k, v]) =>
  `<div class="check-row"><span>${esc(k)}</span><b>${v}</b></div>`
).join("");

// Publish health rows
const checkLabels = {
  pins_and_lakefile: "Pinned math library & safety rules untouched",
  claims_and_ledger: "Every result matches the latest verifier with 0 stale entries",
  claim_lint: "Every proof passes anti-cheat source checks",
  privacy: "No personal computer paths or emails in files",
  readme_sync: "Public README numbers match actual verified count",
  outbox_audit: "All write-ups in outbox/ have valid file links",
};
document.getElementById("health-rows").innerHTML = Object.entries(checkLabels).map(([key, label]) => {
  const c = DATA.publish_checks[key] || { ok: false };
  return `<div class="check-row"><span>${esc(label)}</span><span class="pill ${c.ok ? 'green' : 'red'}">${c.ok ? 'Pass' : 'Needs Fix'}</span></div>`;
}).join("");

// Recent results
const badgeClass = b => b === "Disproof" ? "indigo" : (b === "Bug Certificate" ? "amber" : (b === "Proved Theorem" ? "green" : "slate"));
document.getElementById("recent-body").innerHTML = DATA.results.slice(0, 12).map(r => `
  <tr>
    <td style="white-space:nowrap;">${esc(r.checked_at)}</td>
    <td><span class="pill ${badgeClass(r.badge)}">${esc(r.badge)}</span></td>
    <td><b>${esc(r.id)}</b></td>
    <td>${esc(r.summary || "Machine-checked proof")}</td>
  </tr>
`).join("");

// Review Inbox
const bucketInfo = {
  "ALL": { label: "All Drafts", cls: "slate" },
  "ready-to-share": { label: "Ready to Share", cls: "green" },
  "upstream-bug-new": { label: "New Bug Reports", cls: "indigo" },
  "filed-by-us": { label: "Already Filed by Us", cls: "slate" },
  "already-reported-upstream": { label: "Already Reported Upstream", cls: "amber" },
  "superseded": { label: "Superseded / Duplicate", cls: "amber" },
  "hold": { label: "On Hold", cls: "red" },
  "internal-note": { label: "Internal Notes", cls: "slate" },
};
let activeBucket = "ready-to-share";
const countsByBucket = { ALL: DATA.outbox.length };
DATA.outbox.forEach(x => { countsByBucket[x.bucket] = (countsByBucket[x.bucket] || 0) + 1; });

function renderInboxFilters() {
  const keys = ["ready-to-share", "upstream-bug-new", "already-reported-upstream", "filed-by-us", "superseded", "hold", "internal-note", "ALL"];
  document.getElementById("inbox-filters").innerHTML = keys
    .filter(k => k === "ALL" || countsByBucket[k])
    .map(k => `<button class="filter-btn ${activeBucket === k ? 'active' : ''}" data-bucket="${k}">${bucketInfo[k].label} (${countsByBucket[k] || 0})</button>`)
    .join("");
  document.querySelectorAll("#inbox-filters button").forEach(b => {
    b.addEventListener("click", () => { activeBucket = b.dataset.bucket; renderInboxFilters(); renderInbox(); });
  });
}

let modalText = "";
function openModal(item) {
  modalText = item.body;
  document.getElementById("modal-title").textContent = item.title;
  document.getElementById("modal-file").textContent = item.file + (item.upstream_ref ? ` — ${item.upstream_ref}` : "");
  document.getElementById("modal-body").textContent = item.body;
  document.getElementById("modal").classList.add("open");
}
document.getElementById("modal-close").onclick = () => document.getElementById("modal").classList.remove("open");
document.getElementById("modal").onclick = e => { if (e.target.id === "modal") document.getElementById("modal").classList.remove("open"); };
document.getElementById("modal-copy").onclick = () => {
  navigator.clipboard?.writeText(modalText);
  const b = document.getElementById("modal-copy");
  b.textContent = "Copied!"; setTimeout(() => b.textContent = "Copy Markdown", 1500);
};

function renderInbox() {
  const items = DATA.outbox.filter(x => activeBucket === "ALL" || x.bucket === activeBucket);
  const el = document.getElementById("inbox-list");
  el.innerHTML = items.map((x, idx) => {
    const bi = bucketInfo[x.bucket] || { label: x.bucket, cls: "slate" };
    const verBadge = x.verified_count > 0 ? `<span class="pill green">Verified (${x.verified_count})</span>` : "";
    const refNote = x.upstream_ref ? `<span class="pill slate">${esc(x.upstream_ref)}</span>` : "";
    return `
      <div class="draft-card">
        <div class="draft-head">
          <div class="draft-title">${esc(x.title)}</div>
          <span class="pill ${bi.cls}">${esc(bi.label)}</span>
        </div>
        <div class="draft-meta">${esc(x.file)} ${verBadge} ${refNote}</div>
        <div class="draft-summary">${esc(x.summary)}</div>
        <div class="btn-row">
          <button class="btn primary" data-open="${idx}">Read Full Write-up</button>
          <button class="btn" data-copy="${idx}">Copy Markdown</button>
        </div>
      </div>
    `;
  }).join("");
  el.querySelectorAll("[data-open]").forEach(btn => btn.onclick = () => openModal(items[Number(btn.dataset.open)]));
  el.querySelectorAll("[data-copy]").forEach(btn => btn.onclick = () => {
    navigator.clipboard?.writeText(items[Number(btn.dataset.copy)].body);
    btn.textContent = "Copied!"; setTimeout(() => btn.textContent = "Copy Markdown", 1400);
  });
}
renderInboxFilters();
renderInbox();

// Results Browser
let activeKind = "ALL";
function renderResults() {
  const q = document.getElementById("res-search").value.trim().toLowerCase();
  const filtered = DATA.results.filter(r =>
    (activeKind === "ALL" || r.badge === activeKind) &&
    (!q || r.id.toLowerCase().includes(q) || r.summary.toLowerCase().includes(q))
  );
  document.getElementById("res-count").textContent = `Showing ${Math.min(filtered.length, 150)} of ${filtered.length} matching verified results`;
  document.getElementById("res-body").innerHTML = filtered.slice(0, 150).map(r => `
    <tr>
      <td style="white-space:nowrap;">${esc(r.checked_at)}</td>
      <td><span class="pill ${badgeClass(r.badge)}">${esc(r.badge)}</span></td>
      <td><b>${esc(r.id)}</b></td>
      <td>${esc(r.summary || "Machine-checked proof")}</td>
    </tr>
  `).join("");
}
document.getElementById("res-search").addEventListener("input", renderResults);
document.querySelectorAll("#tab-results .filter-btn").forEach(b => {
  b.addEventListener("click", () => {
    document.querySelectorAll("#tab-results .filter-btn").forEach(x => x.classList.remove("active"));
    b.classList.add("active"); activeKind = b.dataset.kind; renderResults();
  });
});
renderResults();

// Toolkit tab
const solvers = Object.entries(DATA.bench.solvers || {});
const pkgs = Object.entries(DATA.bench.python_packages || {});
document.getElementById("bench-box").innerHTML =
  solvers.map(([k, v]) => `<div class="check-row"><span><b>${esc(k)}</b> — ${esc(v.role)}</span><span class="pill ${v.path ? 'green' : 'red'}">${v.path ? 'Installed' : 'Missing'}</span></div>`).join("") +
  `<div class="draft-meta mt">Python math libraries ready: ${pkgs.filter(([,v])=>v).map(([k])=>k).join(", ") || "none"}</div>`;

const ss = DATA.search_stats || {};
document.getElementById("search-box").innerHTML = ss.indexed
  ? `<div class="check-row"><span>Total searchable math rules</span><b>${Number(ss.total_decls).toLocaleString()}</b></div>
     <div class="check-row"><span>Your own helper rules (boosted first)</span><b>${Number((ss.by_tier||{}).lib || 0).toLocaleString()}</b></div>
     <div class="check-row"><span>Index size on disk</span><b>${ss.size_mb} MB (instant updates)</b></div>
     <div class="check-row"><span>Pending problems skipped as impossible families</span><b>${DATA.triage.blocked_family_pending}</b></div>`
  : `<div class="draft-summary">Local search index not built yet. Run <code>./op smart-search build</code>.</div>`;

document.getElementById("cluster-body").innerHTML = (DATA.triage.top_clusters || []).slice(0, 10).map(c => `
  <tr>
    <td><b>${esc(c.module.replace("FormalConjectures.", ""))}</b></td>
    <td>${c.count} (${c.tier_a} known, ${c.tier_c} open)</td>
    <td>${c.lib_helpers.length ? '<span class="pill green">' + c.lib_helpers.length + ' helper(s)</span>' : '<span class="pill slate">fresh</span>'}</td>
  </tr>
`).join("");

const costs = DATA.costs || {};
document.getElementById("cost-box").innerHTML = `
  <div class="check-row"><span>Total logged queue attempts</span><b>${Number(costs.queue_attempts || 0).toLocaleString()}</b></div>
  <div class="check-row"><span>Average time per logged attempt</span><b>${costs.avg_attempt_minutes != null ? costs.avg_attempt_minutes + ' min' : 'n/a'}</b></div>
  <div class="check-row"><span>Recorded API spend (tracked runs)</span><b>$${Number(costs.recorded_spend_usd || 0).toFixed(2)}</b></div>
  <div class="draft-meta mt">Future runs via <code>./op isolated-swarm</code> automatically record cost per verified proof by model here.</div>
`;
</script>
</body>
</html>
"""


def generate_dashboard(root: Path = ROOT, out_path: Path | None = None) -> Path:
    payload = build_payload(root)
    html = HTML_TEMPLATE.replace("__PAYLOAD_JSON__", json.dumps(payload, ensure_ascii=False).replace("</", "<\\/"))
    dest = out_path or (root / "work" / "dashboard.html")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(html, encoding="utf-8")
    return dest


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="op dashboard", description="Generate or serve the Founder Dashboard.")
    ap.add_argument("--out", help="Output HTML path (default: work/dashboard.html)")
    ap.add_argument("--open", action="store_true", help="Open generated dashboard in your default browser.")
    ap.add_argument("--serve", action="store_true", help="Serve locally on 127.0.0.1:<port>.")
    ap.add_argument("--port", type=int, default=8765)
    args = ap.parse_args(argv)

    dest = generate_dashboard(ROOT, Path(args.out) if args.out else None)
    print(f"dashboard: wrote {dest}")
    if args.serve:
        handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=str(dest.parent))
        httpd = http.server.ThreadingHTTPServer(("127.0.0.1", args.port), handler)
        url = f"http://127.0.0.1:{args.port}/{dest.name}"
        print(f"dashboard: serving at {url} (Ctrl-C to stop)")
        if args.open:
            webbrowser.open(url)
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            pass
        return 0
    if args.open:
        webbrowser.open(dest.resolve().as_uri())
    return 0


if __name__ == "__main__":
    sys.exit(main())
