# open-proofs

Machine-checked Lean 4 proofs of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
statements (Erdős problems and similar) whose upstream proof is still a placeholder. Nobody reviews
results by hand: the checker is the review. Proving sessions therefore leave the checker and what it
trusts unmodified (`OpenProofsChecker/`, `scripts/`, `tests/`, `lakefile.toml`, `lean-toolchain`,
`lake-manifest.json`, `upstream.json`, `.lake/`), or "proved" stops meaning anything;
`.claude/settings.json` denies edits there. Tooling bugs found while proving can go in `docs/TODO.md`.

Tiers: (a) known results with a placeholder upstream proof; (b) special cases and variants we record
in `OpenProofs/Statements/`; (c) open problems, strictly time-boxed. A suspiciously easy proof usually
means a misformalized statement: a finding, not a "solved".

## Startup ("startup", "go", "start", "resume")

Runs unattended from the repo root: `./op status`; `./op preflight` (on `PREFLIGHT FAILED` verdicts
can't be trusted, so don't prove); `./op branch` (moves off `main` onto `task/loop-<date>`); `./op refill`
if fewer than 10 targets are pending. Then loop: Claude Code uses the `startup` skill (parallel `prover`
subagents), any other CLI the Sequential loop, unattended runs `./op swarm`. Stop when the queue is
empty, a given budget is spent, or `work/STOP` exists (`./op stop`); then `./op commit -m "Loop summary <date>"`.

### Sequential loop

Repeat: `./op begin --agent <name>` prints a work order (`TARGET`, `EDIT` file, `UPSTREAM FILE`, earlier
notes, time box; exit code 3 = queue empty, 4 = stop requested), then the Prover procedure.

### Prover procedure (one target)

1. Read the upstream docstring (the informal statement) and earlier notes (`./op notes '<TARGET>'`).
2. In the `EDIT` file keep the theorem statement exactly as scaffolded; replace the placeholder after
   `:= by`. Helpers go above it with distinctive names (never an upstream name), or in `OpenProofs/Lib/`
   (namespace `OpenProofs.Lib`) if reusable.
3. After each change: `./op try <EDIT file> --goals` (errors, goal states, `== OK/FAIL/TIMEOUT`, lint
   preview). Lemmas: `./op smart-search find '<query>'`, `./op smart-search shape <tokens...>`,
   `./op smart-search similar <file-or-target>` (fast incremental index boosting `OpenProofs/Lib/`),
   plus `./op search name|type <regex>` and `./op search exact '<goal>' --ctx '<binders>' [--tactic 'apply?']`.
   For counterexample hunting, finite witness search, or number-theory checks before formalizing,
   use `./op bench status|run|pari|sat|z3` (wraps Z3, PARI/GP, CaDiCaL, Kissat, SymPy, PySAT).
4. `== OK:` with 0 errors and no placeholder warning: `./op done '<TARGET>'` runs the full checker and on
   PASS records, closes and commits. On `== FAIL`, fix the named layer and rerun.
5. Stuck or out of time: `./op giveup '<TARGET>' --notes '<tried; dead ends; next idea>'` (the file is
   saved to `work/attempts/` and restored next time).
6. False or trivially true for a formalization reason (vacuous hypothesis, `sSup`/`sInf` of an empty or
   unbounded set, an answer that can't depend on a quantified parameter, natural subtraction, ...):
   `./op giveup '<TARGET>' --outcome possible-misformalization --notes '<why>'` and draft
   `outbox/misformalization-<target>.md`.
7. Claims expire after 3 h without a heartbeat; `./op try` refreshes it, as does `./op heartbeat '<TARGET>'`.

The lint reads raw text, so these fail even in comments: `sorry`, `admit`, `native_decide`,
`implemented_by`, `skipKernelTC`, `ofReduceBool`, `trustCompiler`, `run_cmd`, `run_tac`, `#eval`,
`addDecl`. Also rejected: `axiom`, `opaque`, `unsafe`, `partial`, `extern`, `export`, `csimp`,
macros/syntax/elab/notation, `set_option debug.*`, `Lean.Elab/Meta/Kernel` APIs, the `module` header.
Kernel `decide` is fine. Imports: only Mathlib, Batteries, Aesop, Plausible, FormalConjectures*,
`OpenProofs.Results.*`, `OpenProofs.Lib.*`. Axioms: only `propext`, `Classical.choice`, `Quot.sound`.
A placeholder anywhere in an imported Lib module rejects the result.

**Variants:** the exact statement goes in `OpenProofs/Statements/<Name>.lean` as
`theorem OpenProofs.Statements.<Name>.<thm> : <statement> := by` plus the placeholder, the claim into
`claims.json` by hand with `ref_kind: "variant"`, then `./op check <claim-id>`. A special case's type is
`type_of% (Upstream.thm arg₁ arg₂)` (see `Statements/Erdos828.lean`). Statements using `<thm>.answer` can
never pass the axiom check; when one is false for every answer, the answer-free negation is a variant.

## Layout and gotchas

- `./op --help` lists every command (`op` runs `scripts/op.py`; swarm/prover settings: `op.config.json`).
  Checker: `scripts/check.py`, `scripts/lint.py`, `OpenProofsChecker/Main.lean`; `tests/run_adversarial.py`
  attacks it. `claims.json` and `ledger/` are written by `./op`; `outbox/` holds drafts for the owner;
  `LOOP.md` is the headless-run prompt; `work/` is gitignored scratch.
- Build and compile through `./op build`/`./op try`, not raw `lake build`/`lean`: they apply the thread
  and memory caps and the global build lock that keep parallel provers from freezing the Mac.
- Batch verification: always use `./op recheck --stale [--no-clean] [--workers 2]` (never spawn ad-hoc
  parallel `lake exe opcheck` or `leanchecker` pools; `scripts/check.py` enforces RAM-capped checker slots,
  a per-process memory watchdog, deduplicated module replay, and incremental saves).
- Upstream problem modules build on demand in `./op begin`/`scaffold` (~20-60 s each).
- Lean via `elan`; `op`, the scripts and `.mcp.json` add `~/.elan/bin` to `PATH` (Claude Code's shell gets
  it from the gitignored `.claude/settings.local.json`). Python: system `python3` 3.9, stdlib only.
- `release.lean-lang.org` is blocked here (Cisco Umbrella), so `elan` can't download toolchains; v4.33.1
  was installed by hand from the GitHub release asset. A toolchain bump needs the same.
- `.mcp.json` runs `lean-lsp-mcp` (a `uv tool`) for `mcp__lean-lsp__*` goal/diagnostic/hover tools.
- Codex: `codex exec -C <repo> -s workspace-write "startup"`. Its sandbox may refuse `.git` writes; then
  `./op commit` fails harmlessly and the next Claude Code session commits.
- Edits under `.lake/packages/*` fail the integrity layer; restore with
  `git -C .lake/packages/<pkg> checkout -- . && git -C .lake/packages/<pkg> clean -fd`.
- Results record the `trusted_base_sha256` they passed under, so after a deliberate checker or pin change
  run `./op preflight --full` and `./op recheck`. A pin bump changes `lakefile.toml` rev and `upstream.json`
  together, then `lake update` and a rebuild; results whose upstream statement changed need re-verifying.
- `outbox/` drafts reach upstream only when the owner sends them: anything posted speaks for the owner's
  GitHub account to the formal-conjectures maintainers.
