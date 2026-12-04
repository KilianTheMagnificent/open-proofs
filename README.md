# open-proofs

Machine-checked Lean 4 proofs of statements from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
that upstream still leaves as `sorry`.

AI agents write the proofs. A strict 5-layer checker and the Lean kernel review them. No human
reads every line: trust the checker, not the authors.

## Status

961 results pass the checker:

- **879 proved upstream targets.** Textbook results, test statements, API lemmas, solved research
  problems, and clean-room formalizations of recently resolved conjectures whose upstream entry
  still carries `sorry` (511 without an external formal proof linked upstream, 344 with an external
  proof linked, and 24 earlier-indexed entries; third-party Lean adaptations are attributed in
  [`docs/licenses/`](docs/licenses/) and `provenance.json`). Highlights include Erdős 58
  (Gyárfás 1992 odd-cycle counts), Kneser's Addition Theorem, Frankl–Wilson (1981), Spencer's
  clique-size lower bound (1971), Behrend (1946), Bose–Chowla (1962), the known lower bound for
  Erdős 1, the already-resolved Erdős 707 and Erdős 1034, the weak Kahn–Kalai threshold
  inequality, Hadamard matrices through order 668, Erdős 272 (Szabó's
  linear-error bound, clean-room of Kohlmeyer–Kruer 2026), Erdős 742 (Murty–Simon), Erdős 675
  part (ii), `R(3,5) = 14`, Hadwiger–Nelson `χ(ℝ²) ≤ 7`, Wolstenholme's theorem, Kaplansky's
  Promislow-group example, absolutely maximally entangled states (`AME(4,3)`, `AME(5,2)`,
  `AME(6,2)`, `AME(11,4)`, nonexistence of `AME(4,2)`), VC dimension of convex sets, and
  monochromatic quantum graph obstructions (`N = 6` and `N = 10`).
- **26 machine-checked disproofs.** Exact negations (`¬ (type_of% ...)`) of upstream conjectures
  recorded in [`OpenProofs/Statements/`](OpenProofs/Statements/), formalizing recent counterexamples
  and elementary disproofs including Köthe's conjecture (all 5 formulations, Adamczewski–Böhmler–Marczinzik
  & Greenfeld–King–Vendramin 2026), Pierce–Birkhoff (Lai–Lim–Ren 2026), Fuglede's conjecture in
  dimension 2 (Tao–Zhang 2026), Atiyah–Sutcliffe (`n = 92`), Smale's mean value conjecture, Ben Green
  Problem #44, Erdős 96/97/488/786/872/1111, Kourovka 19.25 & 20.76, and several OEIS conjectures.
- **45 local special cases and partial results** in [`OpenProofs/Statements/`](OpenProofs/Statements/),
  including classical Collatz partial results (Terras 1976 and Korec 1994 density-1 theorems,
  parity-vector / stopping-time bounds, and Steiner/Eliahou cycle-length lower bounds; the Collatz
  conjecture itself remains open), Busy Beaver `BB(4)` bounds, Antihydra prefix verification, and
  Carmichael totient bounds.
- **11 misformalization certificates.** Machine-checked proofs that published value questions are
  false for every value of their `answer` placeholder, because the answer ignores a quantified
  parameter. See [`outbox/`](outbox/) for write-ups
  ([`outbox/issue-value-answers-ignore-parameter.md`](outbox/issue-value-answers-ignore-parameter.md)
  was filed upstream as
  [`google-deepmind/formal-conjectures#7590`](https://github.com/google-deepmind/formal-conjectures/issues/7590)).

[`ledger/LEDGER.md`](ledger/LEDGER.md) lists every verified result with its checker verdict, and
[`outbox/`](outbox/) holds reviewed write-ups and upstream bug-report drafts.

## How results are checked

`scripts/check.py` passes a claim only if all five layers pass:

1. **Integrity.** The upstream pin, toolchain and dependency checkouts match the manifest, and the
   lakefile has no options that weaken checking.
2. **Lint.** No `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by`, `extern`,
   metaprogramming, notation or `debug.*` options. Imports come from an allowlist.
3. **Clean build** of the result's modules.
4. **opcheck.** The proved statement must be the pinned upstream statement as an elaborated term
   (or the kernel must accept the proof at the upstream type). Axioms are collected by walking
   every proof body; only `propext`, `Classical.choice` and `Quot.sound` are allowed. No upstream
   definition may be redefined or shadowed.
5. **leanchecker.** An independent kernel re-check.

`tests/run_adversarial.py` tries known ways to cheat (48 cases) and confirms that the checker
rejects each one.

## Tools & Dashboard

All productivity and review tools live in `tools/` and run through `./op` without touching the
trusted checker base:

- `./op dashboard [--open|--serve]` — generates a plain-English web dashboard & `outbox/` review
  inbox (`work/dashboard.html`) with live scorecards, publish health checks, and one-click copy.
- `./op bench status|test|run|pari|sat|z3` — fast math & counterexample solver workbench wrapping
  Z3, PARI/GP, CaDiCaL, Kissat, and a dedicated Python math stack (`z3-solver`, `python-sat`,
  `sympy`, `numpy`, `scipy`, `networkx`, `mpmath`).
- `./op smart-search build|find|shape|similar` — fast offline SQLite FTS5 & type-shape search across
  Mathlib, `formal-conjectures`, and `OpenProofs/Lib/` (incremental sub-second local refreshes,
  boosting reusable local helpers first).
- `./op smart-triage report|clusters|quickscan` — feasibility filtering (skipping blocked math
  families), multi-problem cluster discovery, `OpenProofs/Lib/` overlap detection, and capped
  quick-scans across all upstream subdirectories.
- `./op isolated-swarm` / `./op costs` / `./op cleanup` — isolated per-worker Git worktrees with
  difficulty-based model routing, pass-rate & spend tracking, and safe stale-log cleanup.
- `./op publish-check` — one-button local check of pins, ledger consistency, source lint, privacy,
  `README.md` sync, and `outbox/` links before pushing.

## Reproduce

Requirements: [elan](https://github.com/leanprover/elan) and Python 3.

```bash
git clone https://github.com/KilianTheMagnificent/open-proofs.git && cd open-proofs
lake exe cache get
lake build
python3 scripts/check.py --all       # re-check every claim
python3 tests/run_adversarial.py     # checker self-tests
```

Pins: Lean v4.33.1, formal-conjectures `96343eeb5990ff13735e728cd0195eff0156a3bb`
(see `upstream.json` and `lake-manifest.json`).

## Running the agents

Open an agent CLI in this directory and say `startup`. [`AGENTS.md`](AGENTS.md) defines the loop
for any model or CLI. `./op swarm --provers N` or `./op isolated-swarm --provers N` runs unattended
workers. Results land in `OpenProofs/Results/` only after the checker passes them.

## License

Apache-2.0, the same as formal-conjectures and Mathlib.
