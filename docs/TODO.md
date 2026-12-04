# TODO

Updated 2026-10-24 (end of iteration 2, "turnkey"). Branch `task/turnkey` (from
`task/first-iteration`; nothing merged into `main`, nothing pushed). Agent memory for this
project = `AGENTS.md` + this file.

## Done

### Iteration 1 (branch `task/first-iteration`)

- Setup: elan 4.2.4; Lean v4.33.1 installed by hand from the GitHub release asset (sha256
  checked; `release.lean-lang.org` is blocked by a Cisco Umbrella filter); Lake project pinned to
  formal-conjectures `96343eeb` (Mathlib `0df444a3`); Mathlib cache; all Erdős modules built.
- Checker: `scripts/check.py` + `OpenProofsChecker/Main.lean` + `scripts/lint.py`, five layers.
- Triage tools, quick-kill sweep, placeholder-dependency scan, status cross-check.
- 35 claims: 22 tier-a proofs, 2 tier-b special cases, 11 possible misformalizations; drafts in
  `outbox/`.

### Iteration 2 (turnkey; branch `task/turnkey`)

- **Entry points:** `AGENTS.md` "Startup" is the universal entry for any agent CLI and model
  (Sequential loop + Prover procedure, all through `./op`); `CLAUDE.md` = `@AGENTS.md`;
  `.claude/skills/startup` (parallel `prover` subagents); `.claude/agents/prover.md`;
  `LOOP.md` for scheduled headless runs.
- **Session plumbing:** `.claude/settings.json` (env with elan PATH and Lean caps; allowlist for
  `./op`, `lake build/env`, `lean`, project scripts, read-only shell, git add/commit/branch/
  switch, `mcp__lean-lsp`; denies for push, `gh`, `curl`/`wget`/`ssh`, `lake update/clean`,
  posting connectors, Artifact tools, and all tooling/trusted-base edits; `enabledMcpjsonServers`;
  SessionStart hook `op status --brief`, measured 0.06 s).
- **`./op` CLI** (`scripts/op.py`): status, next (lock files, stale-claim expiry), begin,
  scaffold (exact upstream statement incl. opens/variables/`open … in`, verified by a
  `type_of%` identity check), try (JSON messages, goal states, lint preview, crash detection,
  caps), search (250k-declaration local index; `exact?`/`apply?`/… harness), check, done,
  giveup (saves work to `work/attempts/`, requeues once), finish, notes (`ledger/notes/`),
  refill, build, commit, branch, stop, config, swarm (headless workers of any configured CLI),
  preflight, recheck. `scripts/loop.py` is now a shim.
- **Resource caps:** `LEAN_NUM_THREADS=2` (Lake honours it: measured 2 concurrent lean
  processes), `lean -j2 -M8192` for `try`, ≤4 concurrent `try`, one global build lock, wall-clock
  timeouts. Peak RSS seen in a run: ~6.9 GB.
- **Lean LSP MCP:** `lean-lsp-mcp` 0.31.0 via `uv tool` in `.mcp.json` (remote search tools
  disabled); goal and diagnostics calls verified with v4.33.1 by `tests/mcp_smoke.py`
  (MCP SMOKE OK); connected in the headless Claude Code runs.
- **Configurable provers:** `op.config.json` + `OP_*` env (CLI `claude`/`codex`, model default
  empty = CLI default; no hardcoded model ids).
- **Queue:** `./op refill` scored every formal-conjectures directory: 4118 pending → now 4114
  (tier a: d1 35, d2 79, d3 1369, d4 1204, d5 60; tier c: 1371), one target per line.
- **Shared helpers:** `OpenProofs/Lib/{Graph,Padic}.lean`; adversarial cases `LibGoodUse`,
  `LibSorryUse`, `LibSorryUnused` (suite now 48/48).
- **End-to-end runs (all headless, real config):**
  - `claude -p "startup provers=2 budget=2" --max-turns 60`: 636 s, 2 targets proved (PASS):
    `Arxiv.«2604.08040».cyc_alternatingGroup_five`, `Arxiv.«1609.08688».maximalLength_four`;
    0 questions; 1 permission denial (the orchestrator tried to patch `scripts/op.py`; that path
    was "ask", now "deny"; the underlying `op try` crash-reporting bug is fixed).
  - `codex exec -s workspace-write "startup budget=1"`: 193 s, proved
    `BrennanConjecture.integralMeansSpectrum_id` (PASS); the sandbox blocked the first git commit
    (`op commit` now fails softly; `op done` reports it honestly), a later commit succeeded.
  - `claude -p "startup provers=1 budget=1" --max-turns 40` after the fixes: 263 s, 0 denials,
    0 questions, proved `Erdos1074.erdos_1074.variants.EHSNumbers_init` (PASS).
  - `./op swarm --provers 1 --budget 1 --cli claude` (live): 140 s, worker proved
    `Erdos1074.erdos_1074.variants.PillaiPrimes_init` (PASS) and committed.
  - All Claude Code runs printed "Ignoring 51 permissions.allow entries … workspace has not been
    trusted": `open-proofs/` itself is not yet trusted, so the runs went through the owner's
    `auto` permission mode, not the project allowlist (deny rules still applied).
- Ledger: 40 claims, 40 PASS under the current trusted base.

## Remaining

- Keep running the loop (`startup`); 4114 targets pending. Tier-c targets are only time-boxed.
- Difficulty estimates are heuristic (e.g. `Erdos633.IsCuttable.sq` was rated 1 but is a
  geometric dissection); provers should give up early and say why in notes.
- Erdős 506 (conditional), 409.parts.iii, 975.variants.quadratic: suspected issues without Lean
  proof. Re-verifying external `formal_proof` links; sweeps beyond `ErdosProblems`;
  `leanchecker --fresh` deep replay: all still unrun.
- Owner, one time: accept Claude Code's folder-trust dialog in `open-proofs/` (or set
  `hasTrustDialogAccepted` for it in `~/.claude.json`) so the project allowlist takes effect;
  until then interactive sessions outside `auto` mode may prompt.
- Owner decisions: publish the repo (needed for any `formal_proof` URL), send any outbox draft,
  merge `task/turnkey` into `main`. Tooling changes need an owner-approved maintenance session
  (loop sessions are denied tooling edits).

## Next safe action

Open a CLI session in `open-proofs/` and say `startup` (Claude Code: parallel provers; any
other CLI: sequential loop). For an unattended run: `./op swarm --provers 3`.

## Checks (iteration 2)

- Passed: `tests/run_adversarial.py` 48/48; `./op recheck` 35/35 then 4 new PASS (39/39 under the
  current trusted base); `tests/mcp_smoke.py` OK; `./op preflight` OK; SessionStart hook 0.06 s;
  `./op try` 4.4 s (11.7 s with `--goals`) against a 300 s cap; three headless startup runs above.
- Not run: live `op swarm`; `leanchecker --fresh`; any upstream submission (out of scope).

## Loop log

### Loop summary 2026-10-23 (startup provers=2 budget=2, branch task/turnkey)

- Preflight OK. Attempted 2 targets, 2 PASS (identity syntactic; axioms propext, Classical.choice, Quot.sound):
  `Arxiv.«2604.08040».cyc_alternatingGroup_five` (32 cyclic subgroups of A5; kernel `decide`) and
  `Arxiv.«1609.08688».maximalLength_four` (F(4)=8; explicit witness plus a recursor-based DFS checked
  by `decide +kernel` in 7 chunks; peak RSS ~6.9 GB under `-M8192`).
- Bug (FIXED in the turnkey iteration: `run_lean` now reports a nonzero exit without messages as an
  error; verified with a forced `memory_exception`): `./op try` printed `== OK` when Lean crashed without an error message (e.g.
  `lean::memory_exception` under `-M`). `run_lean` in `scripts/op.py` ignores the exit code. Fix: when
  the exit code is nonzero and there is no error message, add a synthetic error. Not in the trusted base;
  the edit was not permitted in this session. Until it is fixed, confirm a kernel-heavy OK with
  `lake env lean <file>` and check its exit status. `./op done` (the full checker) is unaffected.
- Kernel-computation tip: write the search helpers with `List.rec`/`Nat.rec`. The pattern-matching
  versions ran out of kernel memory under `-M8192`.

### Loop summary 2026-10-24 (startup budget=1, branch task/turnkey)

- Budget exhausted: attempted one target, proved `BrennanConjecture.integralMeansSpectrum_id`.
  The identity has derivative one, making the numerator constant; the absolute logarithm in
  the denominator tends to infinity as the radius approaches one from below.
  Proof: `OpenProofs/Results/Wikipedia/Brennanconjecture_integralMeansSpectrum_id.lean`.
- Checks: `./op preflight` OK (10/10 lint and 9/9 integrity expectations);
  `./op try ... --goals` OK with zero errors and warnings; `./op done` PASS on all five layers,
  syntactic statement identity, only `propext`, `Classical.choice`, `Quot.sound`.
  Ledger now has 38/38 PASS, 4115 pending targets, and no active claim.
  Full adversarial suite and deep replay were not rerun; no tooling or trusted-base edits.
- Tooling follow-up (FIXED in 254e153): `cmd_done` ignored `cmd_commit`'s return code and prints "recorded and
  committed" even when sandboxed Git cannot create `.git/index.lock`. Observed here on
  `9aa0625`; the proof and ledger were recorded correctly. Proposed maintenance fix: retain
  the commit return code and report "recorded; commit pending" on failure. No tooling edits
  made during this loop.
- Next safe action: `startup` for the next budgeted loop; next queued target is
  `Erdos1074.erdos_1074.variants.EHSNumbers_init`. No merge, push, or upstream submission.

### Loop summary 2026-10-24 (Claude Code, provers=1 budget=1)

- Preflight OK (10/10 lint, 9/9 integrity). Branch `task/turnkey`.
- Attempted 1 target: `Erdos1074.erdos_1074.variants.EHSNumbers_init` (tier a, test) —
  proved, checker PASS on all five layers, axioms `propext`, `Classical.choice`, `Quot.sound`
  (commit `45c7e73`). Proof by computation for m ≤ 17: prime witnesses p | m!+1 with
  p ≢ 1 (mod m) for members, full factorizations of m!+1 for non-members, then
  `Nat.count`/`Nat.nth_count`. No misformalization signs.
- Ledger: 39/39 PASS, 4114 pending. No give-ups, nothing blocking; no tooling edits.
- Next queued: `Erdos1074.erdos_1074.variants.PillaiPrimes_init`. No merge, push or submission.

### Swarm run 2026-10-24 00:12–03:25 (`./op swarm --provers 3`, Claude Code default model, branch `task/run-2026-10-24`)
- 114 targets attempted: 102 proved, 12 blocked (Poincaré variants ×5, RegularPrimes ×3, MovingSofa, Erdős 69, Erdős 707 small_sidon_sets, AgohGiuga 13000 digits). All tier a; upstream categories of the proved ones: textbook 61, test 28, API 10, research solved 3. No tier b/c target reached; no new misformalization drafts.
- Verified after the run: `scripts/check.py --all` 142/142 PASS (axioms exactly propext/Classical.choice/Quot.sound; identity 140 syntactic, 2 kernel-defeq); `tests/run_adversarial.py` 48/48.
- Next safe action: to reach open problems, give one prover tier b/c targets (the queue is ordered easiest-first, 3,999 pending), or run `./op refill` with tier c prioritised. Branch not merged.

### Publishing (2026-10-24)
- Done: all task branches fast-forwarded into `main`. History rewritten to the owner's GitHub noreply identity with local paths scrubbed (`.mcp.json` uses `${HOME}`; the machine `PATH` lives in the gitignored `.claude/settings.local.json`). Added README and Apache-2.0 LICENSE. Repo-local git identity is now the noreply address.
- Blocked: Claude Code's auto-mode permission check denied creating the public repo (`gh repo create`), so the owner has to run it. Nothing is published or filed yet.
- Ready: `outbox/issue-value-answers-ignore-parameter.md` is one consolidated upstream issue covering 142 (two statements), 319, 321, 361, 409.variants.sigma, 503 and 692.parts.ii. Excluded because they're already reported upstream: 409.parts.i (#7434), 450 and 552 (#7493, PR #7495). Excluded because it has no Lean evidence: 506. Its links point at commit `a1fc786` in KilianTheMagnificent/open-proofs.
- Next safe action (owner): `gh repo create KilianTheMagnificent/open-proofs --public --source . --remote origin && git push -u origin main`, then `gh issue create --repo google-deepmind/formal-conjectures --title "…" --body-file outbox/issue-value-answers-ignore-parameter.md`.
- 2026-10-24: published at https://github.com/KilianTheMagnificent/open-proofs and filed upstream issue google-deepmind/formal-conjectures#7590. The garbled issue title was corrected the same day. Next: watch #7590 for maintainer feedback. Once fixes merge, bump the upstream pin and run `./op recheck`.

### Loop summary 2026-10-29 (Codex quick start; branch task/loop-2026-10-24)

- Completed this interactive quick-start batch with **2 proved targets** out of 5 inspected;
  **3 targets requeued** with specific mathematical blockers. The queue remains open:
  **3,996 pending**, 134 proved, 12 blocked, 11 possible misformalizations; no active claim.
  Ledger: **145/145 PASS**. No numerical target/token budget was specified for this batch.
- `Arxiv.«0805.3777».isMaxRank_three_three_five_bounds` — commit `6276ef9`.
  Recovered the stale 1,044-line attempt, repaired its 72 compile errors, and corrected the
  off-diagonal coefficient roles in three Case 1a rank-one generators. The proof supplies an
  explicit lower-bound witness and seven-term covers via annihilator matrix normal forms.
  File: `OpenProofs/Results/Arxiv/P0805_3777_TensorRank_isMaxRank_three_three_five_bounds.lean`.
  Final `op try`: zero errors, 35 harmless style/unused-tactic warnings; no source-lint findings.
- `Arxiv.«1609.08688».maximalLength_ge_of_isSquare` — commit `42954e8`.
  For n = m², lexicographically enumerate triples (i,j,k) in Fin m cubed and map them to
  (m*i+j+1, m*i+k+1, m*j+k+1). Proved pairwise two-coordinate increase, coordinate bounds,
  cardinality m³, and boundedness of the defining supremum using the pigeonhole bound.
  File: `OpenProofs/Results/Arxiv/P1609_08688_sIncreasingrTuples_maximalLength_ge_of_isSquare.lean`.
  Final `op try`: zero errors and warnings. The checker initially rejected the generic helper
  name `sequence` for shadowing a trusted definition; all construction helpers now have
  distinctive names, and the full check passed after renaming.
- Requeued `cprank_le_of_three_slices`, `isMaxRank_three`, and `isMaxRank_two` (all in
  `Arxiv.«0805.3777»`). The first two stale attempts were preserved in `work/attempts/`;
  `./op begin` restores them. Their missing global upper-bound/classification arguments and
  local compile errors are recorded in `ledger/notes/`; the two-slice target needs matrix-pencil
  decomposition/rank machinery for the essential m ≤ n < 2m range. No new misformalization claim.
- Checks: `./op preflight --full` passed **48/48 expectations** (10 lint, 9 integrity, 29 Lean).
  Both new proofs passed integrity, lint, clean build, opcheck, and independent leanchecker;
  both have syntactic statement identity and only propext/Classical.choice/Quot.sound.
  Both verdicts use trusted-base SHA256
  `10a78286602faf3d8cd1c290b0b246542054fa4f7b66ed289db405819e0c3513`.
  Full-preflight log: `work/preflight-full-2026-10-29.log`. No tooling or trusted-base edits.
  Historical claims were not all rechecked; deep `leanchecker --fresh` was not run.
- Scaffolding follow-up for a maintenance session: `op begin` omitted upstream's local `F`
  abbreviation for the sequence target. Expanding `F n` to `maximalLength n` repaired the
  result source, and opcheck confirmed identical statement expressions. Consider expanding
  local aliases during scaffolding; no tool changes were made in this loop.
- Git writes required sandbox escalation; all completed work was committed on the task branch.
  No merge, push, or external submission. Next safe action: `startup`; the next target is
  `Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one`.

### Loop checkpoint 2026-10-29 (Codex; ongoing goal remains active)

- Owner explicitly requested: "Just keep working. The goal is never done." This is an
  ongoing goal, not a completed batch objective. Continue the sequential loop without
  asking again. No token or target budget was specified.
- Added **5 proved targets** since the quick-start summary above. Current ledger:
  **150/150 PASS**. Queue: **3,991 pending**, 139 proved, 12 blocked,
  11 possible misformalizations; no active claim at this checkpoint.
- `Arxiv.«2602.05192».four_2` — commit `aaf57a1`.
  Factored monic real-rooted quadratics, evaluated reciprocal root energy as half the
  squared root gap, and gave explicit convolution roots. The inequality is equality.
  Result: `OpenProofs/Results/Arxiv/P2602_05192_FirstProof4_four_2.lean`.
- `Arxiv.«2602.05192».four_3` — commit `ba4314d`.
  Used the centered cubic coefficient expressions E and J, with reciprocal energy
  `(4*E^3-J^2)/(54*E^2)`. Both expressions add under convolution; a sum-of-squares
  argument proves superadditivity. Repeated roots and the formal definition's small
  real-root-count case are covered. Reuses the checked convolution-degree result.
  Result: `OpenProofs/Results/Arxiv/P2602_05192_FirstProof4_four_3.lean`.
- `Arxiv.«2605.12342».conjecture_1.variants.rank_3_3` — commit `7adaaae`.
  Proved the exact upstream statement that no pair generates the equal-parity subgroup
  of S3 × S3. Even generators stay in a proper kernel. An odd generator reduces the
  pair to involutions with product of order dividing three, whose closure has at most
  six elements; the whole group has eighteen. Small finite facts use kernel decision.
  A broad all-pairs finite closure certificate exceeded the 8 GB cap; do not repeat it.
  The structural replacement compiles cleanly. Scratch attempts: `work/Fern33*.lean`.
- `Arxiv.«2605.12342».conjecture_1.variants.rank_4_3` — commit `2a793ff`.
  Built the action of S4 on the three pair partitions, checked signature preservation
  and surjectivity, and transferred the three-by-three obstruction. Reusable helpers
  `fern43Hom`, `fern43GammaHom`, and `fernNotTwoOfSurj` are in its result module.
- `Arxiv.«2605.12342».conjecture_1.variants.rank_4_4` — commit `b4b640b`.
  Applied the checked S4-to-S3 quotient to both factors and transferred the same
  non-generation obstruction. The three group statements prove failure of two
  generators; they do not separately assert or prove an upper bound of three.
- Requeued with specific attempt notes: the dimension-one Zariski cancellation target
  (`fd98a8f`), `nilpotent_of_cyc_lt` (`5e2305f`), and
  `solvable_of_cyc_lt_two_pow_succ` (`bf3ebcb`). Cancellation needs the stable-isomorphism
  to fraction-field/coordinate-ring bridge. The group targets need structural lower
  bounds for the number of cyclic subgroups. No new misformalization assessment.
- All five new results compiled with zero errors and warnings, then passed integrity,
  source lint, clean build, opcheck, and independent leanchecker. Statement identity
  is syntactic; reachable axioms are only propext/Classical.choice/Quot.sound.
  Trusted-base SHA256 remains
  `10a78286602faf3d8cd1c290b0b246542054fa4f7b66ed289db405819e0c3513`.
  Standard preflight passed at the start of this goal turn; the earlier full 48/48 run
  remains applicable under the unchanged trusted base. Historical claims were not all
  rechecked and deep replay was not run. No tooling changes, merges, pushes or submissions.
- Next safe action: `./op begin --agent codex`. Next target is
  `Arxiv.«math.0608009».dixmier_conjecture`. Read ahead found explicit, proved Jacobian
  counterexample lemmas in `FormalConjectures/Wikipedia/JacobianConjecture.lean` and the
  Weyl-algebra quotient presentation in `FormalConjecturesForMathlib/Algebra/WeylAlgebra.lean`.
  No Dixmier proof attempt has been started; investigate the Weyl/Jacobian bridge before
  treating the counterexample itself as missing. Continue on `task/loop-2026-10-24`.

### Loop checkpoint 2026-10-29 (Codex; resumed Poisson work)

- Owner resumed the ongoing "Just keep working" goal after an interruption. Added
  **5 checked Poisson results** since checkpoint `665d1ec`; ledger now **155/155 PASS**.
  The current active target is `Bloch.blochConstant_lower_bound`; its quantitative
  complex-analysis step is under investigation. Continue the loop after this checkpoint.
- `Arxiv.«math.0608009».poisson_conjecture` — commit `2d00319`.
  Explicit three-pair cotangent lift of the pinned, proved Jacobian counterexample G.
  Integer cofactor momentum polynomials satisfy all canonical brackets. Two distinct
  zero-momentum points have the same image, proving non-surjectivity by evaluation.
  The result contains reusable `pc3Counterexample` and works over every field.
- `Arxiv.«math.0608009».poisson_conjecture.variants.dimension_three` — `ea588dd`.
  Applies the checked three-pair witness to the exact upstream statement.
- `Arxiv.«math.0608009».poisson_conjecture.variants.dimension_two` — `f00a912`.
  Integer rescaling of the explicit formulas in Christopher D. Long,
  https://arxiv.org/abs/2608.23777. A factored intermediate-coordinate bracket table
  proves all six canonical identities. Rational points
  (0,0,1/720,-1/240) and (1/30,1/45,247/2880,-89/1920) have equal images;
  evaluation at them proves non-surjectivity over every characteristic-zero field.
  The fully expanded method exceeded Lean's 8 GB cap. Do not repeat it: the factored
  proof compiles in about 11 seconds. Scratch is `work/Poisson2Factored.lean`;
  authoritative source is the checked dimension-two result. The Python sparse
  calculations were construction aids, not proof evidence.
- `Arxiv.«math.0608009».poisson_conjecture.variants.dimension_ge_two` — `b4508e2`.
  Pads the rank-two endomorphism by identity canonical pairs. `Lib/Poisson.lean`
  supplies bracket laws and injective renaming; `Lib/PoissonPadding.lean` proves
  bracket preservation and transfers non-surjectivity using `killCompl`.
- `Arxiv.«math.0608009».poisson_conjecture.variants.jacobian_implication` — `7cb45c3`.
  Its general proof makes the
  Jacobian symplectic, obtains a unit determinant, transports the Jacobian conjecture
  along an index equivalence, and converts its polynomial inverse to an inverse
  algebra homomorphism. It covers n=0 and n=1 directly. No counterexample shortcut.
- Four Dixmier targets were requeued with precise construction notes: base
  (`c9e1777`), dimension_ge_three (`2eab188`), dimension_three (`2b4edbb`), and
  jacobian_implication (`3a04761`). The pinned Jacobian witness is already proved.
  Missing work is the Weyl lift and non-surjectivity bridge, not the witness itself.
  A polynomial representation applied to 1 may avoid a full PBW development for
  the specific collision argument. Appendix B of the Long paper gives a Weyl4
  route using PBW/order filtration. The generic implication needs more than collision.
- Each new result passed integrity, lint, clean build, opcheck and independent
  leanchecker. Statement identity is syntactic; reachable axioms are only
  propext/Classical.choice/Quot.sound. The base, dimension-three, and implication
  proofs retain an unused upstream CharZero binder (one harmless warning each).
  The rank-two and padded results compile with zero warnings.
- Standard preflight passed on resumption. The earlier full 48/48 adversarial run
  remains under unchanged trusted-base SHA256
  `10a78286602faf3d8cd1c290b0b246542054fa4f7b66ed289db405819e0c3513`.
  Historical claims were not globally rechecked; deep replay was not run.
  No tooling changes, merge, push or external submission. Branch remains
  `task/loop-2026-10-24`; Git commits needed sandbox escalation.

### Loop checkpoint 2026-10-29 (Codex; BB(2) verified)

- Added `BusyBeaver.BB_2`, commit `8ba7610`: exact upstream `BB 2 = 6`.
  Ledger **156/156 PASS**; queue 145 proved, 12 blocked, 11 possible
  misformalizations, 3,984 pending, one active claim at this checkpoint.
- The proof transports arbitrary two-symbol/two-state candidates to Boolean types,
  preserving the default symbol/state. Thirteen transition choices account for both
  immediate halting and a final write/move into the halting state. A concrete machine
  takes six steps. The upper bound uses an exhaustive 482-node case tree following
  transitions actually read, with 185 halting leaves, 68 cycle-family leaves, 176
  total-transition leaves and 16 closed-state leaves. The 68 families consist of 36
  exact relative-tape cycles and 32 blank-frontier invariants with arbitrary tails.
  Repeated-block induction proves non-halting for all time, not just a bounded run.
- Python scripts in `work/bb2_*.py` emitted the catalog and tree; their enumerations
  are construction aids. All source proof leaves and case coverage are Lean-checked.
  Authoritative source: `OpenProofs/Results/Wikipedia/BusyBeaver_BB_2.lean`.
  It compiles with zero errors/warnings in 9.6 seconds under the usual caps.
- Avoid the failed quantified decision strategy: 169 blocks each quantifying two
  Fin 13 values exceeded 8 GB, including the Boolean reformulation. The pruned
  explicit case tree succeeds. First full checker run also rejected two generated
  private upstream match splitters from simplifying Machine.step and Tape.move.
  Local bb2StepSome/None, bb2MoveLeft/Right and bb2Write lemmas avoid those generated
  declarations. The final source includes this repair; scratch generators do not.
- Final BB(2) check passed all five layers, syntactic statement identity, only
  propext/Classical.choice/Quot.sound. The checker and trusted base are unchanged.
- Requeued five targets with saved, compiling partial reductions and exact gaps:
  Bloch lower bound (`6e154db`), Landau lower (`7ec9637`), Landau upper (`f4d21f2`),
  univalent Bloch lower (`04c189a`), and the eight-part Borsuk cover (`84384bb`).
  The analytic attempts prove the admissible-radius boundedness or the upper-bound
  reduction to one extremal map; the sharp quantitative estimates remain missing.
  The Borsuk attempt reduces to compact sets without changing extended diameter.
  Source inspection of https://arxiv.org/html/2605.19068 and
  https://github.com/Alexandr-Tolmachev/borsuk-problem-r4 found numerical cover data
  and floating-point validation. Formal universal-cover reductions and exact
  diameter certificates remain required. No misformalization finding was made.
- Continuing with same-priority finite targets after those reductions. Current claim:
  `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2` (agent codex).
  The upstream source is `FormalConjectures/Paper/ClaudesCycles.lean`, line 128.
  Read-ahead: vertices are `(ZMod 2)^3`, each edge flips one coordinate; the target
  forbids three edge-disjoint directed Hamiltonian permutations covering all arcs.
  A prospective route is to classify the 81 adjacency-respecting permutations
  (12 Hamiltonian), then check the finite obstruction. No cube proof is checked yet.
- Branch remains `task/loop-2026-10-24`. No tooling edits, merge, push or external
  submission. This is an ongoing loop checkpoint, not completion of the owner's goal.

### Loop checkpoint 2026-10-30 (Codex; two-cube obstruction verified)

- Added `ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2`, commit
  `7e54a63`. Ledger **157/157 PASS**. This proves the exact upstream impossibility
  statement for three directed Hamiltonian cycles on the binary three-dimensional cube.
- The proof transports the eight vertices to `Fin 8`, classifies all 81 permutations
  that follow cube arcs, and isolates the 12 Hamiltonian permutations. Every triple
  contains two cycles sharing an outgoing arc, contradicting unique arc ownership.
  The generated finite cases and their coverage are checked by Lean; the Python
  enumeration in `work/cube2_*.py` is only a construction aid.
- The first full check rejected `ClaudesCycles.bumpAt.congr_simp`, an auxiliary
  declaration generated outside the permitted namespace by the final simplification.
  Replacing that simplification with `existsUnique_congr` removed the declaration.
  Final source: zero errors/warnings; all five checker layers PASS, syntactic
  statement identity, only propext/Classical.choice/Quot.sound. No checker changes.
- Also proved the odd-size cube construction using the external Lean proof
  linked by upstream at kim-em/KnuthClaudeLean commit
  `bdda6025fb7954f614ed9a7ac7382455fd064940`. The source was adapted into
  `OpenProofs/Lib/ClaudeOdd.lean`, with its Apache header and source attribution
  retained. All declarations are under `OpenProofs.Lib.ClaudeOdd`; the deprecated
  `push_neg` tactic was updated to `push Not`. The original source is saved in
  `work/KnuthClaudeBasic.source.lean`.
- `ClaudesCycles.cube_hamiltonian_arc_decomposition` now passes all five checker
  layers with syntactic statement identity and the same three allowed axioms.
  Both helper and result compile with zero errors/warnings. The source construction
  analyzes the return maps on the zero fiber and proves a single full orbit for
  each cycle; its definitions reduce to the pinned upstream definitions.
  Ledger **158/158 PASS** after these two cube results.

### Loop checkpoint 2026-10-30 (Codex; four-dimensional nine-part cover verified)

- Added `Borsuk.borsuk_conjecture.four.nine_parts`. Ledger **159/159 PASS**.
  The exact upstream statement now has a proof built from Mathlib and the new
  `OpenProofs/Lib/BorsukNine.lean`, with no external proof dependency.
- The enclosing-ball proof minimizes the maximum squared distance for a finite
  set. Hilbert projection and a simultaneous small-shift argument put the center
  in the convex hull of its active boundary points. Caratheodory reduces to at most
  five points. A weight at least 1/5 and a weighted squared-distance identity yield
  radius squared at most 2/5 of the diameter squared. Compact intersections extend
  this bound to arbitrary bounded sets.
- For compact sets, a contact point and a reflection/translation produce the
  Lassak enclosure. One cap and eight coordinate-sign regions have squared diameter
  at most 24/25 of the original squared diameter. The proof uses a relaxed diameter
  bound of 49/50, so each of the nine pieces is strictly smaller. The final step
  passes from a bounded set to its compact closure, preserving extended diameter.
- Helper and result compile with zero errors/warnings. All five checker layers
  passed on the first full check, with syntactic statement identity and only
  propext/Classical.choice/Quot.sound. Scratch derivation files are
  `work/BorsukJung.lean`, `BorsukWeights.lean`, `BorsukEnclosure.lean`,
  `BorsukNineLens.lean`, and `BorsukNineFull.lean`.
- Read-ahead for the dimension-nine counterexample: the pinned OpenAI repository
  supplies 266 files in the Borsuk subdirectories (about 3.5 MB), including 145
  finite-case files, plus the root modules. An inventory is saved to
  `work/borsuk-oai-manifest.json`; these sources have not been integrated or checked.
  The all-dimensions extension also needs the additional-point construction.
  The planar three-piece theorem can use the new enclosing-ball argument and is
  the next related target. No tooling changes or external submissions.

### Loop checkpoint 2026-10-30 (Codex; planar three-part cover verified)

- Added `Borsuk.borsuk_conjecture.two`: every bounded nontrivial planar set has a
  three-part cover of strictly smaller diameter. Ledger **160/160 PASS**.
- `OpenProofs/Lib/BorsukPlane.lean` embeds the plane into coordinates 0 and 3 of
  four-dimensional space, uses the checked enclosing-ball bound, and projects the
  center back. A planar contact ball gives a cap and two sign pieces; the shared
  four-dimensional piece estimate proves the same 49/50 diameter bound.
  The helper reuses `Lib/BorsukNine.lean`; no external planar proof was imported.
- Helper and exact result compile with zero errors/warnings. All five checker
  layers passed on the first full check, with syntactic statement identity and only
  propext/Classical.choice/Quot.sound. `work/BorsukPlane.lean` retains the derivation.
- Added a note to the eight-part target pointing to the now-proved enclosing-ball
  and contact-ball reductions. Its remaining gap is the eight-piece partition.
- Downloaded all 269 modules of the pinned OpenAI Borsuk proof to
  `work/oai-borsuk-source/` (about 3.5 MB). Their OAI imports close within that set.
  The next attempt can adapt this concrete source for `borsuk_conjecture.not_nine`.
  This is still unverified external code; its local type aliases need expansion
  to satisfy this project's source rules. The pinned repository uses Apache 2.0.

### Loop diagnostic 2026-10-30 (Codex; large Borsuk import closure)

- All 269 adapted OpenAI modules, the compact-diameter bridge, the spherical
  suspension, the projector norm identity, and the exact nine-dimensional result
  compile with zero errors/warnings. This is not yet an accepted claim.
- The first full check rebuilt the closure but `opcheck` exited 137 before JSON.
  A diagnostic with replay omitted finishes in about six seconds: statement
  identity is syntactic, the axiom walk finds only the three allowed axioms, and
  the declaration scan identifies two source issues: `SimplicialChains.flip`
  shadows `Init.Core.flip`, and a realized `Homeomorph.subtype.congr_simp`
  declaration is outside the project namespace.
- Source repair in progress: use `bcSignedFlip`, construct the sphere rotation
  homeomorphism directly, and group the original files into six dependency-ordered
  proof modules with sections preserving their scopes. The direct rotation
  replacement compiles cleanly. Bundle generation and checks are in
  `work/oai_bundle.py`, `work/oai_check_bundles.py`, and `work/oai-bundle-driver.log`.
- Possible tooling scalability issue for an owner-approved maintenance session:
  repeated kernel replay imports may retain too much memory across 272 candidate
  modules. Exit 137 and the successful diagnostic without replay support that
  hypothesis, but peak-memory evidence is unavailable (`time -l` cannot query the
  needed system information in this sandbox). A potential maintenance approach
  is isolated replay processes with identical checks; any checker change still
  requires the full adversarial suite and recheck. The current attempt uses proof
  source consolidation and the existing full checker.

### Loop checkpoint 2026-10-30 (Codex; nine-dimensional counterexample verified)

- `Borsuk.borsuk_conjecture.not_nine` now passes all five checker layers. Ledger
  **161/161 PASS**. Statement identity is syntactic; only
  propext/Classical.choice/Quot.sound occur. Both kernel replay implementations
  checked all nine candidate modules under the unchanged trusted base.
- `Lib/BorsukImported/Part01.lean` through `Part06.lean` contain the 269 pinned
  OpenAI source files in dependency order, with a section preserving each source
  file's scope. Original source notices and pinned links are retained. The port
  expands 148 local aliases, updates conditional lemma names, renames the signed
  vertex equivalence to avoid a core definition, and constructs the sphere
  rotation homeomorphism directly to avoid an out-of-namespace generated lemma.
- Six bundled modules compile in 14-50 seconds each under the existing caps.
  This reduces the candidate closure from 272 modules to nine and resolves the
  replay failure without changing the checker. Individual module sources are
  preserved in `work/oai-checked-individual/Geometry/Borsuk`; pinned originals,
  Git blob hashes, and source-to-bundle mapping remain in the earlier work files.
- `Lib/BorsukCounterexample.lean` proves the compact real-diameter to extended-
  diameter bridge and a one-point spherical suspension. A new point at full
  diameter consumes one cover piece; recentering keeps squared radius below one,
  enabling induction in dimension. `Lib/BorsukCounterexampleModel.lean` proves
  that the projector model has squared radius 3/4 and supplies the base case.
  These helpers are included in this accepted closure. The exact higher-dimensional
  target is next; it has not yet been claimed as proved.
- Read-ahead for `BusyBeaver.BB_3` is saved in its ledger notes and `work/bb3*`.
  The exploratory search isolates 86 symmetry classes needing variable-length
  nonhalting arguments. No Busy Beaver result is claimed from that computation.

### Loop checkpoint 2026-10-30 (Codex; Borsuk counterexamples in all dimensions at least nine)

- Added `Borsuk.borsuk_conjecture.not_of_nine_le`. Ledger **162/162 PASS**.
  The exact scaffold statement compiles with zero errors/warnings and passes
  all five checker layers, syntactic identity, only the three allowed axioms,
  and independent replay of all nine candidate modules.
- The proof applies dimension induction to the checked spherical suspension.
  For squared radius `r < 1` and diameter `sqrt 2`, the old set is placed at
  height `-(1-r)/sqrt(2-r)` and the new point at `1/sqrt(2-r)`. Cross distances
  equal the diameter; the new squared radius is `1/(2-r) < 1`. Removing the new
  point's cover color transfers a hypothetical smaller-diameter cover back to
  the preceding dimension. The base is the imported compact projector set.
- No tooling changes, source-pin changes, or external submissions. The next
  sequential target is `BusyBeaver.BB_3`; its early computational exploration
  remains separate from a Lean proof.

### 2026-10-30 BB3 checkpoint (active, before final checker)

- Branch remains `task/loop-2026-10-24`; last completed result commit is
  `2c83100`. There are 162 completed PASS results; BB3 has no full verdict yet.
- `BusyBeaver.BB_3` is active. The exact-time search soundness, projection to
  Mathlib execution, and concrete 21-shift champion compile. The generic
  n-gram checker is adapted from pinned MIT-0 ProveIt source; the external
  score theorems are not used as the shift-bound result.
- All 14,224 finite nonhalting certificates passed in 28 source batches and
  rebuilt successfully. Source: `OpenProofs/Lib/BBNGram.lean`, `BBThree*.lean`,
  `BBThreeCertificates/`, and `BBThreeCoverage/`. Data and generators are in
  `work/bb3*`; exact final-result draft is `work/bb3-final-result.lean`.
- Memory cap stays 8 GB. Monolithic builder/search evaluation exceeded it.
  Cache data now uses small named fragments; search proofs use at most 128
  nodes per computational subgoal and explicit known-step equality chains.
  Avoid bare definitional equality across different search-fuel amounts: it
  may reevaluate the entire search. The largest root passed in 42 seconds.
- Current batch: `work/bb3-coverage-batch.log`; root aggregation is checking
  in `work/bb3-upper-try1.log`. Next: finish aggregation, copy the final draft
  into the scaffold, run `op try`, `op done --no-commit`, then commit only
  after all five checker layers pass. No trusted-base/tooling edits.

- Continuation: every coverage root passed, `BBThreeUpper.lean` passed, and
  the exact result `OpenProofs/Results/Wikipedia/BusyBeaver_BB_3.lean` now
  compiles with zero errors/warnings. Full check is running via
  `./op done BusyBeaver.BB_3 --no-commit`, log `work/bb3-done1.log`. The
  full-check verdict and commit remain pending at this checkpoint.

### 2026-10-30 BB3 checker repair (active)

- First full run (`work/bb3-done1.log`) passed integrity, lint and fresh
  build, then `opcheck` exited 137 without JSON. The independent checker
  only replayed the top module via its fallback; this is not a full PASS.
- The diagnostic without replay (`work/bb3-opcheck-diagnostic.json`)
  confirmed syntactic statement identity and the three allowed axioms.
  It also identified generated executable recursion helpers and derived
  equality helper names rejected by the declaration rules.
- Replaced derived equality with explicit total instances. Definitions are
  now marked noncomputable to omit executable compiler helpers; their total
  kernel bodies still perform every finite check. No trusted-base changes.
- Consolidated the intended closure from 50 modules to 19: generic
  `BBNGram.lean`, `BBThreeCore.lean`, seven certificate bundles, four coverage
  bundles, `BBThreeChampion/Verified/Upper`, and result dependencies. Original
  source sections are preserved in `work/bb3-original-core/`,
  `work/bb3-individual-certificates/`, and `work/bb3-individual-coverage/`.
- A temporary BB2 theorem importing the repaired core passed all metadata
  checks, including candidate declarations (`work/bb3-core-diagnostic.json`);
  replay was intentionally skipped for that diagnostic, and no claim was
  recorded. The temporary source is now `work/BBThreeSourceSanity.lean`.
- New certificate Bundle00 (2,048 certificates) passes in 65.5 seconds under
  the unchanged 8 GB cap. The other six are running via
  `work/bb3_check_bundles.py`, log `work/bb3-cert-bundles-batch.log`. Next:
  rebuild `BBThreeVerified`, verify the four coverage bundles and upper
  theorem, rebuild the exact result, inspect a fresh metadata diagnostic,
  and rerun the unchanged full checker. Commit only on full PASS.

### 2026-10-30 BB3 compact replay retry (active)

- The 19-module rerun also failed at `opcheck` exit 137 around 09:53 UTC
  (`work/bb3-done2.log`). Metadata was clean; a killed replay is not a PASS.
- Preserved that complete source layout in `work/bb3-nineteen-module-layout/`.
  Current closure has eight modules: `BBThreeCore`, four certificate bundles,
  the combined `BusyBeaver_BB_3` result, and the existing BB2/sanity dependencies.
  The generic `BBNGram` namespace now lives in `BBThreeCore.lean`.
- Core passes with zero errors/warnings. Larger certificate bundles 00 and 01
  each pass in about 165 seconds; the remaining two are checking. Logs:
  `work/bb3-compact-cert-batch3.log`, `work/bb3-compact-check-results3.json`.
  The first two checked bundles are building in `work/bb3-cert-first-build3.log`.
- Next: finish all four certificate checks and builds, run `op try` on the
  combined result, then `op done BusyBeaver.BB_3 --no-commit`. All checker layers
  remain mandatory. The current claim's 180-minute time box ends approximately
  10:37:54 UTC. No trusted-base or tooling changes; no external submissions.
- BB4 read-ahead source is available at `work/proveit-git/` at the recorded pin.
  All 32,395 Busy Beaver source blobs match Git hashes; the BB4 score facade's
  closure contains 28,200 modules. This source has not been compiled or accepted.
  Per-target notes record the needed time-bound lemma and useful tape bridge.

- Compact retry continuation: all four certificate bundles passed and rebuilt.
  The combined result passed with zero errors/warnings in 202.6 seconds.
  Full eight-module verification started about 10:12 UTC and is running in
  `work/bb3-done3.log` (exec session 23495). No further source edits have been
  made. The current accepted count is still 162; this target has no full PASS.

### 2026-10-30 BB3 completed

- `BusyBeaver.BB_3 : BB 3 = 21` passed all five checker layers at
  10:38:26 UTC. The statement matches upstream syntactically; only `propext`,
  `Classical.choice`, and `Quot.sound` occur. Both kernel replays covered all
  eight candidate modules, and the declaration audit is clean.
- Accepted result count is now 163. The proof uses 14,224 checked nonhalting
  certificates, 304 coverage checkpoints, an exact-time semantic bridge,
  and a concrete machine attaining 21 shifts. This is the shift bound,
  distinct from the marked-cell score theorem in the external source.
- Successful layout: `BBThreeCore.lean`, four certificate bundles, the
  combined `BusyBeaver_BB_3.lean`, and existing BB2/sanity dependencies.
  `work/bb3-done3.log` is the full-run log; the durable verdict is in the ledger.
- Final verification completed 32 seconds after the nominal target time box.
  The cancellation guard observed the already-recorded PASS and stopped
  nothing. No further source edits were made during verification.
- Trusted base is unchanged (`10a78286602faf3d8cd1c290b0b246542054fa4f7b66ed289db405819e0c3513`).
  No tooling changes, merges, pushes, or external submissions. Continue the
  sequential queue with `BusyBeaver.BB_4`; its read-ahead notes and pinned
  source checkout are ready.

### 2026-10-30 BB4 active / tooling observation

- BB3 is committed as `0c0d79e`; 163 results pass. BB4 was claimed at
  10:40:18 UTC, with a nominal deadline of 13:40:18 UTC.
- `BBFourChampion.lean` compiles and proves the exact 107-shift witness and
  lower bound. The final BB4 scaffold is still unfinished.
- The 23-module guided-search semantic closure has been adapted under
  `OpenProofs/Lib/BBFourImported/`, using only Lean core imports internally.
  Source generator: `work/bb4_adapt_semantics.py`; check/build driver:
  `work/bb4_check_semantics.py`. The large certificate tree is not adapted yet.
- Model metadata audit is clean (`work/bb4-model-diagnostic2.json`), with
  replay deliberately skipped and no claim recorded. Explicit noncomputable
  declarations are necessary: a noncomputable section alone still produced
  executable recursion helpers. The source type Action was renamed RadoAction
  to avoid a trusted-name collision.
- Maintenance observation: `op try` direct Lean invocation and `op build`
  can differ on `relaxedAutoImplicit`. A helper passed the former but failed
  Lake's strict setting. No tooling changes made. Future owner-approved
  maintenance could align the direct probe with Lake options. Source workaround:
  explicit generic binders plus `set_option relaxedAutoImplicit false` in these
  imported helpers, so both paths now use the same inference setting.

### 2026-10-30 BB4 11:37 UTC proof checkpoint

- The 23-module semantic closure now passes strict tries/builds. Full metadata
  audit `work/bb4-semantics-diagnostic2.json` is clean; replay was intentionally
  skipped, so this is not a recorded PASS.
- `BBFourImported/Time.lean` proves halt-by-fuel soundness and root time
  preservation. `MathlibBridge.lean` connects the model to upstream, including
  immediate halts, and proves the conditional exact result from a successful
  root certificate. Both have clean Lean checks. Root coverage remains open.
- The 28,176 certificate modules are packed into 208 files. The first group
  exposed expensive kernel reduction in a legacy aggregation; a small pilot
  reproduced it. `Reduction.lean` supplies explicit known/fresh-step equations
  that fix that pilot within the unchanged caps. Kernel decision tactics halve
  the pilot check time. Scratch refinement driver:
  `work/bb4_refine_coverage.py`. Static data groups 056-060 pass try/build.
- Continue coverage validation; nominal BB4 time box still ends 13:40:18 UTC.
  Do not confuse the conditional theorem or checked data with a final BB4 proof.

### 2026-10-30 BB4 12:10 UTC coverage checkpoint

- Both semantic kernel replays passed: `work/bb4-foundation-replay.json`
  (project checker) and `work/bb4-foundation-leanchecker.json` (30 modules).
  This diagnostic proves only the audit claim; the BB4 root coverage is still
  unfinished and no BB4 verdict has been recorded.
- The Mathlib bridge initially generated a private splitter under an upstream
  namespace. Local `bb4MathlibStepNone/Some` equations remove it without changing
  the checker. Metadata is clean in `work/bb4-semantics-diagnostic4.json`.
- Certificate chunks 000 and 001 now pass try/build; kernel decision tactics
  bring tries to 201 s and 173 s. Static-data chunks 056-060 also pass.
- Chunk 002 hit the 300 s limit without reported errors. It is now an import
  wrapper over four parts, manifest indices 208-211. Parts 208 and 209 have
  passed try/build in about 70 s each combined. Source checkpoint:
  `work/bb4-split-checkpoints/Chunk002.lean`.
- `GuidedReduction.lean` supplies generic branch assembly lemmas. The 19-source
  guided pilot passes (13.8 s); it does not materially improve that small
  pilot's runtime. `work/bb4_refine_guided.py` applies the checked pattern to
  1,559 matching assemblies and removes 4.8 MB of repeated source. Those
  remaining groups still require validation. Earlier files are preserved in
  `work/bb4-before-guided-refinement/`.
- Running batch: `work/bb4_check_certificates.py batch2`, log
  `work/bb4-certificate-batch2.log`, checkpoint
  `work/bb4-certificate-checkpoint.json`, dependency manifest
  `work/bb4-certificate-chunks.json` (212 modules). Two verification workers,
  normal caps and global build lock. The batch stops launching at 12:40 UTC
  to leave room for full checking; BB4's target box ends 13:40:18 UTC.
- Scratch split/refinement scripts must not be rerun blindly: original packed
  checkpoints precede subsequent guided refinements and module splitting.

### 2026-10-30 BB4 lower-bound variant accepted

- `BusyBeaver.BB_4_lower_bound` passed all five checker layers, with syntactic
  statement identity and only the standard permitted axioms. Result:
  `OpenProofs/Results/Wikipedia/BusyBeaver_BB_4_lower.lean`; reference:
  `OpenProofs/Statements/BusyBeaverFour.lean`. The concrete machine and exact
  107-shift run live in `OpenProofs/Lib/BBFourChampion.lean`.
- This records the weaker claim `107 ≤ BB 4` as a tier-b special case.
  The exact upstream claim `BB 4 = 107` remains active and unfinished.
- The first certificate-closure metadata audit is clean apart from deliberately
  skipped replay: `work/bb4-certificate-diagnostic1.json`.
- Coverage manifest now has 218 modules after finer splitting. Dependencies of
  unchecked modules were reconstructed from the original import graph, so
  independent guided branches no longer wait for unrelated legacy branches.
  Current batch: `work/bb4-certificate-batch3.log` (two workers, normal caps).

### 2026-10-30 BB4 12:45 UTC coverage checkpoint

- Lower bound is committed in `3d4fd92`; exact BB4 still has no proof verdict.
- Manifest has 234 modules after isolating individual legacy certificates.
  Thirty-three modules pass try/build, covering 2,364 distinct original sources.
  Checkpoint hashes cover each source only; the shared foundations are unchanged.
- The remaining slow legacy leaf at index 225 exceeds the 8 GB kernel cap.
  An explicit fresh-slot split within one theorem also exceeds memory.
  Separately named fifth-action lemmas are being checked; diagnostic logs:
  `work/bb4-chunk225-split1.log` and `work/bb4-chunk225-split2.log`.
- Batch 5 checks independent work with one worker. The scratch driver supports
  `BB4_BATCH_WORKERS`, `BB4_BATCH_SKIP`, and `BB4_BATCH_KEEP_GOING` for isolating
  failed prerequisites while advancing independent branches. Normal caps stay
  unchanged. The launch cutoff is now 13:20 UTC; the active target's box ends
  13:40:18 UTC. Preserve all incomplete helpers and checkpoint evidence before
  requeuing if root coverage is still unfinished then.

### 2026-10-30 BB4 13:12 UTC decomposition checkpoint

- Individual legacy certificate `fourthBranchA02A08_a03` (manifest index 225)
  now passes try/build. Splitting into fifth-action files was insufficient for
  its action-12 subtree; splitting that at the next fresh transition succeeded.
  The parent assemblies take about two seconds each.
- `work/bb4_shard_legacy_leaf.py` makes fifth-action proof units for the four
  R05.A02.A08 cases entering state D. `work/bb4_split_search_node.py INDEX PATH`
  splits a failed unit at its next unassigned transition. Its finite Python
  simulation proposes a table/configuration; Lean validates the equations and
  every child proof. Do not treat generated context as evidence without checks.
- Custom proof units carry `manual_dependencies` in the manifest, so the
  original-source dependency refiner preserves them. Import wrappers explicitly
  import all their children. Never rerun the original packing scripts over this
  refined source tree.
- Manifest: 488 modules; active log: `work/bb4-certificate-batch9.log`.
  The batch uses two workers and prioritizes already decomposed legacy branches.
  Launch cutoff remains 13:20 UTC, target deadline 13:40:18 UTC.
- Static lint: `work/bb4-all-helpers-lint-current.json`, 521 helper files,
  zero findings. The declaration/axiom audit of the 68-module first-legacy
  closure is clean: `work/bb4-legacy-audit-metadata1.json`; replay was deliberately
  skipped in that diagnostic. This is not a global BB4 proof or recorded PASS.

### 2026-10-30 BB4 13:34 UTC end-of-attempt preparation

- Certificate checking stopped cleanly after batch 9: 246 of 488 current
  modules pass try/build, representing 2,496 original source modules. The
  original R05.A02.A08 leaves for actions 03, 07, and 11 are fully assembled.
  There are 242 remaining manifest modules; the full root is unfinished.
- `Lib/BBFourImported/LegacyBound.lean` derives a 107-step upper bound for
  halting Mathlib machines with four specified transitions. Its try passes
  with zero warnings/errors, as does the thin result
  `Results/Wikipedia/BusyBeaver_BB_4_prefix.lean`. Reference:
  `Statements/BusyBeaverFourPrefix.lean`, claim `BusyBeaver.BB_4_prefix`.
  The full checker is running in `work/bb4-prefix-full-check1.log`; the clean
  68-module rebuild is complete and independent replay has started. No final
  verdict is recorded yet in this checkpoint.
- Full source/work backup:
  `work/attempts/bb4-checkpoint-20261030T133316Z.tar.gz`, SHA256
  `1c4b6b291fc2b061d5a8a7cd8554d6b5d0a83f6d8b58ebadefdb6e606682ae6b`.
  All 1,245 archived file hashes verified. Its manifest is adjacent; the
  snapshot predates the final checker verdict. Resume instructions and pending
  indices are in `work/bb4-resume-checkpoint.json`.
- Stop marker `work/bb4-certificate-batch.stop` is scratch-batch-specific.
  The global `work/STOP` is absent. A later BB4 attempt must set a fresh launch
  deadline and clear only that scratch marker when ready.

### 2026-10-30 BB4 13:40 UTC target close

- The exact BB4 target reached its180-minute box and was requeued after its
  first failed attempt. The lower bound is accepted; root coverage is incomplete.
- The separate prefix-family claim remains in its full checker. Its source
  is stable; commit the result only after its final PASS. Queue/notes will be
  committed together with that verdict. Continue the sequential queue afterward.

### 2026-10-30 BB4 prefix-family result accepted

- `BusyBeaver.BB_4_prefix` passed all five checker layers with syntactic
  statement identity and only the three permitted axioms. The full 68-module
  result closure was rebuilt and replayed by both kernel checkers.
- The proved statement bounds the halting number by 107 for halting four-state
  machines with the four transitions specified in
  `OpenProofs/Statements/BusyBeaverFourPrefix.lean`. This is a tier-b special
  case. The global `BusyBeaver.BB_4` claim remains pending after its time box.
- Full evidence: `work/bb4-prefix-full-check1.log`; the accepted result is
  `OpenProofs/Results/Wikipedia/BusyBeaver_BB_4_prefix.lean` and its proof bridge
  is `OpenProofs/Lib/BBFourImported/LegacyBound.lean`. The earlier source archive
  remains valid, and its pending-verdict note is superseded by this entry.
- The sequential loop has claimed `CarmichaelTotient.carchimaelTotient_bound`
  at 13:41:02 UTC, with a new 180-minute box. Its exact upstream scaffold is
  unchanged. `OpenProofs/Lib/Carmichael.lean` now proves totient scaling when the
  multiplier divides the argument, plus prime-square propagation for a positive
  unique-totient preimage; its first try has zero errors or warnings. These
  helpers have no accepted claim yet. Next: derive an explicit elementary
  lower bound for a counterexample, then assess the larger certificate method.

### 2026-10-30 Carmichael elementary bound accepted

- `CarmichaelTotient.bound_3261636` passed all five checker layers with
  syntactic statement identity and only the permitted axioms. Every positive
  integer below 3,261,636 has a distinct totient preimage. This is a tier-b
  range variant; the full Ford bound is still unfinished.
- `OpenProofs/Lib/Carmichael.lean` proves scaling of the totient when the
  multiplier divides the argument, two prime-square propagation lemmas, and
  the divisor `2^2 * 3^2 * 7^2 * 43^2` for any positive unique preimage.
  Keep this accepted core stable; add later certificates in separate modules.
- Reference: `OpenProofs/Statements/CarmichaelSmall.lean`; result:
  `OpenProofs/Results/Wikipedia/CarmichaelTotient_small_bound.lean`.
  Evidence: `work/carmichael-small-check1.log`. All three core tries and the
  result try have zero errors/warnings. Next: split on whether 27 divides the
  putative counterexample, establish 13-square or 19-square divisibility, and
  generate a bounded collection of further prime-square certificates.

### Carmichael finite range 2026-10-30 (Codex sequential loop)

- Proved the tier-b variant `CarmichaelTotient.bound_ten_pow_10000`: every positive
  integer `n < 10^10000` has a distinct integer with the same Euler totient.
  Result: `OpenProofs/Results/Wikipedia/CarmichaelTotient_finite_bound.lean`.
- The proof splits on `27 ∣ n`, certifies 955 primes by Lucas certificates, and makes
  518 and 431 divisor extensions. The forced divisors have 10007 and 10018 decimal
  digits. Python proposes data; every primality, divisibility, coprimality, and final
  comparison is checked by Lean. The modular-power helper uses explicit structural
  recursion and a proved exponent bound, with no extra trust assumptions.
- Full checker PASS at 2026-10-30T14:55 UTC: all five layers, syntactic statement
  identity, only `propext`, `Classical.choice`, and `Quot.sound`; both kernel replays
  cover all 8 candidate modules. Trusted-base SHA256 remains
  `10a78286602faf3d8cd1c290b0b246542054fa4f7b66ed289db405819e0c3513`.
- First full check failed: opcheck exited 137, and diagnostic metadata found a
  compiler-generated recursive helper forbidden by candidate-declaration rules.
  Replaced that definition with `Nat.rec` and consolidated 80 generated blocks into
  three proof modules. The unchanged checker then passed. No tooling edits.
- The full upstream `CarmichaelTotient.carchimaelTotient_bound`, with bound
  `10^(10^10)`, remains unproved and is requeued. This smaller range does not close it.
  Its notes describe the missing certificate scale and the next approach.
- Evidence: `work/carmichael-finite-full-check2.log`,
  `work/carmichael-packed-manifest.json`. Superseded block sources are preserved in
  `work/attempts/carmichael-blocks-20261030T145000Z`; their old compilation checkpoint
  is no longer current. Accepted elementary core `Lib/Carmichael.lean` was unchanged.
- Loop continues with the next queued target. No merge, push, or upstream submission.

- 2026-10-30: `Constant14.c14_ge_4` requeued after exposing the missing independence
  witness and the internal ZFC proofs for all machines below four states. The checked
  Mathlib result `BB(3)=21` does not supply that encoding/provability bridge. The local
  declaration index has no FFL soundness/completeness or incompleteness theorem to use.
- 2026-10-30 tooling follow-up (not changed in the loop): scaffolding `Constant14.c14_ge_4`
  collected unrelated `open` commands and `variable` declarations from earlier namespaces
  in the 1,777-line upstream file. Its saved original has namespace errors. Proposed
  maintenance fix: collect only commands active in the target's lexical namespace/section
  stack, then retain the existing exact-type verification. The local result header was
  cleaned while keeping `theorem c14_ge_4 : 4 ≤ C14` unchanged.

- 2026-10-30: all seven queued solved `Constant14` bounds were inspected and requeued
  with target-specific notes. Lower bounds 4, 5, 6 require independence-set nonemptiness
  plus internal ZFC decisions for small machines; upper bounds 432, 748, 7910, 230 require
  concrete machines and independence proofs in the exact FFL encoding. `c14_le_432`
  was reduced to its explicit witness obligation; the others reuse that diagnosis
  without repeating the same dead end. No C14 theorem was proved and no misformalization
  assessment was made. The loop proceeds to the autocorrelation constant targets.

### 2026-10-30 Autoconvolution baseline accepted

- `Constant1a.elementary_bounds` proves `1 <= C1a <= 2` for the exact upstream
  definition. Full checker PASS at 15:26:23 UTC: all five layers, syntactic
  statement identity, only the three permitted axioms, both replays covering
  the two candidate modules. Claims now 168/168 PASS; trusted base unchanged.
- Result: `OpenProofs/Results/OptimizationConstants/P1a_elementary.lean`;
  reference: `OpenProofs/Statements/C1aElementary.lean`; reusable analytic
  helpers: `OpenProofs/Lib/Autocorrelation.lean`. Keep this accepted core stable.
  The proofs establish integrability and boundedness before using suprema.
- Evidence: `work/ac1-elementary-full-check1.log`, `work/ac1-lib-try8.log`,
  `work/ac1-elementary-try2.log` (last tries have zero errors/warnings).
- Exact upstream lower bound 1.2748 remains unproved and is requeued. The
  related public Lean source at
  `https://github.com/AndreiPiterbarg/sidon-autocorrelation` was inspected at
  commit `1ed5889100617ee086db1ce3456b75c1f8e5f6be`. Its 1.292 headline still
  relies on four explicit numerical axioms: kernel energy, multiplier gain,
  multiplier minimum, and active Fourier-coefficient positivity. None were
  imported or accepted. `work/ac1-lower-source-audit.json` records file hashes
  and exact locations. The remaining route requires proofs of those bounds
  inside Lean, analytic-library porting, and the upstream-definition bridge.
- Continuing the sequential loop with the upper-bound target. No tooling,
  pins, package sources, or checker rules changed; no upstream submission.

### 2026-10-30 Exact C1a upper bound accepted

- Proved the exact upstream `Constant1a.c1a_upper_bound`: `C1a <= 1.5029`.
  Full checker PASS at 16:42:37 UTC: all five layers, syntactic statement
  identity, only the three permitted axioms, and both kernel replays covering
  all nine candidate modules. Claims now 169/169 PASS; trusted base unchanged.
- Result: `OpenProofs/Results/OptimizationConstants/P1a_c1a_upper_bound.lean`.
  A nonnegative 30000-bin step function has integer height sum 99999944 and
  every convolution coefficient at most 250478430454. Its exact ratio is
  below 1.5029. `Lib/AutocorrelationSteps.lean` supplies the continuous
  convolution geometry; `Lib/DigitPolynomial.lean` proves the carry-free
  integer certificate; `Lib/AutocorrelationWitness.lean` and four modules in
  `Lib/AutocorrelationData/` contain the checked numerical witness.
- Data provenance: togethercomputer/EinsteinArena-new-SOTA at
  `c388c6f7408c886311940896713339a1a70c2394`,
  `first-autocorrelation/solutions/ours_2026.json`, SHA256
  `6cc34889cb40a4e2579c078b08c39d71fd29f07ab7f14f2417f770038e9c0caf`.
  Rounded at scale 10^8; external arithmetic only proposed data. All proof
  obligations, including the packed square identity, are proved in Lean.
- First full check rejected five compiler-generated partial recursive helpers.
  Replaced the five tree folds with explicit noncomputable `DpcTree.rec`
  definitions and proved their node equations. The unchanged checker passed
  the second run. No tooling, package, toolchain, pin, or checker-rule changes.
- Evidence: `work/ac1-upper-full-check2.log`, `work/ac1-digit-try6.log`,
  `work/ac1-upper-checkpoint.json`, and
  `work/c1a-upper-source/sharded-certificate.json`. The exact lower bound
  1.2748 remains unproved. Continuing to the next queued target.
- Read-ahead for the next pi targets found a separate implementation entry
  point under `lean/OAI/NumberTheory/PiExponent/Main.lean` in openai/math;
  the ComparatorChallenges link is only a challenge statement. Source at
  `4eaee87548250b2682affda7d05d947c05554bae` is saved in
  `work/pi-exponent-source`. Its 869-module import closure has no raw proof
  holes or extra axiom declarations in the initial scan, but uses Lean
  4.34.1 and a newer Mathlib. No port or checker acceptance is claimed.
  Dependency manifest: `work/pi-source-audit.json`. Scratch approximation,
  polynomial-degree, quadratic-equality, and algebraic-finiteness lemmas
  compile in `work/IrrationalityBounds.lean` (try9: zero errors/warnings).

### 2026-10-30 Pi-exponent port in progress

- Active target: `Constant7a.c7a_le_42`, claimed at 16:44:20 UTC with a
  180-minute box (19:44:20 UTC). No pi upper-bound claim has passed yet.
- Porting the openai/math implementation identified above under
  `OpenProofs.Lib.PiExponentImported`; the exact result scaffold is unchanged.
  The source dependency graph is grouped into 64 modules. Batches 000-063,
  covering all 869 original modules, passed `op try` and `op build`.
- Compatibility edits so far: older Mathlib namespace names, conditional
  rewrite-lemma names, product inequalities, derivative arguments, one
  prime-ideal instance, equality normalization, local-homomorphism TFAE indices,
  explicit recursors or library folds for twenty-six recursive definitions, and private-name
  collisions caused by grouping source files. No checker or dependency changes.
- Batch063's declaration-only audit is clean:
  `work/pi-batch063-declarations-auditauto2.json`. The earlier Batch003 audit rejected two
  simplifier-generated congruence lemmas outside `OpenProofs` and a custom
  projective `genericPoint` definition that shadows Mathlib. Fixed the first
  two simplifier calls with direct proofs, gave the custom point a distinctive
  name, and used the standard `simp -congrConsts` option in later batches to
  keep congruence proofs inline. A custom congruence helper was ineffective
  for later calls and was removed. These diagnostics deliberately skip replay
  and do not constitute a claim PASS. A full exact-statement check and both
  kernel replays remain required for the final result. Also renamed the
  custom `OrdinaryDerivatives.Polynomial` and `TranslatedPowerCover.Ring`
  aliases to avoid shadowing Mathlib. Batch024 also replaces a newer
  localization-maximality lemma with the older contraction theorem and
  `Ideal.IsMaximal.of_isLocalization_of_disjoint`.
- Resume state: `work/pi-resume-checkpoint.json`,
  `work/pi-port-validation.json`, `work/pi-port-manifest.json`.
  Generator and adaptations: `work/port_pi_batches.py`, `work/pi_compat.py`.
  Source archive: `work/pi-source-closure-4eaee875.tar.gz`, SHA256
  `0741b4d02a5b88ba6f204a9f5bb9686d112a3e601c64aaf776e3fb15367854e9`.
- A verified port snapshot through Batch014 (164 source modules), including
  the original-source archive and scratch adapters, is saved at
  `work/attempts/pi-port-through014-20261030T175320Z.tar.gz`, SHA256
  `680694e8d42b600d475289fd370480d0b7dc47b84613d479ff7c3c2d6c5db628`.
  This snapshot predates the Batch016 fix.
- A newer verified snapshot through Batch022 (290 source modules) is
  `work/attempts/pi-port-through022-20261030T180232Z.tar.gz`, SHA256
  `2e0fbf801b37c7ee37b8c312ab6eadca52d7c1b4c0685f4d782416b0933c7d7c`.
  It includes the current adapter scripts and original-source archive, but
  predates the Batch024 localization-map replacement.
- Snapshot through Batch025 (332 source modules):
  `work/attempts/pi-port-through025-20261030T182023Z.tar.gz`, SHA256
  `9c7c380cbfb78d72fd367bd01ab0cb4b62dd0c1d6953b2ab614650fb1c9482c8`.
- Snapshot through Batch033 (428 source modules):
  `work/attempts/pi-port-through033-20261030T183044Z.tar.gz`, SHA256
  `67e474e2091ae83b1ac110814e13b92c9a2edb41999b4dd0fbd90305deefc52f`.
- Snapshot through Batch040 (528 source modules), including the exponent bridge:
  `work/attempts/pi-port-through040-20261030T184054Z.tar.gz`, SHA256
  `0f3e70556c95d2d01c1bbdc3716cca36389c0087e84bc7a7f566623e2176176b`.
- Snapshot through Batch048 (661 source modules):
  `work/attempts/pi-port-through048-20261030T185005Z.tar.gz`, SHA256
  `2433f48ff497bc21747cf8a4b75833850a3a3ad5b0e70abb1ea15a993700d13a`.
  Latest archive metadata: `work/pi-port-archive.json`.
- Next: inspect the current range and latest per-batch logs in
  `work/pi-resume-checkpoint.json` and `work/pi-port-validation.json`;
  inspect the first failure or continue the next range with
  `python3 work/validate_pi_batches.py --first N --last M --audit`.
  The runner now audits declarations
  after each new batch. It honors `work/STOP`, its own
  `work/pi-batches.stop`, and the target deadline. Its temporary stop marker
  was cleared. Batch025's kernel timeout is resolved by a named theorem for
  inverse-field finite-dimensionality and a factored valuation-sum identity;
  try6 passes in 8.3s with the default heartbeat/resource settings. A larger
  heartbeat experiment hit the 8 GB cap and was removed. Batch026 adapts
  derivative arguments, the older power-series unit-order lemma, and a
  logarithm derivative identity proved in `work/PiLogIdentity.lean` (try1).
  Batch027 reuses the transcendental nonzero lemma; 028-029 pass unchanged.
  Batch030 passes using the explicit `StructureSheaf.IsLocalization.to_basicOpen R`
  theorem instead of inferred localization. Batch031 needs `Set.image_insert_eq`.
  Recursor adaptations in batches 030, 032, and 033 now compile and pass audits.
  Batch032 has two unused `NatTrans.id_app` simp-argument warnings, with no
  errors or proof placeholders. A static name-collision scan
  prepared a rename of `Collision.multiplicity` for Batch061; that integration
  remains untested.
- `OpenProofs/Lib/PiExponentImported/BoundBridge.lean` compiles with zero
  errors/warnings (`work/pi-bound-bridge-try2.log`) and builds
  (`work/pi-bound-bridge-build1.log`). It proves that the imported
  `EventualLowerBound x` implies the upstream exponent is at most two.
  This is conditional on the imported estimate; the closed pi estimate
  still needs the remaining source port. No pi claim is accepted.
- Batch036 uses `MvPolynomial.coeff_add` in the nested-polynomial proof.
  Batch038 replaces two expensive rewrites with explicit congruence/transitivity
  proofs and proves the nonpositive sum inequality directly. Batch039 uses
  `TensorProduct.induction_on` with its explicit zero case. Batch040 renames
  the custom `cancelIso` to avoid shadowing a Mathlib tactic declaration.
  Batch042 uses `Sigma.ι_desc`, an explicit isomorphism-cancellation proof,
  and the prepared line-tensor recursor. Batch044 uses the older polynomial
  dimension lemma and derives structure-sheaf quasicoherence from the earlier
  finite-presentation theorem.
  Batch045 qualifies the tensor-frame definition and makes the zero-power
  base case explicit. All 26 scanned recursive definitions have now been
  ported through explicit recursors or library folds and passed compilation
  and cumulative declaration audits. The Batch047 fold needs its cons/nil
  equations in one arithmetic proof. The Hilbert-polynomial diagonal identity
  from `work/PiPreHilbertChoice.lean` is successfully integrated in Batch046.
- Batch049 makes two section-comparison conversions explicit with `using!`.
  Batch050 renames the custom `BaseSections.congr` helper to avoid shadowing
  a Lean tactic declaration. Batch052 installs the stalk algebra instance
  explicitly. Batches 051 and 053-057 compile, build, and pass cumulative
  declaration audits without further changes.
- Snapshot through Batch057 (784 source modules):
  `work/attempts/pi-port-through057-20261030T185853Z.tar.gz`, SHA256
  `0e593438d676770ecd0c5ff007f1972bbc781b78a15e915599db6a6abfd3fc9c`.
- Batch058 uses the older `Finsupp.mapDomain_apply` theorem with an explicit
  `AddMonoidAlgebra.coeff p` argument. The old elaborator resolved bare
  `p.coeff` to an ordinary function, which did not satisfy the finite-support
  argument type. Try3 passes with zero errors/warnings; build and declaration audit also pass.
- All 64 batches compile and build, and Batch063's cumulative declaration
  audit is clean. Batch061's prepared multiplicity rename is verified.
  Batch062 uses the old `Finset.prod_le_one` name and explicit definitional
  conversion for complex series instances. Batch063 uses the same conversion
  in its finite-spacing sum inequality. No dependency or checker changes.
- Complete port snapshot before the exact target check:
  `work/attempts/pi-port-through063-20261030T190533Z.tar.gz`, SHA256
  `11760fa773f8ceab4f57785b67393e421b41968ad5c72f3c58ad1c0246c3b66d`.
  Durable source/port hashes and attribution: `docs/pi-exponent-port.json`.
  The exact result now derives exponent equality with two and then the
  scaffolded upper bound 42. Full checker acceptance is still pending.
- Exact target try1 passes with zero errors/warnings (6.9 s). Full check
  started 19:06:11 UTC; log `work/pi-exponent-full-check1.log`.
- Read-ahead: the imported closed theorem also matches the queued Flint Hills
  summability statement after natural-cast simplification. A conditional
  Cookson-from-Flint reduction compiles with zero errors/warnings in
  `work/CooksonFromFlint.lean` (try2): each cosine term is at most 32 times
  the corresponding even sine term, by the double-angle identity. Promoted
  to `OpenProofs/Lib/HillsSeries.lean` for its own check. Neither series claim
  is accepted yet; they can follow once the current pi checker finishes.
- Clean rebuild produced all 64 batch objects and the exact result object
  by 19:18:50 UTC. At 19:23 UTC the full check was in `opcheck`; the final
  verdict and independent replay remain pending.
- `work/PiConsequences.lean` try2 passes with zero errors/warnings (35.1 s).
  It checks the exact equality, both decimal pi bounds, and the Flint Hills
  cast conversion. The decimal inequalities use `ENNReal.coe_lt_coe` after
  changing to coerced `NNReal` numerals; direct `norm_num` leaves them open.
  `Lib/HillsSeries.lean` try1 also passes, zero errors/warnings (5.1 s).

### 2026-10-30 Pi replay resource failure and consolidation

- Full check at 19:26:09 UTC failed: `opcheck` exited 137 without JSON.
  Integrity, lint (68 files), and clean build passed. The independent checker
  used its one-module fallback, so it did not validate the entire closure.
  This is not an accepted pi claim.
- `work/pi-full-diagnostic1.json` confirms strict syntactic statement identity,
  only the three permitted axioms, trusted reference constants, and clean
  declarations. Replay was deliberately omitted for this diagnostic.
- This matches the earlier replay scalability failure recorded above for
  Borsuk, BB3, and Carmichael. A read-only process check observed opcheck at
  about 5 GiB resident memory before termination, but the termination cause is
  not confirmed. No checker or trusted-base changes are authorized in this loop.
- Source-only repair: consolidate the 869 original sources into six modules
  `Lib/PiExponentImported/Bundle00.lean` through `Bundle05.lean`, preserving
  each original source section and distinctly renaming all private declarations.
  The earlier 64-batch sources and complete archive are retained.
  Generator `work/pack_pi_sources.py`, manifest `work/pi-packed-manifest.json`.
  Bundle00 try1 is running in `work/pi-bundle00-try1.log`.
- After all bundles pass, put the short direct approximation-to-exponent proof
  in the result, importing only Bundle05 and the already checked Dirichlet
  result. This yields eight candidate modules instead of 68, the successful
  closure size used for prior large ports. All full checks remain required.
- Bundle00 try1 passes in 134.7 s with zero errors/warnings, within the
  existing 300 s / 8 GB try caps. The sequential packed runner is
  `work/validate_pi_packed.py`, log `work/pi-packed-run1.log`; it checks
  each bundle, builds it, and audits candidate declarations. It honors the
  current target deadline and stop markers.
- Pending compact exact-result text: `work/pi-compact-result.txt`. It inlines
  the already checked approximation bridge and imports six bundles plus the
  accepted Dirichlet result. Do not apply it until Bundle05 builds; then run
  `op try` and the unchanged full checker. The normal result is still the
  earlier compiled but replay-unaccepted 68-module version.
- Before the 19:44:20 UTC deadline, Bundles00-03 all passed try, build, and
  cumulative declaration audits, covering 564 original source modules.
  Bundle03 retains only the two known unused-simp warnings. The runner
  stopped cleanly before Bundle04; no proof process remains from this run.
- The c7a_le_42 attempt is being requeued without an accepted result. The
  original 68-module proof compiled and passed metadata, but full replay
  terminated with exit 137. The source-only repair is incomplete: Bundles04-05
  and a full eight-module check remain. Continue with the queued exact pi
  equality using this shared proof work; preserve the upper-bound attempt.
- Latest consolidated checkpoint: `work/attempts/pi-packed-checkpoint-20261030T194410Z.tar.gz`,
  SHA256 `c61787fc5890bb97e93764ca33d65a765273265bf2b8048cfc7efc3a00159c9a`.

### 2026-10-30 Exact pi equality continuation

- Active target `Constant7a.c7a_eq_two`, claimed at 19:44:34 UTC, deadline
  22:44:34 UTC. The upstream statement and fresh scaffold are exactly `C7a = 2`.
- Prior upper-bound attempt and failed replay were checkpointed in commit
  `292d523`; that target is pending again, not proved. Bundles00-03 are fully
  compiled/built/declaration-audited, covering 564 of 869 source modules.
- Resume Bundles04-05 under the new target using `work/validate_pi_packed.py`.
  The temporary packed-run stop marker was cleared; global `work/STOP` remains
  authoritative. Then adapt the compact proof to this exact equality statement
  and run every checker layer. The earlier acceptance-record helper is specific
  to the failed upper-bound claim and is not valid for this new target.
- All six consolidated bundles now pass try, build, and declaration audit.
  The exact equality result try1 passes with zero errors/warnings (4.4 s),
  and its build succeeds. The exact diagnostic has strict syntactic identity,
  only the three permitted axioms, and eight clean candidate modules:
  `work/pi-exact-diagnostic1.json`. Replay is omitted only in that diagnostic.
- Full eight-module check started at about 19:52:40 UTC, log
  `work/pi-exact-full-check1.log`. The current proof remains unaccepted.
  On full PASS, `work/record_pi_equality_acceptance.py` verifies the recorded
  layers and source hashes, records acceptance, and leaves the normal commit.
- Complete consolidated checkpoint before full replay:
  `work/attempts/pi-packed-checkpoint-20261030T195128Z.tar.gz`, SHA256
  `6ac4f857f73adab443ceb907471ac9acfded426a5d27b156fda8317b5eaeb7f4`.

### 2026-10-30 Exact pi equality accepted

- Exact upstream `Constant7a.c7a_eq_two : C7a = 2` passed all five checker
  layers at `2026-10-30T20:08:56Z`; statement identity is syntactic.
- Both kernel replay implementations checked 8 candidate modules. The only
  axioms are `propext`, `Classical.choice`, and `Quot.sound`. Trusted base unchanged.
- The existing openai/math proof at the recorded pin is ported in six
  modules containing 869 original sources. The exact-result file includes
  the approximation-to-exponent bridge and uses the accepted Dirichlet bound.
- Consolidation resolved the earlier replay termination without changing
  the checker, dependencies, or toolchain. This is a port of an existing
  proof, not a new mathematical discovery. Provenance: `docs/pi-exponent-port.json`.
- The failed upper-bound attempt remains pending. It and the two sharper
  bounds can now use this equality. Flint Hills follows from the imported
  closed summability theorem; the Cookson comparison helper compiles but
  neither series claim has passed the full checker yet.
- After full acceptance, the unused 64-batch source layout and its old bridge
  were moved intact to `work/attempts/pi-64-module-layout-20261030T201200Z`.
  All 65 files matched the verified earlier archive and were untracked before
  the move. Manifest: `work/pi-superseded-layout.json`. This avoids duplicate
  public declarations in the live library. Shared algebraic-bound helpers and
  all unrelated Busy Beaver work were preserved. Use `op begin --fresh` when
  returning to c7a_le_42, then prove it from the accepted exact equality.

### 2026-10-30 Pi upper-bound retry from the accepted equality

- Exact pi equality committed as `3129655`.
- Reclaimed `Constant7a.c7a_le_42` with a fresh scaffold at 20:12:46 UTC;
  deadline 23:12:46 UTC. The proof now imports the accepted exact equality
  and proves the elementary comparison 2 <= 42. It does not use the archived
  68-module source layout. Active state: `work/pi-bounds-checkpoint.json`.
- Upper-bound retry try1 passes with zero errors/warnings (4.5 s). Full
  checker started at `2026-10-30T20:14:50Z`, log `work/pi-upper42-full-check2.log`.
  The exact equality remains accepted; this separate upper-bound claim is
  pending its own complete verification and normal task-branch commit.
- Read-ahead: both exact Hills-series statement compositions now compile
  together with zero errors/warnings (6.3 s), in `work/PiHillsConsequences.lean`;
  log `work/pi-hills-consequences-try1.log`. Flint uses the imported closed
  summability theorem; Cookson applies `Lib/HillsSeries.lean` to Flint.
  Neither series has yet been claimed or passed the full checker.

### 2026-11-14 Startup and pi-bound continuation

- Resumed on `task/loop-2026-10-24`; no proof workers were running. Saved the
  starting dirty state under `work/startup-20261114-baseline/` and preserved
  the existing checker, configuration, and unfinished proof edits.
- Basic preflight passed (10 lint and 9 integrity expectations); all 7
  workflow regression tests passed. Full verifier self-test is running in
  `work/startup-20261114-preflight.log`.
- Reclaimed `Constant7a.c7a_le_42` through `op begin`; the tool expired the
  other stale claims. The preserved proof has exact upstream statement
  identity and passes `op try` with zero errors and warnings.
- Full verification is queued in `work/startup-20261114-pi42-check.log`.
  The target remains unaccepted until that check passes. Next: record its
  complete verdict, commit the accepted result, then continue the queue.
- The saved follow-up compositions for both sharper pi bounds and the Flint
  Hills series also pass `op try` with zero errors and warnings; scratch
  file `work/startup-20261114-pi-followups.lean`. They are not accepted claims.
- Background recorder: `work/startup-20261114-recorder.py`; live state in
  `work/startup-20261114-state.json`. It waits for both the full preflight and
  the existing proof check, verifies the recorded verdict and source hashes,
  then commits this target only. Failures remain explicit in its state/log;
  it does not start paid workers or alter the trusted checker.

### 2026-11-14 Pi-bound verification outcome

- Full preflight passed all 48 expectations. The resumed `Constant7a.c7a_le_42` passed all five checker layers and both kernel replays.
- The background recorder verified the recorded verdict, permitted axioms, source hashes, and unchanged trusted base before committing.
- Follow-up bounds and Hills-series work remain pending; no paid workers were started. See `work/startup-20261114-state.json` for the commit outcome.

### 2026-11-15 Persistent full-queue goal

- The owner requested continued work until every proof has been completed or
  substantively attempted. Keep the goal active across individual targets;
  a single finished proof is not the end of this run. Starting queue: 4,153
  targets, including 3,975 pending, 155 proved, 12 blocked, and 11 possible
  misformalizations. Preserve concrete attempted-proof notes for unresolved targets.
- Fresh preflight passed; the prior full preflight passed all 48 expectations.
  Existing checker/configuration edits remain untouched and are fingerprinted
  in `work/goal-preserved-files-20261115.json`.
- Current target: `Constant7a.c7a_lt_14_797075`. Replaced the failed decimal
  comparison with an explicit `NNReal` comparison under the `ENNReal` coercion.
  Exact upstream statement identity passes; `op try` has zero errors and warnings.
  Full-check log: `work/goal-pi14-check-20261115.log`. Continue with the next
  `op begin` work order after recording this target's complete outcome.

### 2026-11-15 First persistent-goal proof accepted

- `Constant7a.c7a_lt_14_797075` passed all five checker layers at
  `2026-11-15T02:53:53Z`, with exact syntactic statement identity, the three
  permitted axioms, and independent replay of all nine candidate modules.
  Recorded and committed as `cfae000`.
- Continued immediately to `Constant7a.c7a_upper_bound`. The exact scaffolded
  statement and its proof from the accepted exponent equality compile with
  zero errors and warnings. Full-check log:
  `work/goal-pi-upper-check-20261115.log`; current tool handle and restart
  instructions are saved in `work/goal-current.json`.
- Read-ahead work is saved without accepting additional targets: the rational
  case and conditional Roth reduction compile; seven finite-bit/product lemmas
  for the Dedekind formula compile. Concrete next steps are in each target's
  ledger notes. Continue the full queue after the current verdict.

### 2026-11-15 Read-ahead while the upper-bound replay runs

- The full Dedekind counting identity now compiles with zero errors and
  warnings in `work/goal-dedekind-factors.lean` (try12). It constructs a
  bijection between bounded binary masks and families of subsets, identifies
  the formula's product as the antichain indicator, and counts those families.
  Claim this target next, move the proof into its exact scaffold, and run the
  full checker before treating it as accepted.
- `work/goal-gamma-reduction.lean` isolates the quantitative approximation
  theorem needed for the Gamma upper bound and the transcendence input for
  Gamma irrationality. Its first check is waiting to build the upstream
  import after the active build lock is released (tool session 7689).
- The cached OpenAI source has related Allen-Cahn work under
  `work/pi-exponent-source/lean/OAI/Analysis/AllenCahn/`, including stability
  and a profile-or-positive-defect dichotomy. The inspected results do not
  eliminate the positive-defect alternative in dimensions two or three,
  nor construct the dimension-nine counterexample. The direct coordinate-line
  argument is being checked in `work/goal-degiorgi-line.lean`; it does not by
  itself prove hyperplane level sets.

### 2026-11-15 Upper bound accepted; Dedekind formula submitted next

- `Constant7a.c7a_upper_bound` passed all five layers at
  `2026-11-15T03:10:47Z`: syntactic statement identity, permitted axioms,
  and both independent replays of all nine candidate modules. It is committed
  as `1db337a`. The completed check took about 17 minutes; its former tool
  session 36415 is finished and must not be restarted.
- Claimed `DedekindNumber.M_eq_kisielewiczFormula` and transferred the complete
  counting argument to its exact result scaffold. `op try` passed with zero
  errors/warnings in 5.7 seconds. Next is the full checker, recorded in
  `work/goal-dedekind-check-20261115.log` and `work/goal-current.json`.
- Gamma conditional reductions now pass with zero errors/warnings (try2).
  The De Giorgi scratch file also proves the hyperplane conclusion from an
  injective one-dimensional profile (try3); the missing classification is
  documented in the individual target notes. Baker-Davenport scratch
  reductions pass (try1). The divisor-sum identity and hyperbola-arm counting
  lemma pass (try2), with the full square-root remainder estimate still open.

### 2026-11-15 Dedekind formula accepted; resume the main queue

- `DedekindNumber.M_eq_kisielewiczFormula` passed all five checker layers at
  `2026-11-15T03:12:37Z`, including exact statement identity, the permitted
  axioms, and both independent replays. Committed as `559e8d3`.
- Continued to `Constant7a.irrationalityExponent_of_algebraic`. The exact
  attempted proof handles rational numbers and reduces the irrational case
  to the missing Roth transcendence theorem for exponents greater than two.
  Preserve the concrete failure and close it honestly if that theorem cannot
  be supplied, then continue the remaining queue.
- Further Dirichlet scratch progress: the union/intersection decomposition of
  the lattice points below the hyperbola now proves their exact count from
  two short floor sums and a square overlap. All helpers compile with zero
  errors/warnings (try3). Connecting that count to the divisor sum and
  obtaining the real square-root error estimate remain unfinished.

### 2026-11-15 Four unresolved attempts recorded; Dirichlet proof ready

- Recorded substantive unresolved attempts, with exact failed sources archived
  under `work/attempts/` and concrete missing prerequisites in their ledger notes:
  Roth (`5fd77d2`), the Gamma exponent upper bound (`f4560a1`), Gamma
  irrationality (`87a0248`), and the high-dimensional De Giorgi counterexample
  (`cc3c1b5`). These are not accepted proofs. The overall goal remains active.
- Prioritized the promising `DirichletDivisorProblem.divisor_error_dirichlet`
  target next. Its exact result file now proves the hyperbola identity,
  harmonic remainder bound, floor-sum error, and the explicit estimate
  `|divisorError x| <= 25 * sqrt(x)` for `x >= 1`. This yields the requested
  Big-O statement. The complete candidate compiles with zero errors/warnings
  (5.7 seconds; `work/goal-dirichlet-target-try1.log`).
- Run the full checker and inspect every layer before accepting Dirichlet.
  The current handle/log is in `work/goal-current.json`. Afterwards resume
  the default queue: De Giorgi in dimensions three and two and the two
  Diophantine tuple targets still have only read-ahead work, not closed attempts.

### 2026-11-15 Dirichlet accepted; full-queue goal still active

- `DirichletDivisorProblem.divisor_error_dirichlet` passed all five layers at
  `2026-11-15T03:21:06Z`, including syntactic statement identity, the permitted
  axioms, and both independent replays. Committed as `0a84526`. The checker
  session 2836 is complete and must not be restarted.
- Current queue: 3,967 pending, 159 proved, 16 blocked, and 11 possible
  misformalizations. This run has added five accepted proofs since startup
  and four substantive unresolved attempts. Existing unrelated changes and
  all six protected checker/configuration fingerprints remain unchanged.
- The overall goal is unfinished and active. Continue with `./op begin
  --agent codex-goal`: the next targets are De Giorgi in dimensions three
  and two, followed by the Diophantine tuple targets. Reuse their saved
  read-ahead helpers and notes, but record exact target attempts before
  counting them as attempted. Do not stop after this accepted batch.

### 2026-11-15 Algebra countermodel accepted; continue the full queue

- `EquationalTheories_677_255.Equation677_not_implies_Equation255` passed all
  five layers at `2026-11-15T03:31:33Z`, including exact statement identity,
  the permitted axioms, and both independent replays of its two candidate
  modules. Committed as `ca62c67`. This is a credited Apache-2.0 source port
  of the Equational Theories project construction; provenance and license
  are committed with the proof. No dependencies were added.
- Four further substantive unresolved attempts are archived and committed:
  De Giorgi in dimensions three (`b6329c4`) and two (`1e14359`),
  Baker-Davenport (`5fc1808`), and the Diophantine five-tuple theorem
  (`6edfdad`). Their partial arguments pass; the concrete remaining theorem
  in each attempt is recorded in its ledger notes. None is counted as proved.
- Current ledger: 176/176 accepted claims PASS; queue 3,962 pending,
  160 proved, 20 blocked, 11 possible misformalizations. This run has added
  six accepted proofs since startup and eight unresolved attempts. All six
  protected checker/configuration fingerprints remain unchanged.
- Next: `./op begin --agent codex-goal` selects the infinite-accumulation
  target for fractional parts of powers of 3/2. Read-ahead file
  `work/goal-equidistribution-helpers.lean` passes with zero errors/warnings
  in try2: a finite-range sequence tending to zero is eventually zero;
  bounded errors expanding by 3/2 vanish; an injective sequence's cluster
  points are accumulation points; distance to the accumulation set tends
  to zero for a sequence in [0,1]. This target has not yet been claimed or
  fully attempted. The planned remaining step is in `work/goal-current.json`.
- The overall goal remains active. The algebra checker session 41466 and
  all compile sessions at this checkpoint are complete; do not restart them.

### 2026-11-15 Infinitely many accumulation points accepted

- `Equidistribution.isAccumulationPoint_three_halves_pow_infinite` passed
  all five layers at `2026-11-15T03:37:37Z`, with exact syntactic statement
  identity, the permitted axioms, and both independent kernel replays.
  Committed as `a750102`. The finite-accumulation assumption gives nearest
  points with vanishing errors; a finite-range integer recurrence forces
  those errors eventually to vanish, contradicting injectivity.
- Recorded the nine-element sum-distinct minimum attempt as unresolved
  (`6cdd656`). The independent counting bound N >= 57 passes. A standalone
  sorted-list certificate for the example passes, but the complete witness
  bridge still exceeds the fixed memory cap; the sharp N >= 161 lower
  bound is also missing. No full IsLeast result is claimed.
- Recorded the Lovasz threshold attempt as unresolved (`49cfcb0`). The
  triangle upper bound c <= 1, strict Hall inequalities, and distinct
  representative construction all check. The exact target still needs
  the hyperforest/2-coloring existence argument.
- Current ledger: 177/177 accepted claims PASS. Queue: 3,959 pending,
  161 proved, 22 blocked, and 11 possible misformalizations. Seven accepted
  proofs since startup; ten substantive unresolved attempts. Existing
  checker/configuration fingerprints are unchanged. The full-queue goal
  remains active.
- Next: `./op begin --agent codex-goal` for
  `Erdos1022.erdos_1022.variants.lt_two`. Read-ahead helpers pass in
  `work/goal-sparse-two-helpers.lean`: the t <= 2 case, pulling a coloring
  back through a natural-number embedding, and the induced-family map
  identity. Independently implemented tagged-pair hypergraph definitions
  and the exact edge-size theorem pass in
  `work/goal-sparse-two-construction.lean`. The general counterexample
  still needs non-2-colorability and strict density below 2. Detailed next
  steps are in `work/goal-current.json`; no claim for this target yet.

### 2026-11-15 Hypergraph counterexample and weighted subsequences accepted

- `Erdos1022.erdos_1022.variants.lt_two` passed all five layers and both
  kernel replays (`17a60d7`, 03:53:22Z). The independently implemented finite
  construction has no valid two-coloring and strict induced density below
  two. Its main-theorem consequence also passed all layers and both replays
  (`d2cee62`, 03:56:42Z).
- `Erdos1026.erdos_1026.variants.weighted_erdos_szekeres` passed all five
  layers and both replays (`45f1158`, 03:58:36Z). The new library
  `OpenProofs/Lib/WeightedMonotone.lean` proves the general weighted bound
  using maximal prefix chains, disjoint square packing, and Cauchy-Schwarz.
  This is an independent implementation; no dependency was added.
- Ten accepted proofs since startup and ten unresolved attempts so far.
  The lower-bound1026 exact proof passes its initial check; its full checker
  is running in tool session88175, log
  `work/goal-1026-lower-check-20261115.log`. Wait for the verdict before
  continuing. The complete upper-bound1026 argument also passes in scratch
  (`work/goal-1026-upper.lean`, try6): nearly equal positive weights ordered
  by a block-reversal permutation make every monotone subsequence short.
  Claim and verify that exact target next, then the main1026 theorem.
- The full-queue goal remains active. All six protected configuration/checker
  fingerprints remain unchanged. Current continuation state is in
  `work/goal-current.json`; do not restart completed checker sessions.

### 2026-11-15 Sharp monotone-subsequence constant accepted

- Lower-bound1026 (`e5e4b9e`, 04:00:51Z), upper-bound1026 (`284c448`,
  04:03:01Z), and the main1026 theorem (`6d21d0c`, 04:07:40Z) all passed
  all five checker layers and both kernel replays. The main check replayed
  all five candidate modules. Checker sessions88175,85879,79699 are terminal;
  do not restart them. No dependency was added.
- Current ledger: 183/183 accepted claims PASS. Queue: 3,953 pending,
  167 proved, 22 blocked, 11 possible misformalizations. This run has added
  thirteen accepted proofs since startup and ten unresolved attempts.
  All six protected checker/configuration fingerprints remain unchanged.
- The full-queue goal remains active. Next default target is the Erdős-Spencer
  lower bound for1028; its upper bound has promising read-ahead work and may
  be prioritized. `work/goal-1028-minimum.lean` passes try2 and proves an
  explicit quadratic witness, H <= n squared, and attainment of H.
- `work/goal-1028-signs.lean` passes try8 with zero errors/warnings for fair
  signs, independent finite products, one-sided and two-sided tail bounds,
  a finite-family union bound, existence of a sign-valued good sample, and
  the exponential probability budget. Try10 additionally passes the generic
  finite ordered graph coloring bound of 2*n*sqrt(n), with zero errors and
  warnings in seven seconds. All checker/compile sessions at this checkpoint
  are terminal. This is read-ahead, not a closed target attempt or full1028 proof.
- Remaining upper-bound bridge: convert real signs to integer signs,
  transport the finite vertex coloring to the natural-number interval,
  bound H by the ceiling of 2*n*sqrt(n), and derive the exact Big-O target.
  The Erdős-Spencer lower bound still needs its separate discrepancy argument.

### 2026-11-15 Discrepancy upper bound accepted

- `Erdos1028.erdos_1028.variants.upper_bound` passed all five layers and
  both kernel replays at 04:22:17Z, committed as `960b0b5`. Its fair-sign
  construction controls every induced sum below 2*n*sqrt(n), and the exact
  result gives H = O(n^(3/2)). Checker86820 is terminal. Fourteen accepted
  proofs since startup; ten unresolved attempts. No dependency was added.
- Claimed the Erdős-Spencer lower bound. Its polynomial first-moment estimate,
  exact second/fourth moments, and rectangular/signed-cut bounds pass in
  separate scratch checks. The assembled proof aims for n*sqrt(n) <= 96H
  for n >= 2. Current files, compile handle, and continuation instructions
  are in `work/goal-current.json`. No lower-bound acceptance is claimed yet.
- The full-queue goal remains active. After the lower bound passes, its
  n >= 576 consequence gives the linear lower variant, and the accepted
  upper plus lower bounds give the main1028 Theta statement.

### 2026-11-15 Discrepancy lower bound accepted

- Erdős-Spencer 1028 passed all five verification layers and both independent
  kernel replays at 04:31:19Z, committed as `a54bf9a`. The constructive
  estimate is n*sqrt(n) <= 96H(n) for n >= 2. This is the fifteenth
  accepted proof since startup; ten other targets have documented gaps.
- The linear lower variant passes its exact statement check with zero errors
  and warnings. Its full checker is running; live handle and log are in
  `work/goal-current.json`. Main1028 follows from the two accepted asymptotic
  bounds and passes its read-ahead compile, but is not accepted yet.
- Pollack1066 read-ahead: the independent-set deletion argument, the maximum
  defining g(n), and all three semicircle sector distance estimates compile
  cleanly. The geometric degeneracy assembly is being checked in
  `work/goal-1066-geometry.lean`. This target has not yet been claimed.
- All six preserved checker/configuration files remain unchanged. No
  dependency was added. The full-queue goal remains active.

### 2026-11-15 Discrepancy family complete; Pollack proof prepared

- The linear1028 variant passed all five layers and both kernel replays at
  04:39:09Z (`e0e9667`). Main1028 then passed the same complete verification
  at 04:45:13Z (`176d025`). The main result and all three1028 variants are
  accepted. Seventeen accepted proofs since startup; ten unresolved attempts.
- Pollack1066 has a complete original proof: three semicircle sectors bound
  the degree of an extreme vertex, then independent-set deletion gives n/4.
  `OpenProofs/Lib/PennyGraphs.lean` and the combined proof pass with zero
  errors/warnings. The exact target is claimed and being checked.
- Swanepoel1066 read-ahead verifies independent-set extension, the 8/31
  deletion estimate, and minimal-counterexample local expansion. The boundary
  structure and geometric exclusion from Swanepoel's Sections 3-4 remain
  missing; this is not a complete proof or closed target attempt.
- The credited Apache2 polygon port and exact definition bridge both compile
  without errors/warnings. It proves existence and the general binomial upper
  bound, but not the exponential lower bound. See
  `docs/convex-polygons-port.md`; no dependency or trusted file was changed.
- The full-queue goal stays active. Current handles and continuation are in
  `work/goal-current.json`. After Pollack, attempt Swanepoel, then107 bounds;
  the separate107 existence target can use the compiled port.


### 2026-11-15 Geometry batch accepted; number-theory continuation prepared

- Pollack1066 (`8b4ec6c`, 04:48:37Z), nonempty107 (`0378d8d`, 04:59:43Z),
  and easy-upper1084 (`14db46d`, 05:04:24Z) passed all five layers and both
  independent kernel replays. All checker sessions are terminal. Total:
  190 accepted claims, twenty new accepted proofs since startup.
- The first107 full check rejected generated executable recursion in two
  chain predicates. Making the predicates explicitly noncomputable resolved
  the failure; the complete rerun passed. Provenance and Apache2 attribution
  remain in `docs/convex-polygons-port.md` and the accompanying license.
- Four further targets have substantive unresolved attempts: Swanepoel1066
  (`abcbf9c`, after correcting an initial requeue), exponential-lower107
  (`f4725d2`), triangular-optimal1084 (`9ba7772`), and sharp-upper1084
  (`f8552e6`). Exact candidates and checked intermediate results are archived.
  The latter two retain the elementary edge bound and boundary-deletion
  algebra; the upper variant is proved through n=35. Planar boundary geometry,
  triangular-patch counting, and the exponential polygon construction remain.
- Current queue: 3,942 pending, 174 proved, 26 blocked, 11 possible
  misformalizations. Fourteen new unresolved targets since startup; the extra
  Swanepoel administrative record is not a second target. No target is claimed
  at this checkpoint. The full-queue goal remains active.
- Tooling observation: `op try` can reuse an existing import artifact after
  a library source changes. Explicit `op build OpenProofs.Lib.PennyEdges`
  refreshed it before dependent verification. Trusted tooling was not changed.
- Next: claim factorial1099, then lcm1099. Read-ahead
  `work/goal-1099-energy-port.lean` passes try5 with zero errors/warnings in
  6.1s. It adapts Basic/Energy/Refinement from the pinned plby source and proves
  equality with upstream's divisor statistic, including n=0, plus the exact
  divisor-chain upper-bound bridge. This is not an accepted target or a
  closed target attempt. Vendor files, reading notes, and source hashes are
  under `work/erdos1099-vendor`, `work/goal-1099-reading.json`, and
  `work/goal-1099-source-manifest.json`. No package dependency was added.
- Tenenbaum's original paper and 2000 corrigendum were read for the upcoming
  factorial/lcm variants; the general analytic divisor-distribution step is
  still missing. The Vose construction proves the main cofinal-sequence
  result and does not by itself prove these two variants. Preserve attribution
  and include the Apache2 license before moving the scratch port into Lib.
- All six protected checker/configuration fingerprints remain unchanged.
  Live continuation details are in `work/goal-current.json`.


### 2026-11-15 Divisor-energy results and three-square construction accepted

- Main1099 (`48e34ce`, 05:20:07Z), ratio-sum1099 (`b82e5f0`, 05:27:13Z),
  and weaker1148 (`a0c03ea`, 05:32:19Z) passed all five checker layers and
  both kernel replays. The three full-check processes are terminal. Total:
  193 accepted claims, twenty-three new accepted proofs since startup.
- The Vose construction and divisor-energy bridge are credited in
  `docs/divisor-energy-port.md`, with the accompanying Apache2 license.
  The first main1099 check rejected a helper basename collision; renaming
  the candidate helper resolved it, and the complete rerun passed. The
  accepted libraries must remain unchanged unless deliberately reverified.
- Ratio-sum1099 follows from a new elementary comparison with quadratic
  divisor energy and the accepted cofinal sequence. Weaker1148 is an
  original direct construction using the integer square root and the
  difference of consecutive squares; it handles every natural number.
- Five additional targets have substantive unresolved attempts: factorial1099
  (`8c82ff9`), lcm1099 (`93c037a`), main1140 (`ad59ec9`), exception1140
  (`8b0ac51`), and the bounded1142 classification (`061c6eb`). Their exact
  candidates and checked intermediate results are archived by the queue.
  There are now nineteen new unresolved targets since startup.
- Factorial/lcm1099 have checked divisor chains and exact reductions to
  uniformly bounded energy. Tenenbaum's analytic divisor-distribution step,
  including the corrected argument, remains missing; the Vose cofinal
  result does not establish either variant.
- Both1140 attempts include a kernel-checked classification below200,
  prime/even cases, residue bounds modulo3/5/7, and the scaled even-square
  bridge to the paper. Every exception is proved greater than199 with the
  necessary arithmetic restrictions. The global quadratic-field
  class-number classification and at-most-one exception theorem are missing.
- The1142 attempt proves the finite-exponent equivalence, classification
  through256, reverse inclusion of all seven listed values, and modular
  constraints from primes3/5/11/13/19/29/37 with explicit thresholds.
  Direct enumeration through4096 exceeded the unchanged8GB cap; the smaller
  check passed. Excluding every remaining value through2^44 requires a
  structured, kernel-certified sieve. The exact candidate has one gap.
- Current queue: 3,934 pending, 177 proved, 31 blocked, 11 possible
  misformalizations; no target is claimed at this checkpoint. The full-queue
  goal remains active. No package dependency was added, and all six
  protected checker/configuration fingerprints remain unchanged.
- Next:1186 probabilistic, then PRS bounds and van der Waerden. Upstream
  docstrings and probabilistic notes have been read. Read-ahead
  `work/goal-1186-reduction.lean` passes try3 with zero errors/warnings in
  11.8s: density is between0 and1, finite coloring bounds imply the density
  bound, and a telescoping-square argument bounds the triangular sum used
  to count progressions. The averaging/counting argument is not yet
  implemented, and no1186 target has been claimed or counted as attempted.
  Live continuation details are in `work/goal-current.json`.


### 2026-11-15 Progression densities, finite affine copies, and primitive sums accepted

- Probabilistic1186 (`036a8b3`, 05:42:16Z), van-der-Waerden1186
  (`7224976`, 05:51:04Z), finite-set120 (`e45a189`, 05:54:57Z),
  3/5/7-completeness123 (`e57e189`, 06:16:04Z), and powers2/3-completeness123
  (`de0e77e`, 06:19:03Z), and Alon-upper127 (`c31889c`, 06:25:55Z)
  passed all five checker layers and both independent kernel replays. All six
  checker processes are terminal. Total at this checkpoint: 199 accepted
  claims, twenty-nine new accepted proofs since startup.
- The progression proofs use finite coloring averages and double counting,
  then pass to the defined lower limit. The positive lower bound uses Mathlib's
  finite monochromatic-line theorem and a rectangle covering count.
- Finite-set120 uses a positive-measure compact subset and continuity of
  translation loss to find a common affine copy of the finite set.
- The 3/5/7 proof follows the induction strategy of Erdős and Lewin (1996),
  Proposition 4, with independently generated witnesses for every integer
  from186 through5580. All5,395 witnesses are checked in54 finite blocks by
  the kernel. Explicit logarithmic residue bounds supply the induction step.
  No external Lean source was copied. The first full run rejected compiler-
  generated executable recursion in the certificate evaluator; making that
  definition explicitly noncomputable removed it, and the full rerun passed.
- The powers2/3 proof implements the elementary strong induction described
  upstream and proves representation for every natural number, including zero.
- PRS-bounds1186 remains a substantive unresolved attempt (`2c1fd35`). Its
  archived candidate checks the density reductions, diagonal-penalty bound,
  positive Appendix weights and exact constants. The discrete strip-count
  errors, positive-semidefinite certificate, and scaled block-count argument
  remain missing. There are twenty new unresolved targets since startup.
- Alon-upper127 has a complete read-ahead argument with explicit constant3.
  `work/goal-127-graph-helpers.lean` passes try12 with zero errors/warnings;
  `OpenProofs/Lib/BipartiteExcess.lean` passes its local check and build.
  Disjoint cliques give the coarse square-root cut bound, then one largest
  clique and a residual construction give the fourth-root excess bound.
  The exact target is now accepted. Its first full run rejected private
  matcher helpers synthesized by unfolding the imported graph-sum definition.
  Using the trusted adjacency lemmas avoided those generated declarations;
  the complete rerun passed. The accepted library must remain unchanged.
- ELRSS131 is next after127. Its upstream statement and notes have been read.
  The original paper's Sections5-6 reduce to Olson's quadratic subset-sum
  growth theorem. Taking the maximum of a non-dividing set avoids the paper's
  multiplicity argument. See `work/goal-131-reading.json`; the OCR obscures
  the numeric fraction, so verify it before using the bound. No131 attempt
  has been claimed or counted yet.
- Current queue: 3,927 pending, 183 proved, 32 blocked, 11 possible
  misformalizations; no target is claimed at this checkpoint. No dependency
  was added. All six protected checker/configuration files retain their
  baseline fingerprints. The full-queue goal remains active; next steps
  and logs are in `work/goal-current.json`.

### 2026-11-15 Subset-sum and progression-bound continuation

- ELRSS131 is archived unresolved (`64de5d7`). Its exact candidate passed
  try2 with zero errors and one gap: Olson's quadratic subset-sum bound for
  a zero-sum-free subset of a cyclic group with at least ten elements.
  The maximum-element reduction, injectivity, preservation of zero-sum
  freedom, cardinality at most nine, and the final square-root inequality
  are checked.
- Prime138 is archived unresolved (`45bd7d7`). Original Berlekamp-paper text was read;
  explicit finite-field constructions were independently generated for
  primes2,3,5,7. The combined finite check exceeded the unchanged8GB cap;
  the smaller batch passes try3 with zero errors and one gap. Primes2,3,5
  have kernel-checked certificates; the saved prime7 certificate remains
  unverified. Numerical generation alone is not proof.
  The arbitrary-prime field construction and interval extension are missing.
- `OpenProofs/Lib/VanDerWaerdenNumbers.lean` passes try4 with zero errors
  or warnings and builds successfully. It proves finite progression
  existence for any finite number of colors, handles zero colors/length,
  proves interval monotonicity and bounds from explicit bad colorings, and
  connects finite certificates to the upstream definition. Nonempty138 is
  now accepted (`03ef06d`, checked 06:49:02Z): all five checker layers and
  both independent two-module kernel replays passed. The checker process
  is terminal. Preserve this accepted library unchanged.
- Upper138 is archived unresolved (`36ea69f`). Exact try3 passes with zero
  errors and one gap: the quantitative density-one-half progression bound
  at the fivefold tower for lengths at least3. The pigeonhole reduction,
  set-valued progression bridge, and lengths0,1,2 are checked. Original
  Gowers-paper Section18 was read; qualitative existence does not establish
  its numeric bound. There are now23 new unresolved targets since startup.
- Current checkpoint:200 accepted claims,30 new accepted proofs,23 new
  unresolved targets; queue184 proved,35 blocked,11 possible
  misformalizations,3,923 pending. No target is claimed. No dependency was
  added. All six protected checker/configuration files remain unchanged.
- Next is first-cases141. Its upstream docstring and notes are read, plus
  the original Dubner et al. paper and the discoverer's certificate notice.
  `work/goal-141-reading.json` records the93-digit ten-prime example, step210,
  historical ECPP certificate locations, and an initial-segment proof plan.
  This is read-ahead only, with no141 attempt claimed or counted. The
  global goal remains active; next steps are in `work/goal-current.json`.


### 2026-11-15 Consecutive-prime progressions attempted

- First-cases141 has a substantive unresolved attempt. The exact candidate
  checks the cases3 through6 using the six primes starting at121174811,
  step30, and explicit factors for all145 numbers in their gaps.
  The generic local-certificate-to-consecutive-prime argument passes its
  local check and build in `OpenProofs/Lib/ConsecutivePrimeProgressions.lean`.
  It has not undergone the full acceptance checker as a new claim.
- The remaining exact gap is local primality and compositeness certificates
  for the93-digit ten-prime example in Dubner et al. (2002), step210.
  Eight of ten predecessor factorizations remain incomplete; probable-prime
  diagnostics are not proofs. Historical ECPP certificate URLs could not be
  retrieved. No dependency was added.
- Python generated witnesses for all1,881 intervening composites, but the
  generated Lean certificate check exceeded the unchanged8GB memory cap.
  Those ten-term certificates remain unverified. The failed source, generator,
  diagnostics and original-paper references are saved under `work/goal-141-*`.
  Next attempt: retrieve verifiable large-prime certificates and break the
  composite certificates into smaller independently checked modules.
- Total accepted claims remains200, with30 new accepted proofs since startup.
  No141 acceptance is claimed. The six protected checker/configuration files
  remain byte-for-byte unchanged. Continue with150 after archiving141.

- First150 equality variant: a complete local proof gives c(5)>=5 from the
  five-cycle, contradicting the literal all-m equality at m=1. Exact try1
  has zero errors, no proof gaps and one documentation-placement warning.
  Its intended scope is uncertain: this finite counterexample does not prove
  the asymptotic disproof cited in the upstream docstring. Archive as a
  possible scope/formalization issue, with draft
  `outbox/misformalization-erdos150-erdos-nesetril.md`; no full acceptance is
  claimed. Original1988 page1 and2024 paper were read. The finite count bound
  explicitly rules out any empty/unbounded-supremum shortcut.

- Seymour150 is accepted (`2994142`, checked07:11:28Z). All five checker
  layers and both independent two-module kernel replays passed; the checker
  process is terminal. The original parallel-path construction proves3^m
  distinct globally minimal cuts for every m, including zero, transports
  to the exact finite vertex type, and proves the cardinal bound needed by
  sSup. Preserve `OpenProofs/Lib/MinimalVertexCuts.lean` unchanged.
  Counts:201 accepted claims,31 new accepted proofs,25 new unresolved targets.
- Next151 square-root bound has an original draft in `work/goal-151-sqrt.lean`:
  either a large neighborhood exists or a maximal independent set is large
  by the closed-neighborhood covering count. Both complements meet every
  maximal clique with at least two vertices. The draft is not yet checked.


### 2026-11-15 Graph-cut and clique-transversal checkpoint

- Square-root151 is accepted (`08117a1`, checked07:17:30Z). All five checker
  layers and both independent two-module kernel replays passed, with exact
  statement identity and only the three permitted axioms. The checker is
  terminal. Preserve `OpenProofs/Lib/CliqueTransversals.lean` unchanged.
  The proof covers all finite graph sizes, including zero, by a neighborhood
  or independent-set construction and a closed-neighborhood covering count.
- Together with accepted Seymour150 (`2994142`), this turn adds two verified
  proofs. Equality150 is archived for possible scope review (`68201f4`), as
  described in the existing outbox draft. No outreach occurred.
- Checkpoint:202 accepted claims,32 new accepted proofs,25 new unresolved
  targets since startup. Queue186 proved,36 blocked,12 possible
  misformalizations,3,919 pending; no target currently claimed.
  No dependency was added. All six protected checker/configuration files
  retain their baseline fingerprints. The full-queue goal remains active.
- Next:188 estimate, then188 nonempty. Its upstream statement and primary
  sources have been read. `work/goal-188-reading.json` records a concrete
  four-term geometric proof plan, original approximate upper-bound passage,
  later periodic-coloring papers, and an unverified coarse square-grid/net
  alternative for the ten-million bound. These are read-ahead only: no188
  target has been claimed or counted as attempted. Do not assume either a
  paper theorem or these estimates constitute a Lean proof.


### 2026-11-15 Euclidean progression attempt

- The188 estimate has a complete lower-bound argument in
  `OpenProofs/Lib/EuclideanUnitProgressions.lean`: the unit-circle and rotated
  triangle force four blue unit-spaced points, excluding every k below5.
  The clean local check has zero errors and warnings.
- `OpenProofs/Lib/EuclideanSquareColorings.lean` proves that separated
  quarter-grid squares contain no red unit pair, and that a grid set hitting
  every length-M unit progression gives M in the exact upstream set.
  Its local check is clean; both libraries built successfully. These are
  locally checked helpers, not independently accepted claims.
- The exact188 estimate attempt retains one explicit gap: construct a
  separated quarter-grid set that hits every length10,000,000 unit progression.
  The proposed periodic random-selection and finite-net argument still needs
  a complete proof of torus separation, robust net coverage, disjoint sampling
  neighborhoods and the quantitative union bound. Its numerical estimates
  remain unverified. Archive this target as blocked, with no acceptance.
- Sources, proof plans and logs are saved in `work/goal-188-reading.json`
  and `work/goal-188-*`. The next188 nonempty target shares the existence
  gap but does not need the ten-million numerical bound.
- Accepted claims remain202, including32 new accepted since startup.
  All six protected files still match their baseline. No dependency was added.

-188 nonempty: the exact statement has also been attempted via the checked
  square criterion with an existential length M, removing the numerical
  bound. Its remaining gap is the existence of a separated hitting set
  for some finite M; the geometric/coloring bridge is complete. The missing
  finite probability and covering argument prevents acceptance of both
  variants. Archive nonempty separately, retaining its exact attempt.

-188 archive commits: estimate `ee68e78`, nonempty `bc315dc`. Both exact
  attempts checked with zero errors and one explicit proof gap; neither was
  sent to the full acceptance checker. Both archive processes are terminal.
  The two helper libraries are committed in the estimate archive.
- Checkpoint:202 accepted claims,32 new accepted,27 new unresolved targets
  since startup. Queue186 proved,38 blocked,12 possible misformalizations,
  3,917 pending, none in progress. Full-queue goal remains active.
- Next:195 leq4, then leq5. Upstream and the full primary-source Theorem1
  were read; `work/goal-195-reading.json` saves the recursive block argument
  and a possible simpler six-term route. This is read-ahead only; neither
  target has been claimed or counted as attempted.

### 2026-11-15 monotone progression bounds accepted

- Both exact195 bounds are accepted and committed: leq4 `a695ef1`
  (07:55:57Z) and leq5 `da25ff3` (07:59:49Z). Each passed all five checker
  layers and both six-module kernel replays, with syntactic statement identity
  and only the three permitted axioms. Both checker processes are terminal.
- The five MonotoneProgression libraries construct an actual permutation of
  all integers avoiding monotone five-term arithmetic progressions. The bound
  does not use an empty or unbounded supremum. Explicit noncomputable recursive
  definitions avoid generated executable helpers rejected on the first run.
  Preserve these accepted libraries; no checker or dependency changes were made.
- Checkpoint:204 accepted claims,34 new accepted proofs,27 new unresolved
  targets since startup. Queue188 proved,38 blocked,12 possible
  misformalizations,3,915 pending; no target is claimed. All six protected
  files retain their baseline fingerprints. The full-queue goal remains active.
- Next:21 lower, then21 small_values. Upstream and primary sources were read.
  `work/goal-21-reading.json` records a greedy-cover integer-potential proof
  plan and finite witnesses. These are read-ahead, not attempted or accepted
  targets. The five-set lower bound in the cited paper relies partly on
  extensive computational classifications, which need independent formal
  certificates or a replacement proof. Claim the lower target next.

### 2026-11-15 Erdős-Lovász bounds

- The exact21 lower bound is accepted (`3376dea`, checked08:05:19Z).
  All five checker layers and both two-module kernel replays passed, with
  syntactic identity and only permitted axioms. The checker is terminal.
  `ErdosLovaszFamilies.lean` proves the greedy cover bound, actual family
  existence for every positive n, and attainment of the minimum.
- The21 small-values attempt proves the first four exact values locally,
  together with twelve <= f(5) <= thirteen. The two new libraries
  `ErdosLovaszSmallWitnesses.lean` and `ErdosLovaszSmallBounds.lean` have clean
  local checks and successful builds. The five-set witness certificate was
  split into eighteen minimum-vertex cases to stay within the memory cap.
- The exact small-values theorem has one explicit remaining gap: rule out
  a twelve-edge five-uniform family with maximal covering number. The
  checked reduction leaves fifteen through twenty-one support vertices,
  each of degree two through four. Barát's Section6.2 uses extensive
  external classifications for fifteen through twenty vertices and a
  pairwise-balanced-design argument for twenty-one. Those results have
  not been converted into kernel certificates. This target is not accepted;
  archive it as blocked with the exact attempt and complete helper sources.
- Source notes and logs: `work/goal-21-reading.json`, `work/goal-21-*`.
  No dependencies were added; all six protected files match their baseline.
  Next queue item:210 lower bound. Upstream and primary papers have been
  read; no210 target has been claimed or counted as attempted.

- Small-values archive is committed (`b9517e7`), including both complete
  helper libraries and the exact attempt record. Archive process terminal.
  Checkpoint:205 accepted claims,35 new accepted,28 new unresolved targets.
  Queue189 proved,39 blocked,12 possible misformalizations,3,913 pending;
  no target currently claimed. Full-queue goal remains active. Continue with
  `./op begin --agent codex` for210 lower; read-ahead is in
  `work/goal-210-reading.json`.

### 2026-11-15 ordinary-line counting

- The210 Kelly-Moser attempt now has a complete incidence-counting library,
  `OrdinaryLineCounting.lean`, locally checked with no errors or warnings and
  built successfully. It proves the seven-point lower bound three, the pair
  partition identity, total ordinary incidence count, and a pencil bound.
- The general3n/7 counting step is proved conditional on a geometric rank:
  non-order-two points have index at least three and rank sum at most4m.
  Constructing the projective residence-neighbor rank and proving these
  properties is the remaining exact-target gap. The exact attempt checks
  with zero errors and one explicit gap; it has not been accepted.
- The primary Kelly-Moser proof uses projective neighborhoods. Naive affine
  cells can be unbounded two-sided wedges even for a non-near-pencil, so
  ordinary affine polygon counts cannot replace that construction silently.
- Read-ahead for the seven-point witness: integer coordinates
  (0,0),(6,0),(0,6),(3,0),(0,3),(3,3),(2,2). A determinant bridge and finite
  incidence certificate are written in scratch, not yet checked.

- The stronger210 Csima-Sawyer attempt has a complete conditional counting
  proof in `OrdinaryLineRanks.lean`, with a clean local check and successful
  build. Double counting bounds the number of order-two, rank-zero points
  when no ordinary line joins two such points, giving six-thirteenths.
- Exact Csima-Sawyer try1 has zero errors and one explicit gap: construct
  the geometric attachment rank, prove its index and total-rank bounds,
  and exclude an ordinary connection between two exceptional points when
  there are at least eight points. Lenchner's complete2007 proof was read;
  its triangular-cell geometry and seven-line exceptional configuration
  have not been formalized. Archive this exact attempt without acceptance.
- Kelly-Moser210 was archived at `77fb212`, including its complete helper
  library. Accepted claims remain205, with35 new accepted since startup.

### 2026-11-15 seven-point ordinary-line theorem accepted

- The exact210 seven-point theorem is accepted (`3be27ff`, checked08:31:26Z).
  All five checker layers and both independent three-module kernel replays
  passed, with exact syntactic statement identity and only permitted axioms.
  The checker is terminal. The integer-coordinate example and the matching
  lower bound are complete; preserve `OrdinaryLineCounting.lean` and
  `OrdinaryLineSeven.lean` unchanged.
- The general Kelly-Moser and Csima-Sawyer bounds remain unresolved, archived
  separately at `77fb212` and `d7065a9`. Their conditional counting lemmas are
  checked; the required geometric constructions remain explicit gaps.
- Checkpoint:206 accepted claims,36 new accepted proofs,30 new unresolved
  targets since startup. Queue190 proved,41 blocked,12 possible
  misformalizations,3,910 pending; none in progress. All six protected files
  retain their baseline fingerprints. No dependency was added. The full
  queue goal remains active.
- Next is213KK08. Its upstream docstring, prior notes and entire primary
  Kreisel-Kurz paper were read. `work/goal-213-reading.json` saves an exact
  scaled coordinate construction, distance matrix and algebraic proof plan.
  Python diagnostics confirm the squared distances and nonzero triple and
  circle determinants; those diagnostics are not formal proof. No213
  target has been claimed or counted as attempted. Continue with
  `./op begin --agent codex` and the saved determinant/circle proof plan.

### 2026-11-15 integral heptagon accepted

- The exact213KK08 construction is accepted (`751df3c`, checked08:40:32Z).
  All five checker layers and both independent six-module kernel replays
  passed, with syntactic statement identity and only permitted axioms.
  The checker is terminal. The three new IntegralHeptagon libraries prove
  the integer-distance, noncollinearity and noncosphericity conditions for
  the explicit scaled Kreisel-Kurz coordinates; all finite certificates
  are checked by kernel reduction. Preserve these accepted sources.
- Checkpoint:207 accepted claims,37 new accepted proofs,30 new unresolved
  targets since startup. Queue191 proved,41 blocked,12 possible
  misformalizations,3,909 pending; none in progress. No dependency was added;
  all six protected files retain their baseline fingerprints.
- Next is214 bounds. Upstream and both original Juhasz and Csizmadia-Toth
  papers were read. `work/goal-214-reading.json` records the proof plans,
  source URLs and compatibility concerns. A public formalization covers
  the four-point result and a twelve-point counterexample; its original
  source is saved for inspection in `work/goal-214-public-source.lean`.
  It has not been adapted, built or replayed here, and intermediate proof
  bodies remain to be inspected. The eight-point improvement requires
  separate rigorous geometric and trigonometric coverage estimates.
- Continue sequentially with `./op begin --agent codex`. No214 target has
  been claimed or counted as attempted. The full-queue goal remains active.

### 2026-11-15 Juhasz constructions ported

- All fourteen Juhasz214Imported modules have clean local checks and successful
  builds. The public source is attributed to Aristotle and Wouter van Doorn,
  implementing Rozalia Juhasz's 1979 result; each module records its source
  URL and original blob. The port adapts distance congruence, current APIs,
  finite-index functions, and several arithmetic proofs.
- RedCopyThreshold and FiniteEuclideanCongruence are complete, cleanly checked
  and built. They prove downward closure, bounded threshold comparisons, and
  extension of spanning finite congruences to affine isometries.
- JuhaszRedCopies has a clean local check: the exact HasRedCopies 4 and its
  twelve-point negation follow from the imported proofs. The twelve-point
  bridge proves that the explicit configuration spans the plane and enumerates
  its twelve distinct points before extending each congruence.
- CsizmadiaTothConfiguration is complete, cleanly checked and built: the center
  and seven roots-of-unity vertices are distinct, with radius9/10. The remaining
  eight-point gap is geometric coverage of every congruent copy by the blue
  lattice disks. The original Csizmadia-Toth paper's moon-region/arc estimates
  have not been formalized. A checked conditional bridge isolates this gap.
- No214 theorem is accepted yet; local checks and builds are not independent
  kernel replay. Accepted claims remain207,37 added since startup. Preserve
  unrelated work and the six protected baseline files. The full-queue goal
  remains active; finish/archive the exact bounds attempt, then its eight-point
  variant, and run the full checker on the complete weaker Juhasz consequences.

- The exact214 bounds attempt was archived at `5dc2f4d`, including all eighteen
  complete helper modules, and the exact eight-point attempt at `3b96ea0`.
  Both have zero local errors and the same explicit covering gap. New unresolved
  targets since startup:32. The weaker egmrss statement is now being checked
  from the complete four/twelve bridge; do not count it accepted before full PASS.

- First egmrss full verification ended with opcheck exit137 before emitting its
  JSON verdict. All18 helper modules had passed local checks, but no214 claim
  has passed the independent checker. Consolidating the identical proof bodies
  into3 imported bundles and1 original bridge follows the earlier successful
  pi-port remedy for the same termination. The checker remains unchanged.
  Original18 modules are hash-verified in the ignored archive
  `work/attempts/juhasz-14-module-layout-20261115`; remove only superseded own
  module paths after the consolidated layout checks and builds cleanly.

- Consolidated layout is now clean and built: Bundle00, Bundle01, Bundle02,
  and JuhaszRedCopies. The17 superseded source paths were removed only after
  verifying their archived hashes. `docs/juhasz214-port.json` preserves the
  original source blob, attribution, hashes, grouping, and three minor proof
  adapter removals required by the shared module scope. No theorem statement
  was weakened. The expected egmrss closure is now five modules; rerun its
  exact local check and full verification. Six protected fingerprints match.
- Read-ahead232: both lower-bound docstrings and the published construction
  were read. Basic density bounds and the open hexagonal disk witness pass a
  clean local check in `work/goal-232-density-draft.lean` against the old imports;
  update the import to Bundle02 and recheck before installing it. A promising
  route uses `ZLattice.covolume.tendsto_card_div_pow'` for asymptotic lattice
  counts; the draft count bridge remains uncompiled. See
  `work/goal-232-reading.json`. No232 target has been claimed.

- The consolidated egmrss proof passed all five layers and both five-module
  kernel replays at2026-11-15T09:21:42Z, committed as15f6bfb. Accepted claims208,
  with38 new accepted since startup. The six protected file hashes still match.
  Next are the exact Juhasz four-point and twelve-point statements; their
  complete helpers are now independently replayed, but each target still
  requires its own full checker.

- The exact Juhasz four-point theorem passed all five layers and both five-module
  kernel replays at2026-11-15T09:25:17Z, committed asfe401dc. Accepted claims209,
  with39 new accepted since startup. Twelve-point exact theorem is next.

### 2026-11-15 Juhasz verification complete; density queue continues

- Three exact214 targets are fully accepted: egmrss15f6bfb, juhaszfe401dc,
  and twelve-pointf5c30a9. Each passed all five layers and both five-module
  kernel replays. Latest check2026-11-15T09:30:15Z. Accepted claims210,
  with40 new accepted and32 unresolved since startup. The six protected
  baseline hashes remain unchanged; no dependency was added.
- Began232 Croft lower bound; exact theorem scaffold is intact. Its informal
  construction and both lower-bound docstrings are read. Work now formalizes
  the density calculation for separated lattice disks, shared with the next
  hexagonal target. A small original construction avoids importing the entire
  Juhasz proof. See ignored work/goal-232-packing-draft.lean and reading notes.
  This is in progress, with no232 claim accepted or archived yet.
- Continue with the active target; work/goal-current.json has the current
  process handle and logs. The full-queue goal remains active.

- PlanarLatticeDensity is now complete, cleanly checked and built. It proves
  bounded genuine density/supremum comparisons, unit-distance avoidance for
  radius1/2 disks over any lattice separated by2, asymptotic lattice counts,
  finite disk-union volume bounds, and the lower bound pi/(4*covolume).
  It imports no Juhasz construction. This helper has local/build validation;
  no232 result has passed the full checker yet. Next instantiate the triangular
  lattice (basis(2,0),(1,sqrt3), covolume2sqrt3), then develop the clipped Croft
  regions and their rigorous area estimate.

### 2026-11-15 Croft lower bound completed locally

- The triangular lattice basis, separation and covolume are complete. The
  hexagonal lower bound follows from the earlier density machinery. General
  bounded open tiles now have a lattice-density lower bound as well.
- Croft's clipped disk at height1931/2000 avoids unit distances by three
  projection inequalities and integer arithmetic. Its area lower bound removes
  six caps. Each cap is bounded by a polynomial envelope with checked integral
  (4/3-2*d/5)*d*sqrt(d), d=69/4000. Coordinate changes and rotations preserve
  area; a finite-union estimate and rigorous rational bounds for pi and square
  roots prove the numerical threshold. No trigonometric approximation is used.
- All supporting proofs have clean local checks. The exact Croft result is
  complete; finish its final build/local check and run all five checker layers
  and both kernel replays before accepting it. Accepted claims remain210.
  No dependencies were added; all six protected baseline hashes still match.
- Next is the exact hexagonal statement, via ud_hexagonal_lower. The full-queue
  goal remains active; current job details are inwork/goal-current.json.

### 2026-11-15 Croft lower bound fully accepted

- The exact Croft result passed all five checker layers and both independent
  nine-module kernel replays at 09:58:24 UTC. Commit: 4a32bdd. Accepted claims:
  211, including 41 new accepted results since startup; 32 new unresolved
  targets remain archived with their attempts.
- The related hexagonal lower bound now uses the verified triangular-lattice
  construction. Run its local check and full verification before counting it.
  Continue next with problem 241, the two-fold sum case. The full-queue goal
  remains active. No dependencies were added.

### 2026-11-15 Hexagonal bound accepted; Sidon reduction retained

- The hexagonal lower bound passed all five layers and both three-module
  kernel replays at 10:01:04 UTC; commit ff53260. Accepted claims: 212,
  including 42 new results since startup. Both problem 232 lower bounds
  are fully verified and committed.
- Problem 241's two-fold-sum case remains unresolved. SidonMultiset.lean
  proves the exact equivalence of its multiset condition with IsSidon, equality
  of the two extremal functions, and the elementary sqrt(2*N)+1 bound. It also
  proves a conditional reduction to the sharp Sidon square-root asymptotic.
  The helper passes local checking and build; it is not a proof of the target.
- The missing result needs a sharp leading-constant-one upper estimate and
  the asymptotic lower estimate. Reuse the already accepted problem 707
  Singer construction; do not import problem 30's unproved asymptotic.
  A relative prime-gap limit is still needed for the usual lower-bound route;
  the available Bertrand factor-two theorem is insufficient. External source
  leads and exact local searches are in work/goal-241-reading.json.
- Preserve the exact partial attempt with that gap, then continue to problem
  252. No dependencies were added. The full-queue goal remains active.

### 2026-11-15 Divisor factorial series work

- FactorialSeries.lean now proves summability for polynomially bounded natural
  coefficients, positivity and recurrence of factorial-scaled tails, eventual
  integrality under rationality, a telescoping tail bound, and an irrationality
  criterion. It also gives complete local proofs for sigma_0 and sigma_1.
  The installed helper has zero errors and warnings; full verification of the
  exact queued results is still required before accepting either result.
- The active fourth-power case is reduced to arbitrarily late nonintegral
  tails. Pratt's primary paper, arXiv:2209.11124, Section 3, supplies this using
  special shifted-prime counts, linear-sieve bounds, and exponential sums.
  Searches found no ready theorem for those ingredients in this checkout.
  Archive the exact gap and continue to the first-power result; retain all
  complete shared lemmas. Accepted claims remain 212 pending full checks.

- Update: the first-power result passed all five layers and both two-module
  kernel replays at 10:12:24 UTC and is committed as 1800bc7. Accepted claims:
  213 (43 new this run). The fourth-power gap was archived in 54c72e5.
- FactorialDivisorSquares.lean now has a clean local check and build. It proves
  the reciprocal-square bound 7/4, sigma_2(n) <= 7*n^2/4, and a complete
  irrationality proof for the second-power case. Its exact queued theorem
  still needs full verification when reached.
- The third-power attempt is developing a checked three-term truncation
  bound from the same tail machinery. Schlage-Puchta's proof was read at
  https://arxiv.org/html/1105.1452v1. Its rough shifted-prime count and
  discrepancy/exponential-sum upper estimate remain unformalized here.

- The third-power reduction is now complete and passes local checking/build:
  sigma_3(n) <= 7*n^3/4, scaled tail <= 4*n^2 for n >= 4, the exact
  three-term remainder identity, and a rationality consequence placing the
  truncation within 8/(n+1) below an integer. The final counting contradiction
  is still missing. Archive this exact gap, then verify k=2 and k=0 in order.

- The third-power gap is archived in 653af50 with the complete reduction.
  The exact second-power result passed all five layers and both three-module
  kernel replays at 10:18:42 UTC; commit 8c3db9c. Accepted claims: 214,
  including 44 new results this run; 35 new unresolved targets are archived.
- Next verify the ready zeroth-power result. Then problem 264 has a promising
  constructive route: shifts in {1,2,3,4,5} give overlapping tail intervals.
  Primary source and an elementary gap comparison are recorded in
  work/goal-264-reading.json. The full-queue goal remains active.

### 2026-11-15 Divisor-series verification complete for k=0,1,2

- The zeroth-power result passed all five layers and both two-module kernel
  replays at 10:20:57 UTC; commit de30c38. The three accepted results in this
  group are k=1 (1800bc7), k=2 (8c3db9c), and k=0 (de30c38). Accepted claims:
  215, including 45 new results this run. The k=3 and k=4 attempts remain
  archived with checked supporting lemmas and explicit unresolved estimates.
- Problem 264 parts.i is now active; its exact scaffold is intact. Upstream
  and earlier notes are read. Implement the five-choice interval-series
  construction detailed in work/goal-264-reading.json, then prove its exact
  counterexample and run the full checker. No Lean draft exists yet.
- No dependencies were added, and all six protected baseline file hashes
  remain unchanged. The full-queue goal is active; 3,895 targets are pending.

### 2026-11-15 Five-choice counterexample completed locally

- IntervalChoiceSeries.lean proves finite interval coverage and recursively
  chooses terms whose convergent sum reaches any point in the endpoint
  interval. It passes local checking and build.
- DyadicShiftSeries.lean instantiates the construction with shifts 1 through
  5. An exact reciprocal-gap inequality gives overlap at every index. The
  endpoint sums differ, so choosing a rational between them gives the exact
  counterexample to problem 264 parts.i. The complete draft has a clean local
  check; finish the installed build and full checker before counting it.
- The next example, 2^(2^n), may be handled by integer-scaled tails and a
  convergent product. A rational sum would force those integer tails to become
  constant; the squaring recurrence then contradicts bounded integer shifts.
  This next proof is only a plan and has not been implemented.

### 2026-11-15 Dyadic counterexample accepted; doubleexponential proof ready

- Problem 264 parts.i passed all five layers and both three-module kernel
  replays at 10:29:56 UTC; commit 70dc80f. Accepted claims: 216, including
  46 new results this run. The 35 newly unresolved targets remain documented.
- DoubleExpShiftSeries.lean now completes the proposed integer-tail argument
  for the next exact example, 2^(2^n). Both the scratch and installed helper
  checks pass with no errors or warnings, and its build passed. It handles
  all bounded integer shifts with nonzero denominators, including finitely
  many negative denominators. Verify the exact result and full checker before
  increasing the accepted count.
- Next is problem 267, fibonacci_inverse_sum. Its upstream statement and
  earlier notes have been read; no earlier notes or new draft exist. It is
  the irrationality of the full reciprocal Fibonacci series, attributed to
  Andre-Jeannin, and is distinct from the sparse power-of-two specialization.
- All six protected baseline hashes are unchanged; no dependencies added.
  The full-queue goal remains active, with 3,894 pending and one active target.

### 2026-11-15 Both problem 264 results accepted

- The exact doubleexponential example passed all five layers and both
  two-module kernel replays at 10:36:09 UTC; commit d94ad76. The preceding
  dyadic counterexample is accepted in 70dc80f. Accepted claims: 217,
  including 47 new results this run. No checker or Lean job remains live.
- Next pending target: Erdos267.erdos_267.variants.fibonacci_inverse_sum.
  Duverney's 1997 six-page proof is available at
  https://ems.press/content/serial-article-files/44986?nt=1 . Read-ahead notes
  are saved in work/goal-267-reading.json. Its main missing formal machinery
  concerns the q-exponential identity, bounds on algebraic approximants and
  their conjugates, and the integer-norm contradiction. No new proof draft
  exists yet. Begin this target next; 3,894 targets remain pending.
- All six protected baseline hashes were rechecked unchanged. No dependencies
  were added. The full-queue goal remains active.

### 2026-11-15 Reciprocal Fibonacci proof assembled

- Four complete helper modules now pass local checking and builds:
  FibonacciQSeries supplies a derivative-free series transformation;
  FibonacciQSeriesTail proves decay after scaling the linear series tails;
  FibonacciQuadraticNorm proves the integer-norm contradiction and bounds
  the conjugate approximants; FibonacciIrrational joins these into the full
  irrationality proof. The exact problem 267 scaffold uses that result.
- This follows Duverney's 1997 argument, with the analytic identities proved
  here by discrete functional equations. Source attribution is included in
  FibonacciQSeries. No external Lean code or new dependencies were added.
- Run the exact result's local check and the full checker before counting
  this target as accepted. Accepted claims remain 217 until terminal PASS.
- Next is Erdos269.erdos_269.variants.infinite. Its upstream statement and
  empty prior notes have been read. It concerns reciprocals of running least
  common multiples of the increasing P-smooth sequence for an infinite set
  of primes. No next proof draft exists. Keep it distinct from the finite-P
  open cases and from sums over distinct LCM values.
- All six protected baseline hashes remain unchanged. The full-queue goal
  is active; 3,893 targets are pending while problem 267 is in progress.

### 2026-11-15 Reciprocal Fibonacci proof accepted

- The exact problem 267 reciprocal Fibonacci theorem passed all five layers
  and both five-module kernel replays at 10:52:20 UTC; commit f1fe8eb.
  Accepted claims: 218, including 48 new results this run. No Lean job remains
  live. All six protected baseline hashes were rechecked unchanged.
- Next pending target: Erdos269.erdos_269.variants.infinite. Upstream and empty
  notes have been read; no draft exists. Read-ahead context is saved in
  work/goal-269-reading.json. The primary problem page returned 403 directly,
  and the original 1980 book PDF returned 502. Search located the references
  but supplied no proof. Continue from the exact running-LCM statement.
- The full-queue goal remains active; 3,893 targets remain pending. The 35
  newly unresolved targets from earlier work remain documented. No new
  dependencies were added.

### 2026-11-15 Problem 269 arithmetic foundation

- Problem 269 infinite-prime variant is claimed and unfinished. The exact
  result scaffold is unchanged. SmoothPrimeLcm.lean passes its local check
  with zero errors or warnings and builds successfully. It proves the
  enumeration/count identity, threshold LCM divisibility and valuations,
  and the bound H(x)/H(y) <= q*r*x^2/y^2 for two distinct primes in P.
- The original 1988 paper (https://renyi.hu/~p_erdos/1988-22.pdf, page 106)
  calls this result a simple exercise but supplies no proof. The new plan
  splits on summability of the prime reciprocals. In the convergent case,
  Euler products should give summability of all smooth reciprocals and a
  vanishing scaled tail at new primes. In the divergent case, arbitrarily
  large nearby prime pairs should bound that tail by epsilon + K/p.
  Rationality would force a positive integer smaller than one.
- Still needed: threshold-series reindexing and tail bounds, the Euler
  product implication, nearby-prime pairs, and the rational-tail integer
  contradiction. The full informal plan and current check logs are saved
  in work/goal-269-reading.json and work/goal-current.json. This helper is
  not an accepted proof of the target; no full checker has been run for it.
- Accepted claims remain 218, including 48 new results this run; 35 earlier
  new unresolved attempts remain documented. There are 3,892 pending targets
  and one active target. All six protected baseline files remain unchanged;
  no dependencies were added. Continue the active full-queue goal.

### 2026-11-15 Problem 269 proof assembled

- The two-case proof is now complete in Lean. SmoothPrimeSeries supplies
  convergence, exact reindexing, the dense and sparse tail estimates, and
  the positive integer lower bound under rationality. SmoothPrimeReciprocals
  proves the finite-Euler-product summability implication and the nearby
  prime-pair lemma. SmoothPrimeIrrational joins them into the full result.
- Each helper passes local checking with zero errors and warnings. The exact
  result scaffold now invokes the full proof with its statement unchanged.
  Run the exact result check and full verifier before increasing the accepted
  count. Accepted claims remain 218 until terminal PASS. No dependencies
  were added, and the six protected baseline files are unchanged.

### 2026-11-15 Problem 269 accepted

- The exact infinite-prime theorem passed all five layers and both
  five-module kernel replays at 11:14:44 UTC; commit 439ef1c. Accepted
  claims: 219, including 49 new results this run. All six protected
  baseline files were rechecked unchanged. No dependencies were added.
- Problem 270 linear is now claimed. Its upstream statement and empty
  prior notes were read. The new proof draft uses the denominator chain
  D(n+1) = (4n+2) D(n), a geometric tail bound, and integer scaled tails.
  Its first local check is running; see work/goal-current.json and
  work/goal-270-reading.json. The full-queue goal remains active, with
  3,891 pending targets and one active target. Earlier unresolved count: 35.

### 2026-11-15 Problem 270 proof assembled

- FactorialRatioSeries.lean passes local checking with zero errors and
  warnings and builds successfully. It proves the exact interval-product
  identity, denominator divisibility, convergence, geometric tail bound,
  and integer contradiction for rational sums. The exact linear scaffold
  invokes this result with its statement unchanged. Exact local check and
  full verification remain before accepting it; accepted count stays 219.
- Next target 282 Fibonacci has an existing untracked complete candidate.
  Its source and upstream docstring were read; prior notes are empty. The
  scaffold command preserves existing files. Check that candidate before
  making changes; it concerns greedy unit fractions, not Fibonacci numbers.

### 2026-11-15 Problem 270 accepted

- The exact linear theorem passed all five layers and both two-module
  kernel replays at 11:19:37 UTC; commit 88482b1. Accepted claims: 220,
  including 50 new results this run. All six protected baseline files
  remain unchanged; no dependencies were added.
- Problem 282 Fibonacci is claimed with its existing candidate preserved.
  The statement matches upstream; the scaffold probe reports one proof-body
  error, so inspect the exact local check and fix that narrow gap. The next
  283 linear target has a pinned Apache-2.0 general proof available upstream;
  only its header and main theorem were inspected, with read-ahead saved in
  work/goal-283-reading.json. No source was imported or verified for 283.

### 2026-11-15 Problem 282 candidate repaired

- The existing greedy-unit-fraction candidate now passes local checking
  with zero errors and warnings. The repair only unfolds three local
  definitions before cast normalization and removes a redundant tactic.
  The original is saved in work/goal-282-original.lean. Exact statement
  unchanged; run full verification before accepting it. Accepted: 220.
- The pinned Apache-2.0 P283 flat proof and license have been downloaded
  to work/external/p283-286f856 for the next target. They are raw research
  inputs, not imported Lean dependencies; no local compatibility or trust
  checks have been performed on that source yet.

### 2026-11-15 Problem 282 accepted; next 283

- The repaired exact Fibonacci greedy-fraction theorem passed all five
  layers and both one-module kernel replays at 11:22:39 UTC; commit 74663ef.
  Accepted claims: 221, including 51 new results this run. This stretch
  accepted 269, 270 and 282. There are 3,890 pending targets, no active
  claim and no live Lean job. All six protected baseline hashes remain
  unchanged; no dependencies were added. The full-queue goal stays active.
- Begin Erdos283.erdos_283.variants.van_doorn_linear next. Its upstream and
  empty prior notes are read. The Apache-2.0 source and license under
  work/external/p283-286f856 match their pinned Git blob hashes exactly.
  Only a lexical scan has been performed: flagged words are in comments;
  no compilation or full trust check has run on this source.
- The useful general result is PolynomialEgyptianSums.theorem_1 around
  original lines 9738-9908, with rational polynomials. The later Erdos283
  wrapper uses an older integer-polynomial Condition, so it does not match
  current upstream directly. Prefer a new bridge from theorem_1, with a
  sentinel zero and the Fin-indexed sums; the old wrapper shows that
  reindexing. The P351 section and old wrappers after line 9908 are not
  needed for the next target. Preserve attribution and the license when
  porting into OpenProofs.Lib. Read-ahead: work/goal-283-reading.json.

### 2026-11-15 Problem 283 general proof port assembled

- All twelve licensed P283 source modules pass local checking and build.
  The new rational-polynomial bridge also passes with zero errors and
  warnings and builds. The exact linear result uses this general bridge;
  its statement is unchanged. Full verification remains before acceptance.
- Source and Apache-2.0 license match pinned Git blob hashes; attribution,
  omitted sections, namespace wrapping and four compatibility repairs are
  recorded in OpenProofs/Lib/P283Imported. No dependencies were added.
- Accepted count remains 221, including 51 new results this run. Continue
  with the exact result check and full verifier; then the quadratic variant
  and other supported 283 consequences. Preserve unrelated work and keep
  source and staging frozen during full verification.

### 2026-11-15 Problem 283 first full check and repair

- The exact linear result passed statement identity, axiom checks, the
  clean build and both fourteen-module kernel replays. The overall verdict
  was FAIL because intGcdFin and deltaTerms generated executable recursive
  helpers disallowed by the declaration audit. Neither result nor count
  is accepted from that run; accepted remains 221, new results 51.
- Both proof-only recursive definitions now have explicit noncomputable
  annotations. Check and rebuild the affected source chain, then rerun the
  unchanged full verifier. No trusted files or package pins were modified.

- The two repaired modules pass local checks and the entire bridge chain
  rebuilds. A separate Burr power-polynomial draft now passes with zero
  errors and warnings, including the multiset cast transport. Six related
  consequences are prepared in a scratch sequential runner; run it only
  after the current linear target has a terminal full PASS.

### 2026-11-15 Problem 283 linear accepted

- After the two explicit noncomputable annotations, the exact linear
  theorem passed all five layers and both fourteen-module kernel replays
  at 11:51:01 UTC; commit 62badfc. Accepted claims: 222, including 52 new
  results this run. All six protected baseline files remain unchanged.
  The license, source attribution and adaptations are committed together
  with the complete proof closure. No dependencies were added.
- Continue with six related targets: quadratic, main theorem, Graham,
  rational-alpha, Cassels, and Burr. Their upstream statements and prior
  notes have been read. The Burr draft passed with zero errors and warnings.
  The scratch runner work/goal-283-consequences.py claims and checks them
  sequentially, freezes source during each full verification, verifies
  recorded evidence, and stops at the first failure. Its progress file is
  work/goal-283-consequences-progress.json; monitor the live handle recorded
  in work/goal-current.json before launching any other Lean job.
- Read-ahead for the exact Alekseyev bound is in work/goal-283-alekseyev-reading.json;
  the primary paper gives four transformations and a finite certificate
  interval, but those certificates have not been downloaded or checked.
  Read-ahead for 291 gives a divisibility recurrence proof plan, and the same
  pinned source has a possible 351 extension. Neither target is claimed.

### 2026-11-15 Problem 283 quadratic and main theorem accepted

- Quadratic passed all five layers and both fourteen-module replays at
  11:58:57 UTC, commit 4c08ab0. The exact general polynomial theorem passed
  the same full checks at 12:06:33 UTC, commit 127b3d7. Accepted claims:
  224, including 54 new results this run. All six protected files remain
  unchanged. The sequential driver is still active on Graham, followed
  by rational-alpha, Cassels and Burr; see work/goal-current.json and the
  progress JSON before starting another Lean job.
- All 45,991 Alekseyev certificate rows for 8543 through 54533 are saved
  under work/external/p283-alekseyev-2019. Exact Python checks confirm
  distinct denominators at least two, reciprocal sum one, matching square
  sums, and avoidance of 21 and 39 from 9498 onward. This is numerical
  preparation only, not formal proof acceptance. Validation and source
  attribution are recorded alongside the data.
- Ignored scratch drafts now contain a 100-row certificate prototype,
  a certificate-soundness proof, four transformations and the strong
  induction reduction for the exact bound, plus a separate harmonic-number
  divisibility proof for 291. None has been compiled. They are not imported
  by the active proof sequence. Test them only after the driver is terminal;
  details and paths are in the corresponding work/goal-*-reading.json files.

### 2026-11-15 Problem 283 Graham accepted; further drafts prepared

- Graham passed all five layers and both fourteen-module replays at
  12:14:07 UTC, commit fad0be7. Accepted claims: 225, including 55 new
  results this run. The driver is active on rational-alpha, then Cassels
  and Burr. All six protected baseline files remain unchanged.
- The exact-bound data generator produced five ignored scratch modules
  with 460 chunks covering all 45,991 rows. A round-trip check matches
  every generated witness to the validated numerical input. No generated
  module has been compiled. Test the 100-row prototype first, then choose
  compilation sizes based on its measured cost. See the Alekseyev reading
  JSON and work/goal-283-generated-square-data/manifest.json.
- The licensed positive-leading corollary for 351, original lines
  9910-10865, and a bridge to its current statement are drafted in work/.
  Static lexical scanning found no prohibited token; compilation and full
  checking remain. Existing accepted source and provenance are unchanged.

### 2026-11-15 Problem 283 rational-alpha accepted

- Rational-alpha passed all five layers and both fourteen-module replays
  at 12:21:07 UTC, commit 60cce86. Accepted claims: 226, including 56 new
  results this run. All six protected baseline files remain unchanged.
  Cassels is now in full verification, followed by Burr; monitor the live
  driver handle in work/goal-current.json before starting another Lean job.
- An original scratch draft for 287 gap-at-least-two now uses Bertrand's
  theorem and a unique-prime denominator obstruction. Its source docstring
  and prior notes were read. It remains unclaimed and uncompiled; see
  work/goal-287-reading.json and work/goal-287-gap-two-draft.lean. The existing
  accepted conditional 287 result is unchanged.

### 2026-11-15 Additional read-ahead during Cassels verification

- Cassels remains in the live sequential driver; do not start another
  Lean job until that driver is terminal. A separate, uncompiled 291
  leading-digit draft now reduces divisibility using the library theorem
  for prime factorization of the least common multiple. Paths and proof
  plan are in work/goal-291-reading.json.
- A second exact-283 certificate prototype covers the contiguous
  100-row chunk with the most denominators, including the avoidance
  conditions. It is uncompiled; measure it alongside the first prototype
  before choosing final data-module sizes. See the Alekseyev reading JSON.
- For 290, the pinned public reference was read and an endpoint-shift
  requirement recorded in work/goal-290-reading.json. No external proof
  source was installed; the repository root showed no license file.

### 2026-11-15 Problem 283 Cassels accepted

- Cassels passed all five layers and both fourteen-module replays at
  12:28:07 UTC, commit dd9f323. Accepted claims: 227, including 57 new
  results this run. All six protected baseline files remain unchanged.
- Burr is the final full check in the live six-target driver. Poll
  session47225 and the progress JSON until terminal. Then audit the final
  result, checkpoint, claim the exact Alekseyev bound, and test its two
  100-row prototypes plus transformation/induction draft before installing
  generated data modules. All newer read-ahead drafts remain uncompiled.

### 2026-11-15 All six Problem 283 consequences accepted

- Burr passed all five layers and both fourteen-module replays at
  12:35:25 UTC, commit cb99ef1. The six-target driver ended normally with
  all six recorded and committed. Each ledger result and commit was
  audited; all six protected baseline files remain unchanged. Accepted
  claims: 228, including 58 new results this run.
- Next is the exact Alekseyev bound, which remains unclaimed and unchecked
  at this checkpoint. Test certificate soundness, both 100-row prototypes,
  and transformations/induction before installing generated data modules.
  work/goal-283-sync-square-drafts.py propagates foundation corrections
  into both prototypes and the translation draft.

### 2026-11-15 Exact 283 bound claimed and finite certificates building

- Alekseyev's exact bound is claimed. The original scaffold is saved in
  work/goal-283-alekseyev-scaffold.lean; only its imports, proof idea, and
  proof body were edited. The target statement is unchanged.
- Certificate soundness passed op try with zero errors/warnings. Plain
  decide could not reduce rational computations, while direct kernel
  decide +kernel passed a single-row probe. Both 100-row samples then
  passed in 4.47 and 4.65 seconds, and the transformations plus strong
  induction passed in 4.23 seconds, all without errors or warnings.
- The five generated data parts, All, and SquareEgyptianCertificates
  are installed under OpenProofs/Lib, with source attribution and hashes.
  A round-trip check exactly matches all 45,991 generated rows to the
  validated source data. The full data build is still active: poll
  session45524 and work/goal-283-square-all-build1.log. Do not restart
  a live job or change its proof files. This exact target is not accepted.
- After the build is terminal, fix any reported errors or run op try on
  the exact result, update the provenance verification status, stage the
  README/provenance support files explicitly, then run op done. Freeze
  the complete candidate closure and staging during full verification.

### 2026-11-15 Exact 283 bound entering full verification

- All 45,991 finite certificates and their assembly compiled successfully.
  The exact result passed op try with zero errors and warnings in 5.6s.
  Its scaffold statement is byte-for-byte unchanged. All six protected
  baseline files remain unchanged.
- Source attribution and provenance are staged with the candidate.
  work/goal-283-exact-freeze.json records the eight proof-module hashes
  plus README/provenance. The full checker is next; do not edit those
  files or the staging area while it runs. Acceptance still requires
  all five layers, both kernel replays, and a committed terminal PASS.

### 2026-11-15 Original 290 draft prepared during exact 283 checks

- The exact 283 full checker remains live; preserve its frozen proof files
  and staging. A separate original 290 draft is now in
  work/goal-290-original-draft.lean, with helpers and main construction
  saved separately. Its common-denominator argument uses unique maximal
  powers of 2 and 3, then shows the new numerator's gcd with the common
  denominator grows by a factor of at least three.
- This draft uses the pinned library, rather than an external Lean port.
  It is unclaimed and uncompiled; its static prohibited-token scan passed.
  Read work/goal-290-reading.json and claim the target before testing it
  after the current full checker is terminal.

### 2026-11-15 Exact 283 bound accepted; problem 283 queue complete

- The exact Alekseyev bound passed all five layers and both eight-module
  kernel replays with syntactic statement identity; commit 7bf24b5. All
  ten candidate/support files match their frozen hashes and committed
  blobs, and all six protected baseline files remain unchanged.
- All eight queued problem 283 targets are now proved. Accepted claims:
  229, including 59 new results this run. No dependencies were added.
  The broad proof-queue goal remains active with thousands pending.
- Next: claim 287 gap-at-least-two and test its original scratch draft.
  Then handle the prepared 291 base/generalization, original 290, and
  licensed 351 drafts sequentially. All those drafts remain uncompiled.

### 2026-11-15 Problem 287 gap-two entering full verification

- The original Bertrand/unique-prime proof passed op try after normalizing
  three finite-index expressions. The installed helper built successfully,
  and the exact scaffold passed with zero errors and warnings in 4.1s.
  Its theorem statement and all six protected baseline files are unchanged.
- Full verification is next. Freeze the two proof files listed in
  work/goal-287-gap-two-freeze.json and the staging area until terminal.
  Require all five layers, both kernel replays and a committed PASS before
  adding it to the accepted count. Prepared 291 drafts are next afterward.

### 2026-11-15 Problem 287 gap-two accepted

- The original proof passed all five layers and both two-module kernel
  replays; commit 21f0418. Statement identity is kernel-defeq, with the
  scaffold text unchanged. Both proof files match their frozen hashes
  and committed blobs; all six protected baseline files are unchanged.
- Accepted claims: 230, including 60 new results this run. Next claim
  291 parts.ii and test its existing scratch proof. Keep the later
  leading-digit generalization in a separate module after the base is
  accepted, so unchecked new lemmas cannot enter an accepted closure.

### 2026-11-15 Problem 291 parts.ii entering full verification

- The original harmonic-numerator propagation proof passed after making
  one positivity argument explicit and removing a tactic-style warning.
  Its helper built successfully, and the exact scaffold passed op try
  with zero errors and warnings in 4.0s. The statement and all six
  protected baseline files remain unchanged.
- The two-file candidate is frozen in work/goal-291-base-freeze.json for
  full checking. Require terminal PASS, all five layers, both kernel
  replays, and the commit before counting this target. The leading-digit
  generalization remains separate and uncompiled, ready to claim next.

### 2026-11-15 Problem 291 parts.ii accepted

- The base harmonic-number result passed all five layers and both
  two-module kernel replays with syntactic statement identity; commit
  409e3c0. The two proof files match their frozen hashes and committed
  blobs. All six protected baseline files remain unchanged.
- Accepted claims: 231, including 61 new results this run. Next claim
  the leading-digit generalization and test its body in a separate new
  module importing the accepted HarmonicNumerators base. Leave that base
  unchanged. The original 290 draft and licensed 351 port remain later work.

### 2026-11-15 Problem 291 leading-digit criterion entering full verification

- The leading-digit proof passed after an explicit integer-to-rational
  cast and two lint cleanups. The separate HarmonicLeadingDigit helper
  built successfully; the exact scaffold passed with zero errors and
  warnings in 3.9s. The previously accepted base and result are unchanged,
  as are the six protected baseline files and this scaffold statement.
- Freeze the three proof files in work/goal-291-generalization-freeze.json
  and staging during full checking. Acceptance requires terminal PASS,
  all five layers, both kernel replays, and the commit. The prepared
  original 290 proof is next; the licensed 351 port also remains pending.

### 2026-11-15 Problem 291 leading-digit criterion accepted

- The leading-digit criterion passed all five layers and both three-module
  kernel replays with syntactic statement identity; commit 39e5afc. The
  three proof files match their frozen hashes and committed blobs, and
  all six protected baseline files remain unchanged.
- Accepted claims: 232, including 62 new results this run. Next claim
  290 and test the original common-denominator draft recorded in
  work/goal-290-reading.json. The licensed 351 source port remains later
  work. Other open or conditional 291 variants remain in the full queue.

### 2026-11-15 Original problem 290 proof entering full verification

- The original common-denominator proof passed after making the lcm
  function argument and endpoint cast explicit and removing a redundant
  tactic. The helper built successfully; the exact scaffold passed op try
  with zero errors and warnings in 4.0s. Its statement and all six
  protected baseline files remain unchanged. No external Lean source
  was imported for this proof.
- Freeze the two files in work/goal-290-freeze.json and staging during
  the full checker. Require terminal PASS, all five layers, both replays
  and commit before counting it. The licensed positive-leading 351 port
  and bridge are the next prepared proof; their drafts remain uncompiled.

### Problem 290 accepted

Original harmonic denominator-drop proof passed all five checker layers and both independent two-module replays. Exact scaffold statement unchanged. Commit c362afc9a01bb9294cea0c09f84c487d1eca680b; checked 2026-11-15T13:09:48Z. Frozen candidate files match committed blobs and all six preserved baseline files remain unchanged. Accepted total 233 (63 new since startup); 35 newly unresolved. Continuing with the prepared problem 351 port and bridge.

### Problem 351 entering full verification

Extended the licensed P283 import with source lines 9910-10865 as Bundle13 and added a bridge to the current strong-completeness definitions. Port, exact result, and X/X-squared probes compile with zero errors and warnings; library build passed. Exact scaffold text and all six protected baseline hashes are unchanged. Full checker is running; do not count 351 as accepted until all five layers, both replays, and commit are verified. Source closure and provenance frozen in work/goal-351-freeze.json.

### Problem 351 main accepted

All five checker layers and both independent 15-module replays passed. Exact statement identity is syntactic. Commit fdc3f69e20d32aaf5f50d3fad7bb354a08cfebfb; checked 2026-11-15T13:20:31Z. All 18 frozen proof/provenance/license files match committed blobs, and six preserved baseline hashes are unchanged. Total accepted 234 (64 new since startup). Continue sequential full verification of X and X-squared, then the original problem 331 draft.

### Problem 351 X entering full verification

Exact scaffold preserved and result compiles with zero errors and warnings. Reuses the accepted positive-leading corollary. All source/provenance files and six protected baseline files are unchanged and frozen for the full checker. Await all five layers, both replays, and committed-blob audit before counting this target as accepted.

### Problem 351 X squared entering full verification

Exact scaffold preserved and result compiles with zero errors and warnings. Reuses the accepted positive-leading corollary. All source/provenance files and six protected baseline files are unchanged and frozen for the full checker. Await all five layers, both replays, and committed-blob audit before counting this target as accepted.

### Problem 351 variants accepted

Both X and X-squared passed all five layers and both independent 15-module replays with syntactic statement identity. Commits 765e4706d50ca284ea0d9c39ee9d6bcbd5a758eb and 0868e359c558ec2821e94744df8c0c931c9bfdf3. Frozen proof/provenance files match committed blobs and all six protected baseline files are unchanged. Total accepted 236 (66 new since startup), with 35 newly unresolved. Driver finished successfully; next claim 331 and test the original separated-binary-place draft. Prepared 345 and 350 drafts remain uncompiled.

### Problem 331 entering full verification

The original separated binary-place counterexample compiles with zero errors and warnings after one function-reduction fix. The helper builds and exact scaffold compiles cleanly; upstream Classical scope was restored without changing theorem text. The two proof files are frozen in work/goal-331-freeze.json and all six protected baseline files are unchanged. Await all five checker layers, both replays, and committed-blob audit before accepting. No external Lean source imported.

### Original problem 331 proof accepted

The separated binary-place counterexample passed all five layers and both independent two-module replays; statement identity is kernel-defeq after restoring upstream Classical scope. Commit 4e0a422bfd43d34a57d75ea3e0ba87985518876f. Frozen source matches current and committed files and all six protected baseline files are unchanged. Total accepted 237 (67 new since startup), with 35 newly unresolved. Next is the prepared positive-power completeness target under problem345. The stronger Ruzsa variant remains in the queue.

### Positive-power completeness entering full verification

The original bridge from the accepted polynomial Egyptian-sum result proves every sufficiently large integer is a sum of distinct positive k-th powers. Scratch proof and exact scaffold compile with zero errors and warnings; library build passed. Exact statement unchanged. All 18 proof/provenance/license files frozen in work/goal-345-freeze.json; six protected baseline hashes unchanged. Await full checker and both replays before accepting. This does not settle the open threshold comparison in problem345.

### Positive-power completeness accepted

All five checker layers and both independent 15-module replays passed with syntactic statement identity. Commit 787b86fee437ba0740b9b91efe4e818f4ee8b2e2. All 18 frozen proof/provenance/license files match current and committed blobs, and all six protected baseline files are unchanged. Total accepted 238 (68 new since startup), with 35 newly unresolved. Next compile the full real-power comparison for problem350; problem370 licensed port and independent problem363 fixed-size counterexample drafts are prepared but uncompiled. The open threshold comparison in345 remains pending.

### Problem 350 entering full verification

The full positive-real-power comparison compiles with zero errors and warnings after isolating the natural geometric-sum induction and normalizing the exponent-one specialization. The helper builds; exact main target compiles cleanly with theorem text unchanged. Apache-2.0 source, license, and adapted counting/Abel arguments are documented; three support files staged explicitly. Five files frozen in work/goal-350-freeze.json and six protected baseline hashes unchanged. Await full checker and committed-blob audit. Stronger exact target follows separately after acceptance.

### Problem 350 main accepted

All five layers and both independent two-module replays passed with syntactic statement identity. Commit 01c4f68a46acca3f11b6362690431573a2be0805. All five frozen proof/provenance/license files match current and committed blobs, six protected baseline files are unchanged, and staging is empty. Total accepted 239 (69 new since startup), with 35 newly unresolved. Claim and fully verify the exact positive-real-power strengthening next.

### Problem 350 strengthening entering full verification

Exact strengthening compiles with zero errors and warnings and unchanged theorem text, using the accepted reciprocal-power comparison library. Five files frozen in work/goal-350-strong-freeze.json; source/provenance and six protected baseline files unchanged. Await all five checker layers, both independent replays, and committed-blob audit before counting this target.

### Problem 350 strengthening accepted

All five layers and both independent two-module replays passed with syntactic statement identity. Commit 3bcc5cb98b77e87cef3946dce69958eea255694d. All five frozen source/provenance/license files match current and committed blobs and six protected baseline files are unchanged. Total accepted 240 (70 new since startup), with 35 newly unresolved. The exact main and positive-real-power strengthening are both accepted. Next claim370 and test the licensed scratch port; then the new independent implementation of Ulas four-block counterexample for363.

### Problem 370 entering full verification

The licensed consecutive-smooth construction compiles with zero errors and warnings after replacing two obsolete supremum divisor arguments with the current proved maximum-prime-factor divisor lemma. Helper build and exact scaffold try pass; theorem text is unchanged. Source/provenance/license support files staged and five-file closure frozen in work/goal-370-freeze.json. Six protected baseline files unchanged. Await full checker, both independent replays, and committed-blob audit before accepting.

### Problem 370 accepted

All five checker layers and both independent two-module replays passed with syntactic statement identity. Commit e85c818a3a4924b9ec6e83a6a97012edb82c0550. Five frozen proof/provenance/license files match current and committed blobs; six protected baseline files are unchanged. Total accepted 241 (71 new since startup), with 35 newly unresolved. Next claim363 and test the independent four-block square-product counterexample implementation.

### Original problem 363 proof entering full verification

The independent four-block proof compiles with zero errors and warnings; helper build and exact scaffold test pass with theorem text unchanged. Ulas mathematical endpoint/root formulas are attributed in the helper; no external Lean source was imported. Positivity, fixed cardinalities, pairwise disjointness, square-product identity, and an injective infinite family are all proved. Two files frozen in work/goal-363-freeze.json; six protected baseline hashes unchanged. Await all checker layers, both replays, and committed-blob audit before accepting.

### Original problem 363 proof accepted

All five layers and both independent two-module replays passed with syntactic statement identity. Commit 281ea62bac964a7c63f82400d880f2df374d450e. Both frozen proof files match current and committed blobs, and six protected baseline files are unchanged. Total accepted 242 (72 new since startup), with 35 newly unresolved. The fixed-size, positive, disjoint four-block counterexample is fully accepted. Next claim379 and test the pinned Apache-2.0 Tao/Cambie/Kovac proof; source and license blob hashes are verified in work/goal-379-reading.json.

### Problem 379 entering full verification

The pinned Apache-2.0 proof compiles without errors or warnings after only import/namespace changes; helper build and exact scaffold test pass. The exact bridge unfolds identical S definitions, leaving theorem text unchanged. Source attribution/license/provenance files staged; five files frozen in work/goal-379-freeze.json. Six protected baseline hashes unchanged. Await full checker, both independent replays, and committed-blob audit. Next investigate the pending single-even-element counterexample in problem318 and its density consequence.

### Problem 379 accepted

All five checker layers and both independent two-module replays passed with syntactic statement identity. Commit 13993e1498c6f80c2c9f8636ba416d1daa6102e4. Five frozen proof/provenance/license files match current and committed blobs, and six protected baseline files are unchanged. Total accepted 243 (73 new since startup), with 35 newly unresolved. Next claim318 single-even variant and compile the newly prepared original parity/common-denominator draft in work/goal-318-single-even-draft.lean.

### Original single-even counterexample entering full verification

The original odd-denominator/parity proof compiles with zero errors and warnings; helper build and exact scaffold test pass with theorem text unchanged. Corrections made nonzero witnesses explicit, separated the real-to-natural cast, and removed a redundant tactic. No external Lean source imported. Two files frozen in work/goal-318-even-freeze.json and six protected baseline hashes unchanged. Await full checker, both replays, and committed-blob audit before accepting. Next positive-density consequence uses odd naturals plus the element two.

### Original single-even counterexample accepted

All five checker layers and both independent two-module replays passed with syntactic statement identity. Commit 03b876e054de045f87b701b870a0e7486bbb3921. Both frozen proof files match current and committed blobs; six protected baseline files are unchanged. Total accepted 244 (74 new since startup), with 35 newly unresolved. Next claim318partsi and test the original density draft, using odd naturals plus2 and an explicit finite-count identity. Other318 targets remain pending.

### Original positive-density counterexample entering full verification

The density-one-half witness of odd naturals plus two compiles with zero errors and warnings; helper build and exact scaffold test pass with unchanged theorem text. An explicit union/intersection count gives the limit, then the accepted single-even parity result supplies the counterexample. Three proof files frozen in work/goal-318-density-freeze.json; six protected baseline files unchanged. Await full checker, both independent replays, and committed-blob audit before accepting. Remaining318 univ/odd/infinite-AP and squares-excluding-one targets are still pending.

### Original positive-density counterexample accepted

All five checker layers and both independent three-module replays passed with syntactic statement identity. Commit 31a8e785784a52751e1c0b462cd25363c1bb153c. All three frozen proof files match current and committed blobs; six protected baseline files are unchanged and staging is empty. Total accepted 245 (75 new since startup), with 35 newly unresolved. Remaining318 univ/odd/infinite-AP and squares-excluding-one targets remain pending; continue sequential work.

### Remaining 318 targets: read ahead only

The pinned external AP proof reduces to a positive-upper-density unit-fraction theorem absent from the accepted local library. Its file has no explicit license, root has none, and the generic src/latest notice applies only to unspecified external files. No external Lean source was installed, no target was claimed, and this read ahead is not counted as a substantive attempt. Find a licensed source/dependency closure or implement independently; univ/odd are consequences of AP, while squares excluding one is separate. Details in work/goal-318-reading.json. Continue the pending queue.

### Problem 384 strict variant entering full verification

The original proof specializes to n=4,k=2 and contradicts the lower bound two for primes. Exact theorem text is unchanged, and op try passes with zero errors and warnings. One-file freeze recorded; protected baselines unchanged. Await all five layers, both replays, and committed-source audit before accepting. Problem397 licensed scratch port prepared, uncompiled and not yet claimed.

### Erdos384.erdos_384.variants.strict accepted

All five checker layers and both independent 1-module replays passed; statement identity syntactic. Commit 6119279a0404bd47e9b475ec1d1e6f689a95a357; checked 2026-11-15T14:11:42Z. Frozen proof/support files match current and committed blobs, all six protected baseline files are unchanged, and staging is empty. Total accepted 246 (76 new since startup). Continue the pending queue.

### Problem397 entering full verification

The Apache-2.0 Somani family port, helper build, and exact result all pass with zero errors/warnings and unchanged theorem text. Pinned source/license blobs verified, attribution and adaptation details preserved. Support files explicitly staged; five-file freeze recorded. Protected baselines unchanged. Await all five layers, both replays, and committed-source audit before accepting. Next original radius-one counterexample395 is drafted but uncompiled.

### Erdos397.erdos_397 accepted

All five checker layers and both independent 2-module replays passed; statement identity kernel-defeq. Commit fc1fde08a28472fb601f7049ccd60c02eeb1bfa8; checked 2026-11-15T14:13:37Z. Frozen proof/support files match current and committed blobs, all six protected baseline files are unchanged, and staging is empty. Total accepted 247 (77 new since startup). Continue the pending queue.

### Original395 radius-one counterexample entering full verification

The two-vector counterexample passes scratch compile, helper build, and exact statement check with zero errors/warnings. All four sign choices are explicitly ruled out, so the counted set is empty. Theorem text unchanged; two-file freeze and protected baseline audit recorded. Await all five layers, both replays, and committed-source audit before accepting. Next licensed392 implication draft is prepared, uncompiled and unclaimed.

### Erdos395.erdos_395.variants.one accepted

All five checker layers and both independent 2-module replays passed; statement identity syntactic. Commit ee8a82c03e9d868dfb700c4d3efe6fc6aa7f59bc; checked 2026-11-15T14:15:50Z. Frozen proof/support files match current and committed blobs, all six protected baseline files are unchanged, and staging is empty. Total accepted 248 (78 new since startup). Continue the pending queue.

### Problem392 implication entering full verification

The licensed factor-pairing and Stirling proof compiles, builds, and matches the exact scaffold with zero errors/warnings. This proves the implication with its lower-variant hypothesis intact. Source stubs were omitted; license and copyright retained. Five files frozen and protected baselines unchanged; support files staged explicitly. Await all five layers, both replays, and committed-source audit. Next394parts.i has26reachableMITlicensed modules, prepared in scratch but uncompiled and unclaimed.

### Erdos392.erdos_392.variants.implication accepted

All five checker layers and both independent 2-module replays passed; statement identity syntactic. Commit c37d21a357ea16146a3cf1072cb3f60440ed8175; checked 2026-11-15T14:18:43Z. Frozen proof/support files match current and committed blobs, all six protected baseline files are unchanged, and staging is empty. Total accepted 249 (79 new since startup). Continue the pending queue.

### Problem394 first claim: licensed port started

All105upstreamrawfiles and the MIT license were fetched at pinned4f915a3 and Gitblob-verified. The first-question closure contains26modules, now installed under isolated namespace P394Imported. Current mathematical definitions agree after unfolding. Source usedLean4.31; current pins remainunchanged. Initial bounded build next; no acceptance yet. Remaining99module second-question closure staysinscratch.

### Problem394 compatibility repair

The initialbuild failed because source assumes implicit type variables, while this project pins autoImplicit=false. Directtries explained the build/try difference. Added explicit type binders in seven modules and removed one unused simp argument; mathematical statements and project settings unchanged. Rebuild next. Other source style warnings are nonfatal and remain visible.

### Problem394 first claim entering full verification

The 26-module MIT-licensed helper build passed after explicit type-variable repairs. The exact bridge failed because the upstream statement infers natural cutoffs while the imported proof uses real cutoffs. A full check was launched before that failed try result was inspected; do not accept it. Wait for checker27826 to terminate before editing the frozen source. Fix by composing the real Big-O bound with natural cast tending to infinity, then retry and rebuild the freeze. Support files remain staged. Source blobs and six protected baselines verified. Hall comparison and second-question closure remain uncompiled.

### Problem394 corrected bridge entering full verification

The first fullcheck terminatedFAIL on the old bridge. The corrected proof restricts the stronger real-cutoff bound along natural cast tending to infinity, unfolds function composition, and simplifies both floor operations. Exacttry4nowpasses with zeroerrors/warnings and unchangedstatement. No imported theorem statements changed. Thirtyfilesrefrozen in work/goal-394-first-freeze2.json, sixbaselines unchanged, and the same three supportfiles are staged. Await terminal secondfullcheck, allfive layers, both27module replays, and committedblobaudit before accepting.

### Problem 394 verification and prepared follow-ups

The main checker has finished its process and independent leanchecker replay is active under full-check session 89257; acceptance still requires its terminal result and the complete audit. No frozen proof or support file was changed. Prepared an original lower-bound draft in work/goal-394-prime-lower-draft.lean using the prime reciprocal block estimate and t2(p)=p-1. The Hall comparison draft is ready, and five additional explicit-type-variable fixes were prepared only in the second-claim scratch sources. These follow-ups are uncompiled and unclaimed.

### Problem 394 replay termination and consolidation

Full-check session 89257 terminated with FAIL: opcheck exited 137 without JSON; integrity, lint, and build passed, and the fallback independent replay covered only the result module. This is not accepted. The 26 repaired source units are SHA-256 archived in work/ports/p394-first-repaired-source. A dependency-ordered single-module draft preserves the same mathematical declarations in isolated sections, reducing repeated imports during replay. The checker and all pins remain unchanged. Compile the draft before replacing the uncommitted module layout, then rerun exact-statement and full checks.

### Problem 394 consolidated candidate ready

The single source bundle builds, and its exact scaffold proof passes with zero errors and warnings. Original statement and all six protected baselines match. Five candidate and support files are frozen in work/goal-394-first-bundle-freeze.json; the three license/provenance files are staged. Await full check 3 and both two-module replays before acceptance.

### Erdos394.erdos_394.parts.i accepted

All five checker layers and both independent 2-module replays passed; statement identity syntactic. Commit c637d8eb1d88b1dfcc27bbca9899959e9cd8bc6f; checked 2026-11-15T14:38:43Z. Frozen proof/support files match current and committed blobs, all six protected baseline files are unchanged, and staging is empty. Total accepted 250 (80 new since startup). Continue the pending queue.

### Problem 394 lower bound entering full verification

Original prime-witness argument compiles and builds, and the exact unchanged scaffold passes with zero errors and warnings. Uses the accepted licensed prime reciprocal block bound; six proof/support files frozen in work/goal-394-lower-freeze.json. Six protected baselines unchanged and staging empty. Await all five layers and both three-module replays before acceptance.

### Erdos394.erdos_394.variants.lower_bound accepted

All five checker layers and both independent 3-module replays passed; statement identity syntactic. Commit 5cfc6b300b337ae8b1bf6a1860cabc94840e1ed3; checked 2026-11-15T14:41:20Z. Frozen proof/support files match current and committed blobs, all six protected baseline files are unchanged, and staging is empty. Total accepted 251 (81 new since startup). Continue the pending queue.

### Problem 394 Hall bound entering full verification

The original logarithmic comparison and exact unchanged scaffold pass with zero errors and warnings; helper build passed. Six proof/support files frozen in work/goal-394-hall-freeze.json. Six protected baselines unchanged and staging empty. Await all five layers and both three-module replays before acceptance.

### Erdos394.erdos_394.variants.hall_bound accepted

All five checker layers and both independent 3-module replays passed; statement identity syntactic. Commit 0ac632999db7db5ccf6a40ab15ae8923ed8645da; checked 2026-11-15T14:44:06Z. Frozen proof/support files match current and committed blobs, all six protected baseline files are unchanged, and staging is empty. Total accepted 252 (82 new since startup). Continue the pending queue.

### Problem 394 second main claim started

The 75 additional MIT-licensed source units were Git-blob verified and their bundled sections compared byte-for-byte with the prepared namespace/type-variable adaptations. Five hierarchy bundles are installed; provenance now covers 101 original source units. The accepted first bundle is unchanged. Initial build is next; no acceptance claimed.

### Problem 394 second main claim entering full verification

All five hierarchy bundles build successfully after source-only compatibility fixes; the exact unchanged scaffold passes with zero errors and warnings. The raw scanner rejects standalone module tactics as module headers, so three source tactics were replaced with scalar distribution and additive algebra; checker unchanged. Provenance records every repair and verifies all 75 final source sections against the repaired-unit archive. Ten proof/support files are frozen in work/goal-394-second-freeze.json, two updated support files staged, the accepted first bundle and six protected baselines unchanged. Await all five layers and both seven-module replays before acceptance.

### Continuing full verification of Problem 394

Full-check session 47741 remains live; poll it instead of restarting. Log work/goal-394-second-done1.log and ten-file freeze work/goal-394-second-freeze.json. Expected seven candidate modules. No other Lean jobs or candidate/support/staging changes until terminal output. Then run work/goal_audit_accept.py with expected module count 7 only after PASS, recorded and committed. Three claims accepted this continuation; total 252 (82 new). Next candidate P450 has eight Git-verified MIT sources and one uncompiled scratch bundle recorded in work/goal-450-reading.json; unclaimed.

### Problem 394 declaration ownership repair

Full checker 47741 terminated FAIL solely on two generated congr_simp declarations outside OpenProofs: basisOfLinearIndependentOfCardEqFinrank'.congr_simp and LinearEquiv.ofLinear.congr_simp. Integrity, lint, build, exact statement, allowed axioms, and both seven-module kernel replays passed. This is not accepted. Replace the deprecated linear-equivalence constructor with the direct structure and use an explicit basis coercion rewrite instead of broad simplification, then rebuild and rerun full verification.

### Paused at user request

No live Lean job remains. Accepted total 252 (82 new). Problem394 second main claim remains unaccepted: first full check failed only declaration ownership, while both seven-module replays passed. Source repairs in HierarchyBundle01 compile and build successfully (work/goal-394-hierarchy01-try4.log; work/goal-394-second-build5.log). The #check diagnostic may realize auxiliary declarations on demand and is inconclusive for their ownership. On authorized resume, inspect the repairs, update provenance and section ranges, run the exact result try, refresh the ten-file freeze and the two staged support files, then rerun full verification and audit. Existing freeze/provenance predates these latest source repairs. P450 source, configs and bridge drafts remain scratch-only and unclaimed.

### 2026-11-25 Loop summary, audit hardening, and merge preparation

- Added 339 newly verified proofs across Erdős problems, OEIS conjectures, `OpenQuantumProblem35` (`ame_4_3_exists`, `ame_5_2_exists`, `ame_6_2_exists`, `ame_11_4_open`, `ame_4_2_not_exists`), and `MonochromaticQuantumGraph` (10 rank-obstruction results via `OpenProofs/Lib/MonochromaticQuantumGraphRank.lean` plus Bogdanov's `eqSystem_no_solution_nnreal_even_ge6_ge3`), bringing the total to **591/591 PASS** (573 upstream targets, 7 local special cases, 11 misformalization certificates).
- Addressed independent audit findings from Astra 6.2 and Fable 5.2:
  - Committed the process-group timeout and claim-bookkeeping audit fixes (`scripts/check.py`, `scripts/op.py`, `op.config.json`, `.claude/`, `AGENTS.md`, `tests/test_op_and_check.py`).
  - Hardened `scripts/op.py`: `status` now reports stale checker passes separately, `cmd_finish` verifies `ref_module`/`ref_theorem` match before marking a target `proved`, and `finalize_claim_check` cleans failed unverified entries from both `claims.json` and `ledger/results.json` (with unit tests in `tests/test_op_and_check.py`).
  - Marked superseded outbox drafts (`Erdos409`, `Erdos450`, `Erdos552`) and added a `HOLD` banner to `outbox/misformalization-OeisA51903-conjecture2.md` pending Lean verification.
  - Released stale claim `Erdos100.erdos_100_piepmeyer` and backed up untracked scratch files (458 untracked `BBFourImported` files to `work/bb4-untracked-backup/` and 4 misc drafts to `work/untracked-backup/`).
  - Merged `main` (`0a0bc5e`, `70a5590`), refreshed `README.md`, ran `./op preflight --full`, and re-checked all 252 older claims under the single committed trusted-base hash (`c5605e949440`) so all 591/591 results match CI before merging into `main`.


### 2026-12-03 Swarm loop summary (stopped at user request, branch `task/loop-2026-10-24`)

- **Verified proofs added:** **194 PASS** (`14:39:48Z`–`23:07:44Z`, under `trusted_base_sha256` `2d33ea47920da4c4dd7e6b4464d34a9bc04182455f8810d01d110b95695adc9d`, pinned `formal_conjectures` `96343eeb`, Lean `v4.33.1`).
  - **140** have `upstream_formal_proof: False` (no external formal proof linked upstream); **54** have `upstream_formal_proof: True`.
  - **Difficulty breakdown:** 122 difficulty-3, 71 difficulty-4, 1 difficulty-5 (`Erdos501` Hechler under CH).
  - **Checker & audit:** 194/194 passed all 5 layers (`integrity`, `lint`, `build`, `opcheck` 9/9, `leanchecker`) with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`; 189 `syntactic`, 5 `kernel-defeq`), plus 194/194 independent read-only `verifier` audits.
  - **Queue / claims after pause:** `claims: 961/964 PASS` (the 3 non-PASS are pre-existing Nov 30 Collatz tier-b drafts); `queue: 863 proved` (`+194` from 669), `3,225 pending`, `48 blocked`, `17 possible-misformalization`, `0 in-progress`.
  - **Headline additions & reusable libraries:** `OpenProofs/Lib/Erdos58Aux.lean` (2,132L) + `Erdos58.erdos_58` (Gyárfás 1992, 3,743L total, 0 warnings, 0 `maxHeartbeats`), `OpenProofs/Lib/Kneser.lean` (1,223L), `Erdos704.variants.frankl_wilson` (Frankl–Wilson 1981), `Erdos775.variants.spencer` (1,234L, 0 warnings) & `moon_moser`, `Erdos743` 3/3 (Bollobás, Gyárfás–Lehel stars-or-paths & 1,235L `all_but_two_stars`), `Erdos1034` (`upper_bound`, `erdos_1034`, `k4_free`), `Erdos44` + `Erdos241` (Bose–Chowla over `GaloisField p r`), `Erdos1.variants.lb` (Erdős–Moser), `Erdos53.variants.upper` (Erdős–Szemerédi), `Erdos41.variants.pairwise`, `Erdos657.variants.dim_one_upper` (Behrend 1946), `Mathoverflow10799` 2/2 (discrete isoperimetric + weak Kahn–Kalai), `NoetherProblem.variants.two`, `InverseGalois` (`abelian`, `cyclic`), `PartitionParity` (`classNumber_eq_ncard_reducedForms`, `kolberg`), `Erdos707` 5/5 (incl. main), `Erdos751` 4/4 (Bondy–Vince), `Erdos1190.variants.lt_one` (Mirsky–Newman), `tx_graffiti_conjecture_1` (2,424L), `Erdos539` 2/2, `Erdos709.variants.ersu_upper`, `Erdos789.variants.isBigO_sq`, `Erdos629` 3/3, `Erdos507` 2/2, `Erdos593` 2/2.
  - **Given up cleanly (2):** `Erdos477.erdos_477` (`8794a17`, Heath-Brown 3D determinant method) and `Erdos480.erdos_480.variants.chung_graham` (`609fd0f`, 42-page upper bound; sibling `chung_graham_best_possible` proved).
- **Near-finished drafts preserved for instant resume (13 targets released back to `pending`, auto-restored by `./op begin` from `work/attempts/`):**
  - 1 error left (5): `Gerstenhaber.finrank_adjoin_pair_le` (`work/pgerst_try.txt`), `Erdos573.erdos_573.variants.kst` (`work/p573_try.txt`), `Erdos1034.erdos_1034.variants.lower_bound` (`work/p1034l_try.txt`), `Green24.variants.upper_HL` (`work/pg24u_try.txt`), `Erdos601.erdos_601.variants.at_omega` (`work/p601_try.txt`).
  - 2–5 errors left (5): `Erdos864.erdos_864.variants.lower_bound` (2), `Erdos859.erdos_859.variants.positive_density` (3), `Erdos697.density_exists` (4; sibling `delta_lt` drafted & waiting — check `opcheck` axioms on `Erdos697.δ`), `Erdos762.erdos_762.variants.bounded_clique_number` (4), `Erdos889.erdos_889.variants.v0_gt_1` (5).
  - 9 errors left (2): `Erdos840.erdos_840.variants.erdos_freud_lower`, `Erdos819.erdos_819.variants.erdos_freud_lower`.
  - Plus 4 untouched empty scaffolds removed & released (`Erdos302` 3/3, `Erdos509.variants.Cartan_bound`). All 20 Batch 8 upstream modules are prebuilt in cache; full menu in `work/batch8_723.txt`.
- **Checks run:** `./op preflight` OK (`integrity`, `lint` 10/10, adversarial 9/9) at startup; `./op done` 5-layer full check on all 194 proofs; `./op status` clean (`0` active claims). No edits made to trusted base or checker (`AGENTS.md`, `OpenProofsChecker/Main.lean`, `scripts/check.py`, `scripts/op.py` and untracked Nov 29–30 Collatz/Antihydra/TernaryPow/Colton files are pre-existing).
- **Tooling observations for a future maintenance session (not modified here):**
  1. `OpenProofsChecker/Main.lean:421-429` (`candidate_decls` whitelist) rejects Lean 4's lazily-generated `*.congr_simp` and `*.match_1.splitter` helper declarations emitted outside `OpenProofs.*` when `simp`/`omega` touches an upstream definition (hit on `residue.congr_simp`, `maxCosetDim.congr_simp`, `EuclideanGeometry.triangle_area.congr_simp`, and `a.match_1.splitter`; worked around via term-mode wrappers).
  2. `./op try` permits `autoImplicit` while `lake build` enforces `autoImplicit = false`.
  3. `./op begin` can hit filename collisions (seen on `WallSunSun_exists_quadraticAlgebra_of_isQuadraticExtension.lean`), and leaves the target claimed even when exiting nonzero on `STATEMENT CHECK FAILED`.
  4. `./op refill` skips `ErdosProblems/707.lean:66` (`erdos_707.variants.prime_power`, `--/` + `by simp; ...`).


### 2026-12-03 Consolidation onto `main`

- **Everything is on `main` as one squashed commit** on top of the published `origin/main`; every other
  local branch and both side checkouts (`open-proofs-release`, `open-proofs-system-maintenance`) are gone.
  It is squashed because two intermediate commits embed a local machine path, which the local `pre-push`
  hook refuses to publish.
- **Backups (local only, never pushed):** the old step-by-step history is reachable from the tags
  `archive/2026-12-03/task-loop-full-history`, `.../maintenance-system-improvements` and
  `.../carbon-audit-fixes`, and a full copy of every branch and tag is in
  `work/backups/2026-12-03-pre-main-consolidation/all-refs-final.bundle` (restore with
  `git clone all-refs-final.bundle <folder>`). The same folder holds the archived unfinished files listed below.
- **Deliberately not on `main`:**
  - `maintenance/system-improvements-20261125` (3 commits, 61 files, about 14,000 lines: worker isolation,
    queue/catalog/release tooling). It rewrites `scripts/check.py`, `scripts/lint.py`, `scripts/op.py` and
    `lakefile.toml`, conflicts with the 2026-11-29 checker and tools work, and was never run against the
    real proofs. Merging it needs an owner-approved maintenance session and a full recheck afterwards.
    Kept under its archive tag and as `maintenance-20261125-commits.patch`.
  - `carbon/audit-fixes-2026-11-10` (an old snapshot plus audit fixes to `scripts/` and tests from
    2026-11-10, 816 commits behind). Kept under its archive tag.
  - 75 never-committed, never-checked draft files (Collatz, Antihydra, ternary-power and Colton drafts) with
    their 22 claims, and 3 Collatz claims that failed the checker
    (`reach_one_discrete_three_sevenths`, `reach_one_pow_87_100`, `reach_one_three_fifths_explicit`):
    `open-proofs-untracked-75.tar.gz`, `open-proofs-orphan-claims.json`, `open-proofs-3-failing-claims.json`.
- **Checker:** the memory/speed hardening in use since 2026-11-29 is now committed
  (trusted base `2d33ea47920d`); `./op preflight --full` passes. 158 verdicts were carried over from the
  release checkout, where the same checker had already passed byte-identical sources; the rest were
  re-verified with `./op recheck --stale --no-clean --workers 2` (log: `work/consolidation_recheck2.log`,
  detached runner: `work/consolidation_recheck_detached.py`).
- **Push rule:** CI on `main` requires every ledger entry to carry the current trusted-base stamp, so push
  only when `./op publish-check` says READY.
