# Consecutive-product divisor bounds

Adapted from Will Blair's `williamjblair/lean-proofs`, commit
`4f915a323443bfb1709a6805a013812016dca88a`, directory
`starfleet/erdos-394/Research`, under the MIT License preserved in LICENSE.
That license includes a third-party notice for Erdos154, which is not a dependency
of this proof. No separate root NOTICE file exists at the pinned commit.

The current import consolidates the 26 source units needed for `FirstQuestion`
into one dependency-ordered bundle with isolated sections. Its
explicit logarithmic saving exponent is 1/2048. All external proof dependencies
are Mathlib modules already in this project's pinned environment. The upstream
source used Lean4.31.0; this port is checked with the project's unchanged4.33.1.

Local adaptations isolate the Research namespace and imports under
OpenProofs.Lib.P394Imported and add per-file attribution. Three SymmetricTail
docstrings replace the phrase partial sum by truncated sum to satisfy raw-text
lint. Definitions of the consecutive product, least positive divisor witness,
and summatory function retain their mathematical content. The result bridge
restricts the real-cutoff bound along natural cast tending to infinity, then
unfolds these definitions to the exact natural-cutoff upstream statement.

Pinned Git blob hashes, original SHA-256 hashes, and compatibility repairs are
recorded in provenance.json. Acceptance requires the project's full checker and
both independent kernel replays; an upstream theorem or local build is not enough.

The initial 27-module candidate closure built successfully, but opcheck exited137
without a result during replay. The source-only consolidation preserves all
mathematical declarations and reduces the candidate closure to two modules.
The superseded uncommitted source layout was SHA-256 verified and archived before
removal; section ranges and repaired-unit hashes are recorded in provenance.json.

The second main claim adds 75 source units, consolidated into HierarchyBundle01
through HierarchyBundle05. Together the two claims use 101 original source units.
Each original Git blob was verified, and every bundled section matches its
namespace-isolated, explicitly typed draft. The accepted FirstQuestionBundle
remains unchanged. The second bridge unfolds the same definitions directly for
real cutoffs, retaining the exact upstream quantifiers and statement.

Compatibility repairs for the hierarchy make matrix and coordinate casts explicit,
unfold dependent prime constructors before simplification, and use focused
finite-set simplification. Three standalone module tactics were replaced by
scalar distributivity and additive algebra because the raw-text scanner treats
them as module headers. These changes preserve the mathematical statements;
all repairs and final section mappings are recorded in provenance.json.
