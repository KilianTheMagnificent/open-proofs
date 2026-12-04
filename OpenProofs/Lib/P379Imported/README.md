# Problem 379 licensed source

`PrimePowers.lean` adapts the Apache-2.0 proof at:

https://github.com/teorth/analysis/blob/4f623b0f4cacdb967f1f8132db0becaee0f1fb3d/Analysis/Misc/erdos_379.lean

The source credits conversations between Stijn Cambie, Vjeko Kovac, and Terry Tao.
That attribution is retained in the Lean file. The full pinned license is included
here and source/license blob hashes are recorded in `provenance.json`. The pinned
repository root has no NOTICE.

Changes: current upstream import, isolated `OpenProofs.Lib.P379Imported` namespace,
and a prominent adaptation notice. The source proof compiles unchanged otherwise.
The exact result unfolds the two identical definitions of S. The source proves
boundedness for n>1 before applying the conditional supremum bound, avoiding the
vacuous small-n cases. The exact target requires full checking and both replays.
