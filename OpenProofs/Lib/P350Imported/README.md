# Problem 350 source and adaptation

`../ReciprocalPowerComparison.lean` adapts parts of the Apache-2.0 proof at:

https://github.com/XC0R/formal-conjectures/blob/ba788c9124b563bce98a3413d474b3a2731fd0af/FormalConjectures/ErdosProblems/350.lean

The pinned source and license Git blob hashes are recorded in `provenance.json`.
The original copyright and license header is retained in the Lean file, and the
full Apache-2.0 license is included here. The pinned repository root has no NOTICE.

The subset-sum counting argument, finite ordered enumeration, and Abel-summation
helper are adapted from that source. The Abel helper uses real numbers in place
of rationals. The negative-power convexity, tangent comparison, and geometric
series argument are new proof code, extending the bound to every positive real
exponent. The main reciprocal bound is its specialization at exponent one.
The later unproved strengthening declaration in the source was not imported.

Compatibility changes include the current upstream import, an isolated
`OpenProofs.Lib.ReciprocalPowerComparison` namespace, removal of benchmark
attributes, and current simplification lemmas. No new axioms or unchecked
computation are introduced. Both exact targets must pass the repository's full
checker separately; a local compile alone does not establish acceptance.
