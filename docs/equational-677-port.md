# Equation 677 countermodel source port

This proof adapts the Equational Theories project construction, rather than claiming a new mathematical result.

- Source: `teorth/equational_theories`, `equational_theories/Generated/Greedy/Eq677.lean`.
- Revision: `8b87204d5b201e1cf6c69b8dcabb0558109bee00`.
- [Pinned source](https://github.com/teorth/equational_theories/blob/8b87204d5b201e1cf6c69b8dcabb0558109bee00/equational_theories/Generated/Greedy/Eq677.lean).
- License: Apache 2.0; the complete license is copied to `docs/licenses/equational-theories-Apache-2.0.txt`. The source revision has no root NOTICE file.
- Original source SHA-256: `625c2719d34062b9b597fa99b3b99b256b6b9bb717ef22f3e54c1504b17326c1`.

The port uses the exact upstream formal-conjectures magma class and equations. It renames the construction into `OpenProofs.Lib.Eq677`, replaces the source-specific resolution and superposition tactics with standard Mathlib proof steps, removes the project-specific registration attribute, and explicitly unfolds the magma operation at the final identity. The finite partial relations, extension rules, natural-number completion sequence, and counterexample seed are retained.

No foreign build tools or dependencies are added. The project checks the candidate source and its dependency closure through the normal `op done` workflow. Compilation alone does not constitute acceptance; the authoritative result is the recorded checker verdict in `ledger/results.json`.

The witness is a magma on the natural numbers. This proof makes no claim about the separate finite-magma target.
