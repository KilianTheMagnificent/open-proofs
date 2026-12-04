# Convex polygon proof provenance

`OpenProofs/Lib/ConvexPolygons.lean` adapts proof declarations from
[linrock/math-proofs](https://github.com/linrock/math-proofs/tree/cd3cf0b176e95209584bf35555a7c0e501255f6e/erdos-107/Proofs),
commit `cd3cf0b176e95209584bf35555a7c0e501255f6e`.

The source files are `Erdos107Unified435.lean`,
`InductiveKCupKCapConvexityAndKKSWedgePentagonForcing107.lean`, and
`XMonotonePerturbationBridgeAndWedgePigeonholePentagon107.lean`.
They credit The Formal Conjectures Authors and Linmiao Xu (2026) and use
Apache License 2.0. The copyright notice is preserved in the adapted file;
the full license is in `docs/licenses/linrock-math-proofs-Apache-2.0.txt`.

The initial adaptation selects 113 of 307 declarations needed for the
convex-polygon existence theorem, its binomial upper bound, and the elementary
linear lower bound. It moves them into `OpenProofs.Lib.ConvexPolygons`, replaces
the custom plane notation with the existing `Plane` abbreviation, and removes
module headers, diagnostic commands, and unrelated declarations. Compatibility
updates remove an unused simplification argument and replace the deprecated
`Set.image_diff` name with `Set.image_sdiff`. The two recursive chain
predicates are explicitly noncomputable so their generated executable
implementations do not enter the proof closure. No external package or
trusted checker file is changed.

The general exponential lower bound is outside this selected proof and remains
unproved here. Acceptance of any exact target requires a recorded full checker
PASS; a successful source compile alone is not acceptance. Current check and
continuation details are in `work/goal-current.json`.
