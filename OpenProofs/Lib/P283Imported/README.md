# Polynomial Egyptian sums proof

Adapted from Shashi Ammanamanchi's `erdos-formalizations` repository, pinned at
`286f856aa3fc08957b80950fd18a45aab8d045ea`, file `Erdos/P283/Proof_flat.lean`.

The original header credits the May 3, 2026 proof to GPT-5.5 Pro, cleaned up by
Liam Price; Kevin Barreto noticed the related problem 351 conclusion. The
formal-conjectures reference credits formalization to Ammanamanchi with Opus
4.6 and GPT-5.5 Pro. The original file includes copyright notices dated 2026.
The Apache-2.0 license is retained in `LICENSE`.

The development through `PolynomialEgyptianSums.theorem_1` is included in
Bundles 01-12. Bundle 13 adds the zero and positive-leading strong-completeness
corollaries for problem 351 (original source lines 9910-10865). The later
negative-leading case and obsolete integer-polynomial wrapper are omitted. Closed namespace blocks are split into sequential modules,
wrapped in `OpenProofs.Lib.P283Imported`. One prohibited prose word was
rephrased in comments for the local raw-text linter. Local compatibility
repairs are recorded in `provenance.json`: three explicit composition
unfoldings, one restricted simplification, and explicit noncomputable
annotations on two recursive definitions used only in proofs. Bundle 13 also
updates two negation tactics, a proof-valued local instance, and module
documentation comments. No trusted project files or package pins are changed.

These sources must pass the local build, exact-statement check, axiom audit,
and both kernel replays before a result importing them is accepted.

Source: https://github.com/Shashi456/erdos-formalizations/blob/286f856aa3fc08957b80950fd18a45aab8d045ea/Erdos/P283/Proof_flat.lean
