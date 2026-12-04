# Problem 370 licensed source

`ConsecutiveSmooth.lean` adapts the Apache-2.0 proof at:

https://github.com/XC0R/formal-conjectures/blob/f58dea7d2cc5c9da2e050ec80a73e838b54a6dd2/FormalConjectures/ErdosProblems/370.lean

The original copyright and license header is retained, the complete license is
included here, and pinned source/blob hashes are recorded in `provenance.json`.
The pinned repository root contains no NOTICE.

The proof constructs arbitrarily large n=m^2-1, where m=(a+3)!+3, so that m-1,
m, and m+1 are composite. Prime-divisor bounds make both consecutive integers
smooth below their respective square roots.

Adaptations: current upstream import; isolated `OpenProofs.Lib.P370Imported`
namespace; renamed result; removed benchmark attribute and the old `answer(True)`
equivalence wrapper, retaining the constructive forward proof. Two obsolete
uses of the supremum definition of `maxPrimeFac` were replaced by the current
proved `Nat.maxPrimeFac_dvd` lemma. The mathematical construction is unchanged.
The exact result requires the full repository checker and both kernel replays.
