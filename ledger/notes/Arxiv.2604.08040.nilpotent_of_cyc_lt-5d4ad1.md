# Attempt log: `Arxiv.«2604.08040».nilpotent_of_cyc_lt`

Append-only. Record what was tried, dead ends, and the next idea, so later sessions do not repeat them.

- 2026-10-30T02:34:40Z [agent] failed: Read Theorem 3.1 and checked the local GroupTheory API and declaration index. Mathlib has IsPGroup.isNilpotent and the finite normalizer/Sylow characterizations, but no lower bound counting cyclic subgroups of a nonnilpotent group in terms of distinct prime factors. The missing step is cyc(G) >= 5*2^(t-2) for a nonnilpotent finite G; simple Sylow-count bounds are additive and do not give this exponential factor. Natural subtraction for t<2 is not a counterexample: those groups have prime-power order (or are trivial) and are nilpotent. Next attempt should formalize the paper structural counting argument, not try to close by typeclass inference or use upstream placeholder theorems. [work saved to work/attempts/Arxiv.2604.08040.nilpotent_of_cyc_lt-5d4ad1.lean; ./op begin restores it]
