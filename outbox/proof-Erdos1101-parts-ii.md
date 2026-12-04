# Machine-Checked Elementary Proof of Erdős Problem 1101, Part (ii) (`Erdos1101.erdos_1101.parts.ii`)

- **Upstream statement (pinned):** `Erdos1101.erdos_1101.parts.ii` in `FormalConjectures/ErdosProblems/1101.lean` (line 67, tagged `@[category research open, AMS 11]` in the pinned snapshot).
- **Proof files:** `OpenProofs/Results/Erdos/P1101_erdos_1101_parts_ii.lean` and 7 helper modules `OpenProofs/Lib/Erdos1101{Primes,Blocks,Sieve,Counting,Conditional,Decay,Reduction}.lean` (8 modules total).
- **Verification:** Passed all five `open-proofs` checker layers (`statement_identity = syntactic`, axioms `[propext, Classical.choice, Quot.sound]`, independent `leanchecker` replay on all 8 modules).
- **Attribution & Novelty:** Although tagged `@[category research open]` in our pinned `formal-conjectures` snapshot, **Peter Li** (*A Subexponential Good Sequence*, April 27, 2026; see `google-deepmind/formal-conjectures` issue `#6591`) previously proved Part (ii) via a probabilistic construction using the Prime Number Theorem. The result delivered here is an **independent, completely elementary Lean 4 proof and formalization** using only dyadic Chebyshev prime bounds (`Mathlib.NumberTheory.Bertrand`), finite `Finset.card` counting, a polynomial generating-function bound, and König's lemma—requiring no Prime Number Theorem, no `MeasureTheory`, and no `ProbabilityTheory`.

## Statement

There exists a "good" sequence $u : \mathbb{N} \to \mathbb{N}$ (strictly monotone, pairwise coprime, $\sum 1/u_n < \infty$, and gaps between consecutive integers not divisible by any $u_i$ bounded asymptotically by $(1 + \varepsilon) t_x \prod_i (1 - 1/u_i)^{-1}$) with subexponential growth $\log u_n = o(n)$.

## Proof Overview

1. **Dyadic prime blocks & growth (`Erdos1101Primes`, `Erdos1101Blocks`):** Using elementary Chebyshev bounds from `Mathlib.NumberTheory.Bertrand`, partition primes into super-exponentially sparse dyadic blocks whose reciprocals sum finitely while the sequence index grows super-linearly relative to $\log u_n$, giving $\log u_n = o(n)$ automatically for any blockwise selection.
2. **Interval sieving & finite counting (`Erdos1101Sieve`, `Erdos1101Counting`):** For any interval of length $L - 1$, count the finite configurations of primes chosen from each block that cover every integer in the interval.
3. **Generating-function decay (`Erdos1101Conditional`, `Erdos1101Decay`):** Bound the fraction of bad finite configurations on each block via elementary finite counting and exponential decay, proving that finite prefixes avoiding long covered intervals exist at every level.
4. **Compactness passage (`Erdos1101Reduction`, `P1101_erdos_1101_parts_ii`):** Apply König's lemma to the finitely branching tree of valid blockwise prefixes to extract an infinite strictly increasing sequence of primes satisfying `Erdos1101.IsGood u` and `(fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ))`.
