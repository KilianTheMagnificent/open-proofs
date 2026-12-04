# Erdős Problem 872 — the length of the divisor-antichain game

Om Buddhdev proved in July 2026 that the number of moves Prolonger can guarantee is sublinear. This contribution gives a clean-room Lean 4 formalization for the Prolonger-first game in the pinned upstream statement. The Lean proofs were written independently of external Lean proof repositories. [Om Buddhdev, *Erdős Problem 872: the divisor-antichain game has o(n) guaranteed length*, July 24, 2026](https://doi.org/10.5281/zenodo.21545919).

## What the two claims say

Players take turns choosing numbers from 2 through `n`. Once a number has been chosen, its divisors and multiples are unavailable. Write `L n` for the length Prolonger can guarantee when moving first.

- **Part (i).** The upstream question asks whether some fixed positive fraction of `n` is an eventual lower bound for `L n`. The variant `Erdos872.erdos_872.parts.i_false` states its exact negation. The formalization proves the stronger estimate that for every positive `ε`, eventually `L n ≤ ε * n`.
- **Part (ii).** The upstream theorem `Erdos872.erdos_872.parts.ii` says that the proposed eventual lower bounds `(1 - ε) * n / 2` cannot hold for every positive `ε`. Taking `ε = 1/2` would give the eventual lower bound `n / 4`, which part (i)'s disproof excludes.

## How the proof works

The cone library groups integers by selected divisors built from their prime factors in descending order. The prime and coverage libraries show that these disjoint groups cover all but an arbitrarily small fraction of a sufficiently large board. The game library bounds how many moves Prolonger can force among the groups, even in an auxiliary game with extra options. In the first result file, this bound forces the infimum of the eventual linear upper bounds to be zero. The comparison between the auxiliary game and the upstream game then gives the estimate for `L n`.

## Reproducing the checks

```sh
./op check Erdos872.erdos_872.parts.i_false
./op check Erdos872.erdos_872.parts.ii
```
