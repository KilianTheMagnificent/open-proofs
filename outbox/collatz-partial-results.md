# Collatz conjecture: machine-checked partial results (2026-11-29)

Upstream targets `CollatzConjecture.collatz_conjecture` and `Erdos1135.erdos_1135` (every positive
`n` reaches `1`) are **open and stay open**. Nothing here proves the conjecture, and none of it is
new mathematics: these are known partial results, now checked by the Lean kernel against the
upstream definition `CollatzConjecture.collatzStep`. Each is recorded as a tier (b) variant and
passes `./op check` with only the standard axioms.

| claim id | statement | source |
| --- | --- | --- |
| `CollatzConjecture.terras_density_one` | The numbers `n` whose orbit eventually drops strictly below `n` have natural density 1. | Terras 1976, Everett 1977 |
| `CollatzConjecture.korec_density_one` | For every real `θ > log 3 / log 4 ≈ 0.7925`, the numbers `n` with some iterate below `n^θ` have natural density 1. | Korec 1994 |
| `CollatzConjecture.verified_below_two_pow_24` | Every positive `n < 2^24 = 16,777,216` reaches 1. | kernel computation |
| `CollatzConjecture.cycle_length_31733` | Every cycle of positive integers other than `1 → 4 → 2 → 1` has at least 31,733 elements (ordinary steps: halvings and triplings both count). | verified range `2^24` with a Crandall–Eliahou type argument |
| `CollatzConjecture.many_reach_one` | For each `d`, at least `2^d` positive integers up to `22^d` reach 1: a lower bound of `x^0.224` at the cutoffs `x = 22^d`, not an estimate of the true count. | explicit predecessor tree, of the type used by Crandall 1978 |

Statements: `OpenProofs/Statements/CollatzTerras.lean`, `CollatzKorec.lean`, `CollatzVerified.lean`,
`CollatzReach.lean`. Proofs: `OpenProofs/Lib/Collatz*.lean`, result files
`OpenProofs/Results/Wikipedia/CollatzConjecture_*.lean`.

## How the proofs go

**Terras and Korec.** Work with the accelerated map `T(n) = n/2` or `(3n+1)/2`. Let `o_k(n)` be the
number of odd terms among the first `k` iterates.

- Shift identity: `T^k(n + 2^k j) = T^k(n) + 3^{o_k(n)} j`, and `o_k` depends only on `n mod 2^k`.
- Weighted count: `Σ_{a < 2^k} x^{o_k(a)} = (1 + x)^k` (induction on `k`; the odd half is
  reindexed by the bijection `b ↦ 3b + 2 mod 2^k`). This replaces the usual "parity vectors are a
  bijection" step and gives tail bounds directly.
- Terras: with `x = 2`, `k = 8t`, at most `3^{8t} / 2^{5t+1}` residues have more than `5t` odd
  terms; every other residue class has `3^o < 2^k` and so sends all `n ≥ 8^k` below themselves.
  The exceptional density is at most `(6561/8192)^t / 2`.
- Korec: with `x = e^{4ε}` and `cosh y ≤ e^{y²/2}`, at most `2^k e^{-2ε²k}` residues have at least
  `(1/2 + ε)k` odd terms. Together with `2^k T^k(n) ≤ 3^{o_k(n)} (n + 2^k)`, any other
  `n ∈ [2^{k-c}, 2^{k+2})` has `T^k(n) < 5 · 3^{(1/2+ε)k} ≤ n^θ` once `k` is large.

**Verified range.** A boolean descent checker is evaluated by the kernel (`decide +kernel`, no
compiler trust) on 256 blocks of 65,536 numbers. Only `n ≡ 3 (mod 4)` needs computing. Strong
induction turns "every `n > 1` drops below itself" into "every `n` reaches 1".

**Cycle length.** A cycle other than the trivial one never enters the verified range, so with `e`
halvings and `o` tripling steps, `0 < o`, `3^o < 2^e` and `2^e N^o ≤ (3N+1)^o` for `N = 2^24`. A
kernel computation shows no power of two fits in that window for `0 < o < 12276`, and
`2^19456 ≤ 3^12276` forces `e ≥ 19457`. The first pair these two inequalities allow is
`o = 12276`, `e = 19457`, hence 31,733; whether a cycle with those counts exists is a separate
question. This is not the most the range can give: a sharper estimate (at least half of the odd
members of a cycle exceed `5N/4`) gives 33,452 from the same range. That refinement was found by
the independent review and is not formalized.

**Many numbers reach 1.** For every odd `n` not divisible by 3 the construction picks two odd
numbers `c = (2^j n - 1)/3` whose next odd iterate is `n`, again not divisible by 3 and at most
`22n`; `j` is read off from `n mod 9`. The `2^d` choices at depth `d` give distinct integers at
that depth (values may recur at different depths; 1 is its own child).

## Also checked, nothing found

`OeisA153330.conjecture1`–`conjecture4` (differences of Collatz step counts) were tested
numerically. In the first 200,000,000 signed differences, 103,352,740 were zero (51.68%). The
values 1, 6 and 16 occurred only at indices 1, 2 and 8, and 3 only at indices 4 and 5. Every value
`v` other than 1, 3 and 6 satisfied `|v| = 5x + 8y` with `x, y ≥ 0`. No counterexample and no sign
of a misformalization. These are finite observations; all four statements stay open.

## Independent review

A second model family (GPT 6.2 Astra) audited the five statements, proofs, attributions and
numbers, and recomputed the finite facts with its own programs: all 16,777,215 starts below `2^24`
reach 1 (longest first drop: 287 accelerated steps, at 13,421,671); the cycle window excludes every
`0 < o < 12276` and first admits `(o, e) = (12276, 19457)`; the block and chunk arithmetic of the
certificates covers the claimed ranges. Verdict: all five statements sound as stated. Its wording
corrections (the word "positive" for cycles, 31,733 not being optimal for the range, "lower bound"
rather than "about" for the count, and the OEIS paragraph) are applied above.

## What would count as real progress beyond this

Published results that go further and are not formalized here: Tao (2019 preprint, published
2022): for any `f(n)` tending to infinity, almost every orbit, in logarithmic density, reaches a
value at most `f(n)`. Krasikov–Lagarias 2003: at least `x^0.84` positive starts up to `x` reach 1
for all large `x`. Bařina 2025: computational verification of all `n < 2^71`, and with Hercher's
cycle analysis a lower bound of 355,504,839,929 steps for any nontrivial positive cycle.
