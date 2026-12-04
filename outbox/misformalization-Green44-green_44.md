# Upstream Misformalization Report: `Green44.green_44`

> **Status: SUPERSEDED (do not file as a small-`N` misformalization).** Subsequently superseded by [`outbox/disproof-Green44.md`](disproof-Green44.md), which gives a machine-checked disproof of `Green44.green_44` for arbitrarily large `N` (matching the September 2026 negative resolution of Ben Green's Problem #44).

- **File:** `FormalConjectures/GreensOpenProblems/44.lean` (lines 43–51)
- **Declaration:** `Green44.green_44` (`@[category research open, question, AMS 11]`)
- **Classification:** **Upstream formalization bug** (missing `∀ᶠ N in Filter.atTop` / sufficiently large `N` hypothesis; NOT a mathematical disproof of Ben Green's Problem 44).

## Problem

The formalized statement quantifies universally over all `N : ℕ`:

```lean
theorem green_44 :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 10 < N ^ 9 →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N
```

Because `N^{9/10} > N / 5` for every `N < 5^{10} = 9,765,625`, for medium values of `N` there exist 1,000 distinct primes `p_0 < ... < p_{999}` simultaneously satisfying BOTH:
1. `p_{999}^{10} < N^9` (so `p_i < N^{9/10}`), and
2. `p_i > 2 * (N / 10 + 1)` (so `⌊p_i / 2⌋ ≤ p_i - (N / 10 + 1) - 1`).

## Concrete Counterexample to the Current Lean Statement

Take **`N = 85,000`**:
- `N / 10 + 1 = 8,501`, and `2 * 8,501 = 17,002`.
- `85,000^{9/10} ≈ 27,319.6`.
- There are **`1,029` primes** in `[17002, 27319]`; take the first 1,000 of them:
  `p_0 = 17,011 < p_1 = 17,021 < ... < p_{999} = 26,987`.
- Check the upper bound:
  `26,987^{10} = 204,973,820,418,754,096,093,537,199,636,053,275,921,250,489 < 231,616,946,283,203,125,000,000,000,000,000,000,000,000,000 = 85,000^9`.
- For each `i ∈ Fin 1000`, since `p_i ≥ 17,011`, we have `8,501 + ⌊p_i / 2⌋ ≤ 8,501 + (p_i - 1)/2 < p_i`.
  Choose `A_i := { ((8502 + k : ℕ) : ZMod (p_i)) | k ∈ Fin (p_i / 2) }`.
  Then `(A_i).card = p_i / 2`, and `A_i` is completely disjoint from `{ (1 : ZMod (p_i)), ..., (8501 : ZMod (p_i)) }`.
- Consequently, every `x ∈ {1, ..., 8501}` satisfies `∀ i, (x : ZMod (p_i)) ∉ A_i`, so:
  `remaining.card ≥ 8,501`, whence **`10 * remaining.card ≥ 85,010 > 85,000 = N`**.

(By contrast, `green_44.variants.less_than_sqrt` is unaffected because `p_{999} ≥ 7,919` forces `N > 7,919^2 > 6.27 × 10^7`, where `N^{1/2} ≪ N / 5`.)

## Suggested Upstream Fix

Quantify over sufficiently large `N` (`∀ᶠ N in Filter.atTop, ...`), matching the asymptotic intent of Ben Green's Problem 44 (`[Gr24]`).
