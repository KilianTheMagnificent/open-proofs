# Upstream Misformalization Report: `RudinsConjecture.rudins_conjecture_unique`

> **Status: SUPERSEDED (do not file).** Duplicate of [`outbox/misformalization-RudinsConjecture-rudins_conjecture_unique.md`](misformalization-RudinsConjecture-rudins_conjecture_unique.md) (which also notes the additional counterexamples at `N = 11, 12`), and already reported upstream in `google-deepmind/formal-conjectures#4568`.

- **File:** `FormalConjectures/Wikipedia/RudinsConjecture.lean` (lines 118–121)
- **Declaration:** `RudinsConjecture.rudins_conjecture_unique` (`@[category research open, AMS 11]`)
- **Classification:** **Upstream formalization bug** (threshold `6 ≤ N` instead of `8 ≤ N`; NOT a disproof of the intended mathematical conjecture for `N ≥ 8`).

## Problem

The formalized uniqueness statement asserts:

```lean
theorem rudins_conjecture_unique (N : ℕ) (hN : 6 ≤ N) (q a : ℕ)
    (hqa : IsNontrivial q a) (hmax : Q N q a = Qmax N) : q = 24
```

However, while the **strong** form of Rudin's conjecture (`Q N 24 1 = Qmax N`) holds starting at `N = 6` (`Qmax 6 = Qmax 7 = 4`, whereas `N = 5` has `Q 5 24 1 = 3 < 4 = Q 5 120 49`), the **uniqueness** of `q = 24` fails at both **`N = 6`** and **`N = 7`**!

## Concrete Counterexample to the Current Lean Statement (`N = 6` and `N = 7`)

Take **`q = 120, a = 49`** (the well-known progression from González-Jiménez & Xarles 2014):
- `IsNontrivial 120 49` holds: `1 ≤ 120`, `1 ≤ 49`, `Nat.Coprime 120 49`, and `(120, 49) ≠ (1, 1)`.
- Its first 7 terms `120 n + 49` (`n = 0, ..., 6`) are:
  - `n = 0`: `49 = 7²` (square)
  - `n = 1`: `169 = 13²` (square)
  - `n = 2`: `289 = 17²` (square)
  - `n = 3`: `409` (non-square)
  - `n = 4`: `529 = 23²` (square)
  - `n = 5`: `649` (non-square)
  - `n = 6`: `769` (non-square)
- Thus `Q 6 120 49 = 4 = Qmax 6` and `Q 7 120 49 = 4 = Qmax 7` (since `Qmax 6 = Qmax 7 = 4` by Fermat's theorem on 4 squares in AP + rank-0 descent on `y² = x(x+1)(x+16)`, `y² = x(x+1)(x+9)`, and `y² = x(x+1)(x+6)`), yet **`q = 120 ≠ 24`**.

(At `N = 8`, `Q 8 24 1 = 5 > 4 = Q 8 120 49` because `24·7 + 1 = 169 = 13²` is a 5th square.)

## Suggested Upstream Fix

Strengthen the hypothesis of `rudins_conjecture_unique` from `6 ≤ N` to `8 ≤ N` (matching González-Jiménez & Xarles 2014, where `N ≥ 8` is the conjectured threshold for uniqueness of `24n + 1`).
