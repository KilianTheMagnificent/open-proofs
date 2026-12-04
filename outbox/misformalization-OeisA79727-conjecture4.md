# Upstream Misformalization Report: `OeisA79727.conjecture4`

- **File:** `FormalConjectures/OEIS/79727.lean`, lines 90–97
- **Declaration:** `OeisA79727.conjecture4` (tagged `@[category research open, AMS 11]`)
- **Severity:** Operator-precedence / missing-parentheses bug rendering the formalized theorem **false** at `S = {3, 13}`.

## Bug Description

The docstring states (Peter Bala, 2024):

> If $n$ is a product of distinct primes from A003625 then $a((n-1)/2)$ is divisible by $n^2$.

However, lines 95–96 formalize this as:

```lean
theorem conjecture4 (S : Finset ℕ) (hS : ∀ p ∈ S, OeisA3625.A p) :
    (∏ p ∈ S, p) ^ 2 ∣ a ((∏ p ∈ S, p - 1) / 2) := by
  sorry
```

In Lean 4, the big-operator binder `∏ p ∈ S, ...` extends to the right across `- 1`, so `∏ p ∈ S, p - 1` parses as:

$$\prod_{p \in S} (p - 1)$$

instead of the intended:

$$\left(\prod_{p \in S} p\right) - 1.$$

## Concrete Counterexample

Take $S = \{3, 13\}$. Both $3$ and $13$ belong to `OeisA3625.A` (primes congruent to $3, 5, \text{ or } 6 \pmod 7$; already proved in `FormalConjectures/OEIS/3625.lean` as `a_3` and `a_13`).

- $n = \prod_{p \in S} p = 3 \cdot 13 = 39$, so $n^2 = 1521$.
- Under the actual Lean parse, the index is $((3 - 1)(13 - 1)) / 2 = 24 / 2 = 12$, and
  $$a(12) = \sum_{k=0}^{12} \binom{2k}{k}^3 \equiv 676 \not\equiv 0 \pmod{1521}.$$
- Under the intended parenthesization, the index is $(39 - 1) / 2 = 19$, and
  $$a(19) = \sum_{k=0}^{19} \binom{2k}{k}^3 \equiv 0 \pmod{1521}.$$

## Suggested Fix

Parenthesize the product on line 96 (and note that `S.Nonempty` is harmless/optional since for `S = ∅`, `n = 1` and `1^2 ∣ a 0`):

```lean
theorem conjecture4 (S : Finset ℕ) (hS : ∀ p ∈ S, OeisA3625.A p) :
    (∏ p ∈ S, p) ^ 2 ∣ a (((∏ p ∈ S, p) - 1) / 2) := by
  sorry
```
