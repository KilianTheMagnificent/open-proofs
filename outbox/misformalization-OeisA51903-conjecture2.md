# Possible misformalization: `OeisA51903.conjecture2`

Status: **HOLD — DO NOT SEND.** Local note only; no Lean proof is recorded here yet, and upstream currently links an external Lean 4 formal proof for this declaration (`anshM123/OEIS-A051903`). Check what the linked proof establishes (or record a machine-checked negation here) before filing anything upstream.

- **Pinned upstream commit:** `96343eeb5990ff13735e728cd0195eff0156a3bb` (`2026-10-23`, `google-deepmind/formal-conjectures`)
- **Upstream file:** `FormalConjectures/OEIS/51903.lean`, lines 73–86

## Exact Lean statement

```lean
/-- Maximum exponent in the prime factorization of $n$. -/
def a (n : ℕ) : ℕ :=
  (n.primeFactorsList.map (n.primeFactorsList.count ·)).foldr max 0

theorem conjecture2 :
    ∃ n : ℕ, Odd n ∧ 1 < a n ∧ ∀ b : ℕ, b ^ n ≡ b ^ (a n) [MOD n] := by
  sorry
```

## Informal statement and upstream docstring

The docstring directly above `conjecture2` asks:

> Are there odd numbers $n$ such that $a(n) > 1$ and $n \equiv a(n) \pmod{\lambda(n)}$?
> (Equivalently, odd numbers $n$ such that $a(n) > 1$ and $b^n \equiv b^{a(n)} \pmod n$ for all $b$.)
> - Thomas Ordowski, Dec 02 2019
>
> **The answer is no.** Let $q^E \| n$ with $E = a(n) \ge 2$ and take $b = q + 1$: then
> $(q+1)^{n-E} \equiv 1 \pmod{q^E}$, so lifting the exponent gives $q^{E-1} \mid n - E$. Since also
> $q^{E-1} \mid n$, we get $q^{E-1} \mid E$, which is impossible for $q \ge 3$.

## Why the Lean statement is false as written

The Lean theorem omits the negation `¬` (or `answer(sorry) ↔` with the `question` tag), so it asserts the **existence** of such an odd `n` even though the docstring states and proves that **no** such `n` exists:

1. Suppose `n : ℕ` satisfies `Odd n`, `1 < a n`, and `∀ b, b ^ n ≡ b ^ (a n) [MOD n]`.
2. Let `E = a n ≥ 2`. By definition of `a`, some prime `q` divides `n` with exact multiplicity `E`, so `q ^ E ∣ n`. Because `n` is odd, `q ≥ 3`, and hence `E < 3 ^ E ≤ q ^ E ≤ n`.
3. Taking `b = q + 1` gives `(q + 1) ^ n ≡ (q + 1) ^ E [MOD q ^ E]`. Since `Nat.Coprime (q + 1) (q ^ E)` and `E ≤ n`, we obtain `(q + 1) ^ (n - E) ≡ 1 [MOD q ^ E]`.
4. For any odd prime `q` and `E ≥ 2`, the multiplicative order of `q + 1` modulo `q ^ E` is `q ^ (E - 1)` (by lifting the exponent / binomial expansion `(1 + q)^(q^k) ≡ 1 + c * q^(k+1) [MOD q^(k+2)]` with `q ∤ c`), so `q ^ (E - 1) ∣ (n - E)`.
5. Combined with `q ^ (E - 1) ∣ q ^ E ∣ n`, this forces `q ^ (E - 1) ∣ E`, so `q ^ (E - 1) ≤ E`.
6. Since `q ≥ 3` and `E ≥ 2`, `3 ^ (E - 1) > E`, contradiction.

## Suggested fix

Add the missing negation to `OeisA51903.conjecture2` so it matches the docstring ("The answer is no"):

```lean
theorem conjecture2 :
    ¬ ∃ n : ℕ, Odd n ∧ 1 < a n ∧ ∀ b : ℕ, b ^ n ≡ b ^ (a n) [MOD n] := by
  sorry
```
