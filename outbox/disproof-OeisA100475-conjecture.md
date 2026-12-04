# Disproof of `OeisA100475.conjecture`

- **Upstream statement:** `OeisA100475.conjecture` in `FormalConjectures/OEIS/100475.lean` (currently tagged `@[category research open, question, AMS 11]`).
- **Claimed statement (false):** There exists `x : ℕ` with `0 < x`, `x ≠ 1`, such that the trajectory `n ↦ aStartAt x n` (iterating `x ↦ reverseDigits (p_x)`) is ultimately periodic.
- **Note on external literature:** While `OeisA100475.conjecture` is still open in `formal-conjectures`, we note that an independent 2026 Lean formalization of this result has been reported externally; our proof below is an independent self-contained formalization in `open-proofs`.
- **Formalization files:**
  - Variant statement: `OpenProofs/Statements/OeisA100475Neg.lean` (`OpenProofs.Statements.OeisA100475Neg.conjecture_false`)
  - Verified proof: `OpenProofs/Results/OEIS/P100475_conjecture_false.lean` (`OpenProofs.OeisA100475.conjecture_false`)

## Proof Summary

1. **Base prime-counting bound (`π'(100000) < 10000`):** Certified via a 210-wheel sieve over primes `≤ 313` in 24 shallow `decide` chunks (`65 + 9528 = 9593 < 10000`).
2. **Chebyshev `30n`-factorial upper bound:** Proves `θ(m) ≤ (log A / 25) m + 60 log(m + 2)` (`A = 30^30 / (15^15 · 10^10 · 6^6) = 1007769600000`) and uses a 4-point summation-by-parts induction to establish `π'(10^d) < 10^{d-1}` for all `d ≥ 5`.
3. **Strict digit-length growth for `x ≥ 10000`:** For any `x ≥ 10000` with `d ≥ 5` base-10 digits, `p_x ≥ 10^d` has at least `d + 1` digits, and since `p_x ≥ 10` is prime (`p_x % 10 ≠ 0`), reversing its base-10 digits preserves its length. Thus the digit length grows strictly at every step once `x ≥ 10000`, ruling out ultimate periodicity.
4. **Finite escape for `2 ≤ x < 10000`:** If `1230 ≤ x < 10000`, then `p_x ≥ 10000` (`π'(10000) = 1229`) so one step reaches `≥ 10000`. For `2 ≤ x ≤ 1229`, exact kernel verification (`decide +kernel`) over the precomputed 100-block table of the 1,229 primes `< 10000` confirms every orbit escapes `≥ 1230` within at most 9 steps, and hence reaches `≥ 10000` on the following step.
