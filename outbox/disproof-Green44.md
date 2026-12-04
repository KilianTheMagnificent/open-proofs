# Clean-Room Lean 4 Disproof of `Green44.green_44` (Ben Green's Open Problem #44)

- **Upstream statement:** `FormalConjectures.GreensOpenProblems.«44»` (`Green44.green_44`), currently tagged `@[category research open, question, AMS 11]` in the pinned upstream snapshot.
- **Disproof claim:** `Green44.green_44_false` (`OpenProofs.Green44.green_44_false`), matching `OpenProofs.Statements.Green44Neg.green_44_false` (`¬ (type_of% Green44.green_44)`).
- **Attribution:** Ben Green's Open Problem #44 (the halving sieve; originating from Erdős's 1980 survey and also cataloged as Erdős #1202) was independently resolved negatively in September 2026 (Liam Price and GPT-5.4 Pro). This formalization is an independent, clean-room elementary Lean 4 disproof using only Chebyshev's lower bound (`Chebyshev.pi_ge`) and pigeonhole on short prime windows, with no lookup tables and no `decide`.

## Proof Summary

1. By `Chebyshev.pi_ge (2 ^ 90)`, there are at least `2 ^ 83` primes `≤ 2 ^ 90`, hence at least `2 ^ 82` primes in `[2 ^ 80, 2 ^ 90)`.
2. Partitioning `[0, 2 ^ 90)` into `2 ^ 30` intervals of width `Δ = 2 ^ 60`, pigeonhole yields a base `M ∈ [2 ^ 80, 2 ^ 90)` such that `[M, M + 2 ^ 60)` contains at least `1000` primes `p_0 < p_1 < ⋯ < p_999`.
3. Set `K = 2 ^ 12` and `N = K · M`. Then `(p_999)^10 ≤ (2M)^10 < 2^100 M^9 < 2^108 M^9 = N^9`.
4. Removing the upper half `A_i = [p_i - ⌊p_i / 2⌋, p_i) ⊂ ZMod (p_i)` modulo each prime `p_i` leaves every integer `x = q M + r` (`0 ≤ q < K`, `K Δ + 1 ≤ r < M / 2`) untouched, because `q M + r = q p_i + (r - q(p_i - M))` with `0 < r - q(p_i - M) < M / 2 ≤ p_i / 2`.
5. This yields strictly more than `0.49 N > N / 10` survivors, refuting `10 * remaining.card ≤ N`.
