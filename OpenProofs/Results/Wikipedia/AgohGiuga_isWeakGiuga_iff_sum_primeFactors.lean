import FormalConjectures.Wikipedia.AgohGiuga
import OpenProofs.Lib.AgohGiugaHelpers

/-!
# `AgohGiuga.isWeakGiuga_iff_sum_primeFactors`

Upstream: `AgohGiuga.isWeakGiuga_iff_sum_primeFactors` (category research solved), `FormalConjectures/Wikipedia/AgohGiuga.lean` line 112.
Proof idea: Combine the prime-factor characterization of weak Giuga numbers with clearing
denominators by `n`, which turns `∑_{p ∣ n} 1/p - 1/n ∈ ℕ` into `n ∣ ∑_{p ∣ n} (n / p) - 1`,
equivalent prime-by-prime to `p ∣ n / p - 1`.
-/

open scoped Nat
open AgohGiuga

namespace OpenProofs.AgohGiuga

theorem isWeakGiuga_iff_sum_primeFactors {n : ℕ} (hn : n.Composite) :
    IsWeakGiuga n ↔ ∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m := by
  exact (OpenProofs.Lib.AgohGiugaHelpers.weakGiuga_iff_prime_dvd hn).trans
    (OpenProofs.Lib.AgohGiugaHelpers.prime_dvd_iff_sum_primeFactors hn)

end OpenProofs.AgohGiuga
