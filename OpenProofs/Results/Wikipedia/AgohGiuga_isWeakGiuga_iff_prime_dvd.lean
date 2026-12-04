import FormalConjectures.Wikipedia.AgohGiuga
import OpenProofs.Lib.AgohGiugaHelpers

/-!
# `AgohGiuga.isWeakGiuga_iff_prime_dvd`

Upstream: `AgohGiuga.isWeakGiuga_iff_prime_dvd` (category research solved), `FormalConjectures/Wikipedia/AgohGiuga.lean` line 101.
Proof idea: Reduce `∑ i ∈ Ioo 0 n, i ^ φ n` modulo each prime factor `p ∣ n` via periodicity of
length `p` and Fermat's little theorem (`p - 1 ∣ φ n`). This forces `n / p ≡ 1 (mod p)` (and hence
squarefreeness of `n`), and conversely pairwise coprimality of the prime factors of a squarefree
number lifts the prime congruences back to divisibility by `n`.
-/

open scoped Nat
open AgohGiuga

namespace OpenProofs.AgohGiuga

theorem isWeakGiuga_iff_prime_dvd {n : ℕ} (hn : n.Composite) :
    IsWeakGiuga n ↔ ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) := by
  exact OpenProofs.Lib.AgohGiugaHelpers.weakGiuga_iff_prime_dvd hn

end OpenProofs.AgohGiuga
