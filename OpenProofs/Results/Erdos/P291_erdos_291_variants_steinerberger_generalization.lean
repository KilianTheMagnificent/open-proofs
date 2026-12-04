import FormalConjectures.ErdosProblems.«291»
import OpenProofs.Lib.HarmonicLeadingDigit

/-!
# `Erdos291.erdos_291.variants.steinerberger_generalization`

Upstream: `Erdos291.erdos_291.variants.steinerberger_generalization` (category research solved), `FormalConjectures/ErdosProblems/291.lean` line 87.
Proof idea: Let q be the largest power of p not exceeding n, and k=n/q. The least common multiple L(n) has p-adic exponent log_p(n), using the library factorization theorem. The terms L(n)/i with q not dividing i are multiples of p. The remaining terms sum to c times a(k), where L(n)=q L(k)c and p does not divide c. Thus p divides a(n) exactly when it divides a(k). Since k<p, L(k) is prime to p, and reducing the harmonic fraction does not change numerator divisibility by p. Finally p divides L(n), so the same criterion characterizes divisibility of the gcd.
-/

open Nat Finset Set Filter
open Erdos291

namespace OpenProofs.Erdos291

theorem erdos_291.variants.steinerberger_generalization (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    let k := n / p ^ Nat.log p n;
    p ∣ Nat.gcd (a n) (L n) ↔ (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num := by
  exact OpenProofs.Lib.HarmonicNumerators.h291g_leading_digit n p hp hpn

end OpenProofs.Erdos291
