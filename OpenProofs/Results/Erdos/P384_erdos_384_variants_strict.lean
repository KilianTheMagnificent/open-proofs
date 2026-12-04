import FormalConjectures.ErdosProblems.«384»

/-!
# `Erdos384.erdos_384.variants.strict`

Upstream: `Erdos384.erdos_384.variants.strict` (category research solved), `FormalConjectures/ErdosProblems/384.lean` line 63.
Proof idea: Specialize to n=4 and k=2. Every prime is at least two,
which is incompatible with the required strict bound 2*p<4.
-/

open Erdos384

namespace OpenProofs.Erdos384

theorem erdos_384.variants.strict :
    ¬ ∀ n k : ℕ, 1 < k → k < n - 1 → (n, k) ≠ (7, 3) → (n, k) ≠ (7, 4) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ 2 * p < n := by
  intro h
  obtain ⟨p, hp, _, hlt⟩ := h 4 2 (by omega) (by omega) (by decide) (by decide)
  have := hp.two_le
  omega

end OpenProofs.Erdos384
