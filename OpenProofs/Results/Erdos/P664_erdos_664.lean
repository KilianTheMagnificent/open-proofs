import FormalConjectures.ErdosProblems.«664»
import OpenProofs.Results.Erdos.P664_erdos_664_variants_two_fifths

/-!
# `Erdos664.erdos_664`

Upstream: `Erdos664.erdos_664` (category research solved), `FormalConjectures/ErdosProblems/664.lean` line 52.
Proof idea: Direct corollary of Alon's counterexample at `c = 2 / 5`, proved in
`OpenProofs.Erdos664.erdos_664.variants.two_fifths`. Specializing a hypothetical universal
statement over `0 < c < 1` to `c = 2 / 5` yields an immediate contradiction.
-/

open Filter Real Finset
open Erdos664

namespace OpenProofs.Erdos664

theorem erdos_664 :
    ¬ ∀ c : ℝ, 0 < c → c < 1 → ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, c * √n < (A i).card) → (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
        ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
          ∀ i, (B ∩ A i).card ≤ K := by
  intro h
  exact OpenProofs.Erdos664.erdos_664.variants.two_fifths
    (h (2 / 5) (by norm_num) (by norm_num))

end OpenProofs.Erdos664
