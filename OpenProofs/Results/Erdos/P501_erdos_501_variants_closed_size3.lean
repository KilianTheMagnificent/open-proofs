import FormalConjectures.ErdosProblems.«501»
import OpenProofs.Results.Erdos.P501_erdos_501_variants_gladysz_size2

/-!
# `Erdos501.erdos_501.variants.closed_size3`

Upstream: `Erdos501.erdos_501.variants.closed_size3` (category research solved), `FormalConjectures/ErdosProblems/501.lean` line 120.
Proof idea: Immediate application of the Borel-envelope + Tonelli theorem `e501_closed_size3` proved
in `OpenProofs.Results.Erdos.P501_erdos_501_variants_gladysz_size2`.
-/

open Set MeasureTheory
open scoped Cardinal ENNReal
open Erdos501

namespace OpenProofs.Erdos501

theorem erdos_501.variants.closed_size3 :
    ∀ (A : ℝ → Set ℝ),
      (∀ x, IsClosed (A x)) →
      (∀ x, volume (A x) < 1) →
      ∃ X : Set ℝ, 3 ≤ X.ncard ∧ X.Pairwise (fun x y => x ∉ A y) := by
  exact e501_closed_size3

end OpenProofs.Erdos501
