import FormalConjectures.ErdosProblems.«1121»
import OpenProofs.Results.Erdos.P1121_erdos_1121_variants_higher_dimension

/-!
# `Erdos1121.erdos_1121`

Upstream: `Erdos1121.erdos_1121` (category research solved), `FormalConjectures/ErdosProblems/1121.lean` line 49.
Proof idea: Immediate specialization `d = 2` of the higher-dimensional Goodman–Goodman (1945) theorem
proved in `OpenProofs.Erdos1121.erdos_1121.variants.higher_dimension`.
-/

open scoped EuclideanGeometry
open Erdos1121

namespace OpenProofs.Erdos1121

theorem erdos_1121 {n : ℕ} (c : Fin n → ℝ²) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ (v : ℝ²) (t : ℝ), v ≠ 0 →
      (∀ i, ∀ p ∈ Metric.closedBall (c i) (r i), inner ℝ v p ≠ t) →
      (∀ i, inner ℝ v (c i) < t) ∨ (∀ i, t < inner ℝ v (c i))) :
    ∃ z : ℝ², (⋃ i, Metric.closedBall (c i) (r i)) ⊆ Metric.closedBall z (∑ i, r i) := by
  exact OpenProofs.Erdos1121.erdos_1121.variants.higher_dimension c r hr hsep

end OpenProofs.Erdos1121
