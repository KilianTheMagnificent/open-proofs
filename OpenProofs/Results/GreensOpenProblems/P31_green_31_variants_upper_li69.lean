import FormalConjectures.GreensOpenProblems.«31»
import OpenProofs.Results.Erdos.P30_erdos_30_variants_lindstrom

/-!
# `Green31.green_31.variants.upper_li69`

Upstream: `Green31.green_31.variants.upper_li69` (category research solved), `FormalConjectures/GreensOpenProblems/31.lean` line 110.
Proof idea: Direct corollary of the committed Lindström (1969) upper bound
`OpenProofs.Erdos30.erdos_30.variants.lindstrom` with `C = 1`, since `Green31.F N` and
`(Erdos30.h N : ℝ)` are both `(Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ)`.
-/

open Filter
open Green31

namespace OpenProofs.Green31

theorem green_31.variants.upper_li69 :
    ∃ C : ℝ, ∀ᶠ N in atTop, F N ≤ Real.sqrt (N : ℝ) + (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨1, Filter.Eventually.of_forall fun N => ?_⟩
  rw [F]
  exact OpenProofs.Erdos30.erdos_30.variants.lindstrom N

end OpenProofs.Green31
