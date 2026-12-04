import FormalConjectures.Paper.DegreeSequencesTriangleFree
import OpenProofs.Results.Paper.DegreeSequencesTriangleFree_F_four_le_fifteen

/-!
# `SimpleGraph.F_four_le`

Upstream: `SimpleGraph.F_four_le` (category research solved), `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` line 307.
Proof idea: Immediate corollary of `OpenProofs.SimpleGraph.F_four_le_fifteen` (`F 4 ≤ 15 ≤ 19`).
-/

open BigOperators
open scoped Finset
open SimpleGraph

namespace OpenProofs.SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (d : ℕ → ℕ) (n k r : ℕ)
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem F_four_le : F 4 ≤ 19 :=
  le_trans OpenProofs.SimpleGraph.F_four_le_fifteen (by decide)

end OpenProofs.SimpleGraph
