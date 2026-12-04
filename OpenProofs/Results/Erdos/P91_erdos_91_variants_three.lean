import FormalConjectures.ErdosProblems.«91»
import OpenProofs.Results.Erdos.P91_erdos_91_test_equiTriangle_unique_optimal

/-!
# `Erdos91.erdos_91.variants.three`

Upstream: `Erdos91.erdos_91.variants.three` (category research solved), `FormalConjectures/ErdosProblems/91.lean` line 160.
Proof idea: By `OpenProofs.Erdos91.erdos_91.test.equiTriangle_unique_optimal`, every optimal
3-point configuration in `ℝ²` is mapped onto `equiTriangle` by some `DilationEquiv`. Given two
optimal 3-point sets `A` and `B` with dilation equivalences `fA` and `fB` sending them to
`equiTriangle`, the composition `fA.trans fB.symm` is a `DilationEquiv` mapping `A` onto `B`.
-/

open Finset EuclideanGeometry Filter
open Erdos91

namespace OpenProofs.Erdos91

theorem erdos_91.variants.three : UniqueMinimizer 3 := by
  intro A B hA hB
  obtain ⟨fA, hfA⟩ := OpenProofs.Erdos91.erdos_91.test.equiTriangle_unique_optimal A hA
  obtain ⟨fB, hfB⟩ := OpenProofs.Erdos91.erdos_91.test.equiTriangle_unique_optimal B hB
  refine ⟨fA.trans fB.symm, ?_⟩
  have hcomp : ⇑(fA.trans fB.symm) = ⇑fB.symm ∘ ⇑fA := rfl
  rw [hcomp, Set.image_comp, hfA, ← hfB, ← Set.image_comp]
  have hid : ⇑fB.symm ∘ ⇑fB = id := funext fB.symm_apply_apply
  rw [hid, Set.image_id]

end OpenProofs.Erdos91
