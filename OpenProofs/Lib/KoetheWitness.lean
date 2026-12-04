import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.RingTheory.Nilpotent.Defs

/-! The counterexample common to the five formulations. -/

namespace OpenProofs.Lib.KoetheTransfer

/-- Each element of the ideal has a power equal to zero. -/
abbrev ElementwiseNil {R : Type*} [Ring R] (I : TwoSidedIdeal R) := ∀ x ∈ I, IsNilpotent x

/-- A counterexample on a ring whose elements lie in the lowest universe. -/
def SmallWitness : Prop :=
  ∃ (R : Type) (_ : Ring R) (I : TwoSidedIdeal R),
    ElementwiseNil I ∧ ¬ ElementwiseNil (TwoSidedIdeal.matrix (Fin 2) I)

end OpenProofs.Lib.KoetheTransfer
