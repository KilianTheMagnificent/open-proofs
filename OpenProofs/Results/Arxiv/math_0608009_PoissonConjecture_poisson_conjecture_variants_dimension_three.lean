import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture
import OpenProofs.Results.Arxiv.math_0608009_PoissonConjecture_poisson_conjecture

/-!
The dimension-three statement follows from the checked explicit cotangent lift.
Its bracket identities and two-point non-surjectivity certificate are proved in
the imported result module, including the stronger field-level helper used here.
-/

open MvPolynomial JacobianConjecture
open Arxiv.«math.0608009»

namespace OpenProofs.Arxiv.«math.0608009»

variable {K : Type*} [Field K] [CharZero K]

theorem poisson_conjecture.variants.dimension_three : ¬ PoissonConjectureFor K 3 := by
  exact pc3Counterexample

end OpenProofs.Arxiv.«math.0608009»
