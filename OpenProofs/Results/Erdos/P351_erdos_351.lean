import FormalConjectures.ErdosProblems.«351»
import OpenProofs.Lib.PolynomialStrongCompletenessBridge

/-!
# `Erdos351.erdos_351`

Upstream: `Erdos351.erdos_351` (category research solved), `FormalConjectures/ErdosProblems/351.lean` line 57.
Proof idea: Apply the licensed polynomial Egyptian-sum strong-completeness
corollary for positive leading coefficient, after identifying its image set
and finite-exclusion condition with the current upstream definitions.
The corollary scales the polynomial to an integer-valued fixed-divisor-free
polynomial and applies the checked representation theorem in each residue class.
-/

open Polynomial
open Erdos351

namespace OpenProofs.Erdos351

theorem erdos_351 :
    ∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff → HasCompleteImage P := by
  intro P _hdegree hleading
  exact OpenProofs.Lib.PolynomialStrongCompletenessBridge.pe_complete_image P hleading

end OpenProofs.Erdos351
