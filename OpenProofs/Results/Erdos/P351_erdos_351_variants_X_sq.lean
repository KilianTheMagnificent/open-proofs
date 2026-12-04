import FormalConjectures.ErdosProblems.«351»
import OpenProofs.Lib.PolynomialStrongCompletenessBridge

/-!
# `Erdos351.erdos_351.variants.X_sq`

Upstream: `Erdos351.erdos_351.variants.X_sq` (category research solved), `FormalConjectures/ErdosProblems/351.lean` line 78.
Proof idea: Specialize the checked positive-leading polynomial strong-completeness
corollary to X squared. Its leading coefficient is one. The licensed source
and adaptation are documented in OpenProofs/Lib/P283Imported/README.md.
-/

open Polynomial
open Erdos351

namespace OpenProofs.Erdos351

theorem erdos_351.variants.X_sq : HasCompleteImage (X ^ 2) := by
  exact OpenProofs.Lib.PolynomialStrongCompletenessBridge.pe_complete_image _ (by simp)

end OpenProofs.Erdos351
