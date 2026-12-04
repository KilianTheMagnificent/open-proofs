import FormalConjectures.ErdosProblems.«345»
import OpenProofs.Lib.PowerCompleteness

/-!
# `Erdos345.kthPowers_isAddComplete`

Upstream: `Erdos345.kthPowers_isAddComplete` (category research solved), `FormalConjectures/ErdosProblems/345.lean` line 62.
Proof idea: Apply the checked polynomial Egyptian-sum result to X^k. This
polynomial is integer-valued, has positive leading coefficient, and has no
nontrivial fixed divisor since its value at one is one. The resulting distinct
positive arguments yield distinct k-th powers and represent every sufficiently
large integer. The underlying licensed source is documented in
OpenProofs/Lib/P283Imported/README.md.
-/

open IsAddComplete
open Erdos345

namespace OpenProofs.Erdos345

theorem kthPowers_isAddComplete : ∀ k : ℕ, 0 < k → IsAddComplete (kthPowers k) := by
  exact OpenProofs.Lib.PowerCompleteness.pc_powers

end OpenProofs.Erdos345
