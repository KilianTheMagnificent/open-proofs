import FormalConjectures.ErdosProblems.«120»
import OpenProofs.Lib.FiniteAffineCopies

/-!
# `Erdos120.erdos_120.variants.finite_set`

Upstream: `Erdos120.erdos_120.variants.finite_set` (category research solved), `FormalConjectures/ErdosProblems/120.lean` line 55.
Proof idea: choose a compact subset of positive measure. Continuity of
translation makes the total measure lost under finitely many small shifts
smaller than its measure. A point surviving all shifts supplies a translated
nonzero scaling of the finite set inside the original measurable set.
-/

open Set MeasureTheory
open Erdos120

namespace OpenProofs.Erdos120

theorem erdos_120.variants.finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A := by
  exact OpenProofs.Lib.FiniteAffineCopies.finite_set_finite_not_for h

end OpenProofs.Erdos120
