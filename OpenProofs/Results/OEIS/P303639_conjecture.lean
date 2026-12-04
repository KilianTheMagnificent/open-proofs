import FormalConjectures.OEIS.«303639»
import OpenProofs.Results.OEIS.P303639_conjecture_counterexample

/-!
# `OeisA303639.conjecture`

Upstream: `OeisA303639.conjecture` (category research solved), `FormalConjectures/OEIS/303639.lean` line 95.
Proof idea: Immediate from the verified counterexample `OpenProofs.OeisA303639.conjecture.counterexample`,
which establishes `¬ A 800322180`, while `1 < 800322180`.
-/

open OeisA303639

namespace OpenProofs.OeisA303639

theorem conjecture : ¬ ∀ n : ℕ, 1 < n → A n := by
  intro h
  exact OpenProofs.OeisA303639.conjecture.counterexample (h 800322180 (by norm_num))

end OpenProofs.OeisA303639
