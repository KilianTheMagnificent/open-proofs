import FormalConjectures.ErdosProblems.«270»
import OpenProofs.Lib.FactorialRatioSeries

/-!
# `Erdos270.erdos_270.variants.linear`

Upstream: `Erdos270.erdos_270.variants.linear` (category research solved), `FormalConjectures/ErdosProblems/270.lean` line 92.
Proof idea: The integer denominators D(n)=(2n)!/n! satisfy
D(n+1)=(4n+2)D(n), so all earlier denominators divide the current one.
A geometric comparison bounds the scaled positive tail by 2/(4n+2).
Rationality would make these tails integers after multiplication by a fixed
denominator; choosing n large makes such a positive integer smaller than one.
-/

open Filter
open Erdos270

namespace OpenProofs.Erdos270

theorem erdos_270.variants.linear : Irrational (series id) := by
  exact OpenProofs.Lib.FactorialRatioSeries.fr_linear_irrational

end OpenProofs.Erdos270
