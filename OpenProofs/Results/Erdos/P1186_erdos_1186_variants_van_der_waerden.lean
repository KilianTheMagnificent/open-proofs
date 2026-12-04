import FormalConjectures.ErdosProblems.«1186»
import OpenProofs.Lib.ProgressionLowerBounds

/-!
# `Erdos1186.erdos_1186.variants.van_der_waerden`

Upstream: `Erdos1186.erdos_1186.variants.van_der_waerden` (category research solved), `FormalConjectures/ErdosProblems/1186.lean` line 101.
Proof idea: extract a finite interval length W from Hales-Jewett. Apply it
to a rectangle of translated and scaled intervals. Each short progression can
account for at most W² such occurrences, giving at least n²/(16W³)
monochromatic progressions for n sufficiently large. Pass this positive bound
to the minimum and then to its normalized lower limit.
-/

open Filter Asymptotics
open Erdos1186

namespace OpenProofs.Erdos1186

theorem erdos_1186.variants.van_der_waerden (k : ℕ) (hk : 2 ≤ k) : 0 < δ k := by
  exact OpenProofs.Lib.ProgressionLowerBounds.ap_vdw_density k hk

end OpenProofs.Erdos1186
