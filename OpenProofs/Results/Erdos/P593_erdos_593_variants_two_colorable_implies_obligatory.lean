import FormalConjectures.ErdosProblems.«593»
import OpenProofs.Results.Erdos.P593_erdos_593_variants_common_pair_not_obligatory

/-!
# `Erdos593.erdos_593.variants.two_colorable_implies_obligatory`

Upstream: `Erdos593.erdos_593.variants.two_colorable_implies_obligatory` (category research solved), `FormalConjectures/ErdosProblems/593.lean` line 93.
Proof idea: Instantiate the universal claim at `commonPair : UniformHypergraph (Fin 4) 3`, which is
2-colorable (`Erdos593.erdos_593.variants.commonPair_isTwoColorable`) yet not obligatory
(`OpenProofs.Erdos593.erdos_593.variants.common_pair_not_obligatory`).
-/

open Cardinal Set SimpleGraph
open Erdos593

namespace OpenProofs.Erdos593

theorem erdos_593.variants.two_colorable_implies_obligatory :
    ¬ ∀ (W : Type) [Fintype W] (F : UniformHypergraph W 3),
      F.IsNColorable 2 → F.IsObligatory := fun h =>
  OpenProofs.Erdos593.erdos_593.variants.common_pair_not_obligatory
    (h (Fin 4) commonPair Erdos593.erdos_593.variants.commonPair_isTwoColorable)

end OpenProofs.Erdos593
