import FormalConjectures.Wikipedia.VizingConjecture
import OpenProofs.Results.Wikipedia.VizingConjecture_vizing_conjecture_variants_suen_tarr

/-!
# `VizingConjecture.vizing_conjecture.variants.clark_suen`

Upstream: `VizingConjecture.vizing_conjecture.variants.clark_suen` (category research solved), `FormalConjectures/Wikipedia/VizingConjecture.lean` line 65.
Proof idea: Immediate consequence of the stronger Suen–Tarr inequality (`γ(G) · γ(H) + min(γ(G), γ(H)) ≤ 2 · γ(G □ H)`), proved in `OpenProofs.Results.Wikipedia.VizingConjecture_vizing_conjecture_variants_suen_tarr`, since `min(γ(G), γ(H)) ≥ 0`.
-/

open SimpleGraph
open VizingConjecture

namespace OpenProofs.VizingConjecture

theorem vizing_conjecture.variants.clark_suen
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    G.dominationNumber * H.dominationNumber ≤ 2 * (G □ H).dominationNumber := by
  have h := OpenProofs.VizingConjecture.vizing_conjecture.variants.suen_tarr G H
  omega

end OpenProofs.VizingConjecture
