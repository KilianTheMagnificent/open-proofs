import FormalConjectures.ErdosProblems.«1046»
import OpenProofs.Results.Erdos.P1046_erdos_1046_variants_centroid

/-!
# `Erdos1046.erdos_1046`

Upstream: `Erdos1046.erdos_1046` (category research solved), `FormalConjectures/ErdosProblems/1046.lean` line 67.
Proof idea: Immediate corollary of Pommerenke's stronger centroid theorem `erdos_1046.variants.centroid`, taking the disk center to be the root centroid `f.roots.sum / f.natDegree`.
-/

open Polynomial Metric
open Erdos1046

namespace OpenProofs.Erdos1046

theorem erdos_1046 : ∀ f : ℂ[X], f.Monic → IsConnected (lemniscate f) →
    ∃ c : ℂ, lemniscate f ⊆ ball c 2 := by
  intro f hf hconn
  exact ⟨f.roots.sum / f.natDegree,
    OpenProofs.Erdos1046.erdos_1046.variants.centroid f hf hconn⟩

end OpenProofs.Erdos1046
