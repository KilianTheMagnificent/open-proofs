import FormalConjectures.ErdosProblems.«751»
import OpenProofs.Results.Erdos.P751_erdos_751_parts_i

/-!
# `Erdos751.erdos_751.parts.ii`

Upstream: `Erdos751.erdos_751.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/751.lean` line 65.
Proof idea: Immediate corollary of `erdos_751.parts.i` by specializing the girth bound to `g = 0`.
-/

open Erdos751

namespace OpenProofs.Erdos751

theorem erdos_751.parts.ii :
    ¬ ∀ k g : ℕ, ∃ (V : Type) (G : SimpleGraph V), G.chromaticNumber = 4 ∧ g ≤ G.girth ∧
      ∀ m ∈ G.cycleLengths, ∀ m' ∈ G.cycleLengths, m < m' → m + k ≤ m' := by
  intro h
  refine OpenProofs.Erdos751.erdos_751.parts.i fun k => ?_
  obtain ⟨V, G, hchi, _, hgap⟩ := h k 0
  exact ⟨V, G, hchi, hgap⟩

end OpenProofs.Erdos751
