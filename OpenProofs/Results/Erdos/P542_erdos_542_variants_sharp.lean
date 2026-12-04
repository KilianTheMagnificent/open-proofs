import FormalConjectures.ErdosProblems.«542»

/-!
# `Erdos542.erdos_542.variants.sharp`

Upstream: `Erdos542.erdos_542.variants.sharp` (category research solved), `FormalConjectures/ErdosProblems/542.lean` line 68.
Proof idea: Direct finite verification that `{2, 3, 5} ⊆ {1, ..., 5}`, pairwise `lcm`s `{6, 10, 15}`
are all `> 5`, and `1/2 + 1/3 + 1/5 = 31/30`.
-/

open Filter Real
open Erdos542

namespace OpenProofs.Erdos542

theorem erdos_542.variants.sharp :
    IsLcmFree 5 {2, 3, 5} ∧ ∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / a = 31 / 30 := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | decide
  · norm_num

end OpenProofs.Erdos542
