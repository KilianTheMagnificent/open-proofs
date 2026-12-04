import FormalConjectures.ErdosProblems.«1022»
import OpenProofs.Results.Erdos.P1022_erdos_1022_variants_lt_two

/-!
# `Erdos1022.erdos_1022`

Upstream: `Erdos1022.erdos_1022` (category research solved), `FormalConjectures/ErdosProblems/1022.lean` line 59.
Proof idea: every admissible constant is strictly less than two by the finite counterexample. A sequence tending to infinity is eventually at least two, contradicting that uniform bound.
-/

open Erdos1022

namespace OpenProofs.Erdos1022

theorem erdos_1022 :
    ¬ ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop Filter.atTop ∧
      ∀ t : ℕ, SparseImpliesPropertyB t (c t) := by
  rintro ⟨c, hc, hsp⟩
  obtain ⟨t, ht⟩ := (hc.eventually (Filter.eventually_ge_atTop (2 : ℝ))).exists
  exact (not_lt_of_ge ht) (erdos_1022.variants.lt_two t (c t) (hsp t))

end OpenProofs.Erdos1022
