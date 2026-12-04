import FormalConjectures.ErdosProblems.«1099»
import OpenProofs.Lib.VoseDivisors

/-!
# `Erdos1099.erdos_1099`

Upstream: `Erdos1099.erdos_1099` (category research solved), `FormalConjectures/ErdosProblems/1099.lean` line 65.
Proof idea: Vose's explicit cofinal sequence admits divisor chains with
uniformly bounded relative-gap energy. Refinement bounds the full divisor
statistic; the proved enumeration bridge transfers it to the upstream definition.
Adapted construction and attribution: docs/divisor-energy-port.md.
-/

open Filter
open Erdos1099
open OpenProofs.Lib.DivisorEnergy

namespace OpenProofs.Erdos1099

theorem erdos_1099 :
    ∀ α : ℝ, 1 < α → ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, h α n ≤ C := by
  intro α hα
  refine ⟨globalRelativeBound α, ?_⟩
  apply frequently_le_of_cofinal_sequence
    (voseNumber_tendsto_atTop.comp (tendsto_add_atTop_nat 3))
  intro k
  rw [← hAlpha_eq_upstream]
  exact hAlpha_voseNumber_le_globalRelativeBound hα (by dsimp; omega)

end OpenProofs.Erdos1099
