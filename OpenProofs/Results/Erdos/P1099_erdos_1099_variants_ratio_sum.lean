import FormalConjectures.ErdosProblems.«1099»
import OpenProofs.Lib.VoseDivisors
import OpenProofs.Lib.DivisorRatioSum

/-!
# `Erdos1099.erdos_1099.variants.ratio_sum`

Upstream: `Erdos1099.erdos_1099.variants.ratio_sum` (category research solved), `FormalConjectures/ErdosProblems/1099.lean` line 90.
Proof idea: each relative gap has logarithmic excess at most its square.
The logarithms telescope across the divisor sequence, so the ratio excess
is bounded by h at exponent two. Apply Vose's cofinal bounded-energy sequence.
-/

open Filter
open Erdos1099
open OpenProofs.Lib.DivisorEnergy

namespace OpenProofs.Erdos1099

theorem erdos_1099.variants.ratio_sum : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
    ∑ i : Fin (n.divisors.card - 1), ((Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ C := by
  refine ⟨globalRelativeBound 2,?_⟩
  apply frequently_le_of_cofinal_sequence
    (voseNumber_tendsto_atTop.comp (tendsto_add_atTop_nat 3))
  intro k
  apply (OpenProofs.Lib.DivisorRatioSum.excess_le_h2 _).trans
  rw [← hAlpha_eq_upstream]
  exact hAlpha_voseNumber_le_globalRelativeBound (by norm_num) (by dsimp; omega)

end OpenProofs.Erdos1099
