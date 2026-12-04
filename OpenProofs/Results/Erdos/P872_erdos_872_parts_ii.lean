import FormalConjectures.ErdosProblems.«872»
import OpenProofs.Results.Erdos.P872_erdos_872_parts_i_false

/-!
# Proof of `Erdos872.erdos_872.parts.ii`

Specializing the proposed bound at `ε = 1 / 2` gives an eventual lower bound of `n / 4`,
which contradicts the negation of part (i).
-/

namespace OpenProofs.Erdos872

open Filter

theorem erdos_872.parts.ii :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (_root_.Erdos872.L n : ℝ) ≥ (1 - ε) * n / 2 := by
  intro h
  apply erdos_872.parts.i_false
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [h (1 / 2) (by norm_num)] with n hn
  linarith

end OpenProofs.Erdos872
