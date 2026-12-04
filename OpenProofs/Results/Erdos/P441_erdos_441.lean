import FormalConjectures.ErdosProblems.«441»

/-!
# `Erdos441.erdos_441`

Upstream: `Erdos441.erdos_441` (category research solved), `FormalConjectures/ErdosProblems/441.lean` line 90.
Proof idea: At `N = 12`, `erdosConstruction 12 = {1, 2, 4}` has cardinality `3`, whereas the
5-element subset `A = {1, 2, 3, 4, 6} ⊆ {1, …, 12}` satisfies `lcm(a, b) ≤ 12` for all `a, b ∈ A`,
giving `g 12 ≥ 5 > 3 = (erdosConstruction 12).card`.
-/

open Filter Asymptotics
open Erdos441

namespace OpenProofs.Erdos441

theorem erdos_441 :
    ¬ ∀ N : ℕ, 1 ≤ N → g N = (erdosConstruction N).card := by
  intro hall
  have h12 : g 12 = (erdosConstruction 12).card := hall 12 (by norm_num)
  have hcard_erdos : (erdosConstruction 12).card = 3 := by decide
  let A : Finset ℕ := {1, 2, 3, 4, 6}
  have hA_sub : A ⊆ Finset.Icc 1 12 := by decide
  have hA_lcm : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ 12 := by decide
  have hA_card : A.card = 5 := by decide
  have hge5 : 5 ≤ g 12 := by
    unfold g
    refine le_csSup ?_ ⟨A, hA_sub, hA_lcm, hA_card⟩
    refine ⟨12, ?_⟩
    rintro k ⟨B, hBsub, _, rfl⟩
    exact (Finset.card_le_card hBsub).trans (by simp)
  omega

end OpenProofs.Erdos441
