import FormalConjectures.ErdosProblems.«261»
import OpenProofs.Results.Erdos.P261_erdos_261_variants_borwein_loring_property

/-!
# `Erdos261.erdos_261.parts.i`

Upstream: `Erdos261.erdos_261.parts.i` (category research solved), `FormalConjectures/ErdosProblems/261.lean` line 76.
Proof idea: By the Borwein-Loring construction (`erdos_261.variants.borwein_loring_property`),
every integer of the form `g k = 2 ^ (k + 3) - (k + 2) - 2` (`k : ℕ`) is positive and satisfies
`Erdos261Prop (g k)`. Since `g` is strictly increasing (hence injective), the set of positive
integers satisfying `Erdos261Prop` is infinite.
-/

open scoped Cardinal
open Erdos261

namespace OpenProofs.Erdos261

theorem erdos_261.parts.i : {n : ℕ | 0 < n ∧ Erdos261Prop n}.Infinite := by
  let g : ℕ → ℕ := fun k => 2 ^ (k + 3) - (k + 2) - 2
  have hmono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    dsimp only [g]
    have h1 : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
    have h3 : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; ring
    omega
  refine Set.infinite_of_injective_forall_mem hmono.injective fun k => ?_
  refine ⟨?_, erdos_261.variants.borwein_loring_property (k + 2) (by omega)⟩
  dsimp only [g]
  have h1 : k + 2 < 2 ^ (k + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ]; ring
  omega

end OpenProofs.Erdos261
