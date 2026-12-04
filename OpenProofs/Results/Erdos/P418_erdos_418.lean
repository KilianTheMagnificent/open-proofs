import FormalConjectures.ErdosProblems.«418»
import OpenProofs.Results.Erdos.P418_erdos_418_variants_soln

/-!
# `Erdos418.erdos_418`

Upstream: `Erdos418.erdos_418` (category research solved), `FormalConjectures/ErdosProblems/418.lean` line 58.
Proof idea: By `OpenProofs.Erdos418.erdos_418.variants.soln` (Browkin–Schinzel 1995), the infinite set `{ 2 ^ (k + 1) * 509203 | k : ℕ }` is contained in `{ (n - n.totient : ℕ) | n }ᶜ`, so the set of non-cototients is infinite.
-/

open scoped ArithmeticFunction.sigma
open Erdos418

namespace OpenProofs.Erdos418

theorem erdos_418 : { (n - n.totient : ℕ) | n }ᶜ.Infinite := by
  have hsub : { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ :=
    erdos_418.variants.soln
  have hinj : Function.Injective (fun k : ℕ => 2 ^ (k + 1) * 509203) := by
    intro a b hab
    have hpow : 2 ^ (a + 1) = 2 ^ (b + 1) := Nat.eq_of_mul_eq_mul_right (by norm_num) hab
    have hsucc : a + 1 = b + 1 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow
    omega
  exact (Set.infinite_range_of_injective hinj).mono hsub

end OpenProofs.Erdos418
