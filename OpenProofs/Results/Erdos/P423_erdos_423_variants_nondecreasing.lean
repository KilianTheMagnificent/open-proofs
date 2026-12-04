import FormalConjectures.ErdosProblems.«423»

/-!
# `Erdos423.erdos_423.variants.nondecreasing`

Upstream: `Erdos423.erdos_423.variants.nondecreasing` (category research solved), `FormalConjectures/ErdosProblems/423.lean` line 119.
Proof idea: Any Hofstadter sequence is strictly increasing from index `1` onward (`IsHofstadterSeq.lt_iff_lt`),
so `a k + 1 ≤ a (k + 1)` for every `k ≥ 1`. Consequently `a k - k ≤ a (k + 1) - (k + 1)` at each step,
and induction on `m ≥ n` yields `a n - n ≤ a m - m`.
-/

open Finset BigOperators Filter Asymptotics
open Erdos423

namespace OpenProofs.Erdos423

theorem erdos_423.variants.nondecreasing :
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ n m : ℕ, 1 ≤ n → n ≤ m → a n - n ≤ a m - m := by
  intro a ha n m hn hnm
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hlt : a k < a (k + 1) :=
      (IsHofstadterSeq.lt_iff_lt ha (by omega) (by omega)).mpr (by omega)
    omega

end OpenProofs.Erdos423
