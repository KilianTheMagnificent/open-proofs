import FormalConjectures.ErdosProblems.«967»
import OpenProofs.Results.Erdos.P967_erdos_967_variants_yip

/-!
# `Erdos967.erdos_967`

Upstream: `Erdos967.erdos_967` (category research solved), `FormalConjectures/ErdosProblems/967.lean` line 54.
Proof idea: Immediate corollary of `OpenProofs.Erdos967.erdos_967.variants.yip` applied at
`t = 1 ≠ 0`, which yields a strictly increasing sequence `1 < a 0 < a 1 < ...` with
`∑ 1 / a k < ∞` and `1 + ∑' k, summand 1 (a k) = 0`.
-/

open Filter
open scoped Topology
open Erdos967

namespace OpenProofs.Erdos967

theorem erdos_967 :
    ¬ ∀ a : ℕ → ℕ, StrictMono a → 1 < a 0 → Summable (fun k : ℕ => 1 / (a k : ℝ)) →
      ∀ t : ℝ, 1 + (∑' k, summand t (a k)) ≠ 0 := by
  intro h
  obtain ⟨a, ha_strict, ha0, ha_sum, hzero⟩ :=
    OpenProofs.Erdos967.erdos_967.variants.yip 1 one_ne_zero
  exact h a ha_strict ha0 ha_sum 1 hzero

end OpenProofs.Erdos967
