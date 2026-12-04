import FormalConjectures.ErdosProblems.«1026»
import OpenProofs.Lib.WeightedMonotone

/-!
# `Erdos1026.erdos_1026.variants.weighted_erdos_szekeres`

Upstream: `Erdos1026.erdos_1026.variants.weighted_erdos_szekeres` (category research solved), `FormalConjectures/ErdosProblems/1026.lean` line 137.
Proof idea: the square-packing estimate bounds the largest weighted monotone subsequence below by the total weight divided by the square root of the number of terms. Specializing to k squared terms and total weight one gives the exact bound.
-/

open Filter
open Erdos1026

namespace OpenProofs.Erdos1026

theorem erdos_1026.variants.weighted_erdos_szekeres (k : ℕ) (hk : 0 < k) (x : Fin (k ^ 2) → ℝ)
    (hx : Function.Injective x) (hx' : ∀ i, 0 < x i) (hsum : (∑ i, x i) = 1) :
    ∃ S ∈ monotonicSubsequenceSums x, 1 / (k : ℝ) ≤ S := by
  obtain ⟨I, hI, hbound⟩ := OpenProofs.Lib.WeightedMonotone.weighted_subsequence
    (pow_pos hk 2) x x hx (fun i => (hx' i).le)
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]
  refine ⟨I.sum x, ⟨I, hI, rfl⟩, ?_⟩
  simpa only [hsum, hsqrt] using hbound

end OpenProofs.Erdos1026
