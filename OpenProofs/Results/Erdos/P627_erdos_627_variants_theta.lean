import FormalConjectures.ErdosProblems.«627»
import OpenProofs.Results.Erdos.P627_erdos_627_variants_lower
import OpenProofs.Results.Erdos.P627_erdos_627_variants_upper

/-!
# `Erdos627.erdos_627.variants.theta`

Upstream: `Erdos627.erdos_627.variants.theta` (category research solved),
`FormalConjectures/ErdosProblems/627.lean` line 75.
Proof idea: Immediate corollary of `OpenProofs.Erdos627.erdos_627.variants.lower` (with `ε = 1 / 8`,
giving `f(n) ≥ (1 / 8) n / (log₂ n)^2`) and `OpenProofs.Erdos627.erdos_627.variants.upper` (with
`ε = 1`, giving `f(n) ≤ 5 n / (log₂ n)^2`) for all sufficiently large `n ≥ 2`.
-/

open Filter SimpleGraph
open scoped Topology Asymptotics
open Erdos627

namespace OpenProofs.Erdos627

theorem erdos_627.variants.theta :
    (fun n : ℕ ↦ maxChromaticCliqueRatio n) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 n ^ 2) := by
  have hlow := OpenProofs.Erdos627.erdos_627.variants.lower (1 / 8 : ℝ) (by norm_num)
  have hup := OpenProofs.Erdos627.erdos_627.variants.upper (1 : ℝ) (by norm_num)
  have hge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨5, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨8, ?_⟩⟩
  · filter_upwards [hlow, hup, hge2] with n hln hun _
    have hg_nn : 0 ≤ (n : ℝ) / Real.logb 2 n ^ 2 :=
      div_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    have hf_nn : 0 ≤ maxChromaticCliqueRatio n := by linarith
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg hg_nn]
    linarith
  · filter_upwards [hlow, hge2] with n hln _
    have hg_nn : 0 ≤ (n : ℝ) / Real.logb 2 n ^ 2 :=
      div_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    have hf_nn : 0 ≤ maxChromaticCliqueRatio n := by linarith
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg hg_nn]
    linarith

end OpenProofs.Erdos627
