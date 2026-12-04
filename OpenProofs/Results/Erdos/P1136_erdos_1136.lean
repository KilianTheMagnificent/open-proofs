import FormalConjectures.ErdosProblems.«1136»
import OpenProofs.Results.Erdos.P1136_erdos_1136_variants_mueller

/-!
# `Erdos1136.erdos_1136`

Upstream: `Erdos1136.erdos_1136` (category research solved), `FormalConjectures/ErdosProblems/1136.lean` line 52.
Proof idea: Immediate corollary of `OpenProofs.Erdos1136.erdos_1136.variants.mueller`: `muellerSet`
avoids sums equal to powers of `2` and has natural density `1 / 2`, so eventually its partial
density is at least `5 / 12`, giving `1 / 3 < 5 / 12 ≤ muellerSet.lowerDensity`.
-/

open Erdos1136 Filter
open scoped Topology

namespace OpenProofs.Erdos1136

theorem erdos_1136 :
    ∃ A : Set ℕ, (1 / 3 : ℝ) < A.lowerDensity ∧ AvoidsPowersOfTwo A := by
  obtain ⟨hav, hdens⟩ := OpenProofs.Erdos1136.erdos_1136.variants.mueller
  refine ⟨muellerSet, ?_, hav⟩
  have hev : ∀ᶠ b : ℕ in atTop, (5 / 12 : ℝ) ≤ muellerSet.partialDensity Set.univ b := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdens (1 / 12) (by norm_num)
    refine eventually_atTop.mpr ⟨N, fun b hb => ?_⟩
    have hd := hN b hb
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hbdd : BddAbove {a : ℝ | ∀ᶠ b : ℕ in atTop, a ≤ muellerSet.partialDensity Set.univ b} := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ha
    exact (hN N le_rfl).trans (Set.partialDensity_le_one muellerSet Set.univ N)
  have hge : (5 / 12 : ℝ) ≤ muellerSet.lowerDensity := by
    rw [Set.lowerDensity, Filter.liminf_eq]
    exact le_csSup hbdd hev
  linarith

end OpenProofs.Erdos1136
