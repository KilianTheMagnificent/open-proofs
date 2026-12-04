import FormalConjectures.ErdosProblems.«627»
import OpenProofs.Results.Erdos.P627_erdos_627_variants_lower
import OpenProofs.Results.Erdos.P627_erdos_627_variants_upper

/-!
# `Erdos627.erdos_627.variants.limit_bounds`

Upstream: `Erdos627.erdos_627.variants.limit_bounds` (category research solved),
`FormalConjectures/ErdosProblems/627.lean` line 107.
Proof idea: Immediate corollary of `OpenProofs.Erdos627.erdos_627.variants.lower` and
`OpenProofs.Erdos627.erdos_627.variants.upper`: dividing by `n / (log₂ n)^2 > 0` (for `n ≥ 2`)
gives `1 / 4 - ε ≤ q(n) ≤ 4 + ε` eventually for every `ε > 0`, so `1 / 4 ≤ L ≤ 4` by
`ge_of_tendsto` and `le_of_tendsto`.
-/

open Filter SimpleGraph
open scoped Topology Asymptotics
open Erdos627

namespace OpenProofs.Erdos627

theorem erdos_627.variants.limit_bounds :
    ∀ L : ℝ, Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 L) → 1 / 4 ≤ L ∧ L ≤ 4 := by
  intro L hL
  have hg_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) / Real.logb 2 n ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn_gt1
    exact div_pos (by linarith) (sq_pos_of_pos hlog_pos)
  constructor
  · by_contra hlt
    push Not at hlt
    let ε : ℝ := (1 / 4 - L) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev : ∀ᶠ n : ℕ in atTop,
        1 / 4 - ε ≤ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2) := by
      filter_upwards [OpenProofs.Erdos627.erdos_627.variants.lower ε hε, hg_pos] with n hln hg
      exact (le_div_iff₀ hg).mpr hln
    have hle := ge_of_tendsto hL hev
    dsimp only [ε] at hle
    linarith
  · by_contra hgt
    push Not at hgt
    let ε : ℝ := (L - 4) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev : ∀ᶠ n : ℕ in atTop,
        maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2) ≤ 4 + ε := by
      filter_upwards [OpenProofs.Erdos627.erdos_627.variants.upper ε hε, hg_pos] with n hun hg
      exact (div_le_iff₀ hg).mpr hun
    have hle := le_of_tendsto hL hev
    dsimp only [ε] at hle
    linarith

end OpenProofs.Erdos627
