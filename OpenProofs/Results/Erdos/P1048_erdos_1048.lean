import FormalConjectures.ErdosProblems.«1048»
import OpenProofs.Results.Erdos.P1048_erdos_1048_variants_pommerenke_diam_tendsto_zero

/-!
# `Erdos1048.erdos_1048`

Upstream: `Erdos1048.erdos_1048` (category research solved), `FormalConjectures/ErdosProblems/1048.lean` line 55.
Proof idea: Take `r = 3 / 2` and `ε = 1 / 2 = 2 - r`. By `erdos_1048.variants.pommerenke_diam_tendsto_zero`, for a sufficiently large `n ≥ 1`, every connected component of `levelSet f` for `f = X ^ n - C ((3 / 2 : ℂ) ^ n)` has extended diameter strictly less than `ENNReal.ofReal (1 / 2)`. Since `f` is monic of degree `n ≥ 1` with all roots of norm `3 / 2 ≤ r`, and `openLevelSet f ⊆ levelSet f`, every connected component of `openLevelSet f` is contained in a connected component of `levelSet f` and therefore also has extended diameter strictly less than `ENNReal.ofReal (2 - r)`, contradicting the universal statement.
-/

open Polynomial Erdos1043
open Erdos1048

namespace OpenProofs.Erdos1048

theorem erdos_1048 :
    ¬ ∀ (r : ℝ) (f : ℂ[X]), 0 < r → r < 2 → f.Monic → f.degree ≥ 1 → (∀ z ∈ f.roots, ‖z‖ ≤ r) →
      ∃ z ∈ openLevelSet f, ENNReal.ofReal (2 - r) <
        Metric.ediam (connectedComponentIn (openLevelSet f) z) := by
  intro hall
  have hev := OpenProofs.Erdos1048.erdos_1048.variants.pommerenke_diam_tendsto_zero
    (3 / 2) (by norm_num) (1 / 2) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let n : ℕ := max N 1
  have hnN : N ≤ n := le_max_left N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  let f : ℂ[X] := (X : ℂ[X]) ^ n - C (((3 / 2 : ℝ) : ℂ) ^ n)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hf_deg : f.degree ≥ 1 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega) _]
    exact_mod_cast hn1
  have hf_roots : ∀ z ∈ f.roots, ‖z‖ ≤ (3 / 2 : ℝ) := by
    intro z hz
    have hne : f ≠ 0 := hf_monic.ne_zero
    have hev0 : f.eval z = 0 := (Polynomial.mem_roots hne).mp hz
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hev0
    have hnorm_pow : ‖z‖ ^ n = (3 / 2 : ℝ) ^ n := by
      have h := congrArg norm hev0
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h
      exact h
    by_contra hgt
    push Not at hgt
    have hlt : (3 / 2 : ℝ) ^ n < ‖z‖ ^ n := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    linarith
  obtain ⟨z, hz_open, hdiam_gt⟩ := hall (3 / 2) f (by norm_num) (by norm_num) hf_monic hf_deg hf_roots
  have hsub : openLevelSet f ⊆ levelSet f := fun w hw =>
    show ‖f.eval w‖ ≤ 1 from le_of_lt (show ‖f.eval w‖ < 1 from hw)
  have hz_closed : z ∈ levelSet f := hsub hz_open
  have hcc_sub : connectedComponentIn (openLevelSet f) z ⊆ connectedComponentIn (levelSet f) z :=
    connectedComponentIn_mono z hsub
  have hdiam_le : Metric.ediam (connectedComponentIn (openLevelSet f) z) ≤
      Metric.ediam (connectedComponentIn (levelSet f) z) :=
    Metric.ediam_mono hcc_sub
  have hdiam_lt : Metric.ediam (connectedComponentIn (levelSet f) z) < ENNReal.ofReal (1 / 2) :=
    hN n hnN f rfl z hz_closed
  have h2r : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
  rw [h2r] at hdiam_gt
  exact not_lt_of_ge hdiam_le (lt_trans hdiam_lt hdiam_gt)

end OpenProofs.Erdos1048
