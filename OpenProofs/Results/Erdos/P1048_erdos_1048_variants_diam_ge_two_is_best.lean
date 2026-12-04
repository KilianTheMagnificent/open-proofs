import FormalConjectures.ErdosProblems.«1048»

/-!
# `Erdos1048.erdos_1048.variants.diam_ge_two_is_best`

Upstream: `Erdos1048.erdos_1048.variants.diam_ge_two_is_best` (category research solved), `FormalConjectures/ErdosProblems/1048.lean` line 110.
Proof idea: For `n ≥ 1`, `‖z ^ n‖ ≤ 1` if and only if `‖z‖ ≤ 1`, so the level set `{z : ℂ | ‖(X ^ n).eval z‖ ≤ 1}` is the closed unit disk `Metric.closedBall (0 : ℂ) 1`. Since the closed unit disk is convex, it is connected and contains `0`, so its connected component containing `0` is the whole closed unit disk. Every two points `x, y` in the closed unit disk satisfy `dist x y ≤ ‖x‖ + ‖y‖ ≤ 2`, while `1` and `-1` lie in the disk at distance `2`, so its extended diameter is `2`.
-/

open Polynomial Erdos1043
open Erdos1048

namespace OpenProofs.Erdos1048

theorem erdos_1048.variants.diam_ge_two_is_best (n : ℕ) (hn : 1 ≤ n) :
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2 := by
  change Metric.ediam (connectedComponentIn {z : ℂ | ‖((X : ℂ[X]) ^ n).eval z‖ ≤ 1} 0) = 2
  have hset : {z : ℂ | ‖((X : ℂ[X]) ^ n).eval z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_setOf_eq, Polynomial.eval_pow, Polynomial.eval_X, norm_pow,
      Metric.mem_closedBall, dist_zero_right]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      have hgt : (1 : ℝ) < ‖z‖ ^ n := one_lt_pow₀ hlt (by omega)
      linarith
    · intro h
      exact pow_le_one₀ hnn h
  rw [hset]
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hcc : connectedComponentIn (Metric.closedBall (0 : ℂ) 1) 0 = Metric.closedBall (0 : ℂ) 1 :=
    Set.Subset.antisymm (connectedComponentIn_subset _ _)
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn h0 Set.Subset.rfl)
  rw [hcc]
  apply le_antisymm
  · rw [Metric.ediam_le_iff]
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [edist_dist]
    have hdist : dist x y ≤ 2 := by
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ 1 + 1 := add_le_add hx hy
        _ = 2 := by norm_num
    calc ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hdist
      _ = 2 := by norm_num
  · have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hm1 : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hed : edist (1 : ℂ) (-1 : ℂ) = 2 := by
      rw [edist_dist, dist_eq_norm]
      have hnorm : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
        rw [sub_neg_eq_add, show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
        norm_num
      rw [hnorm]
      norm_num
    rw [← hed]
    exact Metric.edist_le_ediam_of_mem h1 hm1

end OpenProofs.Erdos1048
