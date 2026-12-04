import FormalConjectures.ErdosProblems.«652»

/-!
# `Erdos652.erdos_652.variants.first`

Upstream: `Erdos652.erdos_652.variants.first` (category research solved), `FormalConjectures/ErdosProblems/652.lean` line 75.
Proof idea: Place `p₀ = (0, 0)` together with `n - 1` distinct points
`q k = (k / n, √(1 - (k / n)²))` (`0 ≤ k < n - 1`) on the upper unit semicircle. Every `q k` has
distance `1` from `p₀`, the first coordinates `k / n` are pairwise distinct, and `p₀` is distinct
from every `q k`, so `points = insert p₀ (image q (range (n - 1)))` has cardinality `n` and
`distinctDistancesFrom points p₀ = 1`.
-/

open Filter
open scoped EuclideanGeometry
open Erdos652

namespace OpenProofs.Erdos652

/-- Construct a point `(x, y)` in `ℝ²`. -/
def erdos652_pt (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

theorem erdos652_pt_zero (x y : ℝ) : erdos652_pt x y 0 = x := rfl

theorem erdos652_pt_one (x y : ℝ) : erdos652_pt x y 1 = y := rfl

theorem erdos652_dist_sq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem erdos_652.variants.first (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset ℝ², points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 := by
  classical
  let p₀ : ℝ² := erdos652_pt 0 0
  let q : ℕ → ℝ² := fun k =>
    let x : ℝ := (k : ℝ) / (n : ℝ)
    erdos652_pt x (Real.sqrt (1 - x ^ 2))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist : ∀ k : ℕ, k < n - 1 → dist (q k) p₀ = 1 := by
    intro k hk
    have hk_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    have hx_nn : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
    have hx_lt : (k : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hk_lt
    have hsub_nn : 0 ≤ 1 - ((k : ℝ) / (n : ℝ)) ^ 2 := by nlinarith
    have hsq : dist (q k) p₀ ^ 2 = 1 := by
      rw [erdos652_dist_sq]
      dsimp only [q, p₀]
      rw [erdos652_pt_zero, erdos652_pt_one, erdos652_pt_zero, erdos652_pt_one, sub_zero, sub_zero,
        Real.sq_sqrt hsub_nn]
      ring
    have hd_nn : 0 ≤ dist (q k) p₀ := dist_nonneg
    nlinarith
  have hq_inj : Set.InjOn q (Finset.range (n - 1) : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    have h0 : q k₁ 0 = q k₂ 0 := congrArg (fun v : ℝ² => v 0) heq
    dsimp only [q] at h0
    rw [erdos652_pt_zero, erdos652_pt_zero] at h0
    have hcast : (k₁ : ℝ) = (k₂ : ℝ) := by
      have := congrArg (· * (n : ℝ)) h0
      rwa [div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at this
    exact Nat.cast_injective hcast
  let S : Finset ℝ² := (Finset.range (n - 1)).image q
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_image_of_injOn hq_inj, Finset.card_range]
  have hp₀_notMem : p₀ ∉ S := by
    intro hp
    obtain ⟨k, hk, hqk⟩ := Finset.mem_image.mp hp
    have hd := hdist k (Finset.mem_range.mp hk)
    rw [hqk, dist_self] at hd
    norm_num at hd
  let points : Finset ℝ² := insert p₀ S
  refine ⟨points, ?_, p₀, Finset.mem_insert_self p₀ S, ?_⟩
  · rw [Finset.card_insert_of_notMem hp₀_notMem, hS_card]
    omega
  · unfold distinctDistancesFrom
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext d
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨hxne, hxmem⟩, rfl⟩
      have hx_in_S : x ∈ S := by
        rcases Finset.mem_insert.mp hxmem with rfl | hxS
        · exact absurd rfl hxne
        · exact hxS
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx_in_S
      exact hdist k (Finset.mem_range.mp hk)
    · rintro rfl
      have h0 : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
      have hq0_S : q 0 ∈ S := Finset.mem_image.mpr ⟨0, h0, rfl⟩
      have hq0_ne : q 0 ≠ p₀ := by
        intro heq
        have hd := hdist 0 (by omega)
        rw [heq, dist_self] at hd
        norm_num at hd
      exact ⟨q 0, ⟨hq0_ne, Finset.mem_insert_of_mem hq0_S⟩, hdist 0 (by omega)⟩

end OpenProofs.Erdos652
