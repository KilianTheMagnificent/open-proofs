import FormalConjectures.Wikipedia.GaussCircleProblem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `GaussCircleProblem.error_le`

Upstream: `GaussCircleProblem.error_le` (category research solved), `FormalConjectures/Wikipedia/GaussCircleProblem.lean` line 68.
Proof idea: Place an axis-aligned half-open unit square `Q(m, n) = [m - 1/2, m + 1/2) × [n - 1/2, n + 1/2)`
around each integer lattice point `(m, n) ∈ ℤ × ℤ`. These squares are pairwise disjoint, have unit
Lebesgue measure in `ℝ²`, cover `ℝ²`, and have radius `√2 / 2` around their centers. For any `r ≥ 2`,
the union of the `N r` unit squares centered at lattice points inside `closedBall 0 r` is contained in
`closedBall 0 (r + √2 / 2)` and contains `closedBall 0 (r - √2 / 2)`. Comparing Lebesgue volumes via
`EuclideanSpace.volume_closedBall_fin_two` gives `π (r - √2 / 2)^2 ≤ N r ≤ π (r + √2 / 2)^2`, hence
`|N r - π r^2| ≤ √2 π r + π / 2 ≤ 2 √2 π r`.
-/

open Filter MeasureTheory Metric Finset
open scoped EuclideanGeometry Real Topology
open GaussCircleProblem

namespace OpenProofs.GaussCircleProblem

private def unitSquare (p : ℤ × ℤ) : Set ℝ² :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
    Set.univ.pi (fun i : Fin 2 =>
      if i = 0 then Set.Ico ((p.1 : ℝ) - 1 / 2) ((p.1 : ℝ) + 1 / 2)
      else Set.Ico ((p.2 : ℝ) - 1 / 2) ((p.2 : ℝ) + 1 / 2))

private lemma mem_unitSquare_iff (p : ℤ × ℤ) (x : ℝ²) :
    x ∈ unitSquare p ↔
      ((p.1 : ℝ) - 1 / 2 ≤ x 0 ∧ x 0 < (p.1 : ℝ) + 1 / 2) ∧
      ((p.2 : ℝ) - 1 / 2 ≤ x 1 ∧ x 1 < (p.2 : ℝ) + 1 / 2) := by
  simp only [unitSquare, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Set.mem_Ico]
  rfl

private lemma measurableSet_unitSquare (p : ℤ × ℤ) : MeasurableSet (unitSquare p) := by
  unfold unitSquare
  refine (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable ?_
  refine MeasurableSet.univ_pi fun i => ?_
  split_ifs <;> exact measurableSet_Ico

private lemma volume_unitSquare (p : ℤ × ℤ) : volume (unitSquare p) = 1 := by
  unfold unitSquare
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)
  have hbox_meas : MeasurableSet (Set.univ.pi fun i : Fin 2 =>
      if i = 0 then Set.Ico ((p.1 : ℝ) - 1 / 2) ((p.1 : ℝ) + 1 / 2)
      else Set.Ico ((p.2 : ℝ) - 1 / 2) ((p.2 : ℝ) + 1 / 2)) := by
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs <;> exact measurableSet_Ico
  rw [hmp.measure_preimage hbox_meas.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  rw [Fin.prod_univ_two]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.volume_Ico]
  have h1 : ((p.1 : ℝ) + 1 / 2) - ((p.1 : ℝ) - 1 / 2) = 1 := by ring
  have h2 : ((p.2 : ℝ) + 1 / 2) - ((p.2 : ℝ) - 1 / 2) = 1 := by ring
  rw [h1, h2, ENNReal.ofReal_one, one_mul]

private lemma unitSquare_pairwiseDisjoint :
    Pairwise (fun p q : ℤ × ℤ => Disjoint (unitSquare p) (unitSquare q)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  rw [mem_unitSquare_iff] at hxp hxq
  have h1 : p.1 = q.1 := by
    have hlt1 : (p.1 : ℝ) < (q.1 : ℝ) + 1 := by linarith
    have hlt2 : (q.1 : ℝ) < (p.1 : ℝ) + 1 := by linarith
    have h1' : p.1 < q.1 + 1 := by exact_mod_cast hlt1
    have h2' : q.1 < p.1 + 1 := by exact_mod_cast hlt2
    omega
  have h2 : p.2 = q.2 := by
    have hlt1 : (p.2 : ℝ) < (q.2 : ℝ) + 1 := by linarith
    have hlt2 : (q.2 : ℝ) < (p.2 : ℝ) + 1 := by linarith
    have h1' : p.2 < q.2 + 1 := by exact_mod_cast hlt1
    have h2' : q.2 < p.2 + 1 := by exact_mod_cast hlt2
    omega
  exact hpq (Prod.ext h1 h2)

private lemma dist_le_of_mem_unitSquare {p : ℤ × ℤ} {x : ℝ²} (hx : x ∈ unitSquare p) :
    dist x !₂[(p.1 : ℝ), (p.2 : ℝ)] ≤ √2 / 2 := by
  rw [mem_unitSquare_iff] at hx
  have h0 : |x 0 - (p.1 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 : |x 1 - (p.2 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : ‖x - !₂[(p.1 : ℝ), (p.2 : ℝ)]‖ ^ 2 ≤ (√2 / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hc0 : (x - !₂[(p.1 : ℝ), (p.2 : ℝ)]) 0 = x 0 - (p.1 : ℝ) := by simp
    have hc1 : (x - !₂[(p.1 : ℝ), (p.2 : ℝ)]) 1 = x 1 - (p.2 : ℝ) := by simp
    rw [hc0, hc1, Real.norm_eq_abs, Real.norm_eq_abs]
    have hs0 : |x 0 - (p.1 : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0 - (p.1 : ℝ))]
    have hs1 : |x 1 - (p.2 : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1 - (p.2 : ℝ))]
    have hsqrt2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  rw [dist_eq_norm]
  have hnn : 0 ≤ ‖x - !₂[(p.1 : ℝ), (p.2 : ℝ)]‖ := norm_nonneg _
  have hrnn : 0 ≤ √2 / 2 := by positivity
  nlinarith

private lemma exists_mem_unitSquare (x : ℝ²) : ∃ p : ℤ × ℤ, x ∈ unitSquare p := by
  refine ⟨(⌊x 0 + 1 / 2⌋, ⌊x 1 + 1 / 2⌋), ?_⟩
  rw [mem_unitSquare_iff]
  have h0l := Int.floor_le (x 0 + 1 / 2)
  have h0u := Int.lt_floor_add_one (x 0 + 1 / 2)
  have h1l := Int.floor_le (x 1 + 1 / 2)
  have h1u := Int.lt_floor_add_one (x 1 + 1 / 2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma lattice_set_finite (r : ℝ) :
    { p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : ℝ²) r }.Finite := by
  let B : ℤ := ⌈max r 0⌉ + 1
  refine ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B : Finset (ℤ × ℤ)).finite_toSet).subset ?_
  intro p hp
  simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right] at hp
  have hsq : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (max r 0) ^ 2 := by
    have hnorm := hp.trans (le_max_left r 0)
    have h1 : ‖(!₂[(p.1 : ℝ), (p.2 : ℝ)] : ℝ²)‖ ^ 2 ≤ (max r 0) ^ 2 := by
      nlinarith [norm_nonneg (!₂[(p.1 : ℝ), (p.2 : ℝ)] : ℝ²)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Real.norm_eq_abs, sq_abs] at h1
    exact h1
  have hB : max r 0 ≤ (B : ℝ) := by
    have := Int.le_ceil (max r 0)
    dsimp only [B]; push_cast; linarith
  have hp1 : |(p.1 : ℝ)| ≤ (B : ℝ) := by
    have : (p.1 : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith [le_max_right r 0]
    exact abs_le_of_sq_le_sq this (by linarith [le_max_right r 0])
  have hp2 : |(p.2 : ℝ)| ≤ (B : ℝ) := by
    have : (p.2 : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith [le_max_right r 0]
    exact abs_le_of_sq_le_sq this (by linarith [le_max_right r 0])
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  have h1 := abs_le.mp hp1
  have h2 := abs_le.mp hp2
  exact ⟨⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
    ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩

theorem error_le : ∀ᶠ r in atTop, |E r| ≤ 2 * √2 * π * r := by
  rw [Filter.eventually_atTop]
  refine ⟨2, fun r hr => ?_⟩
  let Sset : Set (ℤ × ℤ) := { p : ℤ × ℤ | !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : ℝ²) r }
  have hfin : Sset.Finite := lattice_set_finite r
  let S : Finset (ℤ × ℤ) := hfin.toFinset
  have hN : N r = S.card := by
    unfold N
    change Sset.ncard = S.card
    exact Set.ncard_eq_toFinset_card Sset hfin
  have hvol_union : volume (⋃ p ∈ S, unitSquare p) = (S.card : ENNReal) := by
    have hdisj : Set.PairwiseDisjoint (S : Set (ℤ × ℤ)) unitSquare :=
      fun p _ q _ hpq => unitSquare_pairwiseDisjoint hpq
    rw [MeasureTheory.measure_biUnion_finset hdisj (fun p _ => measurableSet_unitSquare p)]
    simp [volume_unitSquare]
  have hsub_upper : (⋃ p ∈ S, unitSquare p) ⊆ Metric.closedBall (0 : ℝ²) (r + √2 / 2) := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    have hp_ball : !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : ℝ²) r :=
      (Set.Finite.mem_toFinset hfin).mp hp
    rw [Metric.mem_closedBall] at hp_ball ⊢
    have hd1 := dist_le_of_mem_unitSquare hxp
    have htri := dist_triangle x !₂[(p.1 : ℝ), (p.2 : ℝ)] (0 : ℝ²)
    linarith
  have hsub_lower : Metric.closedBall (0 : ℝ²) (r - √2 / 2) ⊆ ⋃ p ∈ S, unitSquare p := by
    intro x hx
    obtain ⟨p, hxp⟩ := exists_mem_unitSquare x
    rw [Set.mem_iUnion₂]
    refine ⟨p, ?_, hxp⟩
    rw [Set.Finite.mem_toFinset]
    change !₂[(p.1 : ℝ), (p.2 : ℝ)] ∈ Metric.closedBall (0 : ℝ²) r
    rw [Metric.mem_closedBall] at hx ⊢
    have hd1 := dist_le_of_mem_unitSquare hxp
    rw [dist_comm] at hd1
    have htri := dist_triangle !₂[(p.1 : ℝ), (p.2 : ℝ)] x (0 : ℝ²)
    linarith
  have hvol_hi : (S.card : ENNReal) ≤
      ENNReal.ofReal (r + √2 / 2) ^ 2 * ENNReal.ofReal π := by
    rw [← hvol_union, ← EuclideanSpace.volume_closedBall_fin_two (0 : ℝ²) (r + √2 / 2)]
    exact MeasureTheory.measure_mono hsub_upper
  have hvol_lo : ENNReal.ofReal (r - √2 / 2) ^ 2 * ENNReal.ofReal π ≤
      (S.card : ENNReal) := by
    rw [← hvol_union, ← EuclideanSpace.volume_closedBall_fin_two (0 : ℝ²) (r - √2 / 2)]
    exact MeasureTheory.measure_mono hsub_lower
  have hsqrt2_lt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_gt : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_sub_nn : 0 ≤ r - √2 / 2 := by linarith
  have hr_add_nn : 0 ≤ r + √2 / 2 := by positivity
  have hpi_nn : 0 ≤ π := Real.pi_pos.le
  have hN_le : (N r : ℝ) ≤ (r + √2 / 2) ^ 2 * π := by
    rw [hN]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hvol_hi
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr_add_nn, ENNReal.toReal_ofReal hpi_nn] at hto
    exact hto
  have hN_ge : (r - √2 / 2) ^ 2 * π ≤ (N r : ℝ) := by
    rw [hN]
    have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top S.card) hvol_lo
    rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr_sub_nn, ENNReal.toReal_ofReal hpi_nn] at hto
    exact hto
  have hsq2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hexp_hi : (r + √2 / 2) ^ 2 * π = π * r ^ 2 + √2 * π * r + π / 2 := by
    calc (r + √2 / 2) ^ 2 * π = (r ^ 2 + √2 * r + (√2 / 2) ^ 2) * π := by ring
      _ = (r ^ 2 + √2 * r + 1 / 2) * π := by rw [hsq2]
      _ = π * r ^ 2 + √2 * π * r + π / 2 := by ring
  have hexp_lo : (r - √2 / 2) ^ 2 * π = π * r ^ 2 - √2 * π * r + π / 2 := by
    calc (r - √2 / 2) ^ 2 * π = (r ^ 2 - √2 * r + (√2 / 2) ^ 2) * π := by ring
      _ = (r ^ 2 - √2 * r + 1 / 2) * π := by rw [hsq2]
      _ = π * r ^ 2 - √2 * π * r + π / 2 := by ring
  unfold E
  rw [abs_le]
  constructor
  · nlinarith [hN_ge, hexp_lo, Real.pi_pos, hsqrt2_gt]
  · nlinarith [hN_le, hexp_hi, Real.pi_pos, hsqrt2_gt]

end OpenProofs.GaussCircleProblem
