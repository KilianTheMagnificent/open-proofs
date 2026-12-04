import FormalConjectures.ErdosProblems.«507»

/-!
# `Erdos507.erdos_507.variants.upper_trivial`

Upstream: `Erdos507.erdos_507.variants.upper_trivial` (category research solved), `FormalConjectures/ErdosProblems/507.lean` line 103.
Proof idea: Given `n ≥ 3` points `S` inside `Metric.closedBall (0 : ℝ²) 1 ⊆ [-1, 1]²`, sort `S`
by first coordinate as `q 0, ..., q (n - 1)` with `q 0 0 ≤ ... ≤ q (n - 1) 0`. For each
consecutive triple `(q i, q (i + 1), q (i + 2))`, splitting the area determinant about `q (i + 1)`
yields `|triangle_area (q i) (q (i + 1)) (q (i + 2))| ≤ q (i + 2) 0 - q i 0`. Summing over
`i = 0, ..., n - 3` telescopes to `q (n - 1) 0 + q (n - 2) 0 - q 1 0 - q 0 0 ≤ 4`, so some
triple has area at most `4 / (n - 2) ≤ 12 / n`.
-/

open Asymptotics Filter Topology
open scoped EuclideanGeometry
open Erdos507

namespace OpenProofs.Erdos507

lemma erdos507_triangle_area_formula (a b c : ℝ²) :
    EuclideanGeometry.triangle_area a b c =
      ((b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)) / 2 := by
  rw [EuclideanGeometry.triangle_area_eq_det]
  simp [Matrix.det_fin_three]
  ring

lemma erdos507_coord_bounds {p : ℝ²} (hp : p ∈ Metric.closedBall (0 : ℝ²) 1) :
    -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  have hsq : (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := by
    have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg p]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

lemma erdos507_minTriangleArea_nonneg (S : Finset ℝ²) : 0 ≤ minTriangleArea S := by
  apply Real.sInf_nonneg
  rintro _ ⟨_, _, _, rfl⟩
  exact abs_nonneg _

private lemma erdos507_exists_sorted_enum :
    ∀ (n : ℕ) (S : Finset ℝ²), S.card = n →
      ∃ q : Fin n → ℝ², Function.Injective q ∧ (∀ i, q i ∈ S) ∧
        ∀ i j : Fin n, i ≤ j → q i 0 ≤ q j 0 := by
  intro n
  induction n with
  | zero =>
    intro S _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S (fun p : ℝ² => p 0) hne
    have hcard : (S.erase a).card = n := by
      rw [Finset.card_erase_of_mem haS, hS]
      omega
    obtain ⟨q, hq_inj, hq_mem, hq_mono⟩ := ih (S.erase a) hcard
    let r : Fin (n + 1) → ℝ² := fun i =>
      if h : i.1 = 0 then a else q ⟨i.1 - 1, by omega⟩
    refine ⟨r, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [r] at hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos hi, dif_neg hj] at hij
        exact absurd hij.symm (Finset.mem_erase.mp (hq_mem _)).1
      · rw [dif_neg hi, dif_pos hj] at hij
        exact absurd hij (Finset.mem_erase.mp (hq_mem _)).1
      · rw [dif_neg hi, dif_neg hj] at hij
        have hval := congrArg (fun x : Fin n => x.1) (hq_inj hij)
        dsimp only at hval
        exact Fin.ext (by omega)
    · intro i
      dsimp only [r]
      split_ifs with hi
      · exact haS
      · exact Finset.mem_of_mem_erase (hq_mem _)
    · intro i j hij
      dsimp only [r]
      have hij' : i.1 ≤ j.1 := hij
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · rw [dif_pos hi, dif_pos hj]
      · rw [dif_pos hi, dif_neg hj]
        exact hamin _ (Finset.mem_of_mem_erase (hq_mem _))
      · omega
      · rw [dif_neg hi, dif_neg hj]
        exact hq_mono _ _ (show i.1 - 1 ≤ j.1 - 1 by omega)

private lemma erdos507_triple_area_le {a b c : ℝ²}
    (ha : a ∈ Metric.closedBall (0 : ℝ²) 1)
    (hb : b ∈ Metric.closedBall (0 : ℝ²) 1)
    (hc : c ∈ Metric.closedBall (0 : ℝ²) 1)
    (hab : a 0 ≤ b 0) (hbc : b 0 ≤ c 0) :
    |EuclideanGeometry.triangle_area a b c| ≤ c 0 - a 0 := by
  obtain ⟨_, _, ha1l, ha1u⟩ := erdos507_coord_bounds ha
  obtain ⟨_, _, hb1l, hb1u⟩ := erdos507_coord_bounds hb
  obtain ⟨_, _, hc1l, hc1u⟩ := erdos507_coord_bounds hc
  rw [erdos507_triangle_area_formula, abs_le]
  have hid : (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) =
      (b 0 - a 0) * (c 1 - b 1) + (c 0 - b 0) * (a 1 - b 1) := by ring
  have h1 : 0 ≤ (b 0 - a 0) * (2 - (c 1 - b 1)) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (c 0 - b 0) * (2 - (a 1 - b 1)) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (b 0 - a 0) * (2 + (c 1 - b 1)) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (c 0 - b 0) * (2 + (a 1 - b 1)) := mul_nonneg (by linarith) (by linarith)
  constructor <;> linarith

private lemma erdos507_telescope (x : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (x (i + 2) - x i) = x (m + 1) + x m - x 1 - x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma erdos507_minTriangleArea_le {n : ℕ} (hn : 3 ≤ n) {S : Finset ℝ²}
    (hcard : S.card = n) (hball : (S : Set ℝ²) ⊆ Metric.closedBall (0 : ℝ²) 1) :
    minTriangleArea S ≤ 4 / ((n - 2 : ℕ) : ℝ) := by
  obtain ⟨q, hq_inj, hq_mem, hq_mono⟩ := erdos507_exists_sorted_enum n S hcard
  have hq_ball : ∀ i : Fin n, q i ∈ Metric.closedBall (0 : ℝ²) 1 :=
    fun i => hball (Finset.mem_coe.mpr (hq_mem i))
  let m : ℕ := n - 2
  have hm_pos : 0 < m := by omega
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let x : ℕ → ℝ := fun i => if h : i < n then q ⟨i, h⟩ 0 else 0
  have hsum_le : ∑ i ∈ Finset.range m, (x (i + 2) - x i) ≤ 4 := by
    rw [erdos507_telescope]
    have hx_top1 : x (m + 1) ≤ 1 := by
      dsimp only [x]
      rw [dif_pos (by omega)]
      exact (erdos507_coord_bounds (hq_ball ⟨m + 1, by omega⟩)).2.1
    have hx_top0 : x m ≤ 1 := by
      dsimp only [x]
      rw [dif_pos (by omega)]
      exact (erdos507_coord_bounds (hq_ball ⟨m, by omega⟩)).2.1
    have hx_bot1 : -1 ≤ x 1 := by
      dsimp only [x]
      rw [dif_pos (by omega)]
      exact (erdos507_coord_bounds (hq_ball ⟨1, by omega⟩)).1
    have hx_bot0 : -1 ≤ x 0 := by
      dsimp only [x]
      rw [dif_pos (by omega)]
      exact (erdos507_coord_bounds (hq_ball ⟨0, by omega⟩)).1
    linarith
  have hex : ∃ i ∈ Finset.range m, x (i + 2) - x i ≤ 4 / (m : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_r_pos.ne'] at hlt
    linarith
  obtain ⟨i, hi_mem, hi_le⟩ := hex
  have hi_lt : i < m := Finset.mem_range.mp hi_mem
  let p : Fin 3 → ℝ² := fun t => q ⟨i + t.1, by omega⟩
  have hp_inj : Function.Injective p := by
    intro s t hst
    have hval := congrArg (fun z : Fin n => z.1) (hq_inj hst)
    dsimp only at hval
    exact Fin.ext (by omega)
  have hp_mem : ∀ t : Fin 3, p t ∈ S := fun t => hq_mem _
  have hbdd : BddBelow {abs (EuclideanGeometry.triangle_area (r 0) (r 1) (r 2)) |
      (r : Fin 3 → ℝ²) (_ : Function.Injective r) (_ : ∀ t, r t ∈ S)} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _⟩
  have hcs : minTriangleArea S ≤ |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| :=
    csInf_le hbdd ⟨p, hp_inj, hp_mem, rfl⟩
  have harea : |EuclideanGeometry.triangle_area (p 0) (p 1) (p 2)| ≤
      q ⟨i + 2, by omega⟩ 0 - q ⟨i, by omega⟩ 0 :=
    erdos507_triple_area_le (hq_ball _) (hq_ball _) (hq_ball _)
      (hq_mono _ _ (show i + 0 ≤ i + 1 by omega))
      (hq_mono _ _ (show i + 1 ≤ i + 2 by omega))
  have hxeq : q ⟨i + 2, by omega⟩ 0 - q ⟨i, by omega⟩ 0 = x (i + 2) - x i := by
    dsimp only [x]
    rw [dif_pos (by omega), dif_pos (by omega)]
  exact hcs.trans (harea.trans (hxeq.le.trans hi_le))

theorem erdos_507.variants.upper_trivial : α ≪ (fun n ↦ 1 / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨12, Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hα_nonneg : 0 ≤ α n := by
    apply Real.sSup_nonneg
    rintro _ ⟨S, _, rfl⟩
    exact erdos507_minTriangleArea_nonneg S
  have hα_le : α n ≤ 4 / ((n - 2 : ℕ) : ℝ) := by
    apply Real.sSup_le
    · rintro _ ⟨S, ⟨hcard, hball, _⟩, rfl⟩
      exact erdos507_minTriangleArea_le hn hcard hball
    · positivity
  rw [abs_of_nonneg hα_nonneg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)), mul_one_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine hα_le.trans ?_
  rw [div_le_div_iff₀ hm_pos hn_pos]
  have hnat : (n : ℝ) ≤ 3 * ((n - 2 : ℕ) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (show n ≤ 3 * (n - 2) by omega)
    push_cast at h
    exact h
  linarith

end OpenProofs.Erdos507
