import FormalConjectures.ErdosProblems.«503»
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `Erdos503.erdos_503.variants.lower_bound`

Upstream: `Erdos503.erdos_503.variants.lower_bound` (category research solved), `FormalConjectures/ErdosProblems/503.lean` line 85.
Proof idea:
1. Lower construction (Alweiss): For `n ≥ 1`, consider the `n`-dimensional subspace
   `W = {v ∈ ℝ^{n+1} | ∑ i, v i = 0}` of `ℝ^{n+1}`, identified isometrically with `ℝ^n` via
   `stdOrthonormalBasis ℝ W`. Shifting the `(n + 1).choose 2` vectors `e_i + e_j` (`i < j`) by the
   mean vector `(2 / (n + 1)) (1, ..., 1)` lands them inside `W` with only two nonzero pairwise
   distances (`√2` and `2`), so every triple forms an isosceles triangle.
2. Boundedness (`BddAbove`): To apply `le_csSup` in `ℕ`, we prove by induction on `n` that every
   finite isosceles set `S ⊂ ℝ^n` has cardinality bounded by an explicit function `M n`.
   Fixing `v ∈ S`, distinct radii `r` from `v` within any factor `3/2` correspond to unit vectors
   pairwise separated by at least `1/2`, bounded by `5^n` via Lebesgue ball packing; any geometric
   chain of radii with ratio `> 2` yields linearly independent vectors (positive-definite Gram
   matrix `2 ⟨u_a, u_b⟩ = r_{min(a,b)}^2 + δ_{a,b} r_a^2`), bounding its length by `n`, hence at
   most `2 n * 5^n` distinct radii from `v`. Repeating around a point `w` on each sphere `S(v, r)`
   reduces each double sphere `S(v, r) ∩ S(w, s)` to an `(n - 1)`-dimensional affine hyperplane
   isometric to `ℝ^{n - 1}`, closing the induction.
-/

open Finset MeasureTheory Metric
open scoped EuclideanGeometry RealInnerProductSpace
open Erdos503

namespace OpenProofs.Erdos503

/- ## Section 1: Ball-packing bound in `ℝ^n` -/

private lemma card_separated_unit_sphere_le {n : ℕ} (hn : 0 < n) (U : Finset (ℝ^n))
    (hU_norm : ∀ u ∈ U, ‖u‖ = 1)
    (hU_sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (1 / 2 : ℝ) ≤ dist u v) :
    U.card ≤ 5 ^ n := by
  have hnt : Nontrivial (ℝ^n) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩⟩
    intro h
    have h0 := congrArg (fun f : ℝ^n => f ⟨0, hn⟩) h
    simp at h0
  let μ : Measure (ℝ^n) := volume
  have hdisj : Set.PairwiseDisjoint (U : Set (ℝ^n)) (fun u => Metric.ball u (1 / 4 : ℝ)) := by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    rw [Metric.mem_ball, dist_comm] at hxu hxv
    have hsep := hU_sep u hu v hv huv
    have htri := dist_triangle_right u v x
    linarith
  have hsub : (⋃ u ∈ U, Metric.ball u (1 / 4 : ℝ)) ⊆ Metric.ball (0 : ℝ^n) (5 / 4 : ℝ) := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    rw [Metric.mem_ball] at hxu ⊢
    rw [dist_zero_right]
    have h1 : ‖x - u‖ < 1 / 4 := by rwa [dist_eq_norm] at hxu
    have h2 : ‖u‖ = 1 := hU_norm u hu
    have h3 : ‖x‖ ≤ ‖x - u‖ + ‖u‖ := by
      calc ‖x‖ = ‖(x - u) + u‖ := by abel_nf
        _ ≤ ‖x - u‖ + ‖u‖ := norm_add_le _ _
    linarith
  have hmeas_union : μ (⋃ u ∈ U, Metric.ball u (1 / 4 : ℝ)) =
      ∑ u ∈ U, μ (Metric.ball u (1 / 4 : ℝ)) :=
    MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)
  have hle : ∑ u ∈ U, μ (Metric.ball u (1 / 4 : ℝ)) ≤ μ (Metric.ball (0 : ℝ^n) (5 / 4 : ℝ)) := by
    rw [← hmeas_union]
    exact MeasureTheory.measure_mono hsub
  have hfr : Module.finrank ℝ (ℝ^n) = n := by simp
  have hball_u : ∀ u : ℝ^n, μ (Metric.ball u (1 / 4 : ℝ)) =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ n) * μ (Metric.ball (0 : ℝ^n) 1) := by
    intro u
    rw [MeasureTheory.Measure.addHaar_ball μ u (by norm_num : (0 : ℝ) ≤ 1 / 4), hfr]
  have hball_big : μ (Metric.ball (0 : ℝ^n) (5 / 4 : ℝ)) =
      ENNReal.ofReal ((5 / 4 : ℝ) ^ n) * μ (Metric.ball (0 : ℝ^n) 1) := by
    rw [MeasureTheory.Measure.addHaar_ball μ (0 : ℝ^n) (by norm_num : (0 : ℝ) ≤ 5 / 4), hfr]
  simp_rw [hball_u, Finset.sum_const, nsmul_eq_mul] at hle
  rw [hball_big] at hle
  have hvol_pos : μ (Metric.ball (0 : ℝ^n) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hvol_top : μ (Metric.ball (0 : ℝ^n) 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hvol_real_pos : 0 < (μ (Metric.ball (0 : ℝ^n) 1)).toReal :=
    ENNReal.toReal_pos hvol_pos hvol_top
  have hreal : (U.card : ℝ) * (1 / 4 : ℝ) ^ n ≤ (5 / 4 : ℝ) ^ n := by
    have h1 : ((U.card : ℝ) * (1 / 4 : ℝ) ^ n) * (μ (Metric.ball (0 : ℝ^n) 1)).toReal ≤
        ((5 / 4 : ℝ) ^ n) * (μ (Metric.ball (0 : ℝ^n) 1)).toReal := by
      linarith
    exact le_of_mul_le_mul_right h1 hvol_real_pos
  have hpow : (U.card : ℝ) ≤ (5 : ℝ) ^ n := by
    have h4pos : (0 : ℝ) < (1 / 4 : ℝ) ^ n := by positivity
    have hmul : (5 / 4 : ℝ) ^ n = (5 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [hmul] at hreal
    exact le_of_mul_le_mul_right hreal h4pos
  exact_mod_cast hpow

/- ## Section 2: Bound on the number of distinct distances from a point in an isosceles set -/

private lemma gram_chain_le_dim {n k : ℕ} (u : Fin k → ℝ^n) (r : Fin k → ℝ)
    (hr_pos : ∀ i, 0 < r i)
    (hr_norm : ∀ i, ‖u i‖ = r i)
    (hr_step : ∀ i j : Fin k, i < j → 2 * r i < r j)
    (hiso : ∀ i j : Fin k, i ≠ j → dist (u i) (u j) = r i ∨ dist (u i) (u j) = r j) :
    k ≤ n := by
  have hinner : ∀ i j : Fin k, i < j → 2 * ⟪u i, u j⟫ = (r i) ^ 2 := by
    intro i j hij
    have hstep := hr_step i j hij
    have hd : dist (u i) (u j) = r j := by
      rcases hiso i j hij.ne with h1 | h2
      · exfalso
        have htri : ‖u j‖ - ‖u i‖ ≤ ‖u j - u i‖ := norm_sub_norm_le (u j) (u i)
        rw [hr_norm i, hr_norm j, ← dist_eq_norm, dist_comm, h1] at htri
        linarith
      · exact h2
    have hsq : ‖u i - u j‖ ^ 2 = (r j) ^ 2 := by rw [← dist_eq_norm, hd]
    rw [norm_sub_sq_real, hr_norm i, hr_norm j] at hsq
    linarith
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm0 : ‖∑ i : Fin k, c i • u i‖ ^ 2 = 0 := by rw [hc, norm_zero, sq, mul_zero]
    have hexp : 2 * ‖∑ i : Fin k, c i • u i‖ ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, c i * c j * (2 * ⟪u i, u j⟫) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; ring
    have hgram : ∀ i j : Fin k, 2 * ⟪u i, u j⟫ =
        (if i = j then (r i) ^ 2 else 0) + (r (min i j)) ^ 2 := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [if_neg hij.ne, zero_add, min_eq_left hij.le]; exact hinner i j hij
      · rw [if_pos rfl, min_self, real_inner_self_eq_norm_sq, hr_norm i]; ring
      · rw [if_neg hji.ne', zero_add, min_eq_right hji.le, real_inner_comm]; exact hinner j i hji
    let w : Fin k → ℝ := fun t =>
      (r t) ^ 2 - (if h : 0 < t.val then (r ⟨t.val - 1, by omega⟩) ^ 2 else 0)
    have hmin_eq : ∀ i j : Fin k, (r (min i j)) ^ 2 =
        ∑ t : Fin k, (if t ≤ i ∧ t ≤ j then w t else 0) := by
      intro i j
      let m := min i j
      have htel : ∀ a : ℕ, (ha : a < k) → (r ⟨a, ha⟩) ^ 2 =
          ∑ t ∈ (Finset.univ : Finset (Fin k)).filter (fun t => t.val ≤ a), w t := by
        intro a
        induction a with
        | zero =>
          intro ha
          have hf : (Finset.univ : Finset (Fin k)).filter (fun t => t.val ≤ 0) = {⟨0, ha⟩} := by
            ext t; simp [Fin.ext_iff]
          rw [hf, Finset.sum_singleton]; simp [w]
        | succ a ih =>
          intro ha
          have ha' : a < k := by omega
          have hf : (Finset.univ : Finset (Fin k)).filter (fun t => t.val ≤ a + 1) =
              insert ⟨a + 1, ha⟩ ((Finset.univ : Finset (Fin k)).filter (fun t => t.val ≤ a)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨a + 1, ha⟩ : Fin k) ∉
              (Finset.univ : Finset (Fin k)).filter (fun t => t.val ≤ a) := by
            simp
          rw [hf, Finset.sum_insert hnot, ← ih ha']
          dsimp only [w]
          simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
          ring
      have hfilt_eq : (Finset.univ : Finset (Fin k)).filter (fun t => t ≤ i ∧ t ≤ j) =
          (Finset.univ : Finset (Fin k)).filter (fun t => t.val ≤ m.val) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]
        rw [← le_min_iff, Fin.le_iff_val_le_val]
      rw [← Finset.sum_filter, hfilt_eq, ← htel m.val m.isLt]
    have hpsd : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, c i * c j * (r (min i j)) ^ 2 := by
      simp_rw [hmin_eq, Finset.mul_sum]
      have hcomm : ∑ i : Fin k, ∑ j : Fin k, ∑ t : Fin k, c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0) =
          ∑ t : Fin k, ∑ j : Fin k, ∑ i : Fin k, c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0) := by
        calc ∑ i : Fin k, ∑ j : Fin k, ∑ t : Fin k, c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0)
            = ∑ i : Fin k, ∑ t : Fin k, ∑ j : Fin k, c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ t : Fin k, ∑ i : Fin k, ∑ j : Fin k, c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0) :=
              Finset.sum_comm
          _ = ∑ t : Fin k, ∑ j : Fin k, ∑ i : Fin k, c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hswap : ∑ t : Fin k, ∑ j : Fin k, ∑ i : Fin k,
            c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0) =
          ∑ t : Fin k, w t * (∑ i ∈ Finset.univ.filter (fun i : Fin k => t ≤ i), c i) ^ 2 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have h1 : ∀ j : Fin k, ∑ i : Fin k, c i * c j * (if t ≤ i ∧ t ≤ j then w t else 0) =
            if t ≤ j then w t * (c j * ∑ i ∈ Finset.univ.filter (fun i : Fin k => t ≤ i), c i) else 0 := by
          intro j
          by_cases htj : t ≤ j
          · rw [if_pos htj, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hti : t ≤ i
            · simp only [hti, htj, and_self, ↓reduceIte]; ring
            · simp only [hti, htj, false_and, ↓reduceIte, mul_zero]
          · rw [if_neg htj]
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [htj]
        simp_rw [h1, ← Finset.sum_filter]
        rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hcomm, hswap]
      refine Finset.sum_nonneg fun t _ => mul_nonneg ?_ (sq_nonneg _)
      dsimp only [w]
      split_ifs with ht
      · have hlt : (⟨t.val - 1, by omega⟩ : Fin k) < t := by
          simp only [Fin.lt_def]; omega
        have hs := hr_step _ _ hlt
        have hp := hr_pos ⟨t.val - 1, by omega⟩
        nlinarith
      · nlinarith [hr_pos t]
    have hdiag : ∑ i : Fin k, (c i) ^ 2 * (r i) ^ 2 = 0 := by
      have htot : ∑ i : Fin k, ∑ j : Fin k, c i * c j * (2 * ⟪u i, u j⟫) = 0 := by
        rw [← hexp, hnorm0, mul_zero]
      have hsplit : ∑ i : Fin k, ∑ j : Fin k, c i * c j * (2 * ⟪u i, u j⟫) =
          ∑ i : Fin k, (c i) ^ 2 * (r i) ^ 2 +
            ∑ i : Fin k, ∑ j : Fin k, c i * c j * (r (min i j)) ^ 2 := by
        simp_rw [hgram, mul_add, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
      have hnn : 0 ≤ ∑ i : Fin k, (c i) ^ 2 * (r i) ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    intro i
    have hi_le : (c i) ^ 2 * (r i) ^ 2 ≤ ∑ j : Fin k, (c j) ^ 2 * (r j) ^ 2 :=
      Finset.single_le_sum (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    have hci_sq : (c i) ^ 2 * (r i) ^ 2 = 0 :=
      le_antisymm (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hri_ne : (r i) ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos i).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hci_sq).resolve_right hri_ne)
  have hcard := LinearIndependent.fintype_card_le_finrank hli
  simpa using hcard

private lemma distinct_dists_in_band_le {n : ℕ} (hn : 0 < n) {S : Finset (ℝ^n)}
    (hS : (S : Set (ℝ^n)).IsIsosceles) {v : ℝ^n} (hv : v ∈ S) (R : ℝ) (hR : 0 < R) :
    (((S.erase v).image (fun x => dist v x)).filter (fun r => R ≤ r ∧ r ≤ (3 / 2 : ℝ) * R)).card ≤
      5 ^ n := by
  let D := ((S.erase v).image (fun x => dist v x)).filter (fun r => R ≤ r ∧ r ≤ (3 / 2 : ℝ) * R)
  have hex : ∀ r ∈ D, ∃ x ∈ S.erase v, dist v x = r := by
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    exact Finset.mem_image.mp hr'
  choose g hg_mem hg_dist using hex
  let φ : {r // r ∈ D} → ℝ^n := fun r => (r.1)⁻¹ • (g r.1 r.2 - v)
  have hφ_norm : ∀ r : {r // r ∈ D}, ‖φ r‖ = 1 := by
    intro ⟨r, hr⟩
    have hrR : R ≤ r := (Finset.mem_filter.mp hr).2.1
    have hr_pos : 0 < r := lt_of_lt_of_le hR hrR
    dsimp only [φ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), ← dist_eq_norm, dist_comm,
      hg_dist r hr, inv_mul_cancel₀ hr_pos.ne']
  have hφ_sep : ∀ r₁ r₂ : {r // r ∈ D}, r₁ ≠ r₂ → (1 / 2 : ℝ) ≤ dist (φ r₁) (φ r₂) := by
    intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hne
    have hr12 : r₁ ≠ r₂ := fun h => hne (Subtype.ext h)
    have h1b := (Finset.mem_filter.mp hr₁).2
    have h2b := (Finset.mem_filter.mp hr₂).2
    have hr1_pos : 0 < r₁ := lt_of_lt_of_le hR h1b.1
    have hr2_pos : 0 < r₂ := lt_of_lt_of_le hR h2b.1
    let x₁ := g r₁ hr₁
    let x₂ := g r₂ hr₂
    have hx1_mem : x₁ ∈ S.erase v := hg_mem r₁ hr₁
    have hx2_mem : x₂ ∈ S.erase v := hg_mem r₂ hr₂
    have hx1_ne_v : x₁ ≠ v := (Finset.mem_erase.mp hx1_mem).1
    have hx2_ne_v : x₂ ≠ v := (Finset.mem_erase.mp hx2_mem).1
    have hx1_ne_x2 : x₁ ≠ x₂ := by
      intro h; apply hr12; dsimp only [x₁, x₂] at h; rw [← hg_dist r₁ hr₁, ← hg_dist r₂ hr₂, h]
    have hiso := hS.2 (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr (Finset.mem_erase.mp hx1_mem).2)
      (Finset.mem_coe.mpr (Finset.mem_erase.mp hx2_mem).2) hx1_ne_v.symm hx1_ne_x2 hx2_ne_v.symm
    dsimp only at hiso
    unfold _root_.IsIsosceles at hiso
    have hd1 : dist v x₁ = r₁ := hg_dist r₁ hr₁
    have hd2 : dist v x₂ = r₂ := hg_dist r₂ hr₂
    rw [hd1, dist_comm x₂ v, hd2] at hiso
    have hd12 : dist x₁ x₂ = r₁ ∨ dist x₁ x₂ = r₂ := by
      rcases hiso with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr h
      · exact (hr12 h.symm).elim
    have hinner : 2 * ⟪x₁ - v, x₂ - v⟫ = r₂ ^ 2 ∨ 2 * ⟪x₁ - v, x₂ - v⟫ = r₁ ^ 2 := by
      have hsq : ‖(x₁ - v) - (x₂ - v)‖ ^ 2 = dist x₁ x₂ ^ 2 := by
        rw [sub_sub_sub_cancel_right, dist_eq_norm]
      rw [norm_sub_sq_real, ← dist_eq_norm, dist_comm x₁ v, hd1,
        ← dist_eq_norm, dist_comm x₂ v, hd2] at hsq
      rcases hd12 with h | h
      · left; rw [h] at hsq; linarith
      · right; rw [h] at hsq; linarith
    have hratio : 2 * ⟪φ ⟨r₁, hr₁⟩, φ ⟨r₂, hr₂⟩⟫ ≤ 3 / 2 := by
      dsimp only [φ]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rcases hinner with h | h
      · have hval : 2 * (r₁⁻¹ * (r₂⁻¹ * ⟪x₁ - v, x₂ - v⟫)) = r₂ / r₁ := by
          field_simp [hr1_pos.ne', hr2_pos.ne']; linarith
        rw [hval, div_le_iff₀ hr1_pos]; linarith [h1b.1, h2b.2]
      · have hval : 2 * (r₁⁻¹ * (r₂⁻¹ * ⟪x₁ - v, x₂ - v⟫)) = r₁ / r₂ := by
          field_simp [hr1_pos.ne', hr2_pos.ne']; linarith
        rw [hval, div_le_iff₀ hr2_pos]; linarith [h2b.1, h1b.2]
    have hdist_sq : (dist (φ ⟨r₁, hr₁⟩) (φ ⟨r₂, hr₂⟩)) ^ 2 ≥ 1 / 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hφ_norm ⟨r₁, hr₁⟩, hφ_norm ⟨r₂, hr₂⟩]
      linarith
    have hdist_nn : 0 ≤ dist (φ ⟨r₁, hr₁⟩) (φ ⟨r₂, hr₂⟩) := dist_nonneg
    nlinarith
  have hφ_inj : Function.Injective φ := by
    intro r₁ r₂ heq
    by_contra hne
    have hsep := hφ_sep r₁ r₂ hne
    rw [heq, dist_self] at hsep
    linarith
  let U : Finset (ℝ^n) := Finset.univ.image φ
  have hU_card : U.card = D.card := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
  rw [← hU_card]
  refine card_separated_unit_sphere_le hn U ?_ ?_
  · intro u hu
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
    exact hφ_norm r
  · intro u hu w hw huw
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hw
    exact hφ_sep r₁ r₂ (fun h => huw (congrArg φ h))

private lemma distinct_dists_card_le {n : ℕ} (hn : 0 < n) {S : Finset (ℝ^n)}
    (hS : (S : Set (ℝ^n)).IsIsosceles) {v : ℝ^n} (hv : v ∈ S) :
    ((S.erase v).image (fun x => dist v x)).card ≤ 2 * n * 5 ^ n := by
  let D := (S.erase v).image (fun x => dist v x)
  have hD_pos : ∀ r ∈ D, 0 < r := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact dist_pos.mpr (Finset.mem_erase.mp hx).1.symm
  have hcover : ∀ (T : Finset ℝ), T ⊆ D →
      ∃ (k : ℕ) (r : Fin k → ℝ),
        (∀ i, r i ∈ T) ∧ (∀ i j : Fin k, i < j → 2 * r i < r j) ∧
        (∀ x ∈ T, ∃ i : Fin k, r i ≤ x ∧ x ≤ 2 * r i) := by
    intro T
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | h m ih =>
      intro hTD
      by_cases hT : T.Nonempty
      · let r0 := T.min' hT
        have hr0_mem : r0 ∈ T := Finset.min'_mem T hT
        let T' := T.filter (fun x => 2 * r0 < x)
        have hT'_sub : T' ⊆ T := Finset.filter_subset _ _
        have hT'_ssub : T' ⊂ T := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hT'_sub, fun heq => ?_⟩
          have hmem : r0 ∈ T' := heq.symm ▸ hr0_mem
          have hgt : 2 * r0 < r0 := (Finset.mem_filter.mp hmem).2
          linarith [hD_pos r0 (hTD hr0_mem)]
        have hT'_lt : T'.card < m := by rw [← hcard]; exact Finset.card_lt_card hT'_ssub
        obtain ⟨k, r', hr'_mem, hr'_step, hr'_cov⟩ := ih T'.card hT'_lt T' rfl (hT'_sub.trans hTD)
        let r : Fin (k + 1) → ℝ := Fin.cons r0 r'
        refine ⟨k + 1, r, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases hr0_mem (fun j => hT'_sub (hr'_mem j)) i
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j
            exact (Finset.mem_filter.mp (hr'_mem j')).2
          · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j' h => ?_) j
            exact hr'_step i' j' (Fin.succ_lt_succ_iff.mp h)
        · intro x hx
          by_cases hle : x ≤ 2 * r0
          · exact ⟨0, Finset.min'_le T x hx, hle⟩
          · push Not at hle
            have hx' : x ∈ T' := Finset.mem_filter.mpr ⟨hx, hle⟩
            obtain ⟨j, h1, h2⟩ := hr'_cov x hx'
            exact ⟨j.succ, h1, h2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun x hx => by simp at hx⟩
  obtain ⟨k, r, hr_mem, hr_step, hr_cov⟩ := hcover D Subset.rfl
  have hk_le : k ≤ n := by
    have hex : ∀ i : Fin k, ∃ x ∈ S.erase v, dist v x = r i := fun i =>
      Finset.mem_image.mp (hr_mem i)
    choose x hx_mem hx_dist using hex
    refine gram_chain_le_dim (fun i => x i - v) r (fun i => hD_pos (r i) (hr_mem i))
      (fun i => by rw [← dist_eq_norm, dist_comm, hx_dist i]) hr_step ?_
    intro i j hij
    have hxi_ne_v : x i ≠ v := (Finset.mem_erase.mp (hx_mem i)).1
    have hxj_ne_v : x j ≠ v := (Finset.mem_erase.mp (hx_mem j)).1
    have hri_ne_rj : r i ≠ r j := by
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hr_step i j h, hD_pos (r i) (hr_mem i)]
      · linarith [hr_step j i h, hD_pos (r j) (hr_mem j)]
    have hxi_ne_xj : x i ≠ x j := fun h => hri_ne_rj (by rw [← hx_dist i, ← hx_dist j, h])
    have hiso := hS.2 (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr (Finset.mem_erase.mp (hx_mem i)).2)
      (Finset.mem_coe.mpr (Finset.mem_erase.mp (hx_mem j)).2) hxi_ne_v.symm hxi_ne_xj hxj_ne_v.symm
    dsimp only at hiso
    unfold _root_.IsIsosceles at hiso
    rw [hx_dist i, dist_comm (x j) v, hx_dist j] at hiso
    have hdist_sub : dist (x i - v) (x j - v) = dist (x i) (x j) := by
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
    rw [hdist_sub]
    rcases hiso with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr h
    · exact (hri_ne_rj h.symm).elim
  have hD_sub : D ⊆ Finset.univ.biUnion (fun i : Fin k =>
      D.filter (fun x => r i ≤ x ∧ x ≤ (3 / 2 : ℝ) * r i) ∪
      D.filter (fun x => (3 / 2 : ℝ) * r i ≤ x ∧ x ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) * r i))) := by
    intro x hx
    rw [Finset.mem_biUnion]
    obtain ⟨i, h1, h2⟩ := hr_cov x hx
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hmid : x ≤ (3 / 2 : ℝ) * r i
    · exact Or.inl ⟨hx, h1, hmid⟩
    · exact Or.inr ⟨hx, le_of_not_ge hmid, by linarith [hD_pos (r i) (hr_mem i)]⟩
  calc D.card
      ≤ (Finset.univ.biUnion (fun i : Fin k =>
          D.filter (fun x => r i ≤ x ∧ x ≤ (3 / 2 : ℝ) * r i) ∪
          D.filter (fun x => (3 / 2 : ℝ) * r i ≤ x ∧ x ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) * r i)))).card :=
        Finset.card_le_card hD_sub
    _ ≤ ∑ i : Fin k, (D.filter (fun x => r i ≤ x ∧ x ≤ (3 / 2 : ℝ) * r i) ∪
          D.filter (fun x => (3 / 2 : ℝ) * r i ≤ x ∧ x ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) * r i))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, (5 ^ n + 5 ^ n) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.card_union_le _ _).trans ?_
        have hri_pos : 0 < r i := hD_pos (r i) (hr_mem i)
        have hb1 := distinct_dists_in_band_le hn hS hv (r i) hri_pos
        have hb2 := distinct_dists_in_band_le hn hS hv ((3 / 2 : ℝ) * r i) (by linarith)
        exact Nat.add_le_add hb1 hb2
    _ = k * (2 * 5 ^ n) := by simp [two_mul]
    _ ≤ n * (2 * 5 ^ n) := Nat.mul_le_mul_right _ hk_le
    _ = 2 * n * 5 ^ n := by ring

/- ## Section 3: Explicit finite upper bound on isosceles sets in `ℝ^n` -/

private lemma exists_isosceles_card_bound (n : ℕ) :
    ∃ M : ℕ, ∀ S : Finset (ℝ^n), (S : Set (ℝ^n)).IsIsosceles → S.card ≤ M := by
  induction n with
  | zero =>
    refine ⟨1, fun S _ => ?_⟩
    calc S.card ≤ Fintype.card (Fin 0 → ℝ) := by
          have : S.card ≤ (Finset.univ : Finset (ℝ^0)).card := Finset.card_le_univ S
          simpa using this
      _ = 1 := by simp
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    let B : ℕ := 2 * (n + 1) * 5 ^ (n + 1)
    refine ⟨1 + B * (1 + B * M), fun S hS => ?_⟩
    by_cases hSne : S.Nonempty
    · obtain ⟨v, hv⟩ := hSne
      let D := (S.erase v).image (fun x => dist v x)
      have hD_card : D.card ≤ B := distinct_dists_card_le (Nat.succ_pos n) hS hv
      have hfiber : ∀ r ∈ D, ((S.erase v).filter (fun x => dist v x = r)).card ≤ 1 + B * M := by
        intro r hr
        let Sr := (S.erase v).filter (fun x => dist v x = r)
        change Sr.card ≤ 1 + B * M
        by_cases hSr : Sr.Nonempty
        · obtain ⟨w, hw⟩ := hSr
          have hw_ne_v : w ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1
          have hSr_iso : (Sr : Set (ℝ^(n + 1))).IsIsosceles := by
            refine ⟨⟨w, hw⟩, hS.2.mono ?_⟩
            intro x hx
            exact Finset.mem_coe.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
          let D2 := (Sr.erase w).image (fun x => dist w x)
          have hD2_card : D2.card ≤ B := distinct_dists_card_le (Nat.succ_pos n) hSr_iso hw
          have hfiber2 : ∀ s ∈ D2, ((Sr.erase w).filter (fun x => dist w x = s)).card ≤ M := by
            intro s hs
            let Srs := (Sr.erase w).filter (fun x => dist w x = s)
            change Srs.card ≤ M
            by_cases hSrs : Srs.Nonempty
            · obtain ⟨x0, hx0⟩ := hSrs
              let φ : ℝ^(n + 1) →ₗ[ℝ] ℝ := (innerSL ℝ (w - v)).toLinearMap
              let W : Submodule ℝ (ℝ^(n + 1)) := LinearMap.ker φ
              have hφ_surj : LinearMap.range φ = ⊤ := by
                rw [Submodule.eq_top_iff']
                intro y
                have hnwv1 : ‖w - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw_ne_v)
                refine ⟨(y / ‖w - v‖ ^ 2) • (w - v), ?_⟩
                change ⟪w - v, (y / ‖w - v‖ ^ 2) • (w - v)⟫ = y
                rw [inner_smul_right, real_inner_self_eq_norm_sq]
                field_simp [hnwv1]
              have hfinrank_W : Module.finrank ℝ W = n := by
                have hrt := LinearMap.finrank_range_add_finrank_ker φ
                have hE : Module.finrank ℝ (ℝ^(n + 1)) = n + 1 := by simp
                have hR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
                rw [hφ_surj, finrank_top, hR, hE] at hrt
                change 1 + Module.finrank ℝ W = n + 1 at hrt
                omega
              let eW : W ≃ₗᵢ[ℝ] ℝ^n :=
                (stdOrthonormalBasis ℝ W).reindex
                  (Fintype.equivOfCardEq (by simp [hfinrank_W])) |>.repr
              have hmemW : ∀ x ∈ Srs, x - x0 ∈ W := by
                intro x hx
                have hxv : dist v x = r := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2).2
                have hxw : dist w x = s := (Finset.mem_filter.mp hx).2
                have hx0v : dist v x0 = r := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hx0).1).2).2
                have hx0w : dist w x0 = s := (Finset.mem_filter.mp hx0).2
                have h1 : ‖x - v‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hxv]
                have h2 : ‖x - w‖ ^ 2 = s ^ 2 := by rw [← dist_eq_norm, dist_comm, hxw]
                have h3 : ‖x0 - v‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hx0v]
                have h4 : ‖x0 - w‖ ^ 2 = s ^ 2 := by rw [← dist_eq_norm, dist_comm, hx0w]
                rw [norm_sub_sq_real] at h1 h2 h3 h4
                change ⟪w - v, x - x0⟫ = 0
                rw [inner_sub_left, inner_sub_right, inner_sub_right]
                linarith [h1, h2, h3, h4, real_inner_comm x v, real_inner_comm x w,
                  real_inner_comm x0 v, real_inner_comm x0 w]
              let f : {x // x ∈ Srs} → ℝ^n := fun x => eW ⟨x.1 - x0, hmemW x.1 x.2⟩
              have hf_dist : ∀ x y : {x // x ∈ Srs}, dist (f x) (f y) = dist x.1 y.1 := by
                intro x y
                dsimp only [f]
                rw [eW.isometry.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
                  sub_sub_sub_cancel_right]
              have hf_inj : Function.Injective f := by
                intro x y heq
                apply Subtype.ext
                have h0 : dist x.1 y.1 = 0 := by rw [← hf_dist x y, heq, dist_self]
                exact dist_eq_zero.mp h0
              let T : Finset (ℝ^n) := Finset.univ.image f
              have hT_card : T.card = Srs.card := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
              have hT_iso : (T : Set (ℝ^n)).IsIsosceles := by
                refine ⟨⟨f ⟨x0, hx0⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ _))⟩, ?_⟩
                intro a ha b hb c hc hab hbc hac
                obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
                obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
                obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
                have hxy : x.1 ≠ y.1 := fun h => hab (congrArg f (Subtype.ext h))
                have hyz : y.1 ≠ z.1 := fun h => hbc (congrArg f (Subtype.ext h))
                have hxz : x.1 ≠ z.1 := fun h => hac (congrArg f (Subtype.ext h))
                have hxS : x.1 ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp x.2).1).2).1).2
                have hyS : y.1 ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp y.2).1).2).1).2
                have hzS : z.1 ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp z.2).1).2).1).2
                have hiso := hS.2 hxS hyS hzS hxy hyz hxz
                dsimp only at hiso ⊢
                unfold _root_.IsIsosceles at hiso ⊢
                rw [hf_dist x y, hf_dist y z, hf_dist z x]
                exact hiso
              rw [← hT_card]
              exact hM T hT_iso
            · rw [Finset.not_nonempty_iff_eq_empty] at hSrs
              rw [hSrs, Finset.card_empty]; exact Nat.zero_le M
          have hSr_eq : Sr.card = 1 + (Sr.erase w).card := by
            have := Finset.card_erase_add_one hw; omega
          have hpart2 : (Sr.erase w).card ≤ ∑ s ∈ D2, ((Sr.erase w).filter (fun x => dist w x = s)).card := by
            have hsub2 : Sr.erase w ⊆ D2.biUnion (fun s => (Sr.erase w).filter (fun x => dist w x = s)) := by
              intro x hx
              rw [Finset.mem_biUnion]
              exact ⟨dist w x, Finset.mem_image_of_mem _ hx, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
            exact (Finset.card_le_card hsub2).trans Finset.card_biUnion_le
          have hsum2 : ∑ s ∈ D2, ((Sr.erase w).filter (fun x => dist w x = s)).card ≤ B * M := by
            calc ∑ s ∈ D2, ((Sr.erase w).filter (fun x => dist w x = s)).card
                ≤ ∑ _s ∈ D2, M := Finset.sum_le_sum hfiber2
              _ = D2.card * M := by simp
              _ ≤ B * M := Nat.mul_le_mul_right M hD2_card
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hSr
          rw [hSr, Finset.card_empty]; exact Nat.zero_le _
      have hS_eq : S.card = 1 + (S.erase v).card := by
        have := Finset.card_erase_add_one hv; omega
      have hpart1 : (S.erase v).card ≤ ∑ r ∈ D, ((S.erase v).filter (fun x => dist v x = r)).card := by
        have hsub1 : S.erase v ⊆ D.biUnion (fun r => (S.erase v).filter (fun x => dist v x = r)) := by
          intro x hx
          rw [Finset.mem_biUnion]
          exact ⟨dist v x, Finset.mem_image_of_mem _ hx, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
        exact (Finset.card_le_card hsub1).trans Finset.card_biUnion_le
      have hsum1 : ∑ r ∈ D, ((S.erase v).filter (fun x => dist v x = r)).card ≤ B * (1 + B * M) := by
        calc ∑ r ∈ D, ((S.erase v).filter (fun x => dist v x = r)).card
            ≤ ∑ _r ∈ D, (1 + B * M) := Finset.sum_le_sum hfiber
          _ = D.card * (1 + B * M) := by simp
          _ ≤ B * (1 + B * M) := Nat.mul_le_mul_right _ hD_card
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      rw [hSne, Finset.card_empty]; exact Nat.zero_le _

/- ## Section 4: Alweiss lower-bound construction and main theorem -/

theorem erdos_503.variants.lower_bound (n : ℕ) :
    (n + 1).choose 2 ≤ sSup {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨M, hM⟩ := exists_isosceles_card_bound n
    have hbdd : BddAbove {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)} := by
      refine ⟨M, ?_⟩
      rintro m ⟨A, hA, rfl⟩
      by_cases hfin : A.Finite
      · have hcard : A.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card A hfin
        rw [hcard]
        have hA' : (hfin.toFinset : Set (ℝ^n)).IsIsosceles := by simpa [Set.Finite.coe_toFinset] using hA
        exact hM hfin.toFinset hA'
      · rw [Set.Infinite.ncard hfin]; exact Nat.zero_le M
    let E := ℝ^(n + 1)
    let ones : E := ∑ i : Fin (n + 1), EuclideanSpace.single i (1 : ℝ)
    let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ ones).toLinearMap
    let W : Submodule ℝ E := LinearMap.ker φ
    have hsum_single : ∀ (s : Finset (Fin (n + 1))) (j : Fin (n + 1)),
        (∑ i ∈ s, EuclideanSpace.single i (1 : ℝ)) j = if j ∈ s then (1 : ℝ) else 0 := by
      intro s j
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, PiLp.add_apply, ih]
        change (EuclideanSpace.single a (1 : ℝ)) j + (if j ∈ s then (1 : ℝ) else 0) = _
        rw [PiLp.single_apply]
        by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja]
    have hones_i : ∀ i : Fin (n + 1), ones i = 1 := by
      intro i
      dsimp only [ones]
      rw [hsum_single Finset.univ i]
      simp
    have hφ_apply : ∀ v : E, φ v = ∑ i : Fin (n + 1), v i := by
      intro v
      change ⟪ones, v⟫ = ∑ i : Fin (n + 1), v i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, hones_i]
    have hφ_surj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine ⟨EuclideanSpace.single (0 : Fin (n + 1)) y, ?_⟩
      rw [hφ_apply]
      simp [PiLp.single_apply]
    have hfinrank_W : Module.finrank ℝ W = n := by
      have hrt := LinearMap.finrank_range_add_finrank_ker φ
      have hE : Module.finrank ℝ E = n + 1 := by simp [E]
      have hR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
      rw [hφ_surj, finrank_top, hR, hE] at hrt
      change 1 + Module.finrank ℝ W = n + 1 at hrt
      omega
    let eW : W ≃ₗᵢ[ℝ] ℝ^n :=
      (stdOrthonormalBasis ℝ W).reindex
        (Fintype.equivOfCardEq (by simp [hfinrank_W])) |>.repr
    let c : E := ((2 : ℝ) / ((n + 1 : ℕ) : ℝ)) • ones
    let raw : Finset (Fin (n + 1)) → E := fun s =>
      (∑ i ∈ s, EuclideanSpace.single i (1 : ℝ)) - c
    have hraw_coord : ∀ (s : Finset (Fin (n + 1))) (j : Fin (n + 1)),
        raw s j = (if j ∈ s then (1 : ℝ) else 0) - (2 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      intro s j
      dsimp only [raw, c]
      change ((∑ i ∈ s, EuclideanSpace.single i (1 : ℝ)) -
        ((2 : ℝ) / ((n + 1 : ℕ) : ℝ)) • ones) j = _
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsum_single s j, hones_i j, mul_one]
    have hraw_mem : ∀ s ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard 2, raw s ∈ W := by
      intro s hs
      have hsc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
      change φ (raw s) = 0
      rw [hφ_apply]
      simp_rw [hraw_coord s, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hscR : (s.card : ℝ) = 2 := by exact_mod_cast hsc
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hscR]
      field_simp [hpos]; ring
    let P2 := (Finset.univ : Finset (Fin (n + 1))).powersetCard 2
    let p : {s // s ∈ P2} → ℝ^n := fun s => eW ⟨raw s.1, hraw_mem s.1 s.2⟩
    have hdist_sq : ∀ s t : {s // s ∈ P2}, s ≠ t →
        dist (p s) (p t) ^ 2 = 2 ∨ dist (p s) (p t) ^ 2 = 4 := by
      intro s t hst
      have hs_card : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
      have ht_card : t.1.card = 2 := (Finset.mem_powersetCard.mp t.2).2
      have hs_ne_t : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      have hsq : dist (p s) (p t) ^ 2 =
          ∑ j : Fin (n + 1), ((if j ∈ s.1 then (1 : ℝ) else 0) - (if j ∈ t.1 then 1 else 0)) ^ 2 := by
        dsimp only [p]
        rw [eW.isometry.dist_eq, Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        have hdiff : (raw s.1 - raw t.1) j =
            (if j ∈ s.1 then (1 : ℝ) else 0) - (if j ∈ t.1 then (1 : ℝ) else 0) := by
          rw [PiLp.sub_apply, hraw_coord s.1 j, hraw_coord t.1 j]; ring
        rw [hdiff]
      have hsym : ∑ j : Fin (n + 1),
            ((if j ∈ s.1 then (1 : ℝ) else 0) - (if j ∈ t.1 then 1 else 0)) ^ 2 =
          (((s.1 \ t.1).card + (t.1 \ s.1).card : ℕ) : ℝ) := by
        have hterm : ∀ j : Fin (n + 1),
            ((if j ∈ s.1 then (1 : ℝ) else 0) - (if j ∈ t.1 then 1 else 0)) ^ 2 =
            (if j ∈ s.1 \ t.1 then (1 : ℝ) else 0) + (if j ∈ t.1 \ s.1 then (1 : ℝ) else 0) := by
          intro j
          by_cases hjs : j ∈ s.1 <;> by_cases hjt : j ∈ t.1 <;> simp [hjs, hjt]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_add]
      rw [hsq, hsym]
      have hcap_lt : (s.1 ∩ t.1).card < 2 := by
        by_contra hge
        push Not at hge
        have h1 : s.1 ∩ t.1 = s.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2 : s.1 ∩ t.1 = t.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hs_ne_t (h1.symm.trans h2)
      have hs1 : (s.1 \ t.1).card + (s.1 ∩ t.1).card = 2 := by
        rw [Finset.card_sdiff_add_card_inter, hs_card]
      have ht1 : (t.1 \ s.1).card + (t.1 ∩ s.1).card = 2 := by
        rw [Finset.card_sdiff_add_card_inter, ht_card]
      have hcomm : (t.1 ∩ s.1).card = (s.1 ∩ t.1).card := by rw [Finset.inter_comm]
      have hsum_cases : (s.1 \ t.1).card + (t.1 \ s.1).card = 2 ∨
          (s.1 \ t.1).card + (t.1 \ s.1).card = 4 := by omega
      rcases hsum_cases with h | h <;> [left; right] <;> exact_mod_cast h
    have hp_dist : ∀ s t : {s // s ∈ P2}, s ≠ t →
        dist (p s) (p t) = √2 ∨ dist (p s) (p t) = 2 := by
      intro s t hst
      rcases hdist_sq s t hst with h2 | h4
      · left
        have hd : 0 ≤ dist (p s) (p t) := dist_nonneg
        rw [← Real.sqrt_sq hd, h2]
      · right
        have hd : 0 ≤ dist (p s) (p t) := dist_nonneg
        nlinarith
    have hp_inj : Function.Injective p := by
      intro s t heq
      by_contra hne
      rcases hdist_sq s t hne with h2 | h4 <;> rw [heq, dist_self] at * <;> norm_num at *
    let Af : Finset (ℝ^n) := Finset.univ.image p
    have hAf_card : Af.card = (n + 1).choose 2 := by
      rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hAf_ne : (Af : Set (ℝ^n)).Nonempty := by
      have hpos : 0 < Af.card := by
        rw [hAf_card]
        exact Nat.choose_pos (by omega)
      exact Finset.coe_nonempty.mpr (Finset.card_pos.mp hpos)
    have hAf_iso : (Af : Set (ℝ^n)).IsIsosceles := by
      refine ⟨hAf_ne.to_subtype, ?_⟩
      intro x hx y hy z hz hxy hyz hxz
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      have hst : s ≠ t := fun h => hxy (congrArg p h)
      have htu : t ≠ u := fun h => hyz (congrArg p h)
      have hus : u ≠ s := fun h => hxz (congrArg p h.symm)
      unfold _root_.IsIsosceles
      rcases hp_dist s t hst with h1 | h1 <;>
      rcases hp_dist t u htu with h2 | h2 <;>
      rcases hp_dist u s hus with h3 | h3 <;>
      simp [h1, h2, h3]
    have hmem : (n + 1).choose 2 ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)} := by
      refine ⟨(Af : Set (ℝ^n)), hAf_iso, ?_⟩
      rw [Set.ncard_coe_finset, hAf_card]
    exact le_csSup hbdd hmem

end OpenProofs.Erdos503
