import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.QuotientRing

/-!
# Minkowski Reduction of Determinant-1 Ternary Forms and Sums of Three Distinct Squares

We prove:
1. Every positive definite symmetric `3 × 3` integer matrix `A` with `det A = 1` factors as
   `A = Pᵀ * P` for some `P ∈ SL₃(ℤ)` (via explicit Cholesky + Minkowski's convex body theorem
   in `ℝ³` + Bezout unimodular completion + elementary 2D reduction).
2. Every reduced positive definite binary quadratic form `(a, b, c)` of discriminant `-m`
   (`4ac - b² = m`, `0 < a ≤ c`, `|b| ≤ a`) in the genus `2 f(x₀, y₀) ≡ -1 (mod m)` embeds into
   a determinant-1 ternary form, producing a representation `w₀² + w₁² + w₂² = m`, with at most
   `2` reduced forms mapping to the same sorted triple of absolute values.
3. For square-free `m > 3` with `m ≡ 3 (mod 8)`, at most `2 ^ ω(m)` solutions have a repeated
   coordinate (`2x² + z² = m`), so `|GenusZeroForms m| > 2 * 2 ^ ω(m)` yields a representation
   of `m` as a sum of three strictly increasing odd squares.
-/

open Matrix MeasureTheory Set Finset
open scoped Real

namespace OpenProofs.Lib

/-- Explicit 3×3 matrix constructor whose entries reduce by `rfl`. -/
private def mat3 {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) : Matrix (Fin 3) (Fin 3) α
  | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
  | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
  | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

/-- Explicit 2×2 matrix constructor whose entries reduce by `rfl`. -/
private def mat2 {α : Type*} (a00 a01 a10 a11 : α) : Matrix (Fin 2) (Fin 2) α
  | 0, 0 => a00 | 0, 1 => a01
  | 1, 0 => a10 | 1, 1 => a11

private lemma mat3_det {α : Type*} [CommRing α] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det =
      a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
      a02 * a10 * a21 - a02 * a11 * a20 := by
  rw [Matrix.det_fin_three]
  rfl

private lemma mat2_det {α : Type*} [CommRing α] (a00 a01 a10 a11 : α) :
    (mat2 a00 a01 a10 a11).det = a00 * a11 - a01 * a10 := by
  rw [Matrix.det_fin_two]
  rfl

/-! ### Section 1: Elementary 2D reduction of det-1 positive definite symmetric matrices -/

private lemma matrix_2x2_det_one_cholesky_int_aux :
    ∀ (N : ℕ) (a b c : ℤ),
      0 < a → a * c - b ^ 2 = 1 →
      2 * (a.toNat + c.toNat) + (if c < a then 1 else 0) ≤ N →
      ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.det = 1 ∧ Qᵀ * Q = mat2 a b b c := by
  intro N
  induction N with
  | zero =>
    intro a b c ha _ hN
    omega
  | succ N ih =>
    intro a b c ha hdet hN
    have hc : 0 < c := by nlinarith [sq_nonneg b]
    by_cases hca : c < a
    · have hdet' : c * a - (-b) ^ 2 = 1 := by linarith
      have hmeas : 2 * (c.toNat + a.toNat) + (if a < c then 1 else 0) ≤ N := by
        have hnot : ¬ (a < c) := not_lt.mpr hca.le
        simp only [if_pos hca] at hN
        simp only [if_neg hnot]
        omega
      obtain ⟨Q, hQdet, hQeq⟩ := ih c (-b) a hc hdet' hmeas
      let S : Matrix (Fin 2) (Fin 2) ℤ := mat2 0 (-1) 1 0
      refine ⟨Q * S, ?_, ?_⟩
      · rw [Matrix.det_mul, hQdet, mat2_det]; ring
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q S, hQeq]
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [S, mat2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    · have hac : a ≤ c := not_lt.mp hca
      by_cases hb_hi : a < 2 * b
      · let b' := b - a
        let c' := c - 2 * b + a
        have hdet' : a * c' - b' ^ 2 = 1 := by dsimp [b', c']; linarith
        have hc' : 0 < c' := by nlinarith [sq_nonneg b']
        have hc'_lt : c' < c := by dsimp [c']; linarith
        have hmeas : 2 * (a.toNat + c'.toNat) + (if c' < a then 1 else 0) ≤ N := by
          simp only [if_neg hca] at hN
          split_ifs <;> omega
        obtain ⟨Q, hQdet, hQeq⟩ := ih a b' c' ha hdet' hmeas
        let T : Matrix (Fin 2) (Fin 2) ℤ := mat2 1 1 0 1
        refine ⟨Q * T, ?_, ?_⟩
        · rw [Matrix.det_mul, hQdet, mat2_det]; ring
        · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q T, hQeq]
          ext i j
          fin_cases i <;> fin_cases j <;>
            (simp [T, mat2, b', c', Matrix.mul_apply, Fin.sum_univ_two]; try ring)
      · by_cases hb_lo : 2 * b < -a
        · let b' := b + a
          let c' := c + 2 * b + a
          have hdet' : a * c' - b' ^ 2 = 1 := by dsimp [b', c']; linarith
          have hc' : 0 < c' := by nlinarith [sq_nonneg b']
          have hc'_lt : c' < c := by dsimp [c']; linarith
          have hmeas : 2 * (a.toNat + c'.toNat) + (if c' < a then 1 else 0) ≤ N := by
            simp only [if_neg hca] at hN
            split_ifs <;> omega
          obtain ⟨Q, hQdet, hQeq⟩ := ih a b' c' ha hdet' hmeas
          let T : Matrix (Fin 2) (Fin 2) ℤ := mat2 1 (-1) 0 1
          refine ⟨Q * T, ?_, ?_⟩
          · rw [Matrix.det_mul, hQdet, mat2_det]; ring
          · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q T, hQeq]
            ext i j
            fin_cases i <;> fin_cases j <;>
              (simp [T, mat2, b', c', Matrix.mul_apply, Fin.sum_univ_two]; try ring)
        · have ha1 : a = 1 := by nlinarith
          have hb0 : b = 0 := by omega
          have hc1 : c = 1 := by nlinarith
          refine ⟨1, Matrix.det_one, ?_⟩
          subst ha1; subst hb0; subst hc1
          ext i j
          fin_cases i <;> fin_cases j <;> simp [mat2]

lemma matrix_2x2_det_one_factor (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : Bᵀ = B) (hdet : B.det = 1) (h00 : 0 < B 0 0) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.det = 1 ∧ Qᵀ * Q = B := by
  have h10 : B 1 0 = B 0 1 := by
    have := congrFun (congrFun hsym 0) 1
    simpa using this
  have hdet' : B 0 0 * B 1 1 - (B 0 1) ^ 2 = 1 := by
    rw [Matrix.det_fin_two, h10] at hdet
    linarith
  obtain ⟨Q, hQdet, hQeq⟩ := matrix_2x2_det_one_cholesky_int_aux
    (2 * ((B 0 0).toNat + (B 1 1).toNat) + (if B 1 1 < B 0 0 then 1 else 0))
    (B 0 0) (B 0 1) (B 1 1) h00 hdet' le_rfl
  refine ⟨Q, hQdet, ?_⟩
  rw [hQeq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2, h10]

/-! ### Section 2: Explicit 3×3 Cholesky + Minkowski theorem for det-1 positive definite matrices -/

/-- Explicit upper-triangular Cholesky factor `L` for a symmetric `3 × 3` integer matrix `A`
with `det A = 1`, `A 0 0 > 0`, and `A 0 0 * A 1 1 - (A 0 1)^2 > 0`. -/
private noncomputable def cholesky3 (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a00 : ℝ := A 0 0
  let a01 : ℝ := A 0 1
  let a02 : ℝ := A 0 2
  let a11 : ℝ := A 1 1
  let a12 : ℝ := A 1 2
  let d2 : ℝ := a00 * a11 - a01 ^ 2
  mat3 (Real.sqrt a00) (a01 / Real.sqrt a00) (a02 / Real.sqrt a00)
       0 (Real.sqrt (d2 / a00)) ((a00 * a12 - a01 * a02) / Real.sqrt (a00 * d2))
       0 0 (Real.sqrt (1 / d2))

private lemma cholesky3_det (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hd1 : 0 < A 0 0) (hd2 : 0 < A 0 0 * A 1 1 - (A 0 1) ^ 2) :
    (cholesky3 A).det = 1 := by
  have h1 : (0 : ℝ) < (A 0 0 : ℝ) := Int.cast_pos.mpr hd1
  have h2 : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - ((A 0 1 : ℝ)) ^ 2 := by exact_mod_cast hd2
  unfold cholesky3
  rw [mat3_det]
  set d2 : ℝ := (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2
  have hsimp : Real.sqrt (A 0 0 : ℝ) * Real.sqrt (d2 / (A 0 0 : ℝ)) * Real.sqrt (1 / d2) -
      Real.sqrt (A 0 0 : ℝ) * ((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) /
        Real.sqrt ((A 0 0 : ℝ) * d2) * 0 -
      (A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ) * 0 * Real.sqrt (1 / d2) +
      (A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ) *
        (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) /
          Real.sqrt ((A 0 0 : ℝ) * d2)) * 0 +
      (A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ) * 0 * 0 -
      (A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ) * Real.sqrt (d2 / (A 0 0 : ℝ)) * 0 =
      Real.sqrt (A 0 0 : ℝ) * Real.sqrt (d2 / (A 0 0 : ℝ)) * Real.sqrt (1 / d2) := by ring
  calc
    _ = Real.sqrt (A 0 0 : ℝ) * Real.sqrt (d2 / (A 0 0 : ℝ)) * Real.sqrt (1 / d2) := by ring
    _ = Real.sqrt ((A 0 0 : ℝ) * (d2 / (A 0 0 : ℝ)) * (1 / d2)) := by
          rw [← Real.sqrt_mul h1.le, ← Real.sqrt_mul (by positivity)]
    _ = Real.sqrt 1 := by congr 1; field_simp [h1.ne', h2.ne']
    _ = 1 := Real.sqrt_one

private lemma cholesky3_mul_self (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Aᵀ = A) (hdet : A.det = 1)
    (hd1 : 0 < A 0 0) (hd2 : 0 < A 0 0 * A 1 1 - (A 0 1) ^ 2) :
    (cholesky3 A)ᵀ * (cholesky3 A) = A.map (Int.cast : ℤ → ℝ) := by
  have h10 : A 1 0 = A 0 1 := by have := congrFun (congrFun hsym 0) 1; simpa using this
  have h20 : A 2 0 = A 0 2 := by have := congrFun (congrFun hsym 0) 2; simpa using this
  have h21 : A 2 1 = A 1 2 := by have := congrFun (congrFun hsym 1) 2; simpa using this
  have h1 : (0 : ℝ) < (A 0 0 : ℝ) := Int.cast_pos.mpr hd1
  have h2 : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - ((A 0 1 : ℝ)) ^ 2 := by exact_mod_cast hd2
  have hdetR : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) -
      (A 0 0 : ℝ) * (A 1 2 : ℝ) * (A 1 2 : ℝ) -
      (A 0 1 : ℝ) * (A 0 1 : ℝ) * (A 2 2 : ℝ) +
      (A 0 1 : ℝ) * (A 1 2 : ℝ) * (A 0 2 : ℝ) +
      (A 0 2 : ℝ) * (A 0 1 : ℝ) * (A 1 2 : ℝ) -
      (A 0 2 : ℝ) * (A 1 1 : ℝ) * (A 0 2 : ℝ) = 1 := by
    rw [Matrix.det_fin_three, h10, h20, h21] at hdet
    have := congrArg (Int.cast : ℤ → ℝ) hdet
    push_cast at this
    linarith
  have hsq1 : Real.sqrt (A 0 0 : ℝ) ^ 2 = (A 0 0 : ℝ) := Real.sq_sqrt h1.le
  have hsq1' : Real.sqrt (A 0 0 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  set d2 : ℝ := (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2
  have hsq2 : Real.sqrt (d2 / (A 0 0 : ℝ)) ^ 2 = d2 / (A 0 0 : ℝ) := Real.sq_sqrt (by positivity)
  have hsq12 : Real.sqrt ((A 0 0 : ℝ) * d2) ^ 2 = (A 0 0 : ℝ) * d2 := Real.sq_sqrt (by positivity)
  have hsq12' : Real.sqrt ((A 0 0 : ℝ) * d2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqd2 : Real.sqrt (1 / d2) ^ 2 = 1 / d2 := Real.sq_sqrt (by positivity)
  have hratio : Real.sqrt (d2 / (A 0 0 : ℝ)) / Real.sqrt ((A 0 0 : ℝ) * d2) = 1 / (A 0 0 : ℝ) := by
    rw [div_eq_div_iff hsq12' h1.ne', one_mul]
    have hnn1 : 0 ≤ Real.sqrt (d2 / (A 0 0 : ℝ)) * (A 0 0 : ℝ) := by positivity
    have hnn2 : 0 ≤ Real.sqrt ((A 0 0 : ℝ) * d2) := Real.sqrt_nonneg _
    rw [← sq_eq_sq₀ hnn1 hnn2, mul_pow, hsq2, hsq12]
    field_simp [h1.ne']
  ext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · -- (0, 0)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, mul_zero, add_zero]
    rw [← sq, hsq1]
  · -- (0, 1)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, mul_zero, zero_mul, add_zero]
    rw [mul_div_cancel₀ _ hsq1']
  · -- (0, 2)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, zero_mul, add_zero]
    rw [mul_div_cancel₀ _ hsq1']
  · -- (1, 0)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, mul_zero, add_zero, h10]
    rw [div_mul_cancel₀ _ hsq1']
  · -- (1, 1)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, mul_zero, add_zero]
    have t1 : (A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ)) =
        (A 0 1 : ℝ) ^ 2 / (A 0 0 : ℝ) := by rw [div_mul_div_comm, ← sq, ← sq, hsq1]
    have t2 : Real.sqrt (d2 / (A 0 0 : ℝ)) * Real.sqrt (d2 / (A 0 0 : ℝ)) = d2 / (A 0 0 : ℝ) := by
      rw [← sq, hsq2]
    change (A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ)) +
      Real.sqrt (d2 / (A 0 0 : ℝ)) * Real.sqrt (d2 / (A 0 0 : ℝ)) = (A 1 1 : ℝ)
    rw [t1, t2]
    dsimp [d2]; field_simp [h1.ne']; ring
  · -- (1, 2)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, zero_mul, add_zero]
    change (A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ)) +
      Real.sqrt (d2 / (A 0 0 : ℝ)) * (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) /
        Real.sqrt ((A 0 0 : ℝ) * d2)) = (A 1 2 : ℝ)
    have t1 : (A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ)) =
        (A 0 1 : ℝ) * (A 0 2 : ℝ) / (A 0 0 : ℝ) := by rw [div_mul_div_comm, ← sq, hsq1]
    have t2 : Real.sqrt (d2 / (A 0 0 : ℝ)) * (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) /
        Real.sqrt ((A 0 0 : ℝ) * d2)) =
        ((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) * (1 / (A 0 0 : ℝ)) := by
      rw [← hratio]; ring
    rw [t1, t2]
    field_simp [h1.ne']; ring
  · -- (2, 0)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, mul_zero, add_zero, h20]
    rw [div_mul_cancel₀ _ hsq1']
  · -- (2, 1)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three, mul_zero, add_zero, h21]
    change (A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ)) +
      (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) / Real.sqrt ((A 0 0 : ℝ) * d2)) *
        Real.sqrt (d2 / (A 0 0 : ℝ)) = (A 1 2 : ℝ)
    have t1 : (A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 1 : ℝ) / Real.sqrt (A 0 0 : ℝ)) =
        (A 0 1 : ℝ) * (A 0 2 : ℝ) / (A 0 0 : ℝ) := by rw [div_mul_div_comm, ← sq, hsq1]; ring
    have t2 : (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) / Real.sqrt ((A 0 0 : ℝ) * d2)) *
        Real.sqrt (d2 / (A 0 0 : ℝ)) =
        ((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) * (1 / (A 0 0 : ℝ)) := by
      rw [← hratio]; ring
    rw [t1, t2]
    field_simp [h1.ne']; ring
  · -- (2, 2)
    simp only [cholesky3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_three]
    change (A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ)) +
      (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) / Real.sqrt ((A 0 0 : ℝ) * d2)) *
        (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) / Real.sqrt ((A 0 0 : ℝ) * d2)) +
      Real.sqrt (1 / d2) * Real.sqrt (1 / d2) = (A 2 2 : ℝ)
    have t1 : (A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ) * ((A 0 2 : ℝ) / Real.sqrt (A 0 0 : ℝ)) =
        (A 0 2 : ℝ) ^ 2 / (A 0 0 : ℝ) := by rw [div_mul_div_comm, ← sq, ← sq, hsq1]
    have t2 : (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) / Real.sqrt ((A 0 0 : ℝ) * d2)) *
        (((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) / Real.sqrt ((A 0 0 : ℝ) * d2)) =
        ((A 0 0 : ℝ) * (A 1 2 : ℝ) - (A 0 1 : ℝ) * (A 0 2 : ℝ)) ^ 2 / ((A 0 0 : ℝ) * d2) := by
      rw [div_mul_div_comm, ← sq, ← sq, hsq12]
    have t3 : Real.sqrt (1 / d2) * Real.sqrt (1 / d2) = 1 / d2 := by rw [← sq, hsqd2]
    rw [t1, t2, t3]
    field_simp [h1.ne', h2.ne']
    dsimp [d2]
    linear_combination -(A 0 0 : ℝ) * hdetR

private lemma dotProduct_mulVec_self_3 {R : Type*} [CommRing R]
    (L : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    dotProduct (L.mulVec v) (L.mulVec v) = dotProduct v ((Lᵀ * L).mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- By Minkowski's convex body theorem in `ℝ³`, every positive definite symmetric `3 × 3`
integer matrix of determinant `1` represents `1`. -/
lemma exists_vec_quad_eq_one (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Aᵀ = A) (hdet : A.det = 1)
    (hd1 : 0 < A 0 0) (hd2 : 0 < A 0 0 * A 1 1 - (A 0 1) ^ 2) :
    ∃ v : Fin 3 → ℤ, dotProduct v (A.mulVec v) = 1 := by
  let L : Matrix (Fin 3) (Fin 3) ℝ := cholesky3 A
  have hLdet : L.det = 1 := cholesky3_det A hd1 hd2
  have hLmul : Lᵀ * L = A.map (Int.cast : ℤ → ℝ) := cholesky3_mul_self A hsym hdet hd1 hd2
  have hLunit : IsUnit L.det := by rw [hLdet]; exact isUnit_one
  let hInv : Invertible L := Matrix.invertibleOfIsUnitDet L hLunit
  let eMat : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLinearEquiv' L hInv
  let eEucl : (Fin 3 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (Pi.basisFun ℝ (Fin 3)).map (eMat.trans eEucl)
  let b₀ : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hfund := ZSpan.isAddFundamentalDomain' b (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  -- Countability of the lattice `span ℤ (range b)`.
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    have hsurj : Function.Surjective (fun v : Fin 3 → ℤ =>
        (⟨∑ j : Fin 3, v j • b j, Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ :
          (Submodule.span ℤ (Set.range b)).toAddSubgroup)) := by
      rintro ⟨w, hw⟩
      have hw' : w ∈ Submodule.span ℤ (Set.range b) := hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw'
      obtain ⟨v, hv⟩ := hw'
      exact ⟨v, Subtype.ext hv⟩
    exact hsurj.countable
  -- Compute covolume of `b` = `|det L| = 1`.
  have hvol_b₀ : volume (ZSpan.fundamentalDomain b₀) = 1 := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have hpre : ZSpan.fundamentalDomain b₀ =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
          ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)) := by
      ext x
      simp only [ZSpan.mem_fundamentalDomain, Set.mem_preimage, b₀, Pi.basisFun_repr]
      rfl
    have hId : Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hpre, hmp.measure_preimage (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet,
      ZSpan.volume_fundamentalDomain, hId, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hdet_b : b₀.det b = 1 := by
    rw [Module.Basis.det_apply]
    have hmat : b₀.toMatrix b = L := by
      ext i j
      have he : eMat (Pi.single j (1 : ℝ)) = L.mulVec (Pi.single j 1) := by
        change (eMat : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (Pi.single j 1) = _
        rw [show (eMat : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = Matrix.toLin' L from
          Matrix.toLinearEquiv'_apply L hInv]
        rfl
      simp only [b, b₀, eEucl, Module.Basis.toMatrix_apply, Module.Basis.map_apply,
        Pi.basisFun_apply, LinearEquiv.trans_apply, he]
      simp [Matrix.mulVec_single]
    rw [hmat, hLdet]
  have hcovol : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.measure_fundamentalDomain b volume b₀, hdet_b, abs_one, ENNReal.ofReal_one,
      hvol_b₀, mul_one]
  -- Apply Minkowski's theorem to the open ball of radius `√2`.
  let s : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (Real.sqrt 2)
  have hvol_s : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
      volume s := by
    rw [hcovol, one_mul, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    have hsq2_pow : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, Real.sq_sqrt (by norm_num)]
    have hreal : (8 : ℝ) < (Real.sqrt 2) ^ 3 * (Real.pi * 4 / 3) := by
      rw [hsq2_pow]; nlinarith
    calc
      (2 : ENNReal) ^ 3 = ENNReal.ofReal (8 : ℝ) := by norm_num
      _ < ENNReal.ofReal ((Real.sqrt 2) ^ 3 * (Real.pi * 4 / 3)) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal
      _ = ENNReal.ofReal (Real.sqrt 2) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  have hsym_s : ∀ x ∈ s, -x ∈ s := by intro x hx; simpa [s] using hx
  have hconv_s : Convex ℝ s := convex_ball 0 (Real.sqrt 2)
  obtain ⟨⟨w, hwL⟩, hw_ne, hw_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hsym_s hconv_s hvol_s
  have hwL' : w ∈ Submodule.span ℤ (Set.range b) := hwL
  rw [Submodule.mem_span_range_iff_exists_fun] at hwL'
  obtain ⟨v, hv_eq⟩ := hwL'
  have hw_coord : ∀ i : Fin 3, w.ofLp i = (L.mulVec (fun j => (v j : ℝ))) i := by
    intro i
    rw [← hv_eq]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, zsmul_eq_mul,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : eMat (Pi.single j (1 : ℝ)) = L.mulVec (Pi.single j 1) := by
      change (eMat : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (Pi.single j 1) = _
      rw [show (eMat : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = Matrix.toLin' L from
        Matrix.toLinearEquiv'_apply L hInv]
      rfl
    simp only [b, eEucl, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply, he]
    simp [Matrix.mulVec_single, mul_comm]
  have hnorm_sq : ‖w‖ ^ 2 = ((dotProduct v (A.mulVec v) : ℤ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 =
        dotProduct (L.mulVec (fun j => (v j : ℝ))) (L.mulVec (fun j => (v j : ℝ))) := by
      simp only [Real.norm_eq_abs, sq_abs]
      simp only [dotProduct, sq]
      refine Finset.sum_congr rfl fun i _ => by rw [hw_coord i]
    rw [h1, dotProduct_mulVec_self_3, hLmul]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  have hw_lt : ‖w‖ < Real.sqrt 2 := by simpa [s] using hw_mem
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (by intro h0; apply hw_ne; ext; simp [h0])
  have hlt2 : ((dotProduct v (A.mulVec v) : ℤ) : ℝ) < 2 := by
    rw [← hnorm_sq]
    calc
      ‖w‖ ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hgt0 : (0 : ℝ) < ((dotProduct v (A.mulVec v) : ℤ) : ℝ) := by
    rw [← hnorm_sq]; positivity
  have hlt2Z : dotProduct v (A.mulVec v) < 2 := by exact_mod_cast hlt2
  have hgt0Z : 0 < dotProduct v (A.mulVec v) := by exact_mod_cast hgt0
  exact ⟨v, by omega⟩

/-! ### Section 3: Unimodular completion and factorization `A = Pᵀ * P` -/

private lemma exists_sl3_first_col (v : Fin 3 → ℤ)
    (hprim : Int.gcd (v 0) (Int.gcd (v 1) (v 2) : ℤ) = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, U.det = 1 ∧ (∀ i, U i 0 = v i) := by
  let g : ℕ := Int.gcd (v 1) (v 2)
  by_cases hg0 : g = 0
  · have hv1 : v 1 = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
    have hv2 : v 2 = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    have hv0 : v 0 = 1 ∨ v 0 = -1 := by
      have h1 : (v 0).natAbs = 1 := by simpa [g, hg0] using hprim
      omega
    refine ⟨mat3 (v 0) 0 0 0 (v 0) 0 0 0 1, ?_, ?_⟩
    · rw [mat3_det]; rcases hv0 with h | h <;> simp [h]
    · intro i; fin_cases i <;> simp [mat3, hv1, hv2]
  · have hg_pos : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hg0)
    obtain ⟨b1, hb1⟩ : (g : ℤ) ∣ v 1 := Int.gcd_dvd_left (v 1) (v 2)
    obtain ⟨b2, hb2⟩ : (g : ℤ) ∣ v 2 := Int.gcd_dvd_right (v 1) (v 2)
    have hbez1 : (g : ℤ) = v 1 * Int.gcdA (v 1) (v 2) + v 2 * Int.gcdB (v 1) (v 2) :=
      Int.gcd_eq_gcd_ab (v 1) (v 2)
    let x := Int.gcdA (v 1) (v 2)
    let y := Int.gcdB (v 1) (v 2)
    have hbx : b1 * x + b2 * y = 1 := by
      have : (g : ℤ) * (b1 * x + b2 * y) = (g : ℤ) * 1 := by
        calc
          (g : ℤ) * (b1 * x + b2 * y) = (g : ℤ) * b1 * x + (g : ℤ) * b2 * y := by ring
          _ = v 1 * x + v 2 * y := by rw [← hb1, ← hb2]
          _ = (g : ℤ) := hbez1.symm
          _ = (g : ℤ) * 1 := by ring
      exact mul_left_cancel₀ hg_pos.ne' this
    have hbez2 : (1 : ℤ) = v 0 * Int.gcdA (v 0) (g : ℤ) + (g : ℤ) * Int.gcdB (v 0) (g : ℤ) := by
      have := Int.gcd_eq_gcd_ab (v 0) (g : ℤ)
      rw [hprim] at this
      simpa using this
    let r := Int.gcdA (v 0) (g : ℤ)
    let s := Int.gcdB (v 0) (g : ℤ)
    refine ⟨mat3 (v 0) (-s) 0 (v 1) (r * b1) (-y) (v 2) (r * b2) x, ?_, ?_⟩
    · rw [mat3_det]
      linear_combination r * v 0 * hbx + s * (-hbez1) + (-hbez2)
    · intro i; fin_cases i <;> rfl

/-- **Minkowski–Hermite Factorization Theorem for `det = 1` Ternary Forms:**
Every symmetric `3 × 3` integer matrix `A` with `det A = 1`, `A 0 0 > 0`, and
`A 0 0 * A 1 1 - (A 0 1)^2 > 0` factors as `Pᵀ * P` for some `P ∈ SL₃(ℤ)`. -/
theorem matrix_3x3_det_one_factor (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Aᵀ = A) (hdet : A.det = 1)
    (hd1 : 0 < A 0 0) (hd2 : 0 < A 0 0 * A 1 1 - (A 0 1) ^ 2) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ Pᵀ * P = A := by
  obtain ⟨v, hv⟩ := exists_vec_quad_eq_one A hsym hdet hd1 hd2
  have hprim : Int.gcd (v 0) (Int.gcd (v 1) (v 2) : ℤ) = 1 := by
    let d : ℕ := Int.gcd (v 0) (Int.gcd (v 1) (v 2) : ℤ)
    have hd0 : (d : ℤ) ∣ v 0 := Int.gcd_dvd_left _ _
    have hdg : (d : ℤ) ∣ (Int.gcd (v 1) (v 2) : ℤ) := Int.gcd_dvd_right _ _
    have hd1' : (d : ℤ) ∣ v 1 := hdg.trans (Int.gcd_dvd_left _ _)
    have hd2' : (d : ℤ) ∣ v 2 := hdg.trans (Int.gcd_dvd_right _ _)
    have hd_all : ∀ i : Fin 3, (d : ℤ) ∣ v i := fun i => by fin_cases i <;> assumption
    have hd_sum : (d : ℤ) ∣ dotProduct v (A.mulVec v) := by
      simp only [dotProduct]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hd_all i) _
    rw [hv] at hd_sum
    have := Int.ofNat_dvd_left.mp hd_sum
    exact Nat.dvd_one.mp (by simpa using this)
  obtain ⟨U₀, hU₀det, hU₀col⟩ := exists_sl3_first_col v hprim
  let M₀ := U₀ᵀ * A * U₀
  have hM₀00 : M₀ 0 0 = 1 := by
    simp only [M₀, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hU₀col]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hv
    linarith
  let c₁ := M₀ 0 1
  let c₂ := M₀ 0 2
  let E : Matrix (Fin 3) (Fin 3) ℤ := mat3 1 (-c₁) (-c₂) 0 1 0 0 0 1
  have hEdet : E.det = 1 := by rw [mat3_det]; ring
  let U := U₀ * E
  have hUdet : U.det = 1 := by rw [Matrix.det_mul, hU₀det, hEdet, mul_one]
  let M := Uᵀ * A * U
  have hMsym : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  have hMdet : M.det = 1 := by
    simp only [M, Matrix.det_mul, Matrix.det_transpose, hUdet, hdet, mul_one]
  have hME : M = Eᵀ * M₀ * E := by
    simp only [M, U, M₀, Matrix.transpose_mul, Matrix.mul_assoc]
  have hM00 : M 0 0 = 1 := by
    rw [hME]; simp [E, mat3, Matrix.mul_apply, Fin.sum_univ_three, hM₀00]
  have hM01 : M 0 1 = 0 := by
    rw [hME]; simp [E, mat3, Matrix.mul_apply, Fin.sum_univ_three, hM₀00, c₁]
  have hM02 : M 0 2 = 0 := by
    rw [hME]; simp [E, mat3, Matrix.mul_apply, Fin.sum_univ_three, hM₀00, c₂]
  have hM10 : M 1 0 = 0 := by have := congrFun (congrFun hMsym 0) 1; simpa [hM01] using this
  have hM20 : M 2 0 = 0 := by have := congrFun (congrFun hMsym 0) 2; simpa [hM02] using this
  let B : Matrix (Fin 2) (Fin 2) ℤ := mat2 (M 1 1) (M 1 2) (M 2 1) (M 2 2)
  have hBsym : Bᵀ = B := by
    ext i j
    have h21 : M 2 1 = M 1 2 := by have := congrFun (congrFun hMsym 1) 2; simpa using this
    fin_cases i <;> fin_cases j <;> simp [B, mat2, h21]
  have hBdet : B.det = 1 := by
    rw [Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM20] at hMdet
    rw [mat2_det]
    linarith
  have hB00 : 0 < B 0 0 := by
    have hLmul := cholesky3_mul_self A hsym hdet hd1 hd2
    have hLdet := cholesky3_det A hd1 hd2
    let u : Fin 3 → ℤ := fun i => U i 1
    have hu_ne : u ≠ 0 := by
      intro h0
      have hdet0 : U.det = 0 := by
        rw [Matrix.det_fin_three]
        have h00 : U 0 1 = 0 := congrFun h0 0
        have h10 : U 1 1 = 0 := congrFun h0 1
        have h20 : U 2 1 = 0 := congrFun h0 2
        rw [h00, h10, h20]; ring
      rw [hUdet] at hdet0; norm_num at hdet0
    have hM11_eq : (M 1 1 : ℝ) = dotProduct ((cholesky3 A).mulVec (fun i => (u i : ℝ)))
        ((cholesky3 A).mulVec (fun i => (u i : ℝ))) := by
      rw [dotProduct_mulVec_self_3, hLmul]
      simp only [M, u, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Matrix.map_apply, Fin.sum_univ_three, Int.cast_add, Int.cast_mul]
      ring
    have hLu_ne : (cholesky3 A).mulVec (fun i => (u i : ℝ)) ≠ 0 := by
      intro h0
      have hU_inv := Matrix.nonsing_inv_mul (cholesky3 A) (by rw [hLdet]; exact isUnit_one)
      have hzero : (fun i => (u i : ℝ)) = 0 := by
        calc
          (fun i => (u i : ℝ)) = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun i => (u i : ℝ)) := by simp
          _ = ((cholesky3 A)⁻¹ * (cholesky3 A)).mulVec (fun i => (u i : ℝ)) := by rw [hU_inv]
          _ = (cholesky3 A)⁻¹.mulVec ((cholesky3 A).mulVec (fun i => (u i : ℝ))) := by
                rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      apply hu_ne
      ext i
      have hi : (u i : ℝ) = 0 := congrFun hzero i
      exact Int.cast_eq_zero.mp hi
    have hposR : (0 : ℝ) < (M 1 1 : ℝ) := by
      rw [hM11_eq]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hLu_ne
      simp only [dotProduct, Fin.sum_univ_three]
      have hsq0 : 0 ≤ ((cholesky3 A).mulVec (fun i => (u i : ℝ)) 0) * ((cholesky3 A).mulVec (fun i => (u i : ℝ)) 0) := mul_self_nonneg _
      have hsq1 : 0 ≤ ((cholesky3 A).mulVec (fun i => (u i : ℝ)) 1) * ((cholesky3 A).mulVec (fun i => (u i : ℝ)) 1) := mul_self_nonneg _
      have hsq2 : 0 ≤ ((cholesky3 A).mulVec (fun i => (u i : ℝ)) 2) * ((cholesky3 A).mulVec (fun i => (u i : ℝ)) 2) := mul_self_nonneg _
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk' with rfl | rfl | rfl
      · have := mul_self_pos.mpr hk; linarith
      · have := mul_self_pos.mpr hk; linarith
      · have := mul_self_pos.mpr hk; linarith
    exact_mod_cast hposR
  obtain ⟨Q, hQdet, hQeq⟩ := matrix_2x2_det_one_factor B hBsym hBdet hB00
  let Q3 : Matrix (Fin 3) (Fin 3) ℤ := mat3 1 0 0 0 (Q 0 0) (Q 0 1) 0 (Q 1 0) (Q 1 1)
  have hQ3det : Q3.det = 1 := by
    rw [mat3_det]
    rw [Matrix.det_fin_two] at hQdet
    linarith
  have hQ3mul : Q3ᵀ * Q3 = M := by
    have h00 := congrFun (congrFun hQeq 0) 0
    have h01 := congrFun (congrFun hQeq 0) 1
    have h10 := congrFun (congrFun hQeq 1) 0
    have h11 := congrFun (congrFun hQeq 1) 1
    simp only [B, mat2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q3, mat3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        hM00, hM01, hM02, hM10, hM20, h00, h01, h10, h11]
  let P := Q3 * U.adjugate
  have hUadj_mul : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hUdet, one_smul]
  have hUadj_det : U.adjugate.det = 1 := by
    have h := congrArg Matrix.det hUadj_mul
    rw [Matrix.det_mul, hUdet, one_mul, Matrix.det_one] at h
    exact h
  refine ⟨P, by rw [Matrix.det_mul, hQ3det, hUadj_det, mul_one], ?_⟩
  calc
    Pᵀ * P = U.adjugateᵀ * (Q3ᵀ * Q3) * U.adjugate := by
          simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = U.adjugateᵀ * (Uᵀ * A * U) * U.adjugate := by rw [hQ3mul]
    _ = (U * U.adjugate)ᵀ * A * (U * U.adjugate) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hUadj_mul, Matrix.transpose_one, one_mul, mul_one]

/-! ### Section 4: Reduced binary quadratic forms and embedding into `ℤ³` -/

/-- A triple `(a, b, c)` representing `a x² + b x y + c y²` is reduced of discriminant `-m` if
`0 < a ≤ c`, `|b| ≤ a`, and `4 a c - b² = m`. -/
def IsReducedForm (m : ℕ) (f : ℕ × ℤ × ℕ) : Prop :=
  0 < f.1 ∧ f.1 ≤ f.2.2 ∧ |f.2.1| ≤ (f.1 : ℤ) ∧
    4 * (f.1 : ℤ) * (f.2.2 : ℤ) - f.2.1 ^ 2 = (m : ℤ)

/-- Evaluate a binary quadratic form `(a, b, c)` at `(x, y)`. -/
def evalForm (f : ℕ × ℤ × ℕ) (x y : ℤ) : ℤ :=
  (f.1 : ℤ) * x ^ 2 + f.2.1 * x * y + (f.2.2 : ℤ) * y ^ 2

/-- A reduced form lies in the genus `𝒢₀` if `2 f(x₀, y₀) ≡ -1 (mod m)` is solvable. -/
def InGenusZero (m : ℕ) (f : ℕ × ℤ × ℕ) : Prop :=
  IsReducedForm m f ∧ ∃ x y : ℤ, (m : ℤ) ∣ 2 * evalForm f x y + 1

private lemma one_le_abs_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ |x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h]; omega
  · rw [abs_of_pos h]; omega

lemma reducedForm_eval_ge_a {m : ℕ} {f : ℕ × ℤ × ℕ} (hf : IsReducedForm m f)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    (f.1 : ℤ) ≤ evalForm f x y := by
  rcases hf with ⟨ha, hac, hb, _⟩
  unfold evalForm
  have habs : -((f.1 : ℤ) * |x| * |y|) ≤ f.2.1 * x * y := by
    have h1 : |f.2.1 * x * y| ≤ (f.1 : ℤ) * |x| * |y| := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_right hb (mul_nonneg (abs_nonneg x) (abs_nonneg y))
      linarith
    exact (abs_le.mp h1).1
  have hsqx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hsqy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have haZ : (0 : ℤ) < (f.1 : ℤ) := Int.natCast_pos.mpr ha
  have hacZ : (f.1 : ℤ) ≤ (f.2.2 : ℤ) := Int.ofNat_le.mpr hac
  rcases eq_or_ne y 0 with rfl | hy
  · have hx1 : 1 ≤ |x| := one_le_abs_of_ne_zero (hxy.resolve_right (not_not.mpr rfl))
    have hx2 : 1 ≤ |x| ^ 2 := by nlinarith
    have hmul : (f.1 : ℤ) ≤ (f.1 : ℤ) * |x| ^ 2 := by nlinarith
    simp only [mul_zero, zero_pow two_ne_zero, add_zero]
    rw [hsqx]; exact hmul
  · rcases eq_or_ne x 0 with rfl | hx
    · have hy1 : 1 ≤ |y| := one_le_abs_of_ne_zero hy
      have hy2 : 1 ≤ |y| ^ 2 := by nlinarith
      have hmul : (f.1 : ℤ) ≤ (f.2.2 : ℤ) * |y| ^ 2 := by nlinarith
      simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_add]
      rw [hsqy]; exact hmul
    · have hx1 : 1 ≤ |x| := one_le_abs_of_ne_zero hx
      have hy1 : 1 ≤ |y| := one_le_abs_of_ne_zero hy
      have hxy1 : 1 ≤ |x| * |y| := by nlinarith
      have haxy : (f.1 : ℤ) ≤ (f.1 : ℤ) * |x| * |y| := by nlinarith
      rw [hsqx, hsqy]
      have hsq : 0 ≤ (f.1 : ℤ) * |x| ^ 2 - 2 * (f.1 : ℤ) * |x| * |y| + (f.1 : ℤ) * |y| ^ 2 := by
        calc
          (0 : ℤ) ≤ (f.1 : ℤ) * (|x| - |y|) ^ 2 := mul_nonneg haZ.le (sq_nonneg _)
          _ = (f.1 : ℤ) * |x| ^ 2 - 2 * (f.1 : ℤ) * |x| * |y| + (f.1 : ℤ) * |y| ^ 2 := by ring
      have hcy : (f.1 : ℤ) * |y| ^ 2 ≤ (f.2.2 : ℤ) * |y| ^ 2 :=
        mul_le_mul_of_nonneg_right hacZ (sq_nonneg _)
      linarith

lemma reducedForm_eval_ge_c_of_y_ne_zero {m : ℕ} {f : ℕ × ℤ × ℕ} (hf : IsReducedForm m f)
    {x y : ℤ} (hy : y ≠ 0) :
    (f.2.2 : ℤ) ≤ evalForm f x y := by
  rcases hf with ⟨ha, hac, hb, _⟩
  unfold evalForm
  have habs : -((f.1 : ℤ) * |x| * |y|) ≤ f.2.1 * x * y := by
    have h1 : |f.2.1 * x * y| ≤ (f.1 : ℤ) * |x| * |y| := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_right hb (mul_nonneg (abs_nonneg x) (abs_nonneg y))
      linarith
    exact (abs_le.mp h1).1
  have hsqx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hsqy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have haZ : (0 : ℤ) < (f.1 : ℤ) := Int.natCast_pos.mpr ha
  have hacZ : (f.1 : ℤ) ≤ (f.2.2 : ℤ) := Int.ofNat_le.mpr hac
  have hy1 : 1 ≤ |y| := one_le_abs_of_ne_zero hy
  have hy2 : 1 ≤ |y| ^ 2 := by nlinarith
  rw [hsqx, hsqy]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [abs_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    nlinarith
  · have hx1 : 1 ≤ |x| := one_le_abs_of_ne_zero hx
    have hxy1 : 1 ≤ |x| * |y| := by nlinarith
    have h1 : 0 ≤ (f.1 : ℤ) * |x| ^ 2 - 2 * (f.1 : ℤ) * |x| * |y| + (f.1 : ℤ) * |y| ^ 2 := by
      calc
        (0 : ℤ) ≤ (f.1 : ℤ) * (|x| - |y|) ^ 2 := mul_nonneg haZ.le (sq_nonneg _)
        _ = (f.1 : ℤ) * |x| ^ 2 - 2 * (f.1 : ℤ) * |x| * |y| + (f.1 : ℤ) * |y| ^ 2 := by ring
    have h2 : 0 ≤ (f.1 : ℤ) * |x| * |y| - (f.1 : ℤ) := by nlinarith
    have h3 : 0 ≤ ((f.2.2 : ℤ) - (f.1 : ℤ)) * (|y| ^ 2 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Two `GL₂(ℤ)`-equivalent reduced forms of discriminant `-m` have the same `a`, `c`, and `|b|`. -/
lemma reducedForm_eq_of_equiv {m : ℕ} {f₁ f₂ : ℕ × ℤ × ℕ}
    (hf₁ : IsReducedForm m f₁) (hf₂ : IsReducedForm m f₂)
    {S : Matrix (Fin 2) (Fin 2) ℤ} (hSdet : S.det = 1 ∨ S.det = -1)
    (heq : ∀ x y : ℤ, evalForm f₁ (S 0 0 * x + S 0 1 * y) (S 1 0 * x + S 1 1 * y) = evalForm f₂ x y) :
    f₁.1 = f₂.1 ∧ f₁.2.2 = f₂.2.2 ∧ (f₁.2.1 = f₂.2.1 ∨ f₁.2.1 = -f₂.2.1) := by
  have hS_inj : ∀ x y : ℤ, S 0 0 * x + S 0 1 * y = 0 → S 1 0 * x + S 1 1 * y = 0 → x = 0 ∧ y = 0 := by
    intro x y h0 h1
    have hd : S 0 0 * S 1 1 - S 0 1 * S 1 0 = S.det := (Matrix.det_fin_two S).symm
    have hx : S.det * x = 0 := by linear_combination S 1 1 * h0 - S 0 1 * h1 - x * hd
    have hy : S.det * y = 0 := by linear_combination -S 1 0 * h0 + S 0 0 * h1 - y * hd
    rcases hSdet with h | h <;> rw [h] at hx hy <;> omega
  have ha12 : f₁.1 ≤ f₂.1 := by
    have hnz : S 0 0 * 1 + S 0 1 * 0 ≠ 0 ∨ S 1 0 * 1 + S 1 1 * 0 ≠ 0 := by
      by_contra h; push Not at h; exact one_ne_zero (hS_inj 1 0 h.1 h.2).1
    have hle := reducedForm_eval_ge_a hf₁ hnz
    rw [heq 1 0] at hle
    simp only [evalForm, one_pow, mul_one, mul_zero, add_zero, zero_pow two_ne_zero] at hle
    exact_mod_cast hle
  let T : Matrix (Fin 2) (Fin 2) ℤ := if S.det = 1 then S.adjugate else -S.adjugate
  have hST : S * T = 1 := by
    rcases hSdet with h | h
    · simp only [T, if_pos h, Matrix.mul_adjugate, h, one_smul]
    · simp only [T, if_neg (by omega : S.det ≠ 1), Matrix.mul_neg, Matrix.mul_adjugate, h]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have heq_inv : ∀ u v : ℤ, evalForm f₂ (T 0 0 * u + T 0 1 * v) (T 1 0 * u + T 1 1 * v) = evalForm f₁ u v := by
    intro u v
    have h00 := congrFun (congrFun hST 0) 0
    have h01 := congrFun (congrFun hST 0) 1
    have h10 := congrFun (congrFun hST 1) 0
    have h11 := congrFun (congrFun hST 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
    have := heq (T 0 0 * u + T 0 1 * v) (T 1 0 * u + T 1 1 * v)
    have hu : S 0 0 * (T 0 0 * u + T 0 1 * v) + S 0 1 * (T 1 0 * u + T 1 1 * v) = u := by
      linear_combination u * h00 + v * h01
    have hv : S 1 0 * (T 0 0 * u + T 0 1 * v) + S 1 1 * (T 1 0 * u + T 1 1 * v) = v := by
      linear_combination u * h10 + v * h11
    rw [hu, hv] at this
    exact this.symm
  have hTdet : T.det = 1 ∨ T.det = -1 := by
    have h := congrArg Matrix.det hST
    rw [Matrix.det_mul, Matrix.det_one] at h
    rcases hSdet with h1 | h1 <;> rw [h1] at h <;> [left; right] <;> omega
  have hT_inj : ∀ u v : ℤ, T 0 0 * u + T 0 1 * v = 0 → T 1 0 * u + T 1 1 * v = 0 → u = 0 ∧ v = 0 := by
    intro u v h0 h1
    have hd : T 0 0 * T 1 1 - T 0 1 * T 1 0 = T.det := (Matrix.det_fin_two T).symm
    have hx : T.det * u = 0 := by linear_combination T 1 1 * h0 - T 0 1 * h1 - u * hd
    have hy : T.det * v = 0 := by linear_combination -T 1 0 * h0 + T 0 0 * h1 - v * hd
    rcases hTdet with h | h <;> rw [h] at hx hy <;> omega
  have ha21 : f₂.1 ≤ f₁.1 := by
    have hnz : T 0 0 * 1 + T 0 1 * 0 ≠ 0 ∨ T 1 0 * 1 + T 1 1 * 0 ≠ 0 := by
      by_contra h; push Not at h; exact one_ne_zero (hT_inj 1 0 h.1 h.2).1
    have hle := reducedForm_eval_ge_a hf₂ hnz
    rw [heq_inv 1 0] at hle
    simp only [evalForm, one_pow, mul_one, mul_zero, add_zero, zero_pow two_ne_zero] at hle
    exact_mod_cast hle
  have ha_eq : f₁.1 = f₂.1 := le_antisymm ha12 ha21
  have hc12 : f₁.2.2 ≤ f₂.2.2 := by
    by_cases h10 : S 1 0 ≠ 0
    · have hle := reducedForm_eval_ge_c_of_y_ne_zero hf₁ (x := S 0 0 * 1 + S 0 1 * 0)
        (y := S 1 0 * 1 + S 1 1 * 0) (by simpa using h10)
      rw [heq 1 0] at hle
      simp only [evalForm, one_pow, mul_one, mul_zero, add_zero, zero_pow two_ne_zero] at hle
      have h1' : f₁.2.2 ≤ f₂.1 := by exact_mod_cast hle
      exact h1'.trans hf₂.2.1
    · push Not at h10
      have h11 : S 1 1 ≠ 0 := by
        intro h0
        have hd := Matrix.det_fin_two S
        rw [h10, h0] at hd
        rcases hSdet with h | h <;> omega
      have hle := reducedForm_eval_ge_c_of_y_ne_zero hf₁ (x := S 0 0 * 0 + S 0 1 * 1)
        (y := S 1 0 * 0 + S 1 1 * 1) (by simpa using h11)
      rw [heq 0 1] at hle
      simp only [evalForm, one_pow, mul_one, mul_zero, zero_add, zero_pow two_ne_zero] at hle
      exact_mod_cast hle
  have hc21 : f₂.2.2 ≤ f₁.2.2 := by
    by_cases h10 : T 1 0 ≠ 0
    · have hle := reducedForm_eval_ge_c_of_y_ne_zero hf₂ (x := T 0 0 * 1 + T 0 1 * 0)
        (y := T 1 0 * 1 + T 1 1 * 0) (by simpa using h10)
      rw [heq_inv 1 0] at hle
      simp only [evalForm, one_pow, mul_one, mul_zero, add_zero, zero_pow two_ne_zero] at hle
      have h1' : f₂.2.2 ≤ f₁.1 := by exact_mod_cast hle
      exact h1'.trans hf₁.2.1
    · push Not at h10
      have h11 : T 1 1 ≠ 0 := by
        intro h0
        have hd := Matrix.det_fin_two T
        rw [h10, h0] at hd
        rcases hTdet with h | h <;> omega
      have hle := reducedForm_eval_ge_c_of_y_ne_zero hf₂ (x := T 0 0 * 0 + T 0 1 * 1)
        (y := T 1 0 * 0 + T 1 1 * 1) (by simpa using h11)
      rw [heq_inv 0 1] at hle
      simp only [evalForm, one_pow, mul_one, mul_zero, zero_add, zero_pow two_ne_zero] at hle
      exact_mod_cast hle
  have hc_eq : f₁.2.2 = f₂.2.2 := le_antisymm hc12 hc21
  have hb_sq : f₁.2.1 ^ 2 = f₂.2.1 ^ 2 := by
    have d1 := hf₁.2.2.2
    have d2 := hf₂.2.2.2
    rw [ha_eq, hc_eq] at d1
    linarith
  exact ⟨ha_eq, hc_eq, sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq⟩

/-- Sort three natural numbers into ascending order `(x, y, z)` with `x ≤ y ≤ z`. -/
def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let x1 := min a b
  let y1 := max a b
  let y2 := min y1 c
  let z2 := max y1 c
  (min x1 y2, max x1 y2, z2)

private def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a | 1 => b | 2 => c

lemma sort3_spec (a b c : ℕ) :
    let t := sort3 a b c
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      ∃ σ : Equiv.Perm (Fin 3),
        vec3 t.1 t.2.1 t.2.2 = vec3 a b c ∘ σ := by
  dsimp only [sort3]
  have hsq : ∀ u v : ℕ, (min u v) ^ 2 + (max u v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have e1 := hsq a b
    have e2 := hsq (max a b) c
    have e3 := hsq (min a b) (min (max a b) c)
    linarith
  · rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · refine ⟨1, ?_⟩
        ext i; fin_cases i <;>
          simp [vec3, min_eq_left hab, max_eq_right hab, min_eq_left hbc, max_eq_right hbc]
      · rcases le_total a c with hac | hca
        · refine ⟨Equiv.swap 1 2, ?_⟩
          ext i; fin_cases i <;>
            simp [vec3, Equiv.swap_apply_def, min_eq_left hab, max_eq_right hab,
              min_eq_right hcb, max_eq_left hcb, min_eq_left hac, max_eq_right hac]
        · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, ?_⟩
          ext i; fin_cases i <;>
            simp [vec3, Equiv.swap_apply_def, min_eq_left hab,
              max_eq_right hab, min_eq_right hcb, max_eq_left hcb, min_eq_right hca,
              max_eq_left hca]
    · rcases le_total a c with hac | hca
      · refine ⟨Equiv.swap 0 1, ?_⟩
        ext i; fin_cases i <;>
          simp [vec3, Equiv.swap_apply_def, min_eq_right hba, max_eq_left hba,
            min_eq_left hba, max_eq_right hba, min_eq_left hac, max_eq_right hac]
      · rcases le_total b c with hbc | hcb
        · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩
          ext i; fin_cases i <;>
            simp [vec3, Equiv.swap_apply_def, min_eq_right hba,
              max_eq_left hba, min_eq_right hca, max_eq_left hca, min_eq_left hbc,
              max_eq_right hbc]
        · refine ⟨Equiv.swap 0 2, ?_⟩
          ext i; fin_cases i <;>
            simp [vec3, Equiv.swap_apply_def, min_eq_right hba, max_eq_left hba,
              min_eq_right hca, max_eq_left hca, min_eq_right hcb, max_eq_left hcb]

private lemma exists_orth_of_sort3_eq {w₁ w₂ : Fin 3 → ℤ}
    (h : sort3 (w₁ 0).natAbs (w₁ 1).natAbs (w₁ 2).natAbs =
         sort3 (w₂ 0).natAbs (w₂ 1).natAbs (w₂ 2).natAbs) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℤ, Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧ R.mulVec w₁ = w₂ := by
  obtain ⟨_, _, _, σ₁, hσ₁⟩ := sort3_spec (w₁ 0).natAbs (w₁ 1).natAbs (w₁ 2).natAbs
  obtain ⟨_, _, _, σ₂, hσ₂⟩ := sort3_spec (w₂ 0).natAbs (w₂ 1).natAbs (w₂ 2).natAbs
  rw [h] at hσ₁
  let τ : Equiv.Perm (Fin 3) := σ₁ * σ₂⁻¹
  have habs_eq : ∀ i : Fin 3, (w₁ (τ i)).natAbs = (w₂ i).natAbs := by
    intro i
    have h1 := congrFun hσ₁ (σ₂⁻¹ i)
    have h2 := congrFun hσ₂ (σ₂⁻¹ i)
    have heq : (vec3 (w₁ 0).natAbs (w₁ 1).natAbs (w₁ 2).natAbs ∘ σ₁) (σ₂⁻¹ i) =
               (vec3 (w₂ 0).natAbs (w₂ 1).natAbs (w₂ 2).natAbs ∘ σ₂) (σ₂⁻¹ i) := by
      rw [← h1, h2]
    have hvec1 : ∀ k : Fin 3, vec3 (w₁ 0).natAbs (w₁ 1).natAbs (w₁ 2).natAbs k = (w₁ k).natAbs := by
      intro k; fin_cases k <;> rfl
    have hvec2 : ∀ k : Fin 3, vec3 (w₂ 0).natAbs (w₂ 1).natAbs (w₂ 2).natAbs k = (w₂ k).natAbs := by
      intro k; fin_cases k <;> rfl
    have htau : σ₁ (σ₂⁻¹ i) = τ i := rfl
    have hinv2 : σ₂ (σ₂⁻¹ i) = i := σ₂.apply_symm_apply i
    simp only [Function.comp_apply, hinv2, htau, hvec1, hvec2] at heq
    exact heq
  let sgn : Fin 3 → ℤ := fun i => if w₁ (τ i) = w₂ i then 1 else -1
  have hsgn_sq : ∀ i, sgn i * sgn i = 1 := fun i => by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ i, sgn i * w₁ (τ i) = w₂ i := by
    intro i
    have hcases : w₁ (τ i) = w₂ i ∨ w₁ (τ i) = -w₂ i := Int.natAbs_eq_natAbs_iff.mp (habs_eq i)
    dsimp [sgn]
    split_ifs with heq
    · rw [one_mul, heq]
    · rcases hcases with h1 | h2
      · exact absurd h1 heq
      · rw [h2]; ring
  let R : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => if j = τ i then sgn i else 0
  refine ⟨R, ?_, ?_, ?_⟩
  · ext i j
    simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ⁻¹ i)]
    · by_cases hij : i = j
      · subst hij; simp [hsgn_sq]
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : i ≠ τ k := fun h' => hk (by rw [h']; exact (τ.symm_apply_apply k).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext i j
    simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (τ i)]
    · by_cases hij : i = j
      · subst hij; simp [hsgn_sq]
      · have hne : τ i ≠ τ j := fun h' => hij (τ.injective h')
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext i
    simp only [R, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (τ i)]
    · simp only [↓reduceIte]; exact hsgn_mul i
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma embed_genusZero_form {m : ℕ} (hm : 0 < m) {f : ℕ × ℤ × ℕ} (hf : InGenusZero m f) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℤ), P.det = 1 ∧
      let w : Fin 3 → ℤ := fun i => P.adjugate 2 i
      dotProduct w w = (m : ℤ) ∧
      (∀ x y : ℤ,
        let v : Fin 3 → ℤ := fun i => x * P i 0 + y * P i 1
        dotProduct w v = 0 ∧ dotProduct v v = 2 * evalForm f x y) ∧
      (∀ z : Fin 3 → ℤ, dotProduct w z = 0 →
        ∃ x y : ℤ, ∀ i : Fin 3, z i = x * P i 0 + y * P i 1) := by
  rcases hf with ⟨⟨ha, hac, hb, hdisc⟩, x₀, y₀, hdvd⟩
  obtain ⟨t, ht⟩ := hdvd
  let r : ℤ := -y₀
  let s : ℤ := x₀
  let M : Matrix (Fin 3) (Fin 3) ℤ := mat3 (2 * (f.1 : ℤ)) f.2.1 r f.2.1 (2 * (f.2.2 : ℤ)) s r s t
  have hMsym : Mᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hMdet : M.det = 1 := by
    rw [mat3_det]
    unfold evalForm at ht
    dsimp [r, s]
    linear_combination t * hdisc - ht
  have hM00 : 0 < M 0 0 := by show 0 < 2 * (f.1 : ℤ); omega
  have hMd2 : 0 < M 0 0 * M 1 1 - (M 0 1) ^ 2 := by
    show 0 < 2 * (f.1 : ℤ) * (2 * (f.2.2 : ℤ)) - f.2.1 ^ 2
    have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    linarith
  obtain ⟨P, hPdet, hPeq⟩ := matrix_3x3_det_one_factor M hMsym hMdet hM00 hMd2
  refine ⟨P, hPdet, ?_, ?_, ?_⟩
  · have hMadj : P.adjugate * P.adjugateᵀ = M.adjugate := by
      have h1 : (Pᵀ * P).adjugate = P.adjugate * Pᵀ.adjugate := Matrix.adjugate_mul_distrib Pᵀ P
      rw [hPeq, ← Matrix.adjugate_transpose] at h1
      exact h1.symm
    have h22 : (P.adjugate * P.adjugateᵀ) 2 2 = M.adjugate 2 2 := congrFun (congrFun hMadj 2) 2
    have hMadj22 : M.adjugate 2 2 = (m : ℤ) := by
      rw [Matrix.adjugate_fin_three]
      change M 0 0 * M 1 1 - M 0 1 * M 1 0 = (m : ℤ)
      show 2 * (f.1 : ℤ) * (2 * (f.2.2 : ℤ)) - f.2.1 * f.2.1 = (m : ℤ)
      linarith
    simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] using
      h22.trans hMadj22
  · intro x y
    have hPmul : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul, hPdet, one_smul]
    have h20 : (P.adjugate * P) 2 0 = 0 := by rw [hPmul]; decide
    have h21 : (P.adjugate * P) 2 1 = 0 := by rw [hPmul]; decide
    have h00 : (Pᵀ * P) 0 0 = 2 * (f.1 : ℤ) := by rw [hPeq]; rfl
    have h01 : (Pᵀ * P) 0 1 = f.2.1 := by rw [hPeq]; rfl
    have h10 : (Pᵀ * P) 1 0 = f.2.1 := by rw [hPeq]; rfl
    have h11 : (Pᵀ * P) 1 1 = 2 * (f.2.2 : ℤ) := by rw [hPeq]; rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h20 h21 h00 h01 h10 h11
    constructor
    · simp only [dotProduct, Fin.sum_univ_three]
      linear_combination x * h20 + y * h21
    · simp only [dotProduct, Fin.sum_univ_three, evalForm]
      linear_combination x ^ 2 * h00 + x * y * h01 + x * y * h10 + y ^ 2 * h11
  · intro z hz
    have hPmul' : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate, hPdet, one_smul]
    refine ⟨(P.adjugate.mulVec z) 0, (P.adjugate.mulVec z) 1, fun i => ?_⟩
    have hrec : (P.mulVec (P.adjugate.mulVec z)) i = z i := by
      rw [Matrix.mulVec_mulVec, hPmul', Matrix.one_mulVec]
    have h2 : (P.adjugate.mulVec z) 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hz
    have hrec' : P i 0 * (P.adjugate.mulVec z) 0 + P i 1 * (P.adjugate.mulVec z) 1 +
        P i 2 * (P.adjugate.mulVec z) 2 = z i := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hrec
    rw [h2, mul_zero, add_zero] at hrec'
    linarith

private lemma orth_pres_dot (R : Matrix (Fin 3) (Fin 3) ℤ) (h : Rᵀ * R = 1) (u v : Fin 3 → ℤ) :
    dotProduct (R.mulVec u) (R.mulVec v) = dotProduct u v := by
  have h1 : dotProduct (R.mulVec u) (R.mulVec v) = dotProduct u ((Rᵀ * R).mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  rw [h1, h, Matrix.one_mulVec]

lemma genusZero_fiber_at_most_two {m : ℕ} {f₁ f₂ : ℕ × ℤ × ℕ}
    (hf₁ : InGenusZero m f₁) (hf₂ : InGenusZero m f₂)
    {P₁ P₂ : Matrix (Fin 3) (Fin 3) ℤ}
    (hP₁_orth : ∀ x y : ℤ,
      let v : Fin 3 → ℤ := fun i => x * P₁ i 0 + y * P₁ i 1
      dotProduct (fun i => P₁.adjugate 2 i) v = 0 ∧ dotProduct v v = 2 * evalForm f₁ x y)
    (hP₁_span : ∀ z : Fin 3 → ℤ, dotProduct (fun i => P₁.adjugate 2 i) z = 0 →
      ∃ x y : ℤ, ∀ i : Fin 3, z i = x * P₁ i 0 + y * P₁ i 1)
    (hP₂_orth : ∀ x y : ℤ,
      let v : Fin 3 → ℤ := fun i => x * P₂ i 0 + y * P₂ i 1
      dotProduct (fun i => P₂.adjugate 2 i) v = 0 ∧ dotProduct v v = 2 * evalForm f₂ x y)
    (hP₂_span : ∀ z : Fin 3 → ℤ, dotProduct (fun i => P₂.adjugate 2 i) z = 0 →
      ∃ x y : ℤ, ∀ i : Fin 3, z i = x * P₂ i 0 + y * P₂ i 1)
    (hsort : sort3 (P₁.adjugate 2 0).natAbs (P₁.adjugate 2 1).natAbs (P₁.adjugate 2 2).natAbs =
             sort3 (P₂.adjugate 2 0).natAbs (P₂.adjugate 2 1).natAbs (P₂.adjugate 2 2).natAbs) :
    f₁.1 = f₂.1 ∧ f₁.2.2 = f₂.2.2 ∧ (f₁.2.1 = f₂.2.1 ∨ f₁.2.1 = -f₂.2.1) := by
  let w₁ : Fin 3 → ℤ := P₁.adjugate 2
  let w₂ : Fin 3 → ℤ := P₂.adjugate 2
  obtain ⟨R, hRTR, hRRT, hRw⟩ := exists_orth_of_sort3_eq hsort
  have hR_pres_dot := orth_pres_dot R hRTR
  have hRT_pres_dot := orth_pres_dot Rᵀ (by rwa [Matrix.transpose_transpose])
  have hRTw : Rᵀ.mulVec w₂ = w₁ := by
    rw [show w₂ = R.mulVec w₁ from hRw.symm, Matrix.mulVec_mulVec, hRTR, Matrix.one_mulVec]
  have hcol0 : dotProduct w₁ (Rᵀ.mulVec (fun i => P₂ i 0)) = 0 := by
    rw [← hRTw, hRT_pres_dot]
    simpa [w₂] using (hP₂_orth 1 0).1
  have hcol1 : dotProduct w₁ (Rᵀ.mulVec (fun i => P₂ i 1)) = 0 := by
    rw [← hRTw, hRT_pres_dot]
    simpa [w₂] using (hP₂_orth 0 1).1
  obtain ⟨s00, s10, hs0⟩ := hP₁_span _ hcol0
  obtain ⟨s01, s11, hs1⟩ := hP₁_span _ hcol1
  have hcol0' : dotProduct w₂ (R.mulVec (fun i => P₁ i 0)) = 0 := by
    rw [show w₂ = R.mulVec w₁ from hRw.symm, hR_pres_dot]
    simpa [w₁] using (hP₁_orth 1 0).1
  have hcol1' : dotProduct w₂ (R.mulVec (fun i => P₁ i 1)) = 0 := by
    rw [show w₂ = R.mulVec w₁ from hRw.symm, hR_pres_dot]
    simpa [w₁] using (hP₁_orth 0 1).1
  obtain ⟨t00, t10, ht0⟩ := hP₂_span _ hcol0'
  obtain ⟨t01, t11, ht1⟩ := hP₂_span _ hcol1'
  let S : Matrix (Fin 2) (Fin 2) ℤ := mat2 s00 s01 s10 s11
  let T : Matrix (Fin 2) (Fin 2) ℤ := mat2 t00 t01 t10 t11
  have heval : ∀ x y : ℤ,
      evalForm f₁ (S 0 0 * x + S 0 1 * y) (S 1 0 * x + S 1 1 * y) = evalForm f₂ x y := by
    intro x y
    have hvec : Rᵀ.mulVec (fun i => x * P₂ i 0 + y * P₂ i 1) =
        fun i => (S 0 0 * x + S 0 1 * y) * P₁ i 0 + (S 1 0 * x + S 1 1 * y) * P₁ i 1 := by
      ext i
      have hlin : (Rᵀ.mulVec (fun j => x * P₂ j 0 + y * P₂ j 1)) i =
          x * (Rᵀ.mulVec (fun j => P₂ j 0)) i + y * (Rᵀ.mulVec (fun j => P₂ j 1)) i := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hlin, hs0 i, hs1 i]
      show x * (s00 * P₁ i 0 + s10 * P₁ i 1) + y * (s01 * P₁ i 0 + s11 * P₁ i 1) =
        (s00 * x + s01 * y) * P₁ i 0 + (s10 * x + s11 * y) * P₁ i 1
      ring
    have h1 := (hP₁_orth (S 0 0 * x + S 0 1 * y) (S 1 0 * x + S 1 1 * y)).2
    have h2 := (hP₂_orth x y).2
    have h3 : dotProduct (fun i => (S 0 0 * x + S 0 1 * y) * P₁ i 0 + (S 1 0 * x + S 1 1 * y) * P₁ i 1)
        (fun i => (S 0 0 * x + S 0 1 * y) * P₁ i 0 + (S 1 0 * x + S 1 1 * y) * P₁ i 1) =
        dotProduct (fun i => x * P₂ i 0 + y * P₂ i 1) (fun i => x * P₂ i 0 + y * P₂ i 1) := by
      rw [← hvec, hRT_pres_dot]
    linarith
  have hP₁_indep : ∀ x y : ℤ, (∀ i : Fin 3, x * P₁ i 0 + y * P₁ i 1 = 0) → x = 0 ∧ y = 0 := by
    intro x y h0
    have hdot : dotProduct (fun i => x * P₁ i 0 + y * P₁ i 1) (fun i => x * P₁ i 0 + y * P₁ i 1) = 0 := by
      simp [dotProduct, h0]
    have he := (hP₁_orth x y).2
    rw [hdot] at he
    by_contra hne
    have hnz : x ≠ 0 ∨ y ≠ 0 := by tauto
    have hge := reducedForm_eval_ge_a hf₁.1 hnz
    have hpos := hf₁.1.1
    omega
  have hST : S * T = 1 := by
    have hcheck : ∀ (a b : ℤ),
        (S 0 0 * (T 0 0 * a + T 0 1 * b) + S 0 1 * (T 1 0 * a + T 1 1 * b)) = a ∧
        (S 1 0 * (T 0 0 * a + T 0 1 * b) + S 1 1 * (T 1 0 * a + T 1 1 * b)) = b := by
      intro a b
      have h1 : ∀ i : Fin 3,
          ((S 0 0 * (T 0 0 * a + T 0 1 * b) + S 0 1 * (T 1 0 * a + T 1 1 * b)) - a) * P₁ i 0 +
          ((S 1 0 * (T 0 0 * a + T 0 1 * b) + S 1 1 * (T 1 0 * a + T 1 1 * b)) - b) * P₁ i 1 = 0 := by
        intro i
        have hstep1 : R.mulVec (fun j => a * P₁ j 0 + b * P₁ j 1) =
            fun j => (T 0 0 * a + T 0 1 * b) * P₂ j 0 + (T 1 0 * a + T 1 1 * b) * P₂ j 1 := by
          ext j
          have hlin : (R.mulVec (fun k => a * P₁ k 0 + b * P₁ k 1)) j =
              a * (R.mulVec (fun k => P₁ k 0)) j + b * (R.mulVec (fun k => P₁ k 1)) j := by
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
          rw [hlin, ht0 j, ht1 j]
          show a * (t00 * P₂ j 0 + t10 * P₂ j 1) + b * (t01 * P₂ j 0 + t11 * P₂ j 1) =
            (t00 * a + t01 * b) * P₂ j 0 + (t10 * a + t11 * b) * P₂ j 1
          ring
        have hstep2 : (Rᵀ.mulVec (R.mulVec (fun j => a * P₁ j 0 + b * P₁ j 1))) i =
            a * P₁ i 0 + b * P₁ i 1 := by
          rw [Matrix.mulVec_mulVec, hRTR, Matrix.one_mulVec]
        rw [hstep1] at hstep2
        have hlin : (Rᵀ.mulVec (fun j => (T 0 0 * a + T 0 1 * b) * P₂ j 0 +
            (T 1 0 * a + T 1 1 * b) * P₂ j 1)) i =
            (T 0 0 * a + T 0 1 * b) * (Rᵀ.mulVec (fun j => P₂ j 0)) i +
            (T 1 0 * a + T 1 1 * b) * (Rᵀ.mulVec (fun j => P₂ j 1)) i := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        rw [hlin, hs0 i, hs1 i] at hstep2
        change ((s00 * (T 0 0 * a + T 0 1 * b) + s01 * (T 1 0 * a + T 1 1 * b)) - a) * P₁ i 0 +
          ((s10 * (T 0 0 * a + T 0 1 * b) + s11 * (T 1 0 * a + T 1 1 * b)) - b) * P₁ i 1 = 0
        linarith
      have h0 := hP₁_indep _ _ h1
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hc1 := hcheck 1 0
    have hc2 := hcheck 0 1
    ext i j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]; linarith
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      linarith
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      linarith
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]; linarith
  have hSdet : S.det = 1 ∨ S.det = -1 := by
    have h := congrArg Matrix.det hST
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp h).imp And.left And.left
  exact reducedForm_eq_of_equiv hf₁.1 hf₂.1 hSdet heval

/-! ### Section 5: Counting repeated-coordinate solutions `2x² + z² = m` -/

lemma card_sq_eq_neg_two_le {m : ℕ} [NeZero m] (hm : Odd m) (hsf : Squarefree m) :
    (Finset.univ.filter fun u : ZMod m => u ^ 2 = -2).card ≤ 2 ^ m.primeFactors.card := by
  suffices h : ∀ n : ℕ, [NeZero n] → Odd n → Squarefree n →
      (Finset.univ.filter fun u : ZMod n => u ^ 2 = -2).card ≤ 2 ^ n.primeFactors.card from
    h m hm hsf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro _ hm hsf
    by_cases hn1 : n = 1
    · subst hn1
      have : (Finset.univ.filter fun u : ZMod 1 => u ^ 2 = -2).card ≤ 1 := by
        calc _ ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      simpa using this
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      let q := n / p
      have hnq : n = p * q := (Nat.mul_div_cancel' hpn).symm
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hnq; exact NeZero.ne n hnq
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero q := ⟨hq_pos.ne'⟩
      have hcop : Nat.Coprime p q := by
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hpdvd
        exact hp.not_isUnit (hsf p (by rw [hnq]; exact mul_dvd_mul_left p hpdvd))
      have hq_odd : Odd q := by
        by_contra h
        have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h)
        have h2n : 2 ∣ n := h2q.trans (by rw [hnq]; exact dvd_mul_left q p)
        exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2n)) hm
      have hq_sf : Squarefree q := hsf.squarefree_of_dvd (by rw [hnq]; exact dvd_mul_left q p)
      have hq_lt : q < n := by have hp2 : 2 ≤ p := hp.two_le; rw [hnq]; nlinarith
      have hih := ih q hq_lt hq_odd hq_sf
      have hcard_p : (Finset.univ.filter fun u : ZMod p => u ^ 2 = -2).card ≤ 2 := by
        by_cases hempty : (Finset.univ.filter fun u : ZMod p => u ^ 2 = -2) = ∅
        · rw [hempty]; simp
        · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
          rw [Finset.mem_filter] at hu₀
          have hsub : (Finset.univ.filter fun u : ZMod p => u ^ 2 = -2) ⊆ {u₀, -u₀} := by
            intro u hu
            rw [Finset.mem_filter] at hu
            have hsq : u ^ 2 = u₀ ^ 2 := hu.2.trans hu₀.2.symm
            have hdvd : (p : ℤ) ∣ ((u.val : ℤ) - (u₀.val : ℤ)) * ((u.val : ℤ) + (u₀.val : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              linear_combination hsq
            rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h1 | h2
            · have h0 : (((u.val : ℤ) - (u₀.val : ℤ) : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
              push_cast at h0; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
              simp [sub_eq_zero.mp h0]
            · have h0 : (((u.val : ℤ) + (u₀.val : ℤ) : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
              push_cast at h0; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
              simp [eq_neg_of_add_eq_zero_left h0]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      let e := (ZMod.ringEquivCongr hnq).trans (ZMod.chineseRemainder hcop)
      have hcard_eq : (Finset.univ.filter fun u : ZMod n => u ^ 2 = -2).card =
          ((Finset.univ.filter fun u : ZMod p => u ^ 2 = -2) ×ˢ
           (Finset.univ.filter fun v : ZMod q => v ^ 2 = -2)).card := by
        refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          have hmap : e u ^ 2 = (-2 : ZMod p × ZMod q) := by
            rw [← map_pow, hu.2, map_neg, map_ofNat]
          exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩,
                 ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩
        · intro u₁ _ u₂ _ h; exact e.injective h
        · intro uv huv
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at huv
          refine ⟨e.symm uv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply uv⟩
          apply e.injective
          rw [map_pow, e.apply_symm_apply, map_neg, map_ofNat]
          exact Prod.ext huv.1.2 huv.2.2
      rw [hcard_eq, Finset.card_product]
      have hpf : n.primeFactors.card = q.primeFactors.card + 1 := by
        rw [hnq, Nat.Coprime.primeFactors_mul hcop, Finset.card_union_of_disjoint
          (Nat.Coprime.disjoint_primeFactors hcop), hp.primeFactors, Finset.card_singleton, add_comm]
      rw [hpf, pow_succ']
      exact Nat.mul_le_mul hcard_p hih

private lemma coprime_of_two_sq_add_sq {m x z : ℕ} (hsf : Squarefree m)
    (heq : 2 * x ^ 2 + z ^ 2 = m) : Nat.Coprime x m := by
  by_contra hnc
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hnc
  have hqp : q ∣ x := hqdvd.trans (Nat.gcd_dvd_left _ _)
  have hqm : q ∣ m := hqdvd.trans (Nat.gcd_dvd_right _ _)
  have hqz2 : q ∣ z ^ 2 := (Nat.dvd_add_right
    (dvd_mul_of_dvd_right (dvd_pow hqp two_ne_zero) 2)).mp (by rw [heq]; exact hqm)
  have hqz : q ∣ z := hq.dvd_of_dvd_pow hqz2
  have hq2m : q * q ∣ m := by
    rw [← heq]
    obtain ⟨k₁, rfl⟩ := hqp; obtain ⟨k₂, rfl⟩ := hqz
    exact ⟨2 * k₁ ^ 2 + k₂ ^ 2, by ring⟩
  exact hq.not_isUnit (hsf q hq2m)

lemma card_two_sq_add_sq_le {m : ℕ} [NeZero m] (hm8 : m % 8 = 3) (hsf : Squarefree m) :
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun p : ℕ × ℕ => 2 * p.1 ^ 2 + p.2 ^ 2 = m).card ≤ 2 ^ m.primeFactors.card := by
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  set S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => 2 * p.1 ^ 2 + p.2 ^ 2 = m
  set T := Finset.univ.filter fun u : ZMod m => u ^ 2 = -2
  suffices h : S.card ≤ T.card from h.trans (card_sq_eq_neg_two_le hm_odd hsf)
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2 : ZMod m) * (p.1 : ZMod m)⁻¹) ?_ ?_
  · intro p hp
    have heq : 2 * p.1 ^ 2 + p.2 ^ 2 = m := (Finset.mem_filter.mp hp).2
    have hcop := coprime_of_two_sq_add_sq hsf heq
    have hunit : IsUnit (p.1 : ZMod m) := (ZMod.isUnit_iff_coprime p.1 m).mpr hcop
    have hmul_inv : (p.1 : ZMod m) * (p.1 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
    have heqZ : (2 : ZMod m) * (p.1 : ZMod m) ^ 2 + (p.2 : ZMod m) ^ 2 = 0 := by
      have h := congrArg (Nat.cast : ℕ → ZMod m) heq
      push_cast at h
      simpa using h
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mul_pow]
    have h1 : (p.2 : ZMod m) ^ 2 = -(2 : ZMod m) * (p.1 : ZMod m) ^ 2 := by linear_combination heqZ
    rw [h1, mul_assoc, ← mul_pow, hmul_inv, one_pow, mul_one]
  · intro p₁ hp₁ p₂ hp₂ heq_u
    have h1 : 2 * p₁.1 ^ 2 + p₁.2 ^ 2 = m := (Finset.mem_filter.mp hp₁).2
    have h2 : 2 * p₂.1 ^ 2 + p₂.2 ^ 2 = m := (Finset.mem_filter.mp hp₂).2
    have hinv1 : (p₁.1 : ZMod m) * (p₁.1 : ZMod m)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p₁.1 m).mpr (coprime_of_two_sq_add_sq hsf h1))
    have hinv2 : (p₂.1 : ZMod m) * (p₂.1 : ZMod m)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p₂.1 m).mpr (coprime_of_two_sq_add_sq hsf h2))
    have hcrossZ : (((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℤ) : ZMod m) = 0 := by
      have hmul := congrArg (fun z : ZMod m => z * (p₁.1 : ZMod m) * (p₂.1 : ZMod m)) heq_u
      dsimp only at hmul
      have hL : (p₁.2 : ZMod m) * (p₁.1 : ZMod m)⁻¹ * (p₁.1 : ZMod m) * (p₂.1 : ZMod m) =
          (p₁.2 : ZMod m) * (p₂.1 : ZMod m) := by
        rw [mul_assoc (p₁.2 : ZMod m), mul_comm (p₁.1 : ZMod m)⁻¹, hinv1, mul_one]
      have hR : (p₂.2 : ZMod m) * (p₂.1 : ZMod m)⁻¹ * (p₁.1 : ZMod m) * (p₂.1 : ZMod m) =
          (p₂.2 : ZMod m) * (p₁.1 : ZMod m) := by
        calc
          (p₂.2 : ZMod m) * (p₂.1 : ZMod m)⁻¹ * (p₁.1 : ZMod m) * (p₂.1 : ZMod m)
              = (p₂.2 : ZMod m) * ((p₂.1 : ZMod m) * (p₂.1 : ZMod m)⁻¹) * (p₁.1 : ZMod m) := by ring
          _ = (p₂.2 : ZMod m) * (p₁.1 : ZMod m) := by rw [hinv2, mul_one]
      rw [hL, hR] at hmul
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      exact sub_eq_zero.mpr hmul
    have hdvd : (m : ℤ) ∣ ((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcrossZ
    have hmpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (NeZero.pos m)
    have hlt1 : (p₁.2 : ℤ) * (p₂.1 : ℤ) < (m : ℤ) := by
      have hz1 : (p₁.2 : ℤ) ^ 2 ≤ (m : ℤ) := by exact_mod_cast (by omega : p₁.2 ^ 2 ≤ m)
      have hx2 : 2 * (p₂.1 : ℤ) ^ 2 ≤ (m : ℤ) := by exact_mod_cast (by omega : 2 * p₂.1 ^ 2 ≤ m)
      have hsq : ((p₁.2 : ℤ) * (p₂.1 : ℤ)) ^ 2 < (m : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hlt2 : (p₂.2 : ℤ) * (p₁.1 : ℤ) < (m : ℤ) := by
      have hz2 : (p₂.2 : ℤ) ^ 2 ≤ (m : ℤ) := by exact_mod_cast (by omega : p₂.2 ^ 2 ≤ m)
      have hx1 : 2 * (p₁.1 : ℤ) ^ 2 ≤ (m : ℤ) := by exact_mod_cast (by omega : 2 * p₁.1 ^ 2 ≤ m)
      have hsq : ((p₂.2 : ℤ) * (p₁.1 : ℤ)) ^ 2 < (m : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hcross0 : (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      have hnn1 : 0 ≤ (p₁.2 : ℤ) * (p₂.1 : ℤ) := by positivity
      have hnn2 : 0 ≤ (p₂.2 : ℤ) * (p₁.1 : ℤ) := by positivity
      have hk0 : k = 0 := by nlinarith
      rw [hk, hk0, mul_zero]
    have hcross : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by exact_mod_cast sub_eq_zero.mp hcross0
    have hmul_x : p₁.1 ^ 2 * m = p₂.1 ^ 2 * m := by
      calc
        p₁.1 ^ 2 * m = p₁.1 ^ 2 * (2 * p₂.1 ^ 2 + p₂.2 ^ 2) := by rw [h2]
        _ = 2 * (p₁.1 * p₂.1) ^ 2 + (p₂.2 * p₁.1) ^ 2 := by ring
        _ = 2 * (p₁.1 * p₂.1) ^ 2 + (p₁.2 * p₂.1) ^ 2 := by rw [hcross]
        _ = p₂.1 ^ 2 * (2 * p₁.1 ^ 2 + p₁.2 ^ 2) := by ring
        _ = p₂.1 ^ 2 * m := by rw [h1]
    have hx_sq : p₁.1 ^ 2 = p₂.1 ^ 2 := Nat.eq_of_mul_eq_mul_right (NeZero.pos m) hmul_x
    have hx_eq : p₁.1 = p₂.1 := by nlinarith
    have hz_eq : p₁.2 = p₂.2 := by nlinarith
    exact Prod.ext hx_eq hz_eq

/-! ### Section 6: Main representation consequences for `m ≡ 3 (mod 8)` -/

lemma odd_of_sum_three_sq_mod_eight {x y z m : ℕ} (hm : m % 8 = 3)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = m) :
    Odd x ∧ Odd y ∧ Odd z := by
  have hsq : ∀ k : ℕ, (k ^ 2) % 8 = 0 ∨ (k ^ 2) % 8 = 1 ∨ (k ^ 2) % 8 = 4 := fun k => by
    have : (k ^ 2) % 8 = ((k % 8) ^ 2) % 8 := by rw [sq, sq, Nat.mul_mod]
    rw [this]; have := Nat.mod_lt k (by decide : 0 < 8); interval_cases (k % 8) <;> decide
  have hodd_of_sq : ∀ k : ℕ, (k ^ 2) % 8 = 1 → Odd k := fun k hk => by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : k = 2 * (k / 2) := by omega
    have h4 : (k ^ 2) % 4 = 0 := by
      have : k ^ 2 = 4 * (k / 2) ^ 2 := by
        calc
          k ^ 2 = (2 * (k / 2)) ^ 2 := by rw [← h2]
          _ = 4 * (k / 2) ^ 2 := by ring
      omega
    omega
  have hx := hsq x; have hy := hsq y; have hz := hsq z
  exact ⟨hodd_of_sq x (by omega), hodd_of_sq y (by omega), hodd_of_sq z (by omega)⟩

theorem exists_three_odd_sq_of_genusZero {m : ℕ} (hm8 : m % 8 = 3)
    {f : ℕ × ℤ × ℕ} (hf : InGenusZero m f) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hm_pos : 0 < m := by omega
  obtain ⟨P, _, hdot, _, _⟩ := embed_genusZero_form hm_pos hf
  let x := (P.adjugate 2 0).natAbs
  let y := (P.adjugate 2 1).natAbs
  let z := (P.adjugate 2 2).natAbs
  have hsumZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = (m : ℤ) := by
    simp only [x, y, z, Int.natAbs_sq]
    simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
  have hsum : x ^ 2 + y ^ 2 + z ^ 2 = m := by exact_mod_cast hsumZ
  obtain ⟨hx, hy, hz⟩ := odd_of_sum_three_sq_mod_eight hm8 hsum
  exact ⟨x, y, z, hx, hy, hz, hsum⟩

private lemma sort3_of_dot_eq {m : ℕ} (hm8 : m % 8 = 3) (w : Fin 3 → ℤ)
    (hdot : dotProduct w w = (m : ℤ)) :
    let s := sort3 (w 0).natAbs (w 1).natAbs (w 2).natAbs
    s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 ∧ s.1 ^ 2 + s.2.1 ^ 2 + s.2.2 ^ 2 = m ∧
      Odd s.1 ∧ Odd s.2.1 ∧ Odd s.2.2 := by
  have hs := sort3_spec (w 0).natAbs (w 1).natAbs (w 2).natAbs
  have hdot_nat : (w 0).natAbs ^ 2 + (w 1).natAbs ^ 2 + (w 2).natAbs ^ 2 = m := by
    have hZ : ((w 0).natAbs : ℤ) ^ 2 + ((w 1).natAbs : ℤ) ^ 2 + ((w 2).natAbs : ℤ) ^ 2 = (m : ℤ) := by
      simp only [Int.natAbs_sq]
      simpa only [dotProduct, Fin.sum_univ_three, sq] using hdot
    exact_mod_cast hZ
  have hsum := hs.2.2.1.trans hdot_nat
  obtain ⟨hx, hy, hz⟩ := odd_of_sum_three_sq_mod_eight hm8 hsum
  exact ⟨hs.1, hs.2.1, hsum, hx, hy, hz⟩

theorem exists_three_distinct_odd_sq_of_genusZero_card {m : ℕ} [NeZero m]
    (hm3 : 3 < m) (hm8 : m % 8 = 3) (hsf : Squarefree m)
    (F : Finset (ℕ × ℤ × ℕ)) (hF : ∀ f ∈ F, InGenusZero m f)
    (hcard : 2 * 2 ^ m.primeFactors.card < F.card) :
    ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ x < y ∧ y < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = m := by
  classical
  have hm_pos : 0 < m := by omega
  have hchoice : ∀ f : ℕ × ℤ × ℕ, InGenusZero m f →
      ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧
        let w : Fin 3 → ℤ := fun i => P.adjugate 2 i
        dotProduct w w = (m : ℤ) ∧
        (∀ x y : ℤ,
          let v : Fin 3 → ℤ := fun i => x * P i 0 + y * P i 1
          dotProduct w v = 0 ∧ dotProduct v v = 2 * evalForm f x y) ∧
        (∀ z : Fin 3 → ℤ, dotProduct w z = 0 →
          ∃ x y : ℤ, ∀ i : Fin 3, z i = x * P i 0 + y * P i 1) :=
    fun f hf => embed_genusZero_form hm_pos hf
  let toTriple : (ℕ × ℤ × ℕ) → ℕ × ℕ × ℕ := fun f =>
    if hf : InGenusZero m f then
      let P := (hchoice f hf).choose
      sort3 (P.adjugate 2 0).natAbs (P.adjugate 2 1).natAbs (P.adjugate 2 2).natAbs
    else (0, 0, 0)
  have hfiber : ∀ t ∈ F.image toTriple, (F.filter fun f => toTriple f = t).card ≤ 2 := by
    intro t ht
    obtain ⟨f₀, hf₀F, hf₀t⟩ := Finset.mem_image.mp ht
    have hf₀ := hF f₀ hf₀F
    have hsub : (F.filter fun f => toTriple f = t) ⊆ {(f₀.1, f₀.2.1, f₀.2.2), (f₀.1, -f₀.2.1, f₀.2.2)} := by
      intro f hf
      rw [Finset.mem_filter] at hf
      have hfG := hF f hf.1
      have hteq : toTriple f = toTriple f₀ := hf.2.trans hf₀t.symm
      simp only [toTriple, dif_pos hfG, dif_pos hf₀] at hteq
      have hspec := (hchoice f hfG).choose_spec
      have hspec0 := (hchoice f₀ hf₀).choose_spec
      obtain ⟨ha, hc, hb⟩ := genusZero_fiber_at_most_two hfG hf₀
        hspec.2.2.1 hspec.2.2.2 hspec0.2.2.1 hspec0.2.2.2 hteq
      rcases f with ⟨a, b, c⟩
      rcases f₀ with ⟨a₀, b₀, c₀⟩
      dsimp only at ha hc hb
      subst ha; subst hc
      rcases hb with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hF_le : F.card ≤ 2 * (F.image toTriple).card := by
    calc
      F.card = ∑ t ∈ F.image toTriple, (F.filter fun f => toTriple f = t).card := by
        rw [Finset.card_eq_sum_card_fiberwise (fun f hf => Finset.mem_image_of_mem toTriple hf)]
      _ ≤ ∑ _t ∈ F.image toTriple, 2 := Finset.sum_le_sum hfiber
      _ = 2 * (F.image toTriple).card := by simp [mul_comm]
  have himg_gt : 2 ^ m.primeFactors.card < (F.image toTriple).card := by omega
  by_contra hnodist
  push Not at hnodist
  set RepSet := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => 2 * p.1 ^ 2 + p.2 ^ 2 = m
  have hrep_map : ∀ t ∈ F.image toTriple,
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m ∧
      (t.1 = t.2.1 ∨ t.2.1 = t.2.2) := by
    intro t ht
    obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp ht
    have hfG := hF f hfF
    simp only [toTriple, dif_pos hfG]
    obtain ⟨h12, h23, hsum, hx, hy, hz⟩ :=
      sort3_of_dot_eq hm8 _ (hchoice f hfG).choose_spec.2.1
    have hnot : ¬ ((sort3 ((hchoice f hfG).choose.adjugate 2 0).natAbs
        ((hchoice f hfG).choose.adjugate 2 1).natAbs
        ((hchoice f hfG).choose.adjugate 2 2).natAbs).1 <
        (sort3 ((hchoice f hfG).choose.adjugate 2 0).natAbs
        ((hchoice f hfG).choose.adjugate 2 1).natAbs
        ((hchoice f hfG).choose.adjugate 2 2).natAbs).2.1 ∧
        (sort3 ((hchoice f hfG).choose.adjugate 2 0).natAbs
        ((hchoice f hfG).choose.adjugate 2 1).natAbs
        ((hchoice f hfG).choose.adjugate 2 2).natAbs).2.1 <
        (sort3 ((hchoice f hfG).choose.adjugate 2 0).natAbs
        ((hchoice f hfG).choose.adjugate 2 1).natAbs
        ((hchoice f hfG).choose.adjugate 2 2).natAbs).2.2) := by
      intro ⟨h1, h2⟩
      exact hnodist _ _ _ hx hy hz h1 h2 hsum
    exact ⟨h12, h23, hsum, by omega⟩
  let toPair : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => if t.1 = t.2.1 then (t.1, t.2.2) else (t.2.1, t.1)
  have hle_rep : (F.image toTriple).card ≤ RepSet.card := by
    refine Finset.card_le_card_of_injOn toPair ?_ ?_
    · intro t ht
      obtain ⟨h12, h23, hsum, hrep⟩ := hrep_map t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only [toPair]
      split_ifs with h
      · have heq : 2 * t.1 ^ 2 + t.2.2 ^ 2 = m := by rw [← hsum, ← h]; ring
        refine ⟨⟨by nlinarith, by nlinarith⟩, heq⟩
      · have h2 : t.2.1 = t.2.2 := hrep.resolve_left h
        have heq : 2 * t.2.1 ^ 2 + t.1 ^ 2 = m := by rw [← hsum, ← h2]; ring
        refine ⟨⟨by nlinarith, by nlinarith⟩, heq⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      obtain ⟨h12_1, h23_1, _, hrep_1⟩ := hrep_map t₁ ht₁
      obtain ⟨h12_2, h23_2, _, hrep_2⟩ := hrep_map t₂ ht₂
      simp only [toPair] at heq
      split_ifs at heq with h1 h2 h2
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩
        rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩
        dsimp only at h1 h2 e1 e2; subst e1; subst e2; rw [← h1, ← h2]
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩
        omega
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩
        omega
      · have h1' : t₁.2.1 = t₁.2.2 := hrep_1.resolve_left h1
        have h2' : t₂.2.1 = t₂.2.2 := hrep_2.resolve_left h2
        rcases Prod.mk.inj heq with ⟨e1, e2⟩
        rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩
        dsimp only at h1' h2' e1 e2; subst e2; rw [e1, ← h1', ← h2', e1]
  have hrep_le : RepSet.card ≤ 2 ^ m.primeFactors.card := card_two_sq_add_sq_le hm8 hsf
  omega

end OpenProofs.Lib
