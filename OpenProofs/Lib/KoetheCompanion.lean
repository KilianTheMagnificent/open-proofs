import OpenProofs.Lib.KoetheWitness
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# The companion matrix

This is the matrix step of the point-module argument of Greenfeld–King–Vendramin.
The calculation works over a noncommutative coefficient ring.
-/

namespace OpenProofs.Lib.KoetheCompanion

open Polynomial Matrix KoetheTransfer

variable {R : Type*} [Ring R]

private def companion (b c : R) : Matrix (Fin 2) (Fin 2) R := !![b, c; 1, 0]

private theorem square_mem {I : TwoSidedIdeal R} {b c : R} (hb : b ∈ I) (hc : c ∈ I) :
    companion b c ^ 2 ∈ TwoSidedIdeal.matrix (Fin 2) I := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [companion, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · exact add_mem (I.mul_mem_left b b hb) hc
  · exact I.mul_mem_left b c hc
  · exact hb
  · exact hc

private theorem companion_inverse {b c : R} (hn : IsNilpotent (companion b c)) :
    ∃ q : R[X], (1 - C b * X - C c * X ^ 2) * q = 1 := by
  classical
  let B := (C : R →+* R[X]).mapMatrix (companion b c)
  let T : Matrix (Fin 2) (Fin 2) R[X] := diagonal fun _ => X
  have hcomm : Commute B T := by
    ext i j
    simp [T, Matrix.mul_diagonal, Matrix.diagonal_mul, Polynomial.X_mul]
  have hnil : IsNilpotent (B * T) :=
    hcomm.isNilpotent_mul_right (hn.map (C : R →+* R[X]).mapMatrix)
  obtain ⟨U, hU⟩ := hnil.isUnit_one_sub
  let Q : Matrix (Fin 2) (Fin 2) R[X] := ↑U⁻¹
  have hQ : (1 - B * T) * Q = 1 := by rw [← hU]; exact U.mul_inv
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R[X] => M 0 0) hQ
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R[X] => M 1 0) hQ
  simp [T, B, companion, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply] at h0 h1
  have h10 : Q 1 0 = X * Q 0 0 := by linear_combination (norm := noncomm_ring) h1
  refine ⟨Q 0 0, ?_⟩
  rw [h10] at h0
  linear_combination (norm := noncomm_ring) h0

/-- Nilness of the matrix ideal would give a right inverse to this degree-two polynomial. -/
theorem polynomial_right_inverse {I : TwoSidedIdeal R} (hI : ElementwiseNil I)
    (hM : ElementwiseNil (TwoSidedIdeal.matrix (Fin 2) I)) {a b c : R}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    ∃ q : R[X], (1 - C a - C b * X - C c * X ^ 2) * q = 1 := by
  obtain ⟨U, hU⟩ := (hI _ ha).isUnit_one_sub
  let v : R := ↑U⁻¹
  have huv : (1 - a) * v = 1 := by rw [← hU]; exact U.mul_inv
  have hN := hM _ (square_mem (I.mul_mem_left v b hb) (I.mul_mem_left v c hc))
  obtain ⟨k, hk⟩ := hN
  obtain ⟨g, hg⟩ := companion_inverse (b := v * b) (c := v * c)
    (show IsNilpotent _ from ⟨2 * k, by rw [pow_mul, hk]⟩)
  have hv : (1 - C a) * C v = (1 : R[X]) := by
    simpa using congrArg (C : R →+* R[X]) huv
  have hfac : 1 - C a - C b * X - C c * X ^ 2 =
      (1 - C a) * (1 - C (v*b) * X - C (v*c) * X ^ 2) := by
    simp only [map_mul, mul_sub, mul_one, ← mul_assoc, hv, one_mul]
  refine ⟨g * C v, ?_⟩
  rw [hfac, mul_assoc, ← mul_assoc _ g, hg, one_mul, hv]

end OpenProofs.Lib.KoetheCompanion
