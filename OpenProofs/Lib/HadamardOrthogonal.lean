import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Orthogonal real sign matrices and their Kronecker products. -/

namespace OpenProofs.Lib.Hadamard

open Matrix
open scoped Kronecker

/-- Real sign matrices whose columns are orthogonal with squared norm equal to their order. -/
def OrthogonalSigns (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) ∧ Mᵀ * M = (n : ℝ) • 1

theorem product {a b : ℕ} (ha : OrthogonalSigns a) (hb : OrthogonalSigns b) :
    OrthogonalSigns (a * b) := by
  obtain ⟨A, hA, gA⟩ := ha
  obtain ⟨B, hB, gB⟩ := hb
  let e := @finProdFinEquiv a b
  refine ⟨(A ⊗ₖ B).reindex e e, ?_, ?_⟩
  · intro i j
    change A (e.symm i).1 (e.symm j).1 * B (e.symm i).2 (e.symm j).2 ∈ _
    specialize hA (e.symm i).1 (e.symm j).1
    specialize hB (e.symm i).2 (e.symm j).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at *
    rcases hA with h | h <;> rcases hB with k | k <;> simp [h,k]
  · change (A ⊗ₖ B)ᵀ.submatrix e.symm e.symm * (A ⊗ₖ B).submatrix e.symm e.symm = _
    rw [Matrix.submatrix_mul_equiv, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      gA, gB, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_one_equiv,
      smul_smul, Nat.cast_mul]

end OpenProofs.Lib.Hadamard
