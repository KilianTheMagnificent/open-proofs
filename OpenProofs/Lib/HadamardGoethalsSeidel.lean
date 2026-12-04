import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The row Gram matrix of the four-circulant Goethals--Seidel array. -/

namespace OpenProofs.Lib.Hadamard

open Matrix

variable {G : Type*} [AddCommGroup G]

def revSeq (f : G → ℤ) (x : G) := f (-x)

def reflCirc (f : G → ℤ) : Matrix G G ℤ := (circulant f).submatrix id (-·)

theorem refl_symm (f : G → ℤ) : (reflCirc f)ᵀ = reflCirc f := by
  ext i j
  simp [reflCirc, add_comm]

theorem rev_twice (f : G → ℤ) : revSeq (revSeq f) = f := by
  funext i
  simp [revSeq]

variable [Fintype G]

theorem refl_pair (f g : G → ℤ) : reflCirc f * (reflCirc g)ᵀ =
    circulant f * circulant (revSeq g) := by
  change (circulant f).submatrix id (Equiv.neg G) *
    (circulant g)ᵀ.submatrix (Equiv.neg G) id = _
  rw [Matrix.submatrix_mul_equiv, Matrix.transpose_circulant]
  rfl

theorem plain_refl (f g : G → ℤ) : circulant f * (reflCirc g)ᵀ =
    (circulant f * circulant g).submatrix id (-·) := by
  rw [refl_symm]
  change (circulant f).submatrix id (Equiv.refl G) *
    (circulant g).submatrix (Equiv.refl G) (-·) = _
  rw [Matrix.submatrix_mul_equiv]

theorem refl_plain (f g : G → ℤ) : reflCirc f * circulant (revSeq g) =
    (circulant f * circulant g).submatrix id (-·) := by
  have hg : circulant (revSeq g) = (circulant g).submatrix (Equiv.neg G) (-·) := by
    ext i j
    simp [revSeq, sub_eq_add_neg, add_comm]
  rw [hg]
  change (circulant f).submatrix id (Equiv.neg G) *
    (circulant g).submatrix (Equiv.neg G) (-·) = _
  rw [Matrix.submatrix_mul_equiv]

def gsBlocks (a b c d : G → ℤ) : Matrix (Fin 4) (Fin 4) (Matrix G G ℤ) :=
  !![circulant a, reflCirc b, reflCirc c, reflCirc d;
     -reflCirc b, circulant a, reflCirc (revSeq d), -reflCirc (revSeq c);
     -reflCirc c, -reflCirc (revSeq d), circulant a, reflCirc (revSeq b);
     -reflCirc d, reflCirc (revSeq c), -reflCirc (revSeq b), circulant a]

def gsGram (a b c d : G → ℤ) : Matrix G G ℤ :=
  circulant a * circulant (revSeq a) + circulant b * circulant (revSeq b) +
  circulant c * circulant (revSeq c) + circulant d * circulant (revSeq d)

theorem gs_block_gram (a b c d : G → ℤ) (i j : Fin 4) :
    (∑ k : Fin 4, gsBlocks a b c d i k * (gsBlocks a b c d j k)ᵀ) =
      if i = j then gsGram a b c d else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, gsBlocks, gsGram, Matrix.transpose_neg,
      neg_mul, mul_neg, refl_pair, plain_refl, refl_plain, Matrix.transpose_circulant,
      ← (show ∀ f : G → ℤ, revSeq f = fun x => f (-x) from fun _ => rfl),
      rev_twice, Matrix.circulant_mul_comm] <;> abel

end OpenProofs.Lib.Hadamard
