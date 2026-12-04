import FormalConjectures.Wikipedia.Hadamard
import OpenProofs.Lib.HadamardOrthogonal

/-! The determinant and infimum steps relating orthogonal signs to the upstream statement. -/

namespace OpenProofs.Lib.Hadamard

open Matrix

theorem isHadamard_of_transpose_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) (hg : Mᵀ * M = (n : ℝ) • 1) :
    _root_.Hadamard.IsHadamard M := by
  refine ⟨hs, ?_⟩
  have hd : M.det ^ 2 = (n : ℝ) ^ n := by
    simpa [Matrix.det_smul, sq] using congrArg Matrix.det hg
  rw [← Real.sqrt_sq_eq_abs, hd, div_eq_mul_inv, Real.rpow_natCast_mul (Nat.cast_nonneg n),
    Real.sqrt_eq_rpow]
  norm_num

theorem exists_of_orthogonal {n : ℕ} (h : OrthogonalSigns n) :
    ∃ M, _root_.Hadamard.IsHadamard (n := n) M := by
  obtain ⟨M, hs, hg⟩ := h
  exact ⟨M, isHadamard_of_transpose_mul hs hg⟩

theorem strict_of_cases (h : ∀ k ≤ 167, ∃ M, _root_.Hadamard.IsHadamard (n := 4*k) M) :
    668 < _root_.Hadamard.hadamardConstant := by
  suffices (672 : ℕ∞) ≤ _root_.Hadamard.hadamardConstant from lt_of_lt_of_le (by decide) this
  apply le_iInf
  intro k
  apply le_iInf
  intro hno
  have hk : 167 < k := lt_of_not_ge (fun hle => hno (h k hle))
  exact_mod_cast (show 672 ≤ 4*k by omega)

end OpenProofs.Lib.Hadamard
