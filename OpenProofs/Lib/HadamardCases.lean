import OpenProofs.Lib.HadamardBasis
import OpenProofs.Lib.HadamardPanelSound
import OpenProofs.Lib.HadamardPaley
import OpenProofs.Lib.HadamardQuadruples
import OpenProofs.Lib.HadamardMiyamoto

/-! The odd indices from 1 to 167 and the Sylvester reduction for even indices. -/

namespace OpenProofs.Lib.Hadamard

set_option maxRecDepth 2048

theorem two_signs : OrthogonalSigns 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  refine ⟨A, ?_, ?_⟩
  · simp [A, Fin.forall_fin_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem odd_cases : (j : ℕ) → j < 84 → OrthogonalSigns (4 * (2*j+1))
  | 0, _ => paley_prime_power_one 3 1 (by decide) (by decide) (by decide)
  | 1, _ => paley_prime_power_one 11 1 (by decide) (by decide) (by decide)
  | 2, _ => paley_prime_power_one 19 1 (by decide) (by decide) (by decide)
  | 3, _ => paley_prime_power_one 3 3 (by decide) (by decide) (by decide)
  | 4, _ => paley_prime_power_two 17 1 (by decide) (by decide) (by decide)
  | 5, _ => paley_prime_power_one 43 1 (by decide) (by decide) (by decide)
  | 6, _ => paley_prime_power_two 5 2 (by decide) (by decide) (by decide)
  | 7, _ => paley_prime_power_one 59 1 (by decide) (by decide) (by decide)
  | 8, _ => paley_prime_power_one 67 1 (by decide) (by decide) (by decide)
  | 9, _ => paley_prime_power_two 37 1 (by decide) (by decide) (by decide)
  | 10, _ => paley_prime_power_one 83 1 (by decide) (by decide) (by decide)
  | 11, _ => sequence_order92
  | 12, _ => paley_prime_power_two 7 2 (by decide) (by decide) (by decide)
  | 13, _ => paley_prime_power_one 107 1 (by decide) (by decide) (by decide)
  | 14, _ => sequence_order116
  | 15, _ => paley_prime_power_two 61 1 (by decide) (by decide) (by decide)
  | 16, _ => paley_prime_power_one 131 1 (by decide) (by decide) (by decide)
  | 17, _ => paley_prime_power_one 139 1 (by decide) (by decide) (by decide)
  | 18, _ => paley_prime_power_two 73 1 (by decide) (by decide) (by decide)
  | 19, _ => sequence_order156
  | 20, _ => paley_prime_power_one 163 1 (by decide) (by decide) (by decide)
  | 21, _ => sequence_order172
  | 22, _ => paley_prime_power_one 179 1 (by decide) (by decide) (by decide)
  | 23, _ => sequence_order188
  | 24, _ => paley_prime_power_two 97 1 (by decide) (by decide) (by decide)
  | 25, _ => paley_prime_power_two 101 1 (by decide) (by decide) (by decide)
  | 26, _ => paley_prime_power_one 211 1 (by decide) (by decide) (by decide)
  | 27, _ => paley_prime_power_two 109 1 (by decide) (by decide) (by decide)
  | 28, _ => paley_prime_power_one 227 1 (by decide) (by decide) (by decide)
  | 29, _ => sequence_order236
  | 30, _ => paley_prime_power_one 3 5 (by decide) (by decide) (by decide)
  | 31, _ => paley_prime_power_one 251 1 (by decide) (by decide) (by decide)
  | 32, _ => sequence_order260
  | 33, _ => sequence_order268
  | 34, _ => paley_prime_power_two 137 1 (by decide) (by decide) (by decide)
  | 35, _ => paley_prime_power_one 283 1 (by decide) (by decide) (by decide)
  | 36, _ => sequence_order292
  | 37, _ => paley_prime_power_two 149 1 (by decide) (by decide) (by decide)
  | 38, _ => paley_prime_power_one 307 1 (by decide) (by decide) (by decide)
  | 39, _ => paley_prime_power_two 157 1 (by decide) (by decide) (by decide)
  | 40, _ => sequence_order324
  | 41, _ => paley_prime_power_one 331 1 (by decide) (by decide) (by decide)
  | 42, _ => paley_prime_power_two 13 2 (by decide) (by decide) (by decide)
  | 43, _ => paley_prime_power_one 347 1 (by decide) (by decide) (by decide)
  | 44, _ => sequence_order356
  | 45, _ => paley_prime_power_two 181 1 (by decide) (by decide) (by decide)
  | 46, _ => sequence_order372
  | 47, _ => paley_prime_power_one 379 1 (by decide) (by decide) (by decide)
  | 48, _ => paley_prime_power_two 193 1 (by decide) (by decide) (by decide)
  | 49, _ => paley_prime_power_two 197 1 (by decide) (by decide) (by decide)
  | 50, _ => sequence_order404
  | 51, _ => sequence_order412
  | 52, _ => paley_prime_power_one 419 1 (by decide) (by decide) (by decide)
  | 53, _ => sequence_order428
  | 54, _ => of_panel_cover words436 length436 (by decide) cover436
  | 55, _ => paley_prime_power_one 443 1 (by decide) (by decide) (by decide)
  | 56, _ => sequence_order452
  | 57, _ => paley_prime_power_two 229 1 (by decide) (by decide) (by decide)
  | 58, _ => paley_prime_power_one 467 1 (by decide) (by decide) (by decide)
  | 59, _ => sequence_order476
  | 60, _ => paley_prime_power_two 241 1 (by decide) (by decide) (by decide)
  | 61, _ => paley_prime_power_one 491 1 (by decide) (by decide) (by decide)
  | 62, _ => paley_prime_power_one 499 1 (by decide) (by decide) (by decide)
  | 63, _ => sequence_order508
  | 64, _ => paley_prime_power_two 257 1 (by decide) (by decide) (by decide)
  | 65, _ => paley_prime_power_one 523 1 (by decide) (by decide) (by decide)
  | 66, _ => sequence_order532
  | 67, _ => paley_prime_power_two 269 1 (by decide) (by decide) (by decide)
  | 68, _ => paley_prime_power_one 547 1 (by decide) (by decide) (by decide)
  | 69, _ => paley_prime_power_two 277 1 (by decide) (by decide) (by decide)
  | 70, _ => paley_prime_power_one 563 1 (by decide) (by decide) (by decide)
  | 71, _ => paley_prime_power_one 571 1 (by decide) (by decide) (by decide)
  | 72, _ => paley_prime_power_two 17 2 (by decide) (by decide) (by decide)
  | 73, _ => paley_prime_power_one 587 1 (by decide) (by decide) (by decide)
  | 74, _ => of_panel_cover words596 length596 (by decide) cover596
  | 75, _ => sequence_order604
  | 76, _ => sequence_order612
  | 77, _ => paley_prime_power_one 619 1 (by decide) (by decide) (by decide)
  | 78, _ => paley_prime_power_two 313 1 (by decide) (by decide) (by decide)
  | 79, _ => paley_prime_power_two 317 1 (by decide) (by decide) (by decide)
  | 80, _ => paley_prime_power_one 643 1 (by decide) (by decide) (by decide)
  | 81, _ => sequence_order652
  | 82, _ => paley_prime_power_one 659 1 (by decide) (by decide) (by decide)
  | 83, _ => sequence_order668
  | j+84, h => by omega

theorem positive_cases (k : ℕ) (hpos : 0 < k) (hmax : k ≤ 167) :
    OrthogonalSigns (4*k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases he : k % 2 = 0
    · have hl : k/2 < k := by omega
      have hsmall := ih (k/2) hl (by omega) (by omega)
      have hs := product two_signs hsmall
      rwa [show 2*(4*(k/2)) = 4*k by omega] at hs
    · have hs := odd_cases (k/2) (by omega)
      rwa [show 2*(k/2)+1 = k by omega] at hs

theorem through_167 (k : ℕ) (hk : k ≤ 167) :
    ∃ M, _root_.Hadamard.IsHadamard (n := 4*k) M := by
  cases k with
  | zero => exact _root_.Hadamard.exists_hadamard_zero
  | succ k => exact exists_of_orthogonal (positive_cases _ (by omega) hk)

end OpenProofs.Lib.Hadamard
