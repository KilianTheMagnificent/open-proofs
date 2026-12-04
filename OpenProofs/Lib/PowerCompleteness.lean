import FormalConjectures.ErdosProblems.«345»
import OpenProofs.Lib.PolynomialEgyptianBridge

/-! Positive powers are additively complete by polynomial Egyptian sums. -/
namespace OpenProofs.Lib.PowerCompleteness
open Filter Polynomial

lemma pc_powers (k : ℕ) (hk : 0 < k) : IsAddComplete (Erdos345.kthPowers k) := by
  have hi : ∀ n : ℤ, ∃ z : ℤ, (X ^ k : ℚ[X]).eval (n : ℚ) = z := by
    intro n
    exact ⟨n ^ k, by simp⟩
  have hl : (0 : ℚ) < (X ^ k : ℚ[X]).leadingCoeff := by simp
  have hn : ¬ ∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 →
      ∃ z : ℤ, (X ^ k : ℚ[X]).eval (n : ℚ) = d * z := by
    rintro ⟨d, hd, hh⟩
    obtain ⟨z, hz⟩ := hh 1 (by norm_num)
    have hz' : (1 : ℤ) = d * z := by
      have ht : (1 : ℚ) = (d : ℚ) * (z : ℚ) := by simpa using hz
      exact_mod_cast ht
    have hzp : 0 < z := by nlinarith
    nlinarith
  unfold IsAddComplete
  filter_upwards [OpenProofs.Lib.PolynomialEgyptianBridge.pe_finite_representations
    (X ^ k) 1 (by norm_num) hi hl hn] with m hm
  obtain ⟨S, hS, _, hp⟩ := hm
  refine ⟨S.image (fun n => n ^ k), ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨n, by have := hS n hn; omega, rfl⟩
  · rw [Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by omega : k ≠ 0) h)]
    have he : (∑ n ∈ S, n ^ k) = m := by
      simp only [Polynomial.eval_pow, Polynomial.eval_X] at hp
      exact_mod_cast hp
    exact he.symm

end OpenProofs.Lib.PowerCompleteness
