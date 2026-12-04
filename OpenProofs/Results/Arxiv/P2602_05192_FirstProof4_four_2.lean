import FormalConjectures.Arxiv.«2602.05192».FirstProof4

/-!
# Degree-two finite additive convolution inequality

Upstream: `Arxiv.«2602.05192».four_2`.

For a monic quadratic with roots a and b, the reciprocal energy is
(a-b)^2/2. This also holds for repeated roots, whose energy is infinite.
The convolution has discriminant (a-b)^2+(c-d)^2, so its reciprocal
energy is exactly the sum of the two input reciprocal energies.
-/
open Polynomial Finset ENNReal
open Arxiv.«2602.05192»
namespace OpenProofs.Arxiv.«2602.05192»

noncomputable def fp2Quad (a b : ℝ) : ℝ[X] := (X - C a) * (X - C b)

theorem fp2Roots (a b : ℝ) : (fp2Quad a b).roots = {a, b} := by
  rw [fp2Quad, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

theorem fp2Factor (p : ℝ[X]) (hd : p.degree = 2) (hr : p.roots.card = 2) (hm : p.Monic) :
    ∃ a b, p = fp2Quad a b := by
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hr
  have hn : p.natDegree = 2 := natDegree_eq_of_degree_eq_some hd
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hr.trans hn.symm)
  refine ⟨a, b, ?_⟩
  simpa [hab, fp2Quad] using h.symm

theorem fp2InvPhi (a b : ℝ) : 1 / Φ (fp2Quad a b) = ENNReal.ofReal ((a - b)^2 / 2) := by
  classical
  by_cases hab : a = b
  · subst b
    simp [Φ, fp2Roots]
  · have hba : b ≠ a := Ne.symm hab
    have hreal : (1 / (a-b))^2 + (1 / (b-a))^2 = 2 / (a-b)^2 := by
      field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hba]
      ring
    have hphi : Φ (fp2Quad a b) = ENNReal.ofReal (2 / (a - b)^2) := by
      simpa [Φ, fp2Roots, hab, hba, ENNReal.ofReal] using congrArg ENNReal.ofReal hreal
    rw [hphi, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    simp

theorem fp2Convolution (a b c d : ℝ) :
    finiteAdditiveConvolution 2 (fp2Quad a b) (fp2Quad c d) =
      X^2 - C (a+b+c+d) * X + C (a*b+c*d+(a+b)*(c+d)/2) := by
  norm_num [finiteAdditiveConvolution, Finset.sum_range_succ, Finset.Nat.antidiagonal_succ,
    fp2Quad, Polynomial.coeff_mul, Polynomial.coeff_X, Polynomial.smul_eq_C_mul,
    map_add, map_mul, map_neg, map_sub]
  ring_nf
  simp only [map_add, map_mul]
  ring

theorem fp2QuadExpand (a b : ℝ) :
    fp2Quad a b = X^2 - C (a+b) * X + C (a*b) := by
  rw [fp2Quad, map_add, map_mul]
  ring

theorem fp2ConvolutionRoots (a b c d : ℝ) :
    finiteAdditiveConvolution 2 (fp2Quad a b) (fp2Quad c d) =
      fp2Quad ((a+b+c+d-Real.sqrt ((a-b)^2+(c-d)^2))/2)
        ((a+b+c+d+Real.sqrt ((a-b)^2+(c-d)^2))/2) := by
  rw [fp2Convolution, fp2QuadExpand]
  have ht : (Real.sqrt ((a-b)^2+(c-d)^2))^2 = (a-b)^2+(c-d)^2 :=
    Real.sq_sqrt (by positivity)
  have hsum : (a+b+c+d-Real.sqrt ((a-b)^2+(c-d)^2))/2 +
      (a+b+c+d+Real.sqrt ((a-b)^2+(c-d)^2))/2 = a+b+c+d := by ring
  have hprod : (a+b+c+d-Real.sqrt ((a-b)^2+(c-d)^2))/2 *
      ((a+b+c+d+Real.sqrt ((a-b)^2+(c-d)^2))/2) =
      a*b+c*d+(a+b)*(c+d)/2 := by nlinarith [ht]
  rw [hsum, hprod]

theorem four_2 : ∀ (p q : ℝ[X]), FourProp p q 2 := by
  intro p q hpdeg hproots hqdeg hqroots hpmonic hqmonic
  obtain ⟨a, b, rfl⟩ := fp2Factor p hpdeg hproots hpmonic
  obtain ⟨c, d, rfl⟩ := fp2Factor q hqdeg hqroots hqmonic
  rw [fp2ConvolutionRoots, fp2InvPhi, fp2InvPhi, fp2InvPhi,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  have ht := Real.sq_sqrt (show 0 ≤ (a-b)^2+(c-d)^2 by positivity)
  nlinarith [ht]

end OpenProofs.Arxiv.«2602.05192»
