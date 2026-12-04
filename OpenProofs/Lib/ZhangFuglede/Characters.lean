import Mathlib
import FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets

namespace OpenProofs.Lib.ZhangFuglede

noncomputable section

open scoped ComplexConjugate

def zf_ch (x : ℝ) : ℂ := Real.fourierChar x

theorem zf_ch_add (x y : ℝ) : zf_ch (x+y) = zf_ch x * zf_ch y :=
  congrArg Subtype.val (Real.fourierChar.map_add_eq_mul x y)

theorem zf_ch_sub (x y : ℝ) : zf_ch (x-y) = zf_ch x * conj (zf_ch y) := by
  rw [sub_eq_add_neg, zf_ch_add]
  simp only [zf_ch, Real.fourierChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem zf_ch_int (m : ℤ) : zf_ch m = 1 :=
  congrArg Subtype.val (Circle.exp_two_pi_mul_int m)

theorem zf_ch_rat (N : ℕ) [NeZero N] (m : ℤ) :
    zf_ch ((m : ℝ) / N) = ZMod.stdAddChar (m : ZMod N) := by
  rw [ZMod.stdAddChar_coe, zf_ch, Real.fourierChar_apply]
  push_cast
  congr 1
  ring

def zf_dot {d : ℕ} (f x : Fin d → ℝ) := ∑ i, f i * x i

theorem zf_exp {d : ℕ} (f x : Fin d → ℝ) : exponentialCharacter f x = zf_ch (zf_dot f x) := by
  rw [zf_ch, Real.fourierChar_apply, exponentialCharacter, zf_dot]
  push_cast
  congr 1
  ring

def zf_real {d : ℕ} (a : Fin d → ℤ) (i : Fin d) : ℝ := a i

def zf_rows {d : ℕ} {I : Type*} [Fintype I]
    (points : I → Fin d → ℤ) (f : Fin d → ℝ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => exponentialCharacter f (zf_real (points i)))

end

end OpenProofs.Lib.ZhangFuglede
