import Mathlib.Analysis.Fourier.AddCircleMulti
import FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets
import Mathlib.Tactic

namespace OpenProofs.Lib.ZhangFuglede

open Set MeasureTheory UnitAddTorus
noncomputable section

local instance zf_cube_measure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem integer_character {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) :
    mFourier n (fun i => (x i : UnitAddCircle)) = exponentialCharacter (fun i => (n i : ℝ)) x := by
  change ∏ i, fourier (n i) (x i : UnitAddCircle) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, exponentialCharacter,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
  rw [← Complex.exp_sum]

def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi univ fun _ => Ico 0 1

/-- Uniqueness of integer Fourier coefficients on the half-open Euclidean unit cube,
    with the same exponential character and restricted Lebesgue measure as the upstream problem. -/
theorem cube_fourier_unique {d : ℕ} (f : (Fin d → ℝ) → ℂ)
    (hf : MemLp f 2 (volume.restrict (unitCube d)))
    (hz : ∀ n : Fin d → ℤ, ∫ x in unitCube d, exponentialCharacter (fun i => (n i : ℝ)) x * f x = 0) :
    f =ᵐ[volume.restrict (unitCube d)] 0 := by
  let Q : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc ((0 : Fin d → ℝ) i) (((0 : Fin d → ℝ) i)+1)}
  have hm : MeasurableSet Q := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have hμ : volume.restrict (unitCube d) = volume.restrict Q := by
    apply Measure.restrict_congr_set
    have h₁ := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := (0 : Fin d → ℝ)) (g := (1 : Fin d → ℝ))
    have h₂ := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := (0 : Fin d → ℝ)) (g := (1 : Fin d → ℝ))
    simpa [unitCube, Q, Set.pi, volume_pi] using h₁.trans h₂.symm
  rw [hμ] at hf ⊢
  change ∀ n : Fin d → ℤ, ∫ x in unitCube d, _ = 0 at hz
  simp only [hμ] at hz
  let e := measurableEquivPiIoc (0 : Fin d → ℝ)
  let lift (t : UnitAddTorus (Fin d)) : Fin d → ℝ := (e t).1
  have hp : MeasurePreserving lift volume (volume.restrict Q) :=
    (measurePreserving_subtype_coe hm).comp (measurePreserving_equivPiIoc _)
  have he : MeasurableEmbedding lift := (MeasurableEmbedding.subtype_coe hm).comp e.measurableEmbedding
  have lift_eq (t : UnitAddTorus (Fin d)) : (fun i => (lift t i : UnitAddCircle)) = t :=
    e.symm_apply_apply t
  let g := hf.toLp f
  let G := Lp.compMeasurePreserving lift hp g
  have hco : G =ᵐ[volume] f ∘ lift :=
    (Lp.coeFn_compMeasurePreserving g hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have hzero : G = 0 := by
    apply mFourierBasis.repr.injective
    ext n
    rw [mFourierBasis_repr, map_zero]
    change (∫ t, mFourier (-n) t * G t) = 0
    refine (integral_congr_ae ?_).trans ((hp.integral_comp he
      (fun x => exponentialCharacter (fun i => ((-n) i : ℝ)) x * f x)).trans (hz (-n)))
    filter_upwards [hco] with t ht
    rw [ht, ← integer_character, lift_eq]
    rfl
  have hg : g = 0 := by
    apply (Lp.isometry_compMeasurePreserving (E := ℂ) (p := 2) hp).injective
    simpa [G] using hzero
  apply hf.coeFn_toLp.symm.trans
  change (g : (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict Q] 0
  rw [hg]
  exact Lp.coeFn_zero ℂ 2 (volume.restrict Q)

end
end OpenProofs.Lib.ZhangFuglede
