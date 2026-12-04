import OpenProofs.Lib.BorsukImported.Part06
import OpenProofs.Lib.BorsukCounterexample

/-! The nine-dimensional projector counterexample in compact spherical form.

The coordinates remove the trace direction. A direct calculation gives squared
norm three quarters on unit projectors, supplying the invariant for suspension.
-/

open OpenProofs.Lib.OAI.BorsukNine

namespace OpenProofs.Lib.BorsukCounterexample

theorem bcProjectorNormSq (u : Vector4) :
    ‖coordinates9 (projector u)‖ ^ 2 = (3 / 4 : ℝ) * ‖u‖ ^ 4 := by
  have h2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have h12 : (Real.sqrt 12) ^ 2 = (12 : ℝ) := Real.sq_sqrt (by norm_num)
  have hu : ‖u‖ ^ 4 = (∑ i : Fin 4, (u i) ^ 2) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    ring
  rw [hu, EuclideanSpace.real_norm_sq_eq]
  simp [coordinates9, projector, Fin.sum_univ_succ, div_pow, mul_pow, h2, h6, h12]
  ring

theorem bcSphericalNine : bcSpherical 9 := by
  obtain ⟨hc, ht, hd, hno⟩ := main_theorem
  refine ⟨3 / 4, coordinates9 '' projectorSet, by norm_num, by norm_num,
    hc.image continuous_coordinates9, ?_, ?_, ?_⟩
  · rw [coordinates9_diam projectorSet ht, hd]
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    change ‖u‖ = 1 at hu
    rw [bcProjectorNormSq, hu]
    norm_num
  · rintro ⟨C, hC, hcover, hsmall⟩
    exact hno (coordinates9_cover_pullback projectorSet ht C hC hcover hsmall)

end OpenProofs.Lib.BorsukCounterexample
