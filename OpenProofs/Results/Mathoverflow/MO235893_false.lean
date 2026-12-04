import FormalConjectures.Mathoverflow.«235893»
import OpenProofs.Lib.RecurrentTubeConstruction

/-! Transfer of a recurrent tube counterexample to Willie Wong’s Euclidean-space statement. -/

namespace OpenProofs.Lib.RecurrentTube

open Mathoverflow235893

/-- Transfer the witness from product coordinates to the upstream Euclidean plane. -/
theorem euclidean_counterexample (d : TubeData) :
    ∃ f : EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2),
      IsConnectedMap f ∧ ¬ IsConnectedMap f.symm := by
  obtain ⟨F, hf, C, hc, hb⟩ := planar_counterexample d
  let H : EuclideanSpace ℝ (Fin 2) ≃ₜ Plane :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans (Homeomorph.piFinTwo _)
  let f := H.toEquiv.trans (F.trans H.symm.toEquiv)
  have hF : IsConnectedMap F := fun {s} hs => hf s hs
  refine ⟨f, ?_, fun hinv => hb ?_⟩
  · change IsConnectedMap (H.symm ∘ F ∘ H)
    exact isConnectedMap_comp (isConnectedMap_comp (isConnectedMap_homeomorph H) hF)
      (isConnectedMap_homeomorph H.symm)
  have he : (F.symm : Plane → Plane) = H ∘ f.symm ∘ H.symm := by
    funext x
    simp [f]
  rw [he]
  exact isConnectedMap_comp (isConnectedMap_comp (isConnectedMap_homeomorph H.symm) hinv)
    (isConnectedMap_homeomorph H) hc

theorem disproof_of_tube (d : TubeData) : ¬ (type_of% Mathoverflow235893.mathoverflow_235893) := by
  obtain ⟨f, hf, hbad⟩ := euclidean_counterexample d
  exact fun h => hbad (h 2 (by decide) f hf)

end OpenProofs.Lib.RecurrentTube

namespace OpenProofs.Mathoverflow235893Neg

/-- A connectedness-preserving bijection of the Euclidean plane can have an inverse
that sends a connected set to a disconnected subset of a ray. -/
theorem mathoverflow_235893_false : ¬ (type_of% Mathoverflow235893.mathoverflow_235893) := by
  exact Lib.RecurrentTube.disproof_of_tube Lib.RecurrentTube.recurrentSnake

end OpenProofs.Mathoverflow235893Neg
