import FormalConjectures.ErdosProblems.«97»
import OpenProofs.Lib.ConvexUnitDist

/-!
# Disproof of `Erdos97.erdos_97.variants.k_equidistant` (variant, tier b)

Reference: `OpenProofs.Statements.Erdos97Neg.erdos_97_k_equidistant_false`, the negation of
`Erdos97.erdos_97.variants.k_equidistant`.

Attribution: Disproved in 2026 via the breakthrough work of OpenAI / Alon–Bloom–Gowers–Litt–Sawin–
Shankar–Tsimerman–Wang–Matchett Wood and Liam Kruer, Jensen Kohlmeyer, and Liam Price. This file
deduces the disproof from `OpenProofs.Lib.ConvexUnitDist.exists_convexIndep_min_unitDist_deg`.
-/

open EuclideanGeometry

namespace OpenProofs.Erdos97

theorem erdos_97_k_equidistant_false :
    ¬ (∃ k : ℕ, ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A →
        ¬Erdos97.HasNEquidistantProperty k A) := by
  rintro ⟨k, hk⟩
  obtain ⟨S, hSne, hSconv, hSdeg⟩ :=
    OpenProofs.Lib.ConvexUnitDist.exists_convexIndep_min_unitDist_deg k
  refine hk S hSne hSconv ?_
  intro p hp
  exact ⟨1, zero_lt_one, hSdeg p hp⟩

end OpenProofs.Erdos97
