import FormalConjectures.Wikipedia.InverseGalois
import OpenProofs.Results.Wikipedia.InverseGalois_inverse_galois_problem_variants_abelian

/-!
# `InverseGalois.inverse_galois_problem.variants.cyclic`

Upstream: `InverseGalois.inverse_galois_problem.variants.cyclic` (category research solved), `FormalConjectures/Wikipedia/InverseGalois.lean` line 61.
Proof idea: Every cyclic group is abelian (`IsCyclic.commGroup`), so this follows immediately
from `OpenProofs.InverseGalois.inverse_galois_problem.variants.abelian`.
-/

open InverseGalois

namespace OpenProofs.InverseGalois

theorem inverse_galois_problem.variants.cyclic
    {G : Type*} [Fintype G] [Group G] [IsCyclic G] :
    IsRealizable ℚ G := by
  let cg : CommGroup G := IsCyclic.commGroup
  obtain ⟨⟨L, hF, hA, hG, iso⟩⟩ := @inverse_galois_problem.variants.abelian G ‹Fintype G› cg
  exact ⟨⟨L, hF, hA, hG,
    { toFun := iso
      invFun := iso.symm
      left_inv := iso.left_inv
      right_inv := iso.right_inv
      map_mul' := iso.map_mul' }⟩⟩

end OpenProofs.InverseGalois
