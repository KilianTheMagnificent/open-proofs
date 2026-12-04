import Mathlib.RingTheory.Nullstellensatz

/-! Extract simultaneous nonzero projective coordinates from a prime ideal
that avoids at least one coordinate in each block. -/

namespace OpenProofs.Lib.KoetheCommonZero

open MvPolynomial

variable {F : Type*} [Field F] [IsAlgClosed F]

/-- A polynomial outside a prime stays nonzero at some point of its zero locus. -/
theorem point_avoiding {ι : Type*} [Finite ι] (P : Ideal (MvPolynomial ι F)) [P.IsPrime]
    {v : MvPolynomial ι F} (hv : v ∉ P) :
    ∃ x ∈ zeroLocus F P, aeval x v ≠ 0 := by
  contrapose! hv
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := F) P]
  exact mem_vanishingIdeal_iff.mpr hv

/-- A product outside the prime remains nonzero at some common zero of the ideal.
Its individual factors then give nonzero vectors in all the blocks at once. -/
theorem point_of_prime {N : ℕ} (P : Ideal (MvPolynomial (Fin N × Fin 3) F)) [P.IsPrime]
    (pick : Fin N → Fin 3) (hpick : ∀ i, X (i, pick i) ∉ P) :
    ∃ p : Fin N → Fin 3 → F, (∀ i, p i ≠ 0) ∧
      ∀ f ∈ P, aeval (fun x => p x.1 x.2) f = 0 := by
  classical
  let v : MvPolynomial (Fin N × Fin 3) F := ∏ i, X (i, pick i)
  have hv : v ∉ P := by
    intro h
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hpick i hi
  obtain ⟨x,hx,hvx⟩ := point_avoiding P hv
  refine ⟨fun i j => x (i,j), ?_, fun f hf => hx _ hf⟩
  intro i hi
  apply hvx
  simp only [v, map_prod, aeval_X]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi (pick i))

end OpenProofs.Lib.KoetheCommonZero
