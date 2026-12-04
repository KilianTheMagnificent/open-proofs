import Mathlib

/-! Polynomial parametrization of orthogonal pairs of positive semidefinite matrices. -/
namespace OpenProofs.Lib.PierceBirkhoff

open Matrix MvPolynomial

variable {R : Type*} [CommRing R]

def gramDet (u v : Fin 5 → R) : R :=
  (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2

def gramProject (u v z : Fin 5 → R) : Fin 5 → R :=
  gramDet u v • z - ((v ⬝ᵥ v) * (u ⬝ᵥ z) - (u ⬝ᵥ v) * (v ⬝ᵥ z)) • u -
    ((u ⬝ᵥ u) * (v ⬝ᵥ z) - (u ⬝ᵥ v) * (u ⬝ᵥ z)) • v

theorem orthogonal_project (u v z : Fin 5 → R) :
    u ⬝ᵥ gramProject u v z = 0 ∧ v ⬝ᵥ gramProject u v z = 0 := by
  simp only [gramProject, gramDet, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v u]
  constructor <;> ring

theorem project_perp (u v z : Fin 5 → R) (hu : u ⬝ᵥ z = 0) (hv : v ⬝ᵥ z = 0) :
    gramProject u v z = gramDet u v • z := by
  simp [gramProject, hu, hv]

def rankPair (u v : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  vecMulVec u u + vecMulVec v v

def gramPair (u v z w : Fin 5 → R) :=
  (rankPair u v, rankPair (gramProject u v z) (gramProject u v w))

theorem gramPair_product (u v z w : Fin 5 → R) :
    (gramPair u v z w).1 * (gramPair u v z w).2 = 0 := by
  obtain ⟨huz, hvz⟩ := orthogonal_project u v z
  obtain ⟨huw, hvw⟩ := orthogonal_project u v w
  change (vecMulVec u u + vecMulVec v v) *
    (vecMulVec (gramProject u v z) (gramProject u v z) +
      vecMulVec (gramProject u v w) (gramProject u v w)) = 0
  simp only [add_mul, mul_add, vecMulVec_mul_vecMulVec, huz, hvz, huw, hvw, zero_smul]
  ext i j
  simp

theorem simultaneousNonzero {σ α : Type*} (family : α → MvPolynomial σ ℝ) (s : Finset α)
    (h : ∀ i ∈ s, family i ≠ 0) :
    ∃ x : σ → ℝ, ∀ i ∈ s, eval x (family i) ≠ 0 := by
  classical
  by_contra! hall
  have hz : (∏ i ∈ s, family i) = 0 := by
    apply MvPolynomial.funext
    intro x
    obtain ⟨i, hi, hzero⟩ := hall x
    simpa only [map_prod, map_zero] using
      (Finset.prod_eq_zero hi hzero : ∏ j ∈ s, eval x (family j) = 0)
  exact (Finset.prod_ne_zero_iff.mpr h) hz

end OpenProofs.Lib.PierceBirkhoff
