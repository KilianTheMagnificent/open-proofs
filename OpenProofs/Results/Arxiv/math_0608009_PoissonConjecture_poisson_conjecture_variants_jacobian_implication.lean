import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture
import Mathlib.LinearAlgebra.SymplecticGroup

/-! A Poisson endomorphism has a unit Jacobian determinant.

Preservation of generator brackets makes the Jacobian symplectic. The Jacobian
conjecture supplies a polynomial inverse after reindexing the canonical pairs by
Fin (2 * n); composing the corresponding algebra homomorphisms proves bijectivity.
This argument applies uniformly, including zero and one canonical pair. -/

open MvPolynomial Arxiv.«math.0608009» JacobianConjecture
namespace OpenProofs.PoissonJacobian

variable {K : Type*} [Field K] {n : ℕ}

lemma pjMatrixEntry (F : RegularFunction K (Fin n ⊕ Fin n) (Fin n ⊕ Fin n))
    (v w : Fin n ⊕ Fin n) :
    (F.Jacobian.transpose * Matrix.J (Fin n) (MvPolynomial (Fin n ⊕ Fin n) K) *
      F.Jacobian) v w = -poissonBracket (F v) (F w) := by
  simp [Matrix.mul_apply, Matrix.J, RegularFunction.Jacobian,
    Matrix.fromBlocks, Matrix.one_apply, poissonBracket,
    mul_ite, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]

lemma pjUnitDet (φ : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K]
    MvPolynomial (Fin n ⊕ Fin n) K) (hφ : IsPoissonEndomorphism φ) :
    IsUnit (RegularFunction.Jacobian (fun v => φ (X v))).det := by
  apply SymplecticGroup.symplectic_det
  rw [SymplecticGroup.mem_iff']
  apply Matrix.ext
  intro v w
  rw [pjMatrixEntry, hφ]
  rcases v with i | i <;> rcases w with j | j <;>
    by_cases hij : i = j <;> simp [Matrix.J, Matrix.fromBlocks, hij]


section General
variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

lemma pjBijectiveOfJC (h : JacobianConjectureProp K σ)
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hd : IsUnit (RegularFunction.Jacobian (fun v => φ (X v))).det) :
    Function.Bijective φ := by
  obtain ⟨G, hleft, hright⟩ := h (fun v => φ (X v)) hd
  have hφ : MvPolynomial.aeval (fun v => φ (X v)) = φ := by
    apply algHom_ext
    intro v
    simp
  have hl : (MvPolynomial.aeval G).comp φ = AlgHom.id K _ := by
    apply algHom_ext
    intro v
    change MvPolynomial.aeval G (φ (X v)) = X v
    simpa only [RegularFunction.comp, RegularFunction.id, ← aeval_eq_bind₁] using
      congrFun hleft v
  have hr : φ.comp (MvPolynomial.aeval G) = AlgHom.id K _ := by
    apply algHom_ext
    intro v
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simpa only [RegularFunction.comp, RegularFunction.id, ← aeval_eq_bind₁, hφ] using
      congrFun hright v
  exact ⟨(show Function.LeftInverse (MvPolynomial.aeval G) φ from
    fun p => AlgHom.congr_fun hl p).injective,
    (show Function.RightInverse (MvPolynomial.aeval G) φ from
    fun p => AlgHom.congr_fun hr p).surjective⟩

lemma pjRenameJacobian (e : σ ≃ τ) (F : RegularFunction K σ σ) :
    (RegularFunction.Jacobian (fun j => rename e (F (e.symm j)))).det =
      rename e F.Jacobian.det := by
  have hm : RegularFunction.Jacobian (fun j => rename e (F (e.symm j))) =
      (F.Jacobian.map (rename e)).submatrix e.symm e.symm := by
    apply Matrix.ext
    intro i j
    change pderiv i (rename e (F (e.symm j))) =
      rename e (pderiv (e.symm i) (F (e.symm j)))
    simpa only [e.apply_symm_apply] using
      pderiv_rename e.injective (e.symm i) (F (e.symm j))
  rw [hm, Matrix.det_submatrix_equiv_self]
  exact ((rename e).map_det F.Jacobian).symm

lemma pjBijectiveOfReindexedJC (e : σ ≃ τ) (h : JacobianConjectureProp K τ)
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hd : IsUnit (RegularFunction.Jacobian (fun v => φ (X v))).det) :
    Function.Bijective φ := by
  let ψ : MvPolynomial τ K →ₐ[K] MvPolynomial τ K :=
    MvPolynomial.aeval (fun j => rename e (φ (X (e.symm j))))
  have hψd : IsUnit (RegularFunction.Jacobian (fun j => ψ (X j))).det := by
    simp only [ψ, aeval_X]
    rw [pjRenameJacobian e (fun v => φ (X v))]
    exact hd.map (rename e)
  have hψ := pjBijectiveOfJC h ψ hψd
  have hc : ψ.comp (rename e) = (rename e).comp φ := by
    apply algHom_ext
    intro i
    simp [ψ]
  have hr : Function.Bijective (rename (R := K) e) := (renameEquiv K e).bijective
  have hb : Function.Bijective ((rename (R := K) e) ∘ φ) := by
    change Function.Bijective ((rename e).comp φ)
    rw [← hc]
    exact hψ.comp hr
  exact hb.of_comp_left hr.1

end General
end OpenProofs.PoissonJacobian

open Arxiv.«math.0608009» JacobianConjecture OpenProofs.PoissonJacobian
namespace OpenProofs.Arxiv.«math.0608009»

variable {K : Type*} [Field K] [CharZero K]

theorem poisson_conjecture.variants.jacobian_implication (n : ℕ)
    (h : JacobianConjectureProp K (Fin (2 * n))) : PoissonConjectureFor K n := by
  intro φ hφ
  exact pjBijectiveOfReindexedJC
    ((finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).trans
      (finCongr (show n + n = 2 * n by omega))) h φ (pjUnitDet φ hφ)

end OpenProofs.Arxiv.«math.0608009»
