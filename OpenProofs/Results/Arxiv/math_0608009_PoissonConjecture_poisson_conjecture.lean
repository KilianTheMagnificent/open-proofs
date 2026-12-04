import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture

/-! An explicit Poisson endomorphism on three canonical pairs that is not surjective.

The position coordinates are the pinned Jacobian counterexample G. The momentum
coordinates use its Jacobian cofactor rows; all canonical bracket identities
are checked directly by polynomial normalization. The two zero-momentum points
with positions (1,0,1) and (0,3,-71) have equal images. Evaluation at these
points agrees on the image algebra, but distinguishes the first coordinate.
The characteristic-zero assumption is retained to match the upstream target. -/

open MvPolynomial
open Arxiv.«math.0608009»
namespace OpenProofs.Arxiv.«math.0608009»

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

section Polynomials
variable {K : Type*} [CommRing K]

noncomputable def pc3Pos : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) K :=
  let x := X (Sum.inl 0)
  let y := X (Sum.inl 1)
  let z := X (Sum.inl 2)
  ![(1 + 2 * x * y) ^ 3 * z + 4 * y ^ 2 * (1 + 2 * x * y) * (2 + 3 * (x * y)),
    y + 3 * x * (1 + 2 * x * y) ^ 2 * z + 12 * x * y ^ 2 * (2 + 3 * (x * y)),
    -x + 3 * x ^ 2 * y + x ^ 3 * z]

noncomputable def pc3Mom : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) K :=
  let x := X (Sum.inl 0)
  let y := X (Sum.inl 1)
  let z := X (Sum.inl 2)
  ![(24 * x ^ 6 * y * z + 72 * x ^ 5 * y ^ 2 + 12 * x ^ 5 * z + 12 * x ^ 4 * y - 8 * x ^ 3) * X (Sum.inr 0) +
    (12 * x ^ 4 * y * z + 36 * x ^ 3 * y ^ 2 + 6 * x ^ 3 * z + 6 * x ^ 2 * y - 3 * x) * X (Sum.inr 1) +
    (- 72 * x ^ 5 * y * z ^ 2 - 360 * x ^ 4 * y ^ 2 * z - 36 * x ^ 4 * z ^ 2 - 432 * x ^ 3 * y ^ 3 - 120 * x ^ 3 * y * z - 108 * x ^ 2 * y ^ 2 + 18 * x ^ 2 * z + 42 * x * y + 1) * X (Sum.inr 2),
    (- 24 * x ^ 6 * y ^ 2 * z - 72 * x ^ 5 * y ^ 3 - 24 * x ^ 5 * y * z - 48 * x ^ 4 * y ^ 2 - 6 * x ^ 4 * z + 2 * x ^ 3 * y + 3 * x ^ 2) * X (Sum.inr 0) +
    (- 12 * x ^ 4 * y ^ 2 * z - 36 * x ^ 3 * y ^ 3 - 12 * x ^ 3 * y * z - 24 * x ^ 2 * y ^ 2 - 3 * x ^ 2 * z + 1) * X (Sum.inr 1) +
    (72 * x ^ 5 * y ^ 2 * z ^ 2 + 360 * x ^ 4 * y ^ 3 * z + 72 * x ^ 4 * y * z ^ 2 + 432 * x ^ 3 * y ^ 4 + 300 * x ^ 3 * y ^ 2 * z + 18 * x ^ 3 * z ^ 2 + 324 * x ^ 2 * y ^ 3 + 42 * x ^ 2 * y * z + 12 * x * y ^ 2 - 6 * x * z - 16 * y) * X (Sum.inr 2),
    (96 * x ^ 6 * y ^ 4 * z + 288 * x ^ 5 * y ^ 5 + 192 * x ^ 5 * y ^ 3 * z + 480 * x ^ 4 * y ^ 4 + 144 * x ^ 4 * y ^ 2 * z + 256 * x ^ 3 * y ^ 3 + 48 * x ^ 3 * y * z + 36 * x ^ 2 * y ^ 2 + 6 * x ^ 2 * z - 6 * x * y - 1) * X (Sum.inr 0) +
    (48 * x ^ 4 * y ^ 4 * z + 144 * x ^ 3 * y ^ 5 + 96 * x ^ 3 * y ^ 3 * z + 240 * x ^ 2 * y ^ 4 + 72 * x ^ 2 * y ^ 2 * z + 132 * x * y ^ 3 + 24 * x * y * z + 24 * y ^ 2 + 3 * z) * X (Sum.inr 1) +
    (- 288 * x ^ 5 * y ^ 4 * z ^ 2 - 1440 * x ^ 4 * y ^ 5 * z - 576 * x ^ 4 * y ^ 3 * z ^ 2 - 1728 * x ^ 3 * y ^ 6 - 2640 * x ^ 3 * y ^ 4 * z - 432 * x ^ 3 * y ^ 2 * z ^ 2 - 3024 * x ^ 2 * y ^ 5 - 1728 * x ^ 2 * y ^ 3 * z - 144 * x ^ 2 * y * z ^ 2 - 1776 * x * y ^ 4 - 468 * x * y ^ 2 * z - 18 * x * z ^ 2 - 356 * y ^ 3 - 42 * y * z) * X (Sum.inr 2)]

lemma pc3PderivOfNat (i : Fin 3 ⊕ Fin 3) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : MvPolynomial (Fin 3 ⊕ Fin 3) K) = 0 := by
  rw [← map_ofNat (C : K →+* MvPolynomial (Fin 3 ⊕ Fin 3) K)]
  exact pderiv_C

lemma pc3PosPos (i j : Fin 3) :
    poissonBracket (pc3Pos (K := K) i) (pc3Pos j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pc3PderivOfNat, poissonBracket, pc3Pos]

lemma pc3PosMom (i j : Fin 3) :
    poissonBracket (pc3Pos (K := K) i) (pc3Mom j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pc3PderivOfNat, poissonBracket, pc3Pos, pc3Mom, Fin.sum_univ_three] <;>
    ring

lemma pc3MomMom (i j : Fin 3) :
    poissonBracket (pc3Mom (K := K) i) (pc3Mom j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [pc3PderivOfNat, poissonBracket, pc3Mom, Fin.sum_univ_three] <;>
    ring

noncomputable def pc3Images : Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 3) K :=
  Sum.elim pc3Pos pc3Mom

noncomputable def pc3End :
    MvPolynomial (Fin 3 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 3 ⊕ Fin 3) K :=
  aeval pc3Images

def pc3PointA : Fin 3 ⊕ Fin 3 → K := Sum.elim ![1, 0, 1] (fun _ => 0)
def pc3PointB : Fin 3 ⊕ Fin 3 → K := Sum.elim ![0, 3, -71] (fun _ => 0)

lemma pc3EvaluationAgreement (v : Fin 3 ⊕ Fin 3) :
    aeval (R := K) (pc3PointA (K := K)) (pc3Images (K := K) v) =
      aeval (R := K) (pc3PointB (K := K)) (pc3Images (K := K) v) := by
  rcases v with i | i <;> fin_cases i <;>
    norm_num [pc3Images, pc3Pos, pc3Mom, pc3PointA, pc3PointB, Matrix.cons_val_two]

end Polynomials

section Fields
variable {K : Type*} [Field K]

lemma pc3IsPoisson : IsPoissonEndomorphism (pc3End (K := K)) := by
  intro v w
  simp only [pc3End, aeval_X]
  rcases v with i | i <;> rcases w with j | j
  · simp [pc3Images, pc3PosPos]
  · simp [pc3Images, pc3PosMom]
  · change poissonBracket (pc3Mom i) (pc3Pos j) = _
    rw [poissonBracket_swap, pc3PosMom, poissonBracket_X_inr_inl]
    by_cases h : i = j <;> simp_all [eq_comm]
  · simp [pc3Images, pc3MomMom]

lemma pc3NotSurjective : ¬ Function.Surjective (pc3End (K := K)) := by
  have he : (aeval (R := K) (pc3PointA (K := K))).comp (pc3End (K := K)) =
      (aeval (R := K) (pc3PointB (K := K))).comp (pc3End (K := K)) := by
    apply algHom_ext
    intro v
    simp only [AlgHom.comp_apply, pc3End, aeval_X]
    exact pc3EvaluationAgreement v
  intro hs
  obtain ⟨p, hp⟩ := hs (X (Sum.inl 0))
  have heval := DFunLike.congr_fun he p
  change aeval (R := K) pc3PointA (pc3End p) =
    aeval (R := K) pc3PointB (pc3End p) at heval
  rw [hp] at heval
  simp [pc3PointA, pc3PointB] at heval

lemma pc3Counterexample : ¬ PoissonConjectureFor K 3 := by
  intro h
  exact pc3NotSurjective (h pc3End pc3IsPoisson).2

variable [CharZero K]

theorem poisson_conjecture : ¬ ∀ n, PoissonConjectureFor K n := by
  intro h
  exact pc3Counterexample (h 3)

end Fields
end OpenProofs.Arxiv.«math.0608009»
