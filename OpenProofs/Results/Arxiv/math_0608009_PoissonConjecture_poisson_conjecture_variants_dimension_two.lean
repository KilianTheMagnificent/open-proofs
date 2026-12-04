import OpenProofs.Lib.Poisson

/-! A rank-two counterexample using an integer rescaling of the explicit formulas in
Christopher D. Long, An Explicit Counterexample to the Rank-Two Poisson Conjecture,
https://arxiv.org/abs/2608.23777.

The four outputs are proved canonical through a small intermediate-coordinate bracket
table. The resulting polynomial endomorphism identifies two distinct rational points,
so evaluation proves that the first coordinate is absent from its image.
All identities are checked by polynomial normalization over a commutative ring; the
collision argument applies over every characteristic-zero field. -/

open MvPolynomial OpenProofs.Lib
namespace OpenProofs.PoissonTwo

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
section Polynomials
variable {K : Type*} [CommRing K]

noncomputable def pc2X : MvPolynomial (Fin 2 ⊕ Fin 2) K := X (Sum.inl 0)
noncomputable def pc2Q : MvPolynomial (Fin 2 ⊕ Fin 2) K := X (Sum.inl 1)
noncomputable def pc2P : MvPolynomial (Fin 2 ⊕ Fin 2) K := X (Sum.inr 0)
noncomputable def pc2Z : MvPolynomial (Fin 2 ⊕ Fin 2) K := X (Sum.inr 1)

noncomputable def pc2B : MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  1350 * pc2X ^ 2 * pc2P + (1 - 2700 * pc2X * pc2Q) * pc2Z - 135 * pc2Q ^ 2
noncomputable def pc2Y : MvPolynomial (Fin 2 ⊕ Fin 2) K := pc2Q - 20 * pc2X * pc2B
noncomputable def pc2D0 : MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  (1 + 2700 * pc2X * pc2Q) * pc2P - 5400 * pc2Q ^ 2 * pc2Z

lemma pc2AuxXY : poissonBracket (pc2X (K := K)) pc2Y =
    -27000 * pc2X ^ 3 := by
  simp [poissonBracket, ppDerivOfNat, pc2X, pc2Q, pc2P, pc2Z, pc2B, pc2Y,
    Fin.sum_univ_two]
  ring

lemma pc2AuxYX : poissonBracket (pc2Y (K := K)) pc2X =
    -(-27000 * pc2X ^ 3) := by
  rw [poissonBracket_swap, pc2AuxXY]

lemma pc2AuxXB : poissonBracket (pc2X (K := K)) pc2B =
    1350 * pc2X ^ 2 := by
  simp [poissonBracket, ppDerivOfNat, pc2X, pc2Q, pc2P, pc2Z, pc2B,
    Fin.sum_univ_two]


lemma pc2AuxBX : poissonBracket (pc2B (K := K)) pc2X =
    -(1350 * pc2X ^ 2) := by
  rw [poissonBracket_swap, pc2AuxXB]

lemma pc2AuxXD0 : poissonBracket (pc2X (K := K)) pc2D0 =
    54000 * pc2X ^ 2 * pc2B + 2700 * pc2X * pc2Y + 1 := by
  simp [poissonBracket, ppDerivOfNat, pc2X, pc2Q, pc2P, pc2Z, pc2B, pc2Y, pc2D0,
    Fin.sum_univ_two]
  ring

lemma pc2AuxD0X : poissonBracket (pc2D0 (K := K)) pc2X =
    -(54000 * pc2X ^ 2 * pc2B + 2700 * pc2X * pc2Y + 1) := by
  rw [poissonBracket_swap, pc2AuxXD0]

lemma pc2AuxYB : poissonBracket (pc2Y (K := K)) pc2B =
    -81000 * pc2X ^ 2 * pc2B - 2700 * pc2X * pc2Y + 1 := by
  simp [poissonBracket, ppDerivOfNat, pc2X, pc2Q, pc2P, pc2Z, pc2B, pc2Y,
    Fin.sum_univ_two]
  ring

lemma pc2AuxBY : poissonBracket (pc2B (K := K)) pc2Y =
    -(-81000 * pc2X ^ 2 * pc2B - 2700 * pc2X * pc2Y + 1) := by
  rw [poissonBracket_swap, pc2AuxYB]

lemma pc2AuxYD0 : poissonBracket (pc2Y (K := K)) pc2D0 =
    -408240000000 * pc2X ^ 4 * pc2B ^ 3 - 61236000000 * pc2X ^ 3 * pc2Y * pc2B ^ 2 - 3061800000 * pc2X ^ 2 * pc2Y ^ 2 * pc2B - 6480000 * pc2X ^ 2 * pc2B ^ 2 - 51030000 * pc2X * pc2Y ^ 3 - 432000 * pc2X * pc2Y * pc2B - 5400 * pc2Y ^ 2 - 20 * pc2B := by
  simp [poissonBracket, ppDerivOfNat, pc2X, pc2Q, pc2P, pc2Z, pc2B, pc2Y, pc2D0,
    Fin.sum_univ_two]
  ring

lemma pc2AuxD0Y : poissonBracket (pc2D0 (K := K)) pc2Y =
    -(-408240000000 * pc2X ^ 4 * pc2B ^ 3 - 61236000000 * pc2X ^ 3 * pc2Y * pc2B ^ 2 - 3061800000 * pc2X ^ 2 * pc2Y ^ 2 * pc2B - 6480000 * pc2X ^ 2 * pc2B ^ 2 - 51030000 * pc2X * pc2Y ^ 3 - 432000 * pc2X * pc2Y * pc2B - 5400 * pc2Y ^ 2 - 20 * pc2B) := by
  rw [poissonBracket_swap, pc2AuxYD0]

lemma pc2AuxBD0 : poissonBracket (pc2B (K := K)) pc2D0 =
    20412000000 * pc2X ^ 3 * pc2B ^ 3 + 3061800000 * pc2X ^ 2 * pc2Y * pc2B ^ 2 + 153090000 * pc2X * pc2Y ^ 2 * pc2B + 162000 * pc2X * pc2B ^ 2 + 2551500 * pc2Y ^ 3 + 8100 * pc2Y * pc2B := by
  simp [poissonBracket, ppDerivOfNat, pc2X, pc2Q, pc2P, pc2Z, pc2B, pc2Y, pc2D0,
    Fin.sum_univ_two]
  ring

lemma pc2AuxD0B : poissonBracket (pc2D0 (K := K)) pc2B =
    -(20412000000 * pc2X ^ 3 * pc2B ^ 3 + 3061800000 * pc2X ^ 2 * pc2Y * pc2B ^ 2 + 153090000 * pc2X * pc2Y ^ 2 * pc2B + 162000 * pc2X * pc2B ^ 2 + 2551500 * pc2Y ^ 3 + 8100 * pc2Y * pc2B) := by
  rw [poissonBracket_swap, pc2AuxBD0]

noncomputable def pc2R : MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  pc2X - 1350 * pc2X ^ 2 * pc2Y - 27000 * pc2X ^ 3 * pc2B
noncomputable def pc2T : MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  -(1 + 900 * pc2X * pc2Y) ^ 3 * pc2B -
    15 * pc2Y ^ 2 * (1 + 900 * pc2X * pc2Y) * (4 + 2700 * pc2X * pc2Y)
noncomputable def pc2S : MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  pc2Y + 180 * pc2X * (1 + 900 * pc2X * pc2Y) ^ 2 * pc2B +
    2700 * pc2X * pc2Y ^ 2 * (4 + 2700 * pc2X * pc2Y)
noncomputable def pc2D : MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  let u := 900 * pc2X * pc2Y (K := K)
  pc2D0 + 2700 * pc2Y ^ 4 * (18 * u ^ 2 + 78 * u + 125) +
    1080 * pc2B * pc2Y ^ 2 * (u ^ 3 + 5 * u ^ 2 + 10 * u - 5) -
    40 * pc2B ^ 2 * (9 * u + 2) - 2160000 * pc2X ^ 2 * pc2B ^ 3

lemma pc2BracketRT : poissonBracket (pc2R (K := K)) pc2T = 0 := by
  simp only [pc2R, pc2T, sub_eq_add_neg, ppBracketAddLeft, ppBracketAddRight, ppBracketMulLeft, ppBracketMulRight, ppBracketPowLeft, ppBracketPowRight, ppBracketNegLeft, ppBracketNegRight, ppBracketOfNatLeft, ppBracketOfNatRight, ppBracketOneRight, poissonBracket_self, pc2AuxXY, pc2AuxYX, pc2AuxXB, pc2AuxBX, pc2AuxYB, pc2AuxBY]
  ring

lemma pc2BracketRD : poissonBracket (pc2R (K := K)) pc2D = 1 := by
  simp only [pc2R, pc2D, sub_eq_add_neg, ppBracketAddLeft, ppBracketAddRight, ppBracketMulLeft, ppBracketMulRight, ppBracketPowLeft, ppBracketPowRight, ppBracketNegLeft, ppBracketNegRight, ppBracketOfNatLeft, ppBracketOfNatRight, poissonBracket_self, pc2AuxXY, pc2AuxYX, pc2AuxXB, pc2AuxBX, pc2AuxXD0, pc2AuxYB, pc2AuxBY, pc2AuxYD0, pc2AuxBD0]
  ring

lemma pc2BracketRS : poissonBracket (pc2R (K := K)) pc2S = 0 := by
  simp only [pc2R, pc2S, sub_eq_add_neg, ppBracketAddLeft, ppBracketAddRight, ppBracketMulLeft, ppBracketMulRight, ppBracketPowLeft, ppBracketPowRight, ppBracketNegLeft, ppBracketOfNatLeft, ppBracketOfNatRight, ppBracketOneRight, poissonBracket_self, pc2AuxXY, pc2AuxYX, pc2AuxXB, pc2AuxBX, pc2AuxYB, pc2AuxBY]
  ring

lemma pc2BracketTD : poissonBracket (pc2T (K := K)) pc2D = 0 := by
  simp only [pc2T, pc2D, sub_eq_add_neg, ppBracketAddLeft, ppBracketAddRight, ppBracketMulLeft, ppBracketMulRight, ppBracketPowLeft, ppBracketPowRight, ppBracketNegLeft, ppBracketNegRight, ppBracketOfNatLeft, ppBracketOfNatRight, ppBracketOneLeft, poissonBracket_self, pc2AuxXY, pc2AuxYX, pc2AuxXB, pc2AuxBX, pc2AuxXD0, pc2AuxYB, pc2AuxBY, pc2AuxYD0, pc2AuxBD0]
  ring

lemma pc2BracketTS : poissonBracket (pc2T (K := K)) pc2S = 1 := by
  simp only [pc2T, pc2S, sub_eq_add_neg, ppBracketAddLeft, ppBracketAddRight, ppBracketMulLeft, ppBracketMulRight, ppBracketPowLeft, ppBracketPowRight, ppBracketNegLeft, ppBracketOfNatLeft, ppBracketOfNatRight, ppBracketOneLeft, ppBracketOneRight, poissonBracket_self, pc2AuxXY, pc2AuxYX, pc2AuxXB, pc2AuxBX, pc2AuxYB, pc2AuxBY]
  ring

lemma pc2BracketDS : poissonBracket (pc2D (K := K)) pc2S = 0 := by
  simp only [pc2D, pc2S, sub_eq_add_neg, ppBracketAddLeft, ppBracketAddRight, ppBracketMulLeft, ppBracketMulRight, ppBracketPowLeft, ppBracketPowRight, ppBracketNegLeft, ppBracketOfNatLeft, ppBracketOfNatRight, ppBracketOneRight, poissonBracket_self, pc2AuxXY, pc2AuxYX, pc2AuxXB, pc2AuxBX, pc2AuxD0X, pc2AuxYB, pc2AuxBY, pc2AuxD0Y, pc2AuxD0B]
  ring

lemma pc2BracketTR : poissonBracket (pc2T (K := K)) pc2R = -(0) := by
  rw [poissonBracket_swap, pc2BracketRT]

lemma pc2BracketDR : poissonBracket (pc2D (K := K)) pc2R = -(1) := by
  rw [poissonBracket_swap, pc2BracketRD]

lemma pc2BracketSR : poissonBracket (pc2S (K := K)) pc2R = -(0) := by
  rw [poissonBracket_swap, pc2BracketRS]

lemma pc2BracketDT : poissonBracket (pc2D (K := K)) pc2T = -(0) := by
  rw [poissonBracket_swap, pc2BracketTD]

lemma pc2BracketST : poissonBracket (pc2S (K := K)) pc2T = -(1) := by
  rw [poissonBracket_swap, pc2BracketTS]

lemma pc2BracketSD : poissonBracket (pc2S (K := K)) pc2D = -(0) := by
  rw [poissonBracket_swap, pc2BracketDS]

noncomputable def pc2Images : Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  Sum.elim ![pc2R, pc2T] ![pc2D, pc2S]

noncomputable def pc2End :
    MvPolynomial (Fin 2 ⊕ Fin 2) K →ₐ[K] MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  aeval pc2Images

end Polynomials
section Fields
variable {K : Type*} [Field K] [CharZero K]

def pc2PointA : Fin 2 ⊕ Fin 2 → K := Sum.elim ![0, 0] ![1 / 720, -1 / 240]
def pc2PointB : Fin 2 ⊕ Fin 2 → K := Sum.elim ![1 / 30, 1 / 45] ![247 / 2880, -89 / 1920]

lemma pc2EvaluationAgreement (v : Fin 2 ⊕ Fin 2) :
    aeval (R := K) (pc2PointA (K := K)) (pc2Images (K := K) v) =
      aeval (R := K) (pc2PointB (K := K)) (pc2Images (K := K) v) := by
  rcases v with i | i <;> fin_cases i <;>
    norm_num [pc2Images, pc2R, pc2T, pc2D, pc2S, pc2Y, pc2B, pc2D0,
      pc2X, pc2Q, pc2P, pc2Z, pc2PointA, pc2PointB]

omit [CharZero K] in
lemma pc2IsPoisson : Arxiv.«math.0608009».IsPoissonEndomorphism (pc2End (K := K)) := by
  intro v w
  simp only [pc2End, aeval_X]
  rcases v with i | i <;> rcases w with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [pc2Images, pc2BracketRT, pc2BracketRD, pc2BracketRS,
      pc2BracketTD, pc2BracketTS, pc2BracketDS, pc2BracketTR, pc2BracketDR,
      pc2BracketSR, pc2BracketDT, pc2BracketST, pc2BracketSD]

lemma pc2NotSurjective : ¬ Function.Surjective (pc2End (K := K)) := by
  have he : (aeval (R := K) (pc2PointA (K := K))).comp (pc2End (K := K)) =
      (aeval (R := K) (pc2PointB (K := K))).comp (pc2End (K := K)) := by
    apply algHom_ext
    intro v
    simp only [AlgHom.comp_apply, pc2End, aeval_X]
    exact pc2EvaluationAgreement v
  intro hs
  obtain ⟨p, hp⟩ := hs (X (Sum.inl 0))
  have heval := DFunLike.congr_fun he p
  change aeval (R := K) pc2PointA (pc2End p) =
    aeval (R := K) pc2PointB (pc2End p) at heval
  rw [hp] at heval
  norm_num [pc2PointA, pc2PointB] at heval

lemma pc2Counterexample : ¬ Arxiv.«math.0608009».PoissonConjectureFor K 2 := by
  intro h
  exact pc2NotSurjective (h pc2End pc2IsPoisson).2

end Fields
end OpenProofs.PoissonTwo

open Arxiv.«math.0608009»
namespace OpenProofs.Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K]

theorem poisson_conjecture.variants.dimension_two : ¬ PoissonConjectureFor K 2 := by
  exact OpenProofs.PoissonTwo.pc2Counterexample

end OpenProofs.Arxiv.«math.0608009»
