import OpenProofs.Lib.PierceBirkhoffFunction
import OpenProofs.Lib.PierceBirkhoffGram

/-! Two dual frames give symmetric matrix paths with equal products. -/
namespace OpenProofs.Lib.PierceBirkhoff

open Matrix Filter Topology
noncomputable section

abbrev FiveVec := Fin 5 → ℝ

def weightedSquare (A : FiveMat) (a : FiveVec) : FiveMat :=
  Aᵀ * diagonal a * A

theorem weightedSquare_symm (A : FiveMat) (a : FiveVec) : (weightedSquare A a).IsSymm := by
  simp [Matrix.IsSymm, weightedSquare, Matrix.transpose_mul, Matrix.mul_assoc]

theorem weightedSquare_apply (A : FiveMat) (a : FiveVec) (i j : Fin 5) :
    weightedSquare A a i j = ∑ k, a k * (A k i * A k j) := by
  rw [weightedSquare, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

def chart (A B : FiveMat) (x y : FiveVec) : Fin 30 → ℝ :=
  packMatrices (weightedSquare A x) (weightedSquare B y)

def maskX (η t : ℝ) : FiveVec := ![1, 1, t^2, t^2, η*t]
def maskY (η t : ℝ) : FiveVec := ![t^2, t^2, 1, 1, η*t]

def framePath (A B : FiveMat) (η t : ℝ) := chart A B (maskX η t) (maskY η t)

theorem framePath_zero (A B : FiveMat) (η : ℝ) :
    framePath A B η 0 = packMatrices (rankPair (A 0) (A 1)) (rankPair (B 2) (B 3)) := by
  unfold framePath chart
  congr 1 <;> ext i j <;>
    simp [weightedSquare_apply, Fin.sum_univ_succ, maskX, maskY, rankPair, vecMulVec_apply]

theorem weightedSquare_mul (A B : FiveMat) (h : A * Bᵀ = 1) (a b : FiveVec)
    {c : ℝ} (hm : ∀ i, a i * b i = c) :
    weightedSquare A a * weightedSquare B b = c • 1 := by
  have hBA : Aᵀ * B = 1 := by
    have hh : Bᵀ * A = 1 := mul_eq_one_comm.mp h
    simpa [transpose_mul] using congrArg Matrix.transpose hh
  have hd : diagonal a * diagonal b = c • (1 : FiveMat) := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij, hm]
  calc
    _ = Aᵀ * (diagonal a * ((A * Bᵀ) * diagonal b)) * B := by
      simp only [weightedSquare, Matrix.mul_assoc]
    _ = c • 1 := by
      rw [h, one_mul, hd, Matrix.mul_smul, mul_one, Matrix.smul_mul, hBA]

theorem framePath_values (A B : FiveMat) (h : A * Bᵀ = 1) (t : ℝ) (ht : 0 < t) :
    counterexample30 (framePath A B 1 t) = t^2 ∧ counterexample30 (framePath A B (-1) t) = 0 := by
  have hdet : A.det ≠ 0 := by
    have hd := congrArg Matrix.det h
    rw [det_mul, det_one] at hd
    exact left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hv (η : ℝ) (hη : η ^ 2 = 1) :
      counterexample30 (framePath A B η t) = if 0 < A.det^2 * (t^4 * (η*t)) then t^2 else 0 := by
    have hm (i : Fin 5) : maskX η t i * maskY η t i = t^2 := by
      fin_cases i <;> simp [maskX, maskY]
      linear_combination t^2 * hη
    rw [framePath, chart, counterexample30_scalar _ _ (weightedSquare_symm _ _)
      (weightedSquare_symm _ _) (sq_pos_of_pos ht) (weightedSquare_mul A B h _ _ hm)]
    congr 2
    simp [weightedSquare, det_mul, det_diagonal, Fin.prod_univ_succ, maskX]
    ring
  constructor
  · rw [hv 1 (by norm_num), if_pos (by positivity)]
  · rw [hv (-1) (by norm_num), if_neg (by have := sq_pos_of_ne_zero hdet; nlinarith [pow_pos ht 5])]

theorem continuous_framePath (A B : FiveMat) (η : ℝ) : Continuous (framePath A B η) := by
  apply continuous_pi
  intro k
  unfold framePath chart packMatrices
  dsimp only
  cases hk : (entryEquiv.symm k).1 <;> simp only [Bool.false_eq_true, ↓reduceIte, weightedSquare_apply]
  all_goals
    apply continuous_finsetSum
    intro i _
    fin_cases i <;> simp [maskX, maskY] <;> fun_prop

end
end OpenProofs.Lib.PierceBirkhoff
