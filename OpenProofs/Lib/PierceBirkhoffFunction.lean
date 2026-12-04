import OpenProofs.Lib.PierceBirkhoffCover

/-! The forty quadratic labels on the thirty entries of two symmetric matrices. -/
namespace OpenProofs.Lib.PierceBirkhoff

open Matrix MvPolynomial Finset
noncomputable section

abbrev FiveMat := Matrix (Fin 5) (Fin 5) ℝ
abbrev ThirtyPoly := MvPolynomial (Fin 30) ℝ
abbrev UpperEntry := {ij : Fin 5 × Fin 5 // ij.1 ≤ ij.2}
abbrev SignedEntry := Bool × {ij : Fin 5 × Fin 5 // ij.1 ≠ ij.2}

instance signedEntryNonempty : Nonempty SignedEntry := ⟨false, (0,1), by decide⟩

def entryEquiv : (Bool × UpperEntry) ≃ Fin 30 := Fintype.equivFinOfCardEq (by decide)

def entryIndex (b : Bool) (i j : Fin 5) : Fin 30 :=
  entryEquiv (b, ⟨(min i j, max i j), min_le_max⟩)

def inputMatrix {R : Type*} (x : Fin 30 → R) (b : Bool) : Matrix (Fin 5) (Fin 5) R :=
  fun i j => x (entryIndex b i j)

def packMatrices {R : Type*} (A B : Matrix (Fin 5) (Fin 5) R) (k : Fin 30) : R :=
  let c := entryEquiv.symm k
  (if c.1 then B else A) c.2.val.1 c.2.val.2

theorem unpackMatrices {R : Type*} (A B : Matrix (Fin 5) (Fin 5) R)
    (hA : A.IsSymm) (hB : B.IsSymm) (b : Bool) :
    inputMatrix (packMatrices A B) b = if b then B else A := by
  ext i j
  simp only [inputMatrix, packMatrices, entryIndex, Equiv.symm_apply_apply]
  rcases le_total i j with h | h
  · simp [min_eq_left h, max_eq_right h]
  · cases b <;> simp [min_eq_right h, max_eq_left h, hA.apply i j, hB.apply i j]

def detLabel : ThirtyPoly := (inputMatrix MvPolynomial.X false).det

def productLabel (e : SignedEntry) : ThirtyPoly :=
  let P := inputMatrix MvPolynomial.X false * inputMatrix MvPolynomial.X true
  let i := e.2.val.1
  let j := e.2.val.2
  P i i + (if e.1 then 4 else -4) * P i j

theorem detLabel_eval (x : Fin 30 → ℝ) :
    eval x detLabel = (inputMatrix x false).det := by
  rw [detLabel, RingHom.map_det]
  congr 1
  ext i j
  exact eval_X _

theorem productLabel_eval (x : Fin 30 → ℝ) (e : SignedEntry) :
    let P := inputMatrix x false * inputMatrix x true
    eval x (productLabel e) = P e.2.val.1 e.2.val.1 +
      (if e.1 then 4 else -4) * P e.2.val.1 e.2.val.2 := by
  rcases e with ⟨b, i, h⟩
  cases b <;> simp [productLabel, Matrix.mul_apply, inputMatrix]

def counterexample30 : (Fin 30 → ℝ) → ℝ := gatedLabel detLabel productLabel

theorem counterexample30_piecewise : _root_.PierceBirkhoff.IsPiecewiseMvPolynomial counterexample30 := by
  apply gatedLabel_piecewise
  intro x hx
  rw [detLabel_eval]
  apply product_det_ne_zero (inputMatrix x false) (inputMatrix x true)
  intro i j hij
  have hpos (b : Bool) := lt_of_lt_of_le hx
    (inf'_le (fun e => eval x (productLabel e)) (mem_univ ((b, ⟨(i, j), hij⟩) : SignedEntry)))
  have h₁ := hpos true
  have h₂ := hpos false
  simp only [productLabel_eval, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  rcases le_total 0 ((inputMatrix x false * inputMatrix x true) i j) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

theorem lowerLabel_scaled {E : Type} [Fintype E] [Nonempty E] (p : E → ThirtyPoly)
    (x y : Fin 30 → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, eval y (p i) = c * eval x (p i)) :
    lowerLabel p y = c * lowerLabel p x := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => eval x (p i)
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty fun j => eval y (p j)
  apply le_antisymm
  · change _ ≤ c * univ.inf' _ _
    rw [hi, ← h]
    exact inf'_le _ (mem_univ i)
  · change _ ≤ univ.inf' _ _
    rw [hj, h]
    exact mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ j)) hc

theorem counterexample30_homogeneous (x : Fin 30 → ℝ) {t : ℝ} (ht : 0 < t) :
    counterexample30 (t • x) = t ^ 2 * counterexample30 x := by
  have hs (b : Bool) : inputMatrix (t • x) b = t • inputMatrix x b := rfl
  have hq (e : SignedEntry) :
      eval (t • x) (productLabel e) = t ^ 2 * eval x (productLabel e) := by
    simp only [productLabel_eval, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hmin := lowerLabel_scaled productLabel x (t • x) (t^2) (sq_nonneg _) hq
  simp only [counterexample30, gatedLabel, detLabel_eval, hs, Matrix.det_smul, hmin,
    mul_pos_iff_of_pos_left (pow_pos ht _)]
  split_ifs <;> simp

theorem counterexample30_scalar (A B : FiveMat) (hA : A.IsSymm) (hB : B.IsSymm)
    {c : ℝ} (hc : 0 < c) (hm : A * B = c • 1) :
    counterexample30 (packMatrices A B) = if 0 < A.det then c else 0 := by
  let z := packMatrices A B
  have hq (e : SignedEntry) : eval z (productLabel e) = c := by
    simp [z, productLabel_eval, unpackMatrices A B hA hB, hm, e.2.property]
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => eval z (productLabel i)
  have hh : lowerLabel productLabel z = c := hi.trans (hq i)
  simp [counterexample30, gatedLabel, ← show z = packMatrices A B from rfl, hh, hc,
    detLabel_eval, z, unpackMatrices A B hA hB]

end
end OpenProofs.Lib.PierceBirkhoff
