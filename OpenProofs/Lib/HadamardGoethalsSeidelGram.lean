import OpenProofs.Lib.HadamardOrthogonal
import Mathlib.Tactic.Ring
import OpenProofs.Lib.HadamardGoethalsSeidel

/-! Periodic autocorrelations determine each row inner product of the Goethals--Seidel array. -/

namespace OpenProofs.Lib.Hadamard

open Matrix

def Sign (x : ℤ) := x = 1 ∨ x = -1

theorem sign_negated {x : ℤ} (h : Sign x) : Sign (-x) := by
  rcases h with h | h <;> simp [Sign,h]

theorem of_int_rows {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (hc : Fintype.card X = n) (M : Matrix X X ℤ) (hs : ∀ i j, Sign (M i j))
    (hg : ∀ i j, (∑ k, M i k * M j k) = if i = j then (n:ℤ) else 0) :
    OrthogonalSigns n := by
  let e := Fintype.equivFinOfCardEq hc
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (M (e.symm j) (e.symm i) : ℤ)
  refine ⟨A, ?_, ?_⟩
  · intro i j
    rcases hs (e.symm j) (e.symm i) with h | h <;> simp [A,h]
  · ext i j
    change (∑ k : Fin n, ((M (e.symm i) (e.symm k) : ℤ) : ℝ) * (M (e.symm j) (e.symm k) : ℤ)) =
      ((n:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j
    rw [e.symm.sum_comp (fun k => ((M (e.symm i) k : ℤ) : ℝ) * (M (e.symm j) k : ℤ))]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_cast
    simpa [mul_ite] using hg (e.symm i) (e.symm j)

variable {G : Type*} [AddCommGroup G] [Fintype G]

def paf (f : G → ℤ) (t : G) := ∑ r, f r * f (r+t)

theorem circ_corr (f : G → ℤ) (x y : G) :
    (circulant f * circulant (revSeq f)) x y = paf f (y-x) := by
  simp only [Matrix.mul_apply, circulant_apply, revSeq, paf, neg_sub]
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro k
  simp only [Equiv.subLeft_apply]
  congr 2
  abel

def gsMatrix (a b c d : G → ℤ) : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
  fun i j => gsBlocks a b c d i.1 j.1 i.2 j.2

theorem gs_matrix_gram (a b c d : G → ℤ) (i j : Fin 4 × G) :
    (∑ k, gsMatrix a b c d i k * gsMatrix a b c d j k) =
      if i.1 = j.1 then paf a (j.2-i.2) + paf b (j.2-i.2) +
        paf c (j.2-i.2) + paf d (j.2-i.2) else 0 := by
  rw [Fintype.sum_prod_type]
  have hg := congrArg (fun M : Matrix G G ℤ => M i.2 j.2) (gs_block_gram a b c d i.1 j.1)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply] at hg
  simp only [gsMatrix]
  rw [hg]
  split <;> simp [gsGram, circ_corr]

omit [Fintype G] in
theorem gs_sign (a b c d : G → ℤ) (ha : ∀ x, Sign (a x)) (hb : ∀ x, Sign (b x))
    (hc : ∀ x, Sign (c x)) (hd : ∀ x, Sign (d x)) (i j : Fin 4 × G) :
    Sign (gsMatrix a b c d i j) := by
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  fin_cases i <;> fin_cases j
  · exact ha _
  · exact hb _
  · exact hc _
  · exact hd _
  · exact sign_negated (hb _)
  · exact ha _
  · exact hd _
  · exact sign_negated (hc _)
  · exact sign_negated (hc _)
  · exact sign_negated (hd _)
  · exact ha _
  · exact hb _
  · exact sign_negated (hd _)
  · exact hc _
  · exact sign_negated (hb _)
  · exact ha _

theorem paf_zero (f : G → ℤ) (hf : ∀ x, Sign (f x)) : paf f 0 = Fintype.card G := by
  have sq (x : G) : f x * f x = 1 := by rcases hf x with h | h <;> simp [h]
  simp [paf,sq]

theorem goethals_seidel [DecidableEq G] (a b c d : G → ℤ)
    (ha : ∀ x, Sign (a x)) (hb : ∀ x, Sign (b x)) (hc : ∀ x, Sign (c x)) (hd : ∀ x, Sign (d x))
    (hp : ∀ t ≠ 0, paf a t + paf b t + paf c t + paf d t = 0) :
    OrthogonalSigns (4*Fintype.card G) := by
  apply of_int_rows (X := Fin 4 × G) (by simp) (gsMatrix a b c d) (gs_sign a b c d ha hb hc hd)
  rintro ⟨i,x⟩ ⟨j,y⟩
  rw [gs_matrix_gram]
  by_cases hij : i = j
  · subst j
    by_cases hxy : x = y
    · subst y
      simp [paf_zero _ ha, paf_zero _ hb, paf_zero _ hc, paf_zero _ hd]
      ring
    · have ht : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      simp [hxy, hp _ ht]
  · simp [hij]

end OpenProofs.Lib.Hadamard
