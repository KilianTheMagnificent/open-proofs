import OpenProofs.Lib.HadamardGoethalsSeidelGram

/-! The width-four bordered Goethals--Seidel construction. -/

namespace OpenProofs.Lib.Hadamard

open Matrix

def corner : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,-1,-1,-1; -1,1,-1,-1; -1,-1,1,-1; -1,-1,-1,1]

def upper : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,1; 1,-1,1,-1; 1,-1,-1,1; 1,1,-1,-1]

def lower : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,1; -1,1,1,-1; -1,-1,1,1; -1,1,-1,1]

theorem corner_sign (i j : Fin 4) : Sign (corner i j) := by
  fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem upper_sign (i j : Fin 4) : Sign (upper i j) := by
  fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem lower_sign (i j : Fin 4) : Sign (lower i j) := by
  fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem border_diagonal (i j : Fin 4) :
    (∑ k, corner i k * corner j k) = (if i=j then 4 else 0) ∧
    (∑ k, upper i k * upper j k) = (if i=j then 4 else 0) ∧
    (∑ k, lower i k * lower j k) = (if i=j then 4 else 0) := by
  revert i j
  decide

theorem border_cross (i j : Fin 4) :
    (∑ k, corner i k * lower j k) + upper i j * 2 = 0 := by
  revert i j
  decide

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem circ_row_sum (f : G → ℤ) (x : G) : ∑ y, circulant f x y = ∑ y, f y :=
  (Equiv.subLeft x).sum_comp f

theorem refl_row_sum (f : G → ℤ) (x : G) : ∑ y, reflCirc f x y = ∑ y, f y := by
  simpa [reflCirc] using Equiv.sum_comp (Equiv.addLeft x) f

theorem rev_total (f : G → ℤ) : ∑ y, revSeq f y = ∑ y, f y :=
  Equiv.sum_comp (Equiv.neg G) f

theorem gs_block_sum (a b c d : G → ℤ)
    (ha : ∑ x, a x = 2) (hb : ∑ x, b x = 0) (hc : ∑ x, c x = 0) (hd : ∑ x, d x = 0)
    (i j : Fin 4) (x : G) : (∑ y, gsBlocks a b c d i j x y) = if i=j then 2 else 0 := by
  fin_cases i <;> fin_cases j
  · change (∑ y, circulant a x y) = 2
    rw [circ_row_sum, ha]
  · change (∑ y, reflCirc b x y) = 0
    rw [refl_row_sum, hb]
  · change (∑ y, reflCirc c x y) = 0
    rw [refl_row_sum, hc]
  · change (∑ y, reflCirc d x y) = 0
    rw [refl_row_sum, hd]
  · change (∑ y, -reflCirc b x y) = 0
    rw [Finset.sum_neg_distrib, refl_row_sum, hb]
    norm_num
  · change (∑ y, circulant a x y) = 2
    rw [circ_row_sum, ha]
  · change (∑ y, reflCirc (revSeq d) x y) = 0
    rw [refl_row_sum, rev_total, hd]
  · change (∑ y, -reflCirc (revSeq c) x y) = 0
    rw [Finset.sum_neg_distrib, refl_row_sum, rev_total, hc]
    norm_num
  · change (∑ y, -reflCirc c x y) = 0
    rw [Finset.sum_neg_distrib, refl_row_sum, hc]
    norm_num
  · change (∑ y, -reflCirc (revSeq d) x y) = 0
    rw [Finset.sum_neg_distrib, refl_row_sum, rev_total, hd]
    norm_num
  · change (∑ y, circulant a x y) = 2
    rw [circ_row_sum, ha]
  · change (∑ y, reflCirc (revSeq b) x y) = 0
    rw [refl_row_sum, rev_total, hb]
  · change (∑ y, -reflCirc d x y) = 0
    rw [Finset.sum_neg_distrib, refl_row_sum, hd]
    norm_num
  · change (∑ y, reflCirc (revSeq c) x y) = 0
    rw [refl_row_sum, rev_total, hc]
  · change (∑ y, -reflCirc (revSeq b) x y) = 0
    rw [Finset.sum_neg_distrib, refl_row_sum, rev_total, hb]
    norm_num
  · change (∑ y, circulant a x y) = 2
    rw [circ_row_sum, ha]

def borderedMatrix (a b c d : G → ℤ) : Matrix (Fin 4 ⊕ Fin 4 × G) (Fin 4 ⊕ Fin 4 × G) ℤ :=
  Matrix.fromBlocks corner (fun i j => upper i j.1) (fun i j => lower i.1 j) (gsMatrix a b c d)

theorem bordered_goethals_seidel [DecidableEq G] (a b c d : G → ℤ)
    (ha : ∀ x, Sign (a x)) (hb : ∀ x, Sign (b x)) (hc : ∀ x, Sign (c x)) (hd : ∀ x, Sign (d x))
    (sa : ∑ x, a x = 2) (sb : ∑ x, b x = 0) (sc : ∑ x, c x = 0) (sd : ∑ x, d x = 0)
    (hp : ∀ t ≠ 0, paf a t + paf b t + paf c t + paf d t = -4) :
    OrthogonalSigns (4*Fintype.card G+4) := by
  let M := borderedMatrix a b c d
  apply of_int_rows (X := Fin 4 ⊕ Fin 4 × G) (by simp [Nat.add_comm]) M
  · rintro (i | ⟨i,x⟩) (j | ⟨j,y⟩)
    · exact corner_sign i j
    · exact upper_sign i j
    · exact lower_sign i j
    · exact gs_sign a b c d ha hb hc hd (i,x) (j,y)
  · have cross (i j : Fin 4) (x : G) :
        (∑ k, M (.inl i) k * M (.inr (j,x)) k) = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      change (∑ k, corner i k * lower j k) +
        (∑ l, ∑ y, upper i l * gsBlocks a b c d j l x y) = 0
      simp_rw [← Finset.mul_sum, gs_block_sum a b c d sa sb sc sd]
      simpa [mul_ite] using border_cross i j
    rintro (i | ⟨i,x⟩) (j | ⟨j,y⟩)
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      change (∑ k, corner i k * corner j k) +
        (∑ l : Fin 4, ∑ _ : G, upper i l * upper j l) = _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        (border_diagonal i j).1, (border_diagonal i j).2.1, Sum.inl.injEq]
      split <;> simp
      ring
    · simpa using cross i j y
    · simpa [mul_comm] using cross j i x
    · rw [Fintype.sum_sum_type]
      change (∑ k, lower i k * lower j k) +
        (∑ k, gsMatrix a b c d (i,x) k * gsMatrix a b c d (j,y) k) = _
      rw [(border_diagonal i j).2.2, gs_matrix_gram]
      by_cases hij : i=j
      · subst j
        by_cases hxy : x=y
        · subst y
          simp [paf_zero _ ha, paf_zero _ hb, paf_zero _ hc, paf_zero _ hd]
          ring
        · have ht : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          simp [hxy, hp _ ht]
      · simp [hij]

end OpenProofs.Lib.Hadamard
