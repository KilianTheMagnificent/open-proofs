import OpenProofs.Lib.HadamardGoethalsSeidelGram
import OpenProofs.Lib.HadamardPaleyCharacter
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finite.GaloisField

/-! Paley's conference matrix and the two Hadamard constructions over odd finite fields. -/

namespace OpenProofs.Lib.Hadamard

open Matrix

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

noncomputable def paleyConference : Matrix (Option F) (Option F) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => quadraticChar F (-1)
  | some x, some y => quadraticChar F (x-y)

theorem paley_gram (hF : ringChar F ≠ 2) :
    paleyConference F * (paleyConference F)ᵀ = (Fintype.card F : ℤ) • 1 := by
  have rowSum (x : F) : ∑ y, quadraticChar F (x-y) = 0 :=
    ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have sq (x : F) : quadraticChar F x * quadraticChar F x = if x = 0 then 0 else 1 := by
    split_ifs with hx
    · simp [hx]
    · simpa [pow_two] using quadraticChar_sq_one hx
  ext i j
  cases i <;> cases j
  · simp [Matrix.mul_apply, Fintype.sum_option, paleyConference]
  · simp [Matrix.mul_apply, Fintype.sum_option, paleyConference, rowSum, -quadraticChar_apply]
  · simp [Matrix.mul_apply, Fintype.sum_option, paleyConference, rowSum, -quadraticChar_apply]
  · rename_i x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, paleyConference,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Option.some.injEq]
    rw [sq, if_neg (neg_ne_zero.mpr (one_ne_zero' F))]
    by_cases hxy : x=y
    · subst y
      simp_rw [sq, sub_eq_zero]
      have step (z : F) : (if x=z then (0:ℤ) else 1) = 1 - (if x=z then 1 else 0) := by
        split <;> simp
      simp_rw [step]
      simp [Finset.sum_sub_distrib]
    · rw [if_neg hxy, mul_zero]
      have he : (∑ k, quadraticChar F (x-k) * quadraticChar F (y-k)) =
          ∑ k, quadraticChar F k * quadraticChar F (k+(y-x)) := by
        apply Fintype.sum_equiv (Equiv.subLeft x)
        intro k
        simp only [Equiv.subLeft_apply]
        have : x-k+(y-x) = y-k := by abel
        rw [this]
      rw [he, quadratic_corr hF _ (sub_ne_zero.mpr (Ne.symm hxy))]
      norm_num

theorem conference_symmetry (e : ℤ) (he : quadraticChar F (-1) = e) (he2 : e*e=1) :
    (paleyConference F)ᵀ = e • paleyConference F := by
  ext i j
  cases i <;> cases j <;> simp [paleyConference, Matrix.transpose_apply, he, he2, -quadraticChar_apply]
  rename_i x y
  rw [show y-x = -1*(x-y) by ring, map_mul, he]

theorem paley_signs (u : ℤ) (hu : Sign u) (i j : Option F) :
    Sign ((paleyConference F + u • (1 : Matrix (Option F) (Option F) ℤ)) i j) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i=j
  · subst j
    have hz : paleyConference F i i = 0 := by cases i <;> simp [paleyConference]
    simpa [hz] using hu
  · simp only [if_neg hij, mul_zero, add_zero]
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some y => exact Or.inl rfl
    | some x =>
      cases j with
      | none => exact quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F))
      | some y => exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun h => hij (congrArg some h)))

theorem paley_one (hq : Fintype.card F % 4 = 3) :
    OrthogonalSigns (Fintype.card F+1) := by
  have hF : ringChar F ≠ 2 := fun h => by have := FiniteField.even_card_of_char_two h; omega
  have he : quadraticChar F (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun h => FiniteField.isSquare_neg_one_iff.mp h hq)
  let C := paleyConference F
  let A := C+1
  have hT : Cᵀ = -C := by simpa [C] using conference_symmetry F (-1) he (by decide)
  have gram : A * Aᵀ = ((Fintype.card F+1 : ℕ) : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    simp only [A, Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, one_mul, mul_one,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rw [show C * Cᵀ = _ from paley_gram F hF, hT]
    abel
  apply of_int_rows (X := Option F) (by simp) A
  · simpa [A,C] using paley_signs F 1 (by decide : (1:ℤ)=1 ∨ (1:ℤ) = -1)
  · intro i j
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite] using congrArg (fun M => M i j) gram


theorem paley_two (hq : Fintype.card F % 4 = 1) :
    OrthogonalSigns (2*(Fintype.card F+1)) := by
  have hF : ringChar F ≠ 2 := fun h => by have := FiniteField.even_card_of_char_two h; omega
  have he : quadraticChar F (-1) = 1 := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero' F))).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  let C := paleyConference F
  let U := C+1
  let V := C-1
  let H := Matrix.fromBlocks U V V (-U)
  have hT : Cᵀ = C := by simpa [C] using conference_symmetry F 1 he (by decide)
  have hsU (i j) : Sign (U i j) := by simpa [U,C] using paley_signs F 1 (Or.inl rfl) i j
  have hsV (i j) : Sign (V i j) := by
    simpa [V,C, sub_eq_add_neg] using paley_signs F (-1) (Or.inr rfl) i j
  have hd : U*Uᵀ + V*Vᵀ =
      ((2*(Fintype.card F+1) : ℕ) : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    simp only [U,V, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one, show C*Cᵀ = _ from paley_gram F hF,
      Nat.cast_add,Nat.cast_ofNat,two_mul,add_smul]
    abel
  have hc : U*Vᵀ - V*Uᵀ = 0 := by
    simp only [U,V, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
      add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,hT]
    abel
  have hg : H*Hᵀ = ((2*(Fintype.card F+1) : ℕ) : ℤ) • 1 := by
    rw [show (1 : Matrix (Option F ⊕ Option F) (Option F ⊕ Option F) ℤ) =
      Matrix.fromBlocks 1 0 0 1 from Matrix.fromBlocks_one.symm, Matrix.fromBlocks_smul]
    simp only [H, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_neg,
      mul_neg, neg_mul, neg_neg, smul_zero, hd, ← sub_eq_add_neg, hc, sub_eq_zero.mpr
        (sub_eq_zero.mp hc).symm, add_comm (V*Vᵀ) (U*Uᵀ)]
  apply of_int_rows (X := Option F ⊕ Option F) (by simp [two_mul]) H
  · rintro (i|i) (j|j)
    · exact hsU i j
    · exact hsV i j
    · exact hsV i j
    · exact sign_negated (hsU i j)
  · intro i j
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite] using congrArg (fun M => M i j) hg

theorem paley_prime_power_one (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 3) :
    OrthogonalSigns (p^e+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have hc : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  rw [← hc] at hq ⊢
  exact paley_one _ hq

theorem paley_prime_power_two (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) (hq : p^e % 4 = 1) :
    OrthogonalSigns (2*(p^e+1)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField p e)
  have hc : Fintype.card (GaloisField p e) = p^e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  rw [← hc] at hq ⊢
  exact paley_two _ hq

end OpenProofs.Lib.Hadamard
