import OpenProofs.Lib.KoetheCompanion

/-! Weighted shifts on a point module force a non-nil matrix in every nil ideal
containing the three generators. -/

noncomputable section

open Polynomial OpenProofs.Lib.KoetheTransfer

namespace OpenProofs.Lib.KoethePoint

variable {F R : Type*} [Field F] [Ring R]

abbrev PointSpace (F : Type*) [Field F] := ℕ →₀ F

private def shiftVector (w : ℕ → F) (v : PointSpace F) : PointSpace F :=
  Finsupp.onFinset (v.support.image Nat.succ)
    (fun k => Nat.casesOn k 0 (fun i => w i * v i)) (by
      rintro (_ | i) h
      · exact (h rfl).elim
      · exact Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr
          (fun hi => h (by simp [hi])), rfl⟩)

/-- The coordinate of the weight at position n goes from basis vector n to n+1. -/
def pointShift (w : ℕ → F) : Module.End F (PointSpace F) where
  toFun := shiftVector w
  map_add' x y := by ext (_ | i) <;> simp [shiftVector, mul_add]
  map_smul' s x := by ext (_ | i) <;> simp [shiftVector, mul_left_comm]

@[simp] theorem shift_first (w : ℕ → F) (v : PointSpace F) : pointShift w v 0 = 0 := rfl

@[simp] theorem shift_next (w : ℕ → F) (v : PointSpace F) (n : ℕ) :
    pointShift w v (n+1) = w n * v n := rfl

variable (ρ : R →+* Module.End F (PointSpace F))

private def vectorAt (r : R) := ρ r (Finsupp.single 0 1)

private def coordinate (n : ℕ) (q : R[X]) : F[X] :=
  .ofFinsupp (.ofCoeff (q.toFinsupp.coeff.mapRange (fun r => vectorAt ρ r n) (by simp [vectorAt])))

private theorem coordinate_coeff (q : R[X]) (n d : ℕ) :
    (coordinate ρ n q).coeff d = vectorAt ρ (q.coeff d) n := rfl

private theorem coordinate_one (n : ℕ) :
    coordinate ρ n 1 = if n = 0 then 1 else 0 := by
  classical
  ext d
  by_cases hn : n = 0 <;> by_cases hd : d = 0 <;>
    simp [coordinate_coeff, vectorAt, coeff_one, hn, hd]

private theorem coordinate_sub (n : ℕ) (q r : R[X]) :
    coordinate ρ n (q-r) = coordinate ρ n q - coordinate ρ n r := by
  ext d
  simp [coordinate_coeff, vectorAt]

private theorem coordinate_shiftX (n k : ℕ) (q : R[X]) :
    coordinate ρ n (q * X ^ k) = coordinate ρ n q * X ^ k := by
  ext d
  simp only [coordinate_coeff, coeff_mul_X_pow']
  split_ifs <;> simp [vectorAt]

private theorem coordinate_act {w : ℕ → F} {a : R} (ha : ρ a = pointShift w)
    (n : ℕ) (q : R[X]) : coordinate ρ (n+1) (C a * q) = C (w n) * coordinate ρ n q := by
  ext d
  simp [coordinate_coeff, coeff_C_mul, vectorAt, ha, Module.End.mul_apply]

private theorem coordinate_act_first {w : ℕ → F} {a : R} (ha : ρ a = pointShift w)
    (q : R[X]) : coordinate ρ 0 (C a * q) = 0 := by
  ext d
  simp [coordinate_coeff, coeff_C_mul, vectorAt, ha, Module.End.mul_apply]

private theorem coordinate_eventually_zero (q : R[X]) :
    ∃ n, coordinate ρ n q = 0 := by
  classical
  obtain ⟨n, hn⟩ := (q.support.biUnion fun d => (vectorAt ρ (q.coeff d)).support).exists_nat_subset_range
  refine ⟨n, ?_⟩
  ext d
  rw [coordinate_coeff, coeff_zero]
  by_contra h
  have hd : d ∈ q.support := mem_support_iff.mpr (fun hz => h (by simp [hz, vectorAt]))
  exact Nat.lt_irrefl n (Finset.mem_range.mp
    (hn (Finset.mem_biUnion.mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h⟩)))

/-- A section polynomial at a nonzero point cannot vanish as a polynomial. -/
private theorem trinomial_ne {a b c : F} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    C a + C b * X + C c * X ^ 2 ≠ 0 := by
  intro he
  rcases h with h | h | h
  · apply h
    simpa [coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (fun q : F[X] => q.coeff 0) he
  · apply h
    simpa [coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (fun q : F[X] => q.coeff 1) he
  · apply h
    simpa [coeff_C_mul_X, coeff_C_mul_X_pow] using congrArg (fun q : F[X] => q.coeff 2) he

/-- If the three shifts arise from a nil ideal, its two-by-two matrix ideal is not nil. -/
theorem not_nil_matrix {I : TwoSidedIdeal R} (hI : ElementwiseNil I)
    (a b c : R) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (A B D : ℕ → F) (hp : ∀ n, A n ≠ 0 ∨ B n ≠ 0 ∨ D n ≠ 0)
    (hA : ρ a = pointShift A) (hB : ρ b = pointShift B) (hD : ρ c = pointShift D) :
    ¬ ElementwiseNil (TwoSidedIdeal.matrix (Fin 2) I) := by
  intro hM
  obtain ⟨q, hq⟩ := KoetheCompanion.polynomial_right_inverse hI hM ha hb hc
  have rearrange (z : R) (k : ℕ) :
      C z * X ^ k * q = (C z * q) * X ^ k := by rw [mul_assoc, X_pow_mul, mul_assoc]
  have shift_one : C b * X * q = (C b * q) * X ^ 1 := by simpa using rearrange b 1
  simp only [sub_mul, one_mul] at hq
  rw [shift_one, rearrange] at hq
  have first := congrArg (coordinate ρ 0) hq
  simp only [coordinate_sub, coordinate_shiftX, coordinate_act_first ρ hA,
    coordinate_act_first ρ hB, coordinate_act_first ρ hD, zero_mul, sub_zero,
    coordinate_one] at first
  have hn : ∀ n, coordinate ρ n q ≠ 0 := by
    intro n
    induction n with
    | zero => rw [first]; exact one_ne_zero
    | succ n ih =>
      have step := congrArg (coordinate ρ (n+1)) hq
      simp only [coordinate_sub, coordinate_shiftX, coordinate_act ρ hA, coordinate_act ρ hB,
        coordinate_act ρ hD, coordinate_one, Nat.succ_ne_zero, if_false] at step
      have hs : coordinate ρ (n+1) q =
          (C (A n) + C (B n)*X + C (D n)*X^2) * coordinate ρ n q := by linear_combination step
      rw [hs]
      exact mul_ne_zero (trinomial_ne (hp n)) ih
  obtain ⟨n, hz⟩ := coordinate_eventually_zero ρ q
  exact hn n hz

end OpenProofs.Lib.KoethePoint
