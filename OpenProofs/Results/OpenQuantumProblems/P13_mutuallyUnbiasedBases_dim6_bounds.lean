import FormalConjectures.OpenQuantumProblems.«13»

/-!
# `OpenQuantumProblem13.mutuallyUnbiasedBases_dim6_bounds`

Upstream: `OpenQuantumProblem13.mutuallyUnbiasedBases_dim6_bounds` (category research solved), `FormalConjectures/OpenQuantumProblems/13.lean` line 533.
Proof idea: For the lower bound `HasMUBs 6 3`, construct three mutually unbiased bases in `ℂ^3`
using the identity matrix, the scaled 3×3 Fourier matrix `F3`, and the phase-twisted Fourier
matrix `G3 = diag(1, ω3, ω3) * F3` with `ω3 = (-1 + i√3) / 2`, then take the Kronecker product
with `Qubit.qubitFamily` via `finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin 6`. For the upper bound
`HasMUBs 6 m → m ≤ 7` (proved generally as `m ≤ d + 1` for `d ≥ 2`), map each basis vector
`a : Fin (d - 1)` of each basis `B r` to the traceless rank-1 projector
`P_{r, a} = |e^{(r)}_a⟩⟨e^{(r)}_a| - d⁻¹ I` in the `(d^2 - 1)`-dimensional `ℂ`-subspace
`ker (Matrix.trace)`. Mutual unbiasedness gives `Tr(P_{r, a} P_{s, b}) = 0` for `r ≠ s`, while
unitarity gives `Tr(P_{r, a} P_{r, b}) = δ_{a, b} - d⁻¹`, yielding `ℂ`-linear independence of
the `m(d - 1)` matrices and hence `m(d - 1) ≤ d^2 - 1 = (d + 1)(d - 1)`.
-/

open scoped BigOperators
open OpenQuantumProblem13

namespace OpenProofs.OpenQuantumProblem13

/- ### Part 1: Three qutrit MUBs and Kronecker products -/

private noncomputable def ω3 : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

private noncomputable def invSqrt3 : ℂ :=
  ((Real.sqrt 3 : ℝ)⁻¹ : ℂ)

private lemma sq_sqrt3_real : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma mul_self_sqrt3_real : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma ω3_mul_ω3 : ω3 * ω3 = star ω3 := by
  apply Complex.ext <;> simp [ω3] <;> nlinarith [sq_sqrt3_real, mul_self_sqrt3_real]

private lemma star_ω3_mul_star_ω3 : star ω3 * star ω3 = ω3 := by
  apply Complex.ext <;> simp [ω3] <;> nlinarith [sq_sqrt3_real, mul_self_sqrt3_real]

private lemma star_ω3_mul_ω3 : star ω3 * ω3 = 1 := by
  apply Complex.ext <;> simp [ω3] <;> nlinarith [sq_sqrt3_real, mul_self_sqrt3_real]

private lemma ω3_mul_star_ω3 : ω3 * star ω3 = 1 := by
  rw [mul_comm, star_ω3_mul_ω3]

private lemma one_add_ω3_add_star_ω3 : 1 + ω3 + star ω3 = 0 := by
  apply Complex.ext <;> simp [ω3] <;> ring

private lemma starRingEnd_ω3 : starRingEnd ℂ ω3 = star ω3 := rfl

private lemma starRingEnd_star_ω3 : starRingEnd ℂ (star ω3) = ω3 :=
  star_star ω3

private lemma star_invSqrt3_mul_invSqrt3 :
    star invSqrt3 * invSqrt3 = ((3 : ℝ)⁻¹ : ℂ) := by
  have hinv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, mul_self_sqrt3_real]
  calc
    star invSqrt3 * invSqrt3 = (((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ : ℝ) : ℂ) := by
      simp [invSqrt3]
    _ = ((3 : ℝ)⁻¹ : ℂ) := by rw [hinv]; push_cast; rfl

private lemma invSqrt3_norm_sq : ‖invSqrt3‖ ^ (2 : ℕ) = (3 : ℝ)⁻¹ := by
  have h : ((‖invSqrt3‖ : ℂ) ^ (2 : ℕ)) = ((3 : ℝ)⁻¹ : ℂ) := by
    calc
      ((‖invSqrt3‖ : ℂ) ^ (2 : ℕ)) = star invSqrt3 * invSqrt3 := by
        simpa using (Complex.conj_mul' invSqrt3).symm
      _ = ((3 : ℝ)⁻¹ : ℂ) := star_invSqrt3_mul_invSqrt3
  exact_mod_cast h

private lemma ω3_norm_sq : ‖ω3‖ ^ (2 : ℕ) = 1 := by
  have h : ((‖ω3‖ : ℂ) ^ (2 : ℕ)) = 1 := by
    calc
      ((‖ω3‖ : ℂ) ^ (2 : ℕ)) = star ω3 * ω3 := by
        simpa using (Complex.conj_mul' ω3).symm
      _ = 1 := star_ω3_mul_ω3
  exact_mod_cast h

private lemma star_ω3_norm_sq : ‖star ω3‖ ^ (2 : ℕ) = 1 := by
  simpa using ω3_norm_sq

private lemma star_smul_mul_smul_mat {d : ℕ} (a : ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    star (a • A) * (a • B) = (star a * a) • (star A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private noncomputable def F3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 1;
     1, ω3, star ω3;
     1, star ω3, ω3]

private noncomputable def G3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 1;
     ω3, star ω3, 1;
     ω3, 1, star ω3]

private lemma star_F3_mul_F3 :
    star F3 * F3 = (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [F3, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, ω3, map_ofNat] <;>
    nlinarith [sq_sqrt3_real, mul_self_sqrt3_real]

private lemma star_G3_mul_G3 :
    star G3 * G3 = (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [G3, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, ω3, map_ofNat] <;>
    nlinarith [sq_sqrt3_real, mul_self_sqrt3_real]

private lemma scaled_F3_mem_unitary :
    (invSqrt3 • F3) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  calc
    star (invSqrt3 • F3) * (invSqrt3 • F3)
        = (star invSqrt3 * invSqrt3) • (star F3 * F3) :=
          star_smul_mul_smul_mat invSqrt3 F3 F3
    _ = ((star invSqrt3 * invSqrt3) * (3 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [star_F3_mul_F3, smul_smul]
    _ = 1 := by
          rw [star_invSqrt3_mul_invSqrt3]
          norm_num

private lemma scaled_G3_mem_unitary :
    (invSqrt3 • G3) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  calc
    star (invSqrt3 • G3) * (invSqrt3 • G3)
        = (star invSqrt3 * invSqrt3) • (star G3 * G3) :=
          star_smul_mul_smul_mat invSqrt3 G3 G3
    _ = ((star invSqrt3 * invSqrt3) * (3 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          rw [star_G3_mul_G3, smul_smul]
    _ = 1 := by
          rw [star_invSqrt3_mul_invSqrt3]
          norm_num

private noncomputable def qutritU0 : UMat 3 := 1
private noncomputable def qutritU1 : UMat 3 := ⟨invSqrt3 • F3, scaled_F3_mem_unitary⟩
private noncomputable def qutritU2 : UMat 3 := ⟨invSqrt3 • G3, scaled_G3_mem_unitary⟩

private lemma qutrit_isUnbiased_0_1 : IsUnbiased qutritU0 qutritU1 := by
  intro i j
  have hrel : relativeUnitary qutritU0 qutritU1 = invSqrt3 • F3 := by
    simp [relativeUnitary, qutritU0, qutritU1]
  rw [hrel]
  fin_cases i <;> fin_cases j <;>
    simp [F3, mul_pow, invSqrt3_norm_sq, ω3_norm_sq]

private lemma qutrit_isUnbiased_0_2 : IsUnbiased qutritU0 qutritU2 := by
  intro i j
  have hrel : relativeUnitary qutritU0 qutritU2 = invSqrt3 • G3 := by
    simp [relativeUnitary, qutritU0, qutritU2]
  rw [hrel]
  fin_cases i <;> fin_cases j <;>
    simp [G3, mul_pow, invSqrt3_norm_sq, ω3_norm_sq]

private lemma star_F3_mul_G3_normSq (i j : Fin 3) :
    Complex.normSq ((star F3 * G3) i j) = 3 := by
  fin_cases i <;> fin_cases j <;>
    simp [F3, G3, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
      ω3, Complex.normSq_apply, map_ofNat] <;>
    nlinarith [sq_sqrt3_real, mul_self_sqrt3_real]

private lemma qutrit_isUnbiased_1_2 : IsUnbiased qutritU1 qutritU2 := by
  intro i j
  have hrel : relativeUnitary qutritU1 qutritU2 = ((3 : ℝ)⁻¹ : ℂ) • (star F3 * G3) := by
    calc
      relativeUnitary qutritU1 qutritU2
          = star (invSqrt3 • F3) * (invSqrt3 • G3) := rfl
      _ = (star invSqrt3 * invSqrt3) • (star F3 * G3) :=
            star_smul_mul_smul_mat invSqrt3 F3 G3
      _ = ((3 : ℝ)⁻¹ : ℂ) • (star F3 * G3) := by rw [star_invSqrt3_mul_invSqrt3]
  rw [hrel]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hnorm : ‖(star F3 * G3) i j‖ ^ (2 : ℕ) = 3 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact star_F3_mul_G3_normSq i j
  rw [hnorm]
  norm_num

private noncomputable def qutritFamily : Fin 3 → UMat 3 :=
  ![qutritU0, qutritU1, qutritU2]

private lemma qutritFamily_isMUB : IsMUBFamily qutritFamily := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact qutrit_isUnbiased_0_1
  · exact qutrit_isUnbiased_0_2
  · exact qutrit_isUnbiased_0_1.symm
  · exact qutrit_isUnbiased_1_2
  · exact qutrit_isUnbiased_0_2.symm
  · exact qutrit_isUnbiased_1_2.symm

private def kronMat {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  fun i j =>
    let i' := finProdFinEquiv.symm i
    let j' := finProdFinEquiv.symm j
    A i'.1 j'.1 * B i'.2 j'.2

private lemma star_kronMat_mul_kronMat {d₁ d₂ : ℕ}
    (A C : Matrix (Fin d₁) (Fin d₁) ℂ) (B D : Matrix (Fin d₂) (Fin d₂) ℂ) :
    star (kronMat A B) * kronMat C D = kronMat (star A * C) (star B * D) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, kronMat]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  calc
    ∑ k₁ : Fin d₁, ∑ k₂ : Fin d₂,
        star (A k₁ (finProdFinEquiv.symm i).1 * B k₂ (finProdFinEquiv.symm i).2) *
          (C k₁ (finProdFinEquiv.symm j).1 * D k₂ (finProdFinEquiv.symm j).2)
      = ∑ k₁ : Fin d₁, ∑ k₂ : Fin d₂,
          (star (A k₁ (finProdFinEquiv.symm i).1) * C k₁ (finProdFinEquiv.symm j).1) *
            (star (B k₂ (finProdFinEquiv.symm i).2) * D k₂ (finProdFinEquiv.symm j).2) := by
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        rw [star_mul']
        ring
    _ = (∑ k₁ : Fin d₁, star (A k₁ (finProdFinEquiv.symm i).1) * C k₁ (finProdFinEquiv.symm j).1) *
          (∑ k₂ : Fin d₂, star (B k₂ (finProdFinEquiv.symm i).2) * D k₂ (finProdFinEquiv.symm j).2) := by
        rw [Finset.sum_mul_sum]

private lemma kronMat_one_one {d₁ d₂ : ℕ} :
    kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  ext i j
  simp only [kronMat, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [if_neg h]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 =>
        h (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private noncomputable def kronUMat {d₁ d₂ : ℕ} (U : UMat d₁) (V : UMat d₂) : UMat (d₁ * d₂) :=
  ⟨kronMat U.1 V.1, by
    rw [Matrix.mem_unitaryGroup_iff', star_kronMat_mul_kronMat]
    have hU : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
    have hV : star V.1 * V.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp V.2
    rw [hU, hV, kronMat_one_one]⟩

private lemma isUnbiased_kronUMat {d₁ d₂ : ℕ} {U₁ U₂ : UMat d₁} {V₁ V₂ : UMat d₂}
    (hU : IsUnbiased U₁ U₂) (hV : IsUnbiased V₁ V₂) :
    IsUnbiased (kronUMat U₁ V₁) (kronUMat U₂ V₂) := by
  intro i j
  have hrel :
      relativeUnitary (kronUMat U₁ V₁) (kronUMat U₂ V₂) =
        kronMat (relativeUnitary U₁ U₂) (relativeUnitary V₁ V₂) :=
    star_kronMat_mul_kronMat U₁.1 U₂.1 V₁.1 V₂.1
  rw [hrel]
  dsimp only [kronMat]
  rw [norm_mul, mul_pow, hU, hV, Nat.cast_mul, mul_inv_rev, mul_comm]

private lemma hasMUBs_six_three : HasMUBs 6 3 := by
  refine ⟨fun r => kronUMat (Qubit.qubitFamily r) (qutritFamily r), ?_⟩
  intro r s hrs
  exact isUnbiased_kronUMat (Qubit.qubitFamily_isMUB hrs) (qutritFamily_isMUB hrs)

/- ### Part 2: General upper bound `HasMUBs d m → m ≤ d + 1` -/

private noncomputable def projMat {d : ℕ} (U : UMat d) (a : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun p q =>
    U.1 p a * star (U.1 q a) - if p = q then ((d : ℂ)⁻¹) else 0

private lemma col_inner_eq {d : ℕ} (U : UMat d) (a b : Fin d) :
    (∑ p : Fin d, star (U.1 p a) * U.1 p b) = if a = b then (1 : ℂ) else 0 := by
  have hu : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
  have hab := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a b) hu
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hab

private lemma col_normSq_sum {d : ℕ} (U : UMat d) (a : Fin d) :
    (∑ p : Fin d, U.1 p a * star (U.1 p a)) = 1 := by
  calc
    (∑ p : Fin d, U.1 p a * star (U.1 p a))
        = ∑ p : Fin d, star (U.1 p a) * U.1 p a := by
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    _ = 1 := by simpa using col_inner_eq U a a

private lemma trace_projMat {d : ℕ} (hd : d ≠ 0) (U : UMat d) (a : Fin d) :
    (projMat U a).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, projMat, ↓reduceIte, Finset.sum_sub_distrib, col_normSq_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [mul_inv_cancel₀ hdc, sub_self]

private lemma trace_projMat_mul_projMat {d : ℕ} (hd : d ≠ 0) (U V : UMat d) (a b : Fin d) :
    (projMat U a * projMat V b).trace =
      ((‖relativeUnitary U V a b‖ ^ (2 : ℕ) : ℝ) : ℂ) - (d : ℂ)⁻¹ := by
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, projMat]
  have hexpand :
      (∑ p : Fin d, ∑ q : Fin d,
          (U.1 p a * star (U.1 q a) - if p = q then (d : ℂ)⁻¹ else 0) *
            (V.1 q b * star (V.1 p b) - if q = p then (d : ℂ)⁻¹ else 0)) =
        (∑ p : Fin d, ∑ q : Fin d,
          (U.1 p a * star (V.1 p b)) * (star (U.1 q a) * V.1 q b)) -
        (∑ p : Fin d, ∑ q : Fin d,
          U.1 p a * star (U.1 q a) * (if q = p then (d : ℂ)⁻¹ else 0)) -
        (∑ p : Fin d, ∑ q : Fin d,
          (if p = q then (d : ℂ)⁻¹ else 0) * (V.1 q b * star (V.1 p b))) +
        (∑ p : Fin d, ∑ q : Fin d,
          (if p = q then (d : ℂ)⁻¹ else 0) * (if q = p then (d : ℂ)⁻¹ else 0)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hexpand]
  have h1 :
      (∑ p : Fin d, ∑ q : Fin d,
          (U.1 p a * star (V.1 p b)) * (star (U.1 q a) * V.1 q b)) =
        ((‖relativeUnitary U V a b‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [← Finset.sum_mul_sum]
    have hconj :
        (∑ p : Fin d, U.1 p a * star (V.1 p b)) = star (relativeUnitary U V a b) := by
      simp only [relativeUnitary, Matrix.mul_apply, Matrix.star_apply, star_sum, star_mul',
        star_star]
    have hval : (∑ q : Fin d, star (U.1 q a) * V.1 q b) = relativeUnitary U V a b := by
      simp [relativeUnitary, Matrix.mul_apply, Matrix.star_apply]
    rw [hconj, hval]
    simpa [Complex.ofReal_pow] using (Complex.conj_mul' (relativeUnitary U V a b))
  have h2 :
      (∑ p : Fin d, ∑ q : Fin d,
          U.1 p a * star (U.1 q a) * (if q = p then (d : ℂ)⁻¹ else 0)) = (d : ℂ)⁻¹ := by
    have hinner : ∀ p : Fin d,
        (∑ q : Fin d, U.1 p a * star (U.1 q a) * (if q = p then (d : ℂ)⁻¹ else 0)) =
          U.1 p a * star (U.1 p a) * (d : ℂ)⁻¹ := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [hqp]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    simp_rw [hinner]
    rw [← Finset.sum_mul, col_normSq_sum, one_mul]
  have h3 :
      (∑ p : Fin d, ∑ q : Fin d,
          (if p = q then (d : ℂ)⁻¹ else 0) * (V.1 q b * star (V.1 p b))) = (d : ℂ)⁻¹ := by
    have hinner : ∀ p : Fin d,
        (∑ q : Fin d, (if p = q then (d : ℂ)⁻¹ else 0) * (V.1 q b * star (V.1 p b))) =
          (d : ℂ)⁻¹ * (V.1 p b * star (V.1 p b)) := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Ne.symm hqp]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    simp_rw [hinner]
    rw [← Finset.mul_sum, col_normSq_sum, mul_one]
  have h4 :
      (∑ p : Fin d, ∑ q : Fin d,
          (if p = q then (d : ℂ)⁻¹ else 0) * (if q = p then (d : ℂ)⁻¹ else 0)) = (d : ℂ)⁻¹ := by
    have hinner : ∀ p : Fin d,
        (∑ q : Fin d,
            (if p = q then (d : ℂ)⁻¹ else 0) * (if q = p then (d : ℂ)⁻¹ else 0)) =
          (d : ℂ)⁻¹ * (d : ℂ)⁻¹ := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [hqp]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hdc, one_mul]
  rw [h1, h2, h3, h4]
  ring

private lemma trace_projMat_of_isUnbiased {d : ℕ} (hd : d ≠ 0) {U V : UMat d}
    (hUV : IsUnbiased U V) (a b : Fin d) :
    (projMat U a * projMat V b).trace = 0 := by
  rw [trace_projMat_mul_projMat hd U V a b, hUV a b]
  simp

private lemma trace_projMat_self {d : ℕ} (hd : d ≠ 0) (U : UMat d) (a b : Fin d) :
    (projMat U a * projMat U b).trace = (if a = b then (1 : ℂ) else 0) - (d : ℂ)⁻¹ := by
  rw [trace_projMat_mul_projMat hd U U a b]
  have hrel : relativeUnitary U U = 1 := by
    rw [relativeUnitary]
    exact (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [hrel, Matrix.one_apply]
  split_ifs <;> simp

private lemma hasMUBs_le_succ {d m : ℕ} (hd : 2 ≤ d) (hMUB : HasMUBs d m) :
    m ≤ d + 1 := by
  have hd0 : d ≠ 0 := by omega
  have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rcases hMUB with ⟨B, hB⟩
  let T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := Matrix.trace
      map_add' := fun A B => Matrix.trace_add A B
      map_smul' := fun c A => by simp [Matrix.trace_smul] }
  let K : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) := LinearMap.ker T
  let aEmb : Fin (d - 1) → Fin d := fun a => ⟨a.1, by omega⟩
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  have haEmb_inj : Function.Injective aEmb := by
    intro a₁ a₂ h
    exact Fin.ext (show a₁.val = a₂.val from congrArg (fun x : Fin d => x.val) h)
  have haEmb_ne_last : ∀ a : Fin (d - 1), aEmb a ≠ lastIdx := by
    intro a h
    have : a.1 = d - 1 := congrArg Fin.val h
    omega
  let v : Fin m × Fin (d - 1) → K := fun p =>
    ⟨projMat (B p.1) (aEmb p.2), by
      change (projMat (B p.1) (aEmb p.2)).trace = 0
      exact trace_projMat hd0 (B p.1) (aEmb p.2)⟩
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hM : (∑ r : Fin m, ∑ a : Fin (d - 1), g (r, a) • projMat (B r) (aEmb a)) = 0 := by
      have hval : ((∑ p : Fin m × Fin (d - 1), g p • v p : K) : Matrix (Fin d) (Fin d) ℂ) = 0 :=
        congrArg Subtype.val hg
      simpa [v, Fintype.sum_prod_type] using hval
    have hproj_eq : ∀ (r₀ : Fin m) (b : Fin d),
        (∑ a : Fin (d - 1),
            g (r₀, a) * ((if b = aEmb a then (1 : ℂ) else 0) - (d : ℂ)⁻¹)) = 0 := by
      intro r₀ b
      have htr0 : T (projMat (B r₀) b *
          (∑ r : Fin m, ∑ a : Fin (d - 1), g (r, a) • projMat (B r) (aEmb a))) = 0 := by
        rw [hM, Matrix.mul_zero, map_zero]
      have htr_expand :
          T (projMat (B r₀) b *
              (∑ r : Fin m, ∑ a : Fin (d - 1), g (r, a) • projMat (B r) (aEmb a))) =
            ∑ r : Fin m, ∑ a : Fin (d - 1),
              g (r, a) * T (projMat (B r₀) b * projMat (B r) (aEmb a)) := by
        rw [Matrix.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_smul, map_smul, smul_eq_mul]
      rw [htr_expand] at htr0
      rw [Finset.sum_eq_single r₀] at htr0
      · simpa [T, trace_projMat_self hd0] using htr0
      · intro r _ hrr₀
        refine Finset.sum_eq_zero fun a _ => ?_
        change g (r, a) * (projMat (B r₀) b * projMat (B r) (aEmb a)).trace = 0
        rw [trace_projMat_of_isUnbiased hd0 (hB (Ne.symm hrr₀)), mul_zero]
      · intro hr₀
        exact False.elim (hr₀ (Finset.mem_univ r₀))
    intro ⟨r₀, a₀⟩
    have hsum0 : (∑ a : Fin (d - 1), g (r₀, a)) = 0 := by
      have hlast := hproj_eq r₀ lastIdx
      have hsimp :
          (∑ a : Fin (d - 1),
              g (r₀, a) * ((if lastIdx = aEmb a then (1 : ℂ) else 0) - (d : ℂ)⁻¹)) =
            -(d : ℂ)⁻¹ * (∑ a : Fin (d - 1), g (r₀, a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hne : lastIdx ≠ aEmb a := (haEmb_ne_last a).symm
        simp [hne]
        ring
      rw [hsimp] at hlast
      have hcoef : -((d : ℂ)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hdc)
      exact (mul_eq_zero.mp hlast).resolve_left hcoef
    have ha0 := hproj_eq r₀ (aEmb a₀)
    have hsimp2 :
        (∑ a : Fin (d - 1),
            g (r₀, a) * ((if aEmb a₀ = aEmb a then (1 : ℂ) else 0) - (d : ℂ)⁻¹)) =
          g (r₀, a₀) - (d : ℂ)⁻¹ * (∑ a : Fin (d - 1), g (r₀, a)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (∑ a : Fin (d - 1), g (r₀, a))]
      congr 1
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ haa₀
        have hne : aEmb a₀ ≠ aEmb a := fun h => haa₀ (haEmb_inj h).symm
        simp [hne]
      · intro ha₀
        exact False.elim (ha₀ (Finset.mem_univ a₀))
    rw [hsimp2, hsum0, mul_zero, sub_zero] at ha0
    exact ha0
  have hcard : Fintype.card (Fin m × Fin (d - 1)) ≤ Module.finrank ℂ K :=
    hlin.fintype_card_le_finrank
  have hsurj : Function.Surjective T := by
    intro c
    let i0 : Fin d := ⟨0, by omega⟩
    refine ⟨fun i j => if i = i0 ∧ j = i0 then c else 0, ?_⟩
    change (∑ i : Fin d, if i = i0 ∧ i = i0 then c else 0) = c
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hii0
      simp [hii0]
    · intro hi0
      exact False.elim (hi0 (Finset.mem_univ i0))
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, finrank_top] at hrk
  have hfin_mat : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) = d * d := by
    change Module.finrank ℂ (Fin d → Fin d → ℂ) = d * d
    rw [Module.finrank_pi_fintype]
    simp
  have hfin_C : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hfinK : Module.finrank ℂ K = d * d - 1 := by
    change Module.finrank ℂ (LinearMap.ker T) = d * d - 1
    omega
  rw [hfinK, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hmul : m * (d - 1) ≤ (d + 1) * (d - 1) := by
    have hdd : d * d - 1 = (d + 1) * (d - 1) := by
      zify [show 1 ≤ d by omega, show 1 ≤ d * d by nlinarith]
      ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

theorem mutuallyUnbiasedBases_dim6_bounds :
    HasMUBs 6 3 ∧ ∀ m : ℕ, HasMUBs 6 m → m ≤ 7 := by
  exact ⟨hasMUBs_six_three, fun m hm => hasMUBs_le_succ (by decide) hm⟩

end OpenProofs.OpenQuantumProblem13
