import FormalConjectures.Paper.PartitionParity

/-!
# `PartitionParity.classNumber_eq_ncard_reducedForms`

Upstream: `PartitionParity.classNumber_eq_ncard_reducedForms` (category textbook), `FormalConjectures/Paper/PartitionParity.lean` line 174.
Proof idea: Direct proof of Cox Theorem 2.8 for square-free `D ≡ 3 (mod 4)` without `SL(2, ℤ)`
action machinery. Identify `K = AdjoinRoot (X ^ 2 + C (D : ℚ))` with `QuadraticAlgebra ℚ (-D) 0`
to obtain coordinate projections `re, im : K → ℚ`, conjugation, and multiplicative norm
`N(z) = re(z) ^ 2 + D * im(z) ^ 2`. Using `minpoly.isIntegrallyClosed_eq_field_fractions'` and
square-freeness of `D`, characterize `𝓞 K` as `{z | ∃ u v : ℤ, re z = u / 2 ∧ im z = v / 2 ∧ 2 ∣ u - v}`.
Map each reduced form `(a, b, c)` of discriminant `-D` to the ideal
`I_{a,b,c} = ℤ · a + ℤ · (b + α) / 2 ⊆ 𝓞 K` (`a⁻¹ I_{a,b,c} = ℤ · 1 + ℤ · τ`, `τ = (b + α) / (2a)`).
Surjectivity onto `ClassGroup (𝓞 K)`: given a nonzero ideal `I`, pick `z₁ ∈ I \ {0}` of minimum
norm, set `L = z₁⁻¹ I`, pick `z₂ ∈ L` of minimal positive `im` shifted into `re ∈ (-1/2, 1/2]`,
and extract `(a, b, c)` from `ω ∈ L` and `ω z₂ ∈ L` (flipping `b ↦ -b` via `z₂⁻¹` when `a = c`
and `b < 0`). Injectivity: if `s L₁ = L₂`, minimum norm `1` forces `N(s) = 1`, taking `im` of
`conj(s) (s τ₁) = τ₁` forces `a₁ = a₂` and `u₁ v₂ - v₁ u₂ = 1`, and the three solutions to
`a u₁² + b₂ u₁ v₁ + c₂ v₁² = a` for a reduced form force `(a₁, b₁, c₁) = (a₂, b₂, c₂)`.
-/

open Nat Real Filter Topology Asymptotics Polynomial
open PartitionParity
open scoped NumberField nonZeroDivisors

namespace OpenProofs.PartitionParity

section Aux

variable (D : ℕ)

private abbrev PPK : Type := AdjoinRoot (X ^ 2 + C (D : ℚ))
private abbrev PPKQ : Type := QuadraticAlgebra ℚ (-(D : ℚ)) 0

private noncomputable def ppToKQ : PPK D →ₐ[ℚ] PPKQ D :=
  AdjoinRoot.liftAlgHom (X ^ 2 + C (D : ℚ)) (Algebra.ofId ℚ (PPKQ D)) QuadraticAlgebra.omega (by
    simp only [eval₂_add, eval₂_X_pow, eval₂_C, AlgHom.coe_toRingHom]
    ext <;> simp [sq])

private noncomputable def ppFromKQ : PPKQ D →ₐ[ℚ] PPK D :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root (X ^ 2 + C (D : ℚ)), by
    have hr := AdjoinRoot.eval₂_root (X ^ 2 + C (D : ℚ))
    simp only [eval₂_add, eval₂_X_pow, eval₂_C] at hr
    have hneg : AdjoinRoot.root (X ^ 2 + C (D : ℚ)) * AdjoinRoot.root (X ^ 2 + C (D : ℚ)) =
        -(AdjoinRoot.of (X ^ 2 + C (D : ℚ)) (D : ℚ)) := by
      rw [← sq]
      exact eq_neg_of_add_eq_zero_left hr
    rw [hneg, zero_smul, add_zero, Algebra.smul_def, mul_one, map_neg, AdjoinRoot.algebraMap_eq]⟩

private lemma ppToKQ_root :
    ppToKQ D (AdjoinRoot.root (X ^ 2 + C (D : ℚ))) = QuadraticAlgebra.omega :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma pp_from_to (z : PPK D) : ppFromKQ D (ppToKQ D z) = z := by
  have h : (ppFromKQ D).comp (ppToKQ D) = AlgHom.id ℚ (PPK D) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply, ppToKQ_root]
    change QuadraticAlgebra.omega.re • (1 : PPK D) +
      QuadraticAlgebra.omega.im • AdjoinRoot.root (X ^ 2 + C (D : ℚ)) =
      AdjoinRoot.root (X ^ 2 + C (D : ℚ))
    simp only [QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im, zero_smul, one_smul, zero_add]
  exact congrArg (fun f => f z) h

private lemma pp_to_from (w : PPKQ D) : ppToKQ D (ppFromKQ D w) = w := by
  rcases w with ⟨p, q⟩
  change ppToKQ D (p • 1 + q • AdjoinRoot.root (X ^ 2 + C (D : ℚ))) = ⟨p, q⟩
  rw [map_add, map_smul, map_smul, map_one, ppToKQ_root]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private noncomputable def ppRe (z : PPK D) : ℚ := (ppToKQ D z).re
private noncomputable def ppIm (z : PPK D) : ℚ := (ppToKQ D z).im
private noncomputable def ppMk (p q : ℚ) : PPK D := ppFromKQ D ⟨p, q⟩
private noncomputable def ppConj (z : PPK D) : PPK D := ppMk D (ppRe D z) (-ppIm D z)
private noncomputable def ppNorm (z : PPK D) : ℚ := ppRe D z ^ 2 + (D : ℚ) * ppIm D z ^ 2

private lemma pp_ext {z w : PPK D} (hr : ppRe D z = ppRe D w) (hi : ppIm D z = ppIm D w) :
    z = w := by
  rw [← pp_from_to D z, ← pp_from_to D w]
  exact congrArg (ppFromKQ D) (QuadraticAlgebra.ext hr hi)

private lemma ppRe_mk (p q : ℚ) : ppRe D (ppMk D p q) = p := by
  simp [ppRe, ppMk, pp_to_from]

private lemma ppIm_mk (p q : ℚ) : ppIm D (ppMk D p q) = q := by
  simp [ppIm, ppMk, pp_to_from]

private lemma ppRe_zero : ppRe D 0 = 0 := by simp [ppRe]
private lemma ppIm_zero : ppIm D 0 = 0 := by simp [ppIm]
private lemma ppRe_one : ppRe D 1 = 1 := by simp [ppRe, QuadraticAlgebra.re_one]
private lemma ppIm_one : ppIm D 1 = 0 := by simp [ppIm, QuadraticAlgebra.im_one]

private lemma ppRe_add (z w : PPK D) : ppRe D (z + w) = ppRe D z + ppRe D w := by simp [ppRe]
private lemma ppIm_add (z w : PPK D) : ppIm D (z + w) = ppIm D z + ppIm D w := by simp [ppIm]
private lemma ppRe_sub (z w : PPK D) : ppRe D (z - w) = ppRe D z - ppRe D w := by simp [ppRe]
private lemma ppIm_sub (z w : PPK D) : ppIm D (z - w) = ppIm D z - ppIm D w := by simp [ppIm]
private lemma ppRe_neg (z : PPK D) : ppRe D (-z) = -ppRe D z := by simp [ppRe]
private lemma ppIm_neg (z : PPK D) : ppIm D (-z) = -ppIm D z := by simp [ppIm]

private lemma ppRe_mul (z w : PPK D) :
    ppRe D (z * w) = ppRe D z * ppRe D w - (D : ℚ) * ppIm D z * ppIm D w := by
  simp only [ppRe, ppIm, map_mul, QuadraticAlgebra.re_mul]; ring

private lemma ppIm_mul (z w : PPK D) :
    ppIm D (z * w) = ppRe D z * ppIm D w + ppIm D z * ppRe D w := by
  simp only [ppRe, ppIm, map_mul, QuadraticAlgebra.im_mul]; ring

private lemma ppRe_of (q : ℚ) : ppRe D (AdjoinRoot.of (X ^ 2 + C (D : ℚ)) q) = q := by
  simp only [ppRe, ppToKQ, AdjoinRoot.liftAlgHom_of]; rfl

private lemma ppIm_of (q : ℚ) : ppIm D (AdjoinRoot.of (X ^ 2 + C (D : ℚ)) q) = 0 := by
  simp only [ppIm, ppToKQ, AdjoinRoot.liftAlgHom_of]; rfl

private lemma ppRe_intCast (n : ℤ) : ppRe D (n : PPK D) = (n : ℚ) := by
  have h : AdjoinRoot.of (X ^ 2 + C (D : ℚ)) (n : ℚ) = (n : PPK D) :=
    map_intCast (AdjoinRoot.of (X ^ 2 + C (D : ℚ)) : ℚ →+* PPK D) n
  rw [← h, ppRe_of]

private lemma ppIm_intCast (n : ℤ) : ppIm D (n : PPK D) = 0 := by
  have h : AdjoinRoot.of (X ^ 2 + C (D : ℚ)) (n : ℚ) = (n : PPK D) :=
    map_intCast (AdjoinRoot.of (X ^ 2 + C (D : ℚ)) : ℚ →+* PPK D) n
  rw [← h, ppIm_of]

private lemma ppRe_natCast (n : ℕ) : ppRe D (n : PPK D) = (n : ℚ) := by
  rw [← map_natCast (AdjoinRoot.of (X ^ 2 + C (D : ℚ))) n, ppRe_of]

private lemma ppIm_natCast (n : ℕ) : ppIm D (n : PPK D) = 0 := by
  rw [← map_natCast (AdjoinRoot.of (X ^ 2 + C (D : ℚ))) n, ppIm_of]

private lemma ppRe_algRat [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (q : ℚ) :
    ppRe D (algebraMap ℚ (PPK D) q) = q := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by
    calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
          congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hd
  have hK : (q.den : PPK D) * algebraMap ℚ (PPK D) q = (q.num : PPK D) := by
    rw [← map_natCast (algebraMap ℚ (PPK D)) q.den, ← map_mul, hmul, map_intCast]
  have hre := congrArg (ppRe D) hK
  rw [ppRe_mul, ppRe_natCast, ppIm_natCast, ppRe_intCast] at hre
  exact mul_left_cancel₀ hd (by linarith)

private lemma ppIm_algRat [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (q : ℚ) :
    ppIm D (algebraMap ℚ (PPK D) q) = 0 := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by
    calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
          congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hd
  have hK : (q.den : PPK D) * algebraMap ℚ (PPK D) q = (q.num : PPK D) := by
    rw [← map_natCast (algebraMap ℚ (PPK D)) q.den, ← map_mul, hmul, map_intCast]
  have him := congrArg (ppIm D) hK
  rw [ppIm_mul, ppRe_natCast, ppIm_natCast, ppIm_intCast] at him
  exact mul_left_cancel₀ hd (by linarith)

private lemma ppRe_conj (z : PPK D) : ppRe D (ppConj D z) = ppRe D z := ppRe_mk D _ _
private lemma ppIm_conj (z : PPK D) : ppIm D (ppConj D z) = -ppIm D z := ppIm_mk D _ _

private lemma ppConj_mul (x y : PPK D) : ppConj D (x * y) = ppConj D x * ppConj D y :=
  pp_ext D (by simp only [ppRe_conj, ppRe_mul, ppIm_conj]; ring)
    (by simp only [ppIm_conj, ppIm_mul, ppRe_conj]; ring)

private lemma ppNorm_mul (z w : PPK D) : ppNorm D (z * w) = ppNorm D z * ppNorm D w := by
  simp only [ppNorm, ppRe_mul, ppIm_mul]; ring

private lemma ppNorm_nonneg (z : PPK D) : 0 ≤ ppNorm D z := by
  unfold ppNorm; positivity

private lemma ppNorm_eq_zero_iff (hD : 0 < D) (z : PPK D) : ppNorm D z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hDQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
    unfold ppNorm at h
    have hr : ppRe D z = 0 := by nlinarith [sq_nonneg (ppRe D z), sq_nonneg (ppIm D z)]
    have hi2 : ppIm D z ^ 2 = 0 := by nlinarith [sq_nonneg (ppIm D z)]
    have hi : ppIm D z = 0 := sq_eq_zero_iff.mp hi2
    exact pp_ext D (by rw [hr, ppRe_zero]) (by rw [hi, ppIm_zero])
  · rintro rfl; simp [ppNorm, ppRe_zero, ppIm_zero]

private lemma pp_conj_mul_self [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (z : PPK D) :
    ppConj D z * z = algebraMap ℚ (PPK D) (ppNorm D z) := by
  apply pp_ext D
  · rw [ppRe_mul, ppRe_conj, ppIm_conj, ppRe_algRat, ppNorm]; ring
  · rw [ppIm_mul, ppRe_conj, ppIm_conj, ppIm_algRat]; ring

private lemma pp_self_mul_conj [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (z : PPK D) :
    z * ppConj D z = algebraMap ℚ (PPK D) (ppNorm D z) := by
  rw [mul_comm, pp_conj_mul_self]

private lemma ppO_add [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (x y : 𝓞 (PPK D)) :
    ((x + y : 𝓞 (PPK D)) : PPK D) = (x : PPK D) + (y : PPK D) := rfl

private lemma ppO_sub [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (x y : 𝓞 (PPK D)) :
    ((x - y : 𝓞 (PPK D)) : PPK D) = (x : PPK D) - (y : PPK D) := rfl

private lemma ppO_mul [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (x y : 𝓞 (PPK D)) :
    ((x * y : 𝓞 (PPK D)) : PPK D) = (x : PPK D) * (y : PPK D) := rfl

private lemma ppO_intCast [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (n : ℤ) :
    ((n : 𝓞 (PPK D)) : PPK D) = (n : PPK D) := rfl

private lemma ppO_mk [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (x : PPK D) (hx : IsIntegral ℤ x) :
    ((⟨x, hx⟩ : 𝓞 (PPK D)) : PPK D) = x := rfl

private lemma pp_dvd4_iff (h3 : D % 4 = 3) (u v : ℤ) :
    4 ∣ u ^ 2 + (D : ℤ) * v ^ 2 ↔ (u - v) % 2 = 0 := by
  let ru : ℤ := u % 2
  let rv : ℤ := v % 2
  let u' : ℤ := u / 2
  let v' : ℤ := v / 2
  let d' : ℤ := (D : ℤ) / 4
  have hru : ru = 0 ∨ ru = 1 := by omega
  have hrv : rv = 0 ∨ rv = 1 := by omega
  have hu : u = 2 * u' + ru := by omega
  have hv : v = 2 * v' + rv := by omega
  have hD : (D : ℤ) = 4 * d' + 3 := by omega
  constructor
  · rintro ⟨m, hm⟩
    rcases hru with h0 | h1 <;> rcases hrv with k0 | k1
    · omega
    · rw [hu, hv, hD, h0, k1] at hm
      have : 4 * (u' ^ 2 + (4 * d' + 3) * (v' ^ 2 + v') + d') + 3 = 4 * m := by linarith
      omega
    · rw [hu, hv, hD, h1, k0] at hm
      have : 4 * (u' ^ 2 + u' + (4 * d' + 3) * v' ^ 2) + 1 = 4 * m := by linarith
      omega
    · omega
  · intro hev
    rcases hru with h0 | h1
    · have k0 : rv = 0 := by omega
      refine ⟨u' ^ 2 + (4 * d' + 3) * v' ^ 2, ?_⟩
      rw [hu, hv, hD, h0, k0]; ring
    · have k1 : rv = 1 := by omega
      refine ⟨u' ^ 2 + u' + (4 * d' + 3) * (v' ^ 2 + v') + d' + 1, ?_⟩
      rw [hu, hv, hD, h1, k1]; ring

private lemma pp_monic_quad {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (X ^ 2 + (C a * X + C b) : R[X]).Monic := by
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  rw [Polynomial.degree_X_pow]
  have h1 : (C a * X : R[X]).degree ≤ 1 := by
    calc (C a * X : R[X]).degree ≤ (C a : R[X]).degree + (X : R[X]).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
      _ = 1 := zero_add 1
  have h2 : (C b : R[X]).degree ≤ 1 := Polynomial.degree_C_le.trans (by decide)
  exact (Polynomial.degree_add_le_of_degree_le h1 h2).trans_lt (by decide)

private lemma pp_isIntegral_iff (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (z : PPK D) :
    IsIntegral ℤ z ↔ ∃ u v : ℤ, ppRe D z = (u : ℚ) / 2 ∧ ppIm D z = (v : ℚ) / 2 ∧
      (u - v) % 2 = 0 := by
  constructor
  · intro hz
    set p : ℚ := ppRe D z
    set q : ℚ := ppIm D z
    have hmp_eq : minpoly ℚ z = (minpoly ℤ z).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
    by_cases hq : q = 0
    · have hza : z = algebraMap ℚ (PPK D) p :=
        pp_ext D (by rw [ppRe_algRat]) (by rw [ppIm_algRat]; exact hq)
      have hmp1 : minpoly ℚ z = X - C p := by
        rw [hza]
        symm
        refine minpoly.unique ℚ (algebraMap ℚ (PPK D) p) (Polynomial.monic_X_sub_C p)
          (by rw [map_sub, aeval_X, aeval_C, sub_self]) (fun f hfm hf0 => ?_)
        rw [Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hfm.ne_zero]
        have hne : f.natDegree ≠ 0 := by
          intro hnd
          have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnd
          have hlc : f.coeff 0 = 1 := by
            have := hfm.leadingCoeff
            rw [hfC, Polynomial.leadingCoeff_C] at this
            exact this
          rw [hfC, hlc, map_one, map_one] at hf0
          exact one_ne_zero hf0
        exact WithBot.coe_le_coe.mpr (Nat.one_le_iff_ne_zero.mpr hne)
      have hc0 := congrArg (fun f : ℚ[X] => f.coeff 0) (hmp1.symm.trans hmp_eq)
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, coeff_map,
        eq_intCast] at hc0
      let n : ℤ := -((minpoly ℤ z).coeff 0)
      refine ⟨2 * n, 0, ?_, ?_, by omega⟩
      · have hp : p = (n : ℚ) := by push_cast [n]; linarith
        push_cast; linarith
      · simp [hq]
    · let P : ℚ[X] := X ^ 2 + (C (-2 * p) * X + C (p ^ 2 + (D : ℚ) * q ^ 2))
      have hP_monic : P.Monic := pp_monic_quad (-2 * p) (p ^ 2 + (D : ℚ) * q ^ 2)
      have hP_deg : P.degree = 2 := by
        have hlt : (C (-2 * p) * X + C (p ^ 2 + (D : ℚ) * q ^ 2) : ℚ[X]).degree <
            (X ^ 2 : ℚ[X]).degree := by
          rw [Polynomial.degree_X_pow]
          have h1 : (C (-2 * p) * X : ℚ[X]).degree ≤ 1 :=
            (Polynomial.degree_mul_le _ _).trans
              ((_root_.add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans_eq (zero_add 1))
          exact (Polynomial.degree_add_le_of_degree_le h1
            (Polynomial.degree_C_le.trans (by decide))).trans_lt (by decide)
        rw [show P = X ^ 2 + (C (-2 * p) * X + C (p ^ 2 + (D : ℚ) * q ^ 2)) from rfl,
          Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
        rfl
      have hP_root : Polynomial.aeval z P = 0 := by
        dsimp only [P]
        rw [map_add, map_add, map_pow, map_mul, aeval_X, aeval_C, aeval_C]
        apply pp_ext D
        · rw [sq z, ppRe_add, ppRe_add, ppRe_mul, ppRe_mul, ppRe_algRat, ppIm_algRat,
            ppRe_algRat, ppRe_zero]
          dsimp only [p, q]; ring
        · rw [sq z, ppIm_add, ppIm_add, ppIm_mul, ppIm_mul, ppRe_algRat, ppIm_algRat,
            ppIm_algRat, ppIm_zero]
          dsimp only [p, q]; ring
      have hP_min : ∀ h : ℚ[X], h ≠ 0 → Polynomial.aeval z h = 0 → P.degree ≤ h.degree := by
        intro h hh0 hhz
        by_contra hlt
        push Not at hlt
        rw [hP_deg] at hlt
        have hle1 : h.degree ≤ 1 := by
          rw [Polynomial.degree_eq_natDegree hh0] at hlt ⊢
          norm_cast at hlt ⊢; omega
        have heq := Polynomial.eq_X_add_C_of_degree_le_one hle1
        rw [heq, map_add, map_mul, aeval_X, aeval_C, aeval_C] at hhz
        have him := congrArg (ppIm D) hhz
        rw [ppIm_add, ppIm_mul, ppRe_algRat, ppIm_algRat, ppIm_algRat, ppIm_zero,
          zero_mul, add_zero, add_zero] at him
        have hc1 : h.coeff 1 = 0 := (_root_.mul_eq_zero.mp him).resolve_right hq
        have hre := congrArg (ppRe D) hhz
        rw [ppRe_add, ppRe_mul, ppRe_algRat, ppIm_algRat, ppRe_algRat, ppRe_zero, hc1] at hre
        have hc0 : h.coeff 0 = 0 := by linarith
        apply hh0
        rw [heq, hc1, hc0, map_zero, zero_mul, add_zero]
      have hmp2 : minpoly ℚ z = P :=
        (minpoly.unique ℚ z hP_monic hP_root (fun f hfm hfz => hP_min f hfm.ne_zero hfz)).symm
      have hc1 := congrArg (fun f : ℚ[X] => f.coeff 1) (hmp2.symm.trans hmp_eq)
      have hc0 := congrArg (fun f : ℚ[X] => f.coeff 0) (hmp2.symm.trans hmp_eq)
      simp only [P, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_map,
        eq_intCast] at hc1 hc0
      norm_num at hc1 hc0
      let u : ℤ := -((minpoly ℤ z).coeff 1)
      let m : ℤ := (minpoly ℤ z).coeff 0
      have huQ : 2 * p = (u : ℚ) := by push_cast [u]; linarith
      have hmQ : p ^ 2 + (D : ℚ) * q ^ 2 = (m : ℚ) := by dsimp only [m]; linarith
      let w : ℚ := 2 * q
      have hw_sq : (D : ℚ) * w ^ 2 = ((4 * m - u ^ 2 : ℤ) : ℚ) := by
        push_cast; dsimp only [w]
        linear_combination 4 * hmQ - (2 * p + (u : ℚ)) * huQ
      have hden_pos : (0 : ℚ) < (w.den : ℚ) := Nat.cast_pos.mpr w.pos
      have hw_eq : w = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
      rw [hw_eq] at hw_sq
      have hZ_eq : (D : ℤ) * w.num ^ 2 = (4 * m - u ^ 2) * (w.den : ℤ) ^ 2 := by
        have hQ : ((D : ℤ) * w.num ^ 2 : ℚ) = ((4 * m - u ^ 2) * (w.den : ℤ) ^ 2 : ℚ) := by
          field_simp [hden_pos.ne'] at hw_sq
          push_cast at hw_sq ⊢
          linarith
        exact_mod_cast hQ
      have hdvd_nat : w.den ^ 2 ∣ D * w.num.natAbs ^ 2 := by
        have hZ : ((w.den ^ 2 : ℕ) : ℤ) ∣ ((D * w.num.natAbs ^ 2 : ℕ) : ℤ) := by
          refine ⟨4 * m - u ^ 2, ?_⟩
          push_cast
          rw [sq_abs, hZ_eq]; ring
        exact Int.natCast_dvd_natCast.mp hZ
      have hcop : (w.den ^ 2).Coprime (w.num.natAbs ^ 2) := w.reduced.symm.pow 2 2
      have hden_dvd_D : w.den * w.den ∣ D := by
        rw [← sq]
        exact hcop.dvd_of_dvd_mul_right hdvd_nat
      have hden1 : w.den = 1 := Nat.isUnit_iff.mp (hsq w.den hden_dvd_D)
      let v : ℤ := w.num
      have hvQ : 2 * q = (v : ℚ) := by
        have : w = (v : ℚ) := by rw [hw_eq, hden1, Nat.cast_one, div_one]
        exact this
      have hsum4 : u ^ 2 + (D : ℤ) * v ^ 2 = 4 * m := by
        rw [hden1] at hZ_eq
        simp only [Nat.cast_one, one_pow, mul_one] at hZ_eq
        dsimp only [v]; linarith
      have hev : (u - v) % 2 = 0 := (pp_dvd4_iff D h3 u v).mp ⟨m, by linarith⟩
      exact ⟨u, v, by linarith, by linarith, hev⟩
  · rintro ⟨u, v, hu, hv, hev⟩
    obtain ⟨m, hm⟩ := (pp_dvd4_iff D h3 u v).mpr hev
    let P : ℤ[X] := X ^ 2 + (C (-u) * X + C m)
    refine ⟨P, pp_monic_quad (-u) m, ?_⟩
    rw [← Polynomial.aeval_def]
    dsimp only [P]
    rw [map_add, map_add, map_pow, map_mul, aeval_X, aeval_C, aeval_C]
    have hci : ∀ k : ℤ, algebraMap ℤ (PPK D) k = (k : PPK D) := fun k => eq_intCast _ k
    rw [hci, hci]
    have hmQ : (u : ℚ) ^ 2 + (D : ℚ) * (v : ℚ) ^ 2 = 4 * (m : ℚ) := by exact_mod_cast hm
    apply pp_ext D
    · rw [sq z, ppRe_add, ppRe_add, ppRe_mul, ppRe_mul, ppRe_intCast, ppIm_intCast, ppRe_intCast,
        ppRe_zero, hu, hv]
      push_cast; linear_combination -(1 / 4 : ℚ) * hmQ
    · rw [sq z, ppIm_add, ppIm_add, ppIm_mul, ppIm_mul, ppRe_intCast, ppIm_intCast, ppIm_intCast,
        ppIm_zero, hu, hv]
      push_cast; ring

private lemma pp_norm_int_of_mem_O (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (z : 𝓞 (PPK D)) :
    ∃ m : ℕ, ppNorm D (z : PPK D) = (m : ℚ) := by
  obtain ⟨u, v, hu, hv, hev⟩ := (pp_isIntegral_iff D hsq h3 (z : PPK D)).mp z.2
  obtain ⟨m, hm⟩ := (pp_dvd4_iff D h3 u v).mpr hev
  have hm_nn : 0 ≤ m := by nlinarith [sq_nonneg u, sq_nonneg v, (Nat.cast_nonneg D : (0 : ℤ) ≤ D)]
  refine ⟨m.toNat, ?_⟩
  have hm_eq : (m.toNat : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm_nn
  have hmQ : (u : ℚ) ^ 2 + (D : ℚ) * (v : ℚ) ^ 2 = 4 * (m : ℚ) := by exact_mod_cast hm
  rw [hm_eq, ppNorm, hu, hv]; linarith

private lemma pp_conj_mem_O (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (z : 𝓞 (PPK D)) :
    IsIntegral ℤ (ppConj D (z : PPK D)) := by
  obtain ⟨u, v, hu, hv, hev⟩ := (pp_isIntegral_iff D hsq h3 (z : PPK D)).mp z.2
  refine (pp_isIntegral_iff D hsq h3 _).mpr ⟨u, -v, ?_, ?_, by omega⟩
  · rw [ppRe_conj, hu]
  · rw [ppIm_conj, hv]; push_cast; ring

private lemma pp_reduced_bounds (h3 : D % 4 = 3) {a b c : ℤ} (h : IsReducedForm D a b c) :
    1 ≤ a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ 3 * a ^ 2 ≤ (D : ℤ) ∧ (b - 1) % 2 = 0 := by
  rcases h with ⟨hdisc, hba, hac, _, hbd⟩
  have hD3 : (3 : ℤ) ≤ D := by omega
  have ha0 : 0 ≤ a := (abs_nonneg b).trans hba
  have ha1 : 1 ≤ a := by
    by_contra hlt
    have hae : a = 0 := by omega
    have hbe : b = 0 := by rw [hae] at hba; exact abs_nonpos_iff.mp hba
    rw [hae, hbe] at hdisc; omega
  have hble : b ≤ a := (le_abs_self b).trans hba
  have hblb : -a ≤ b := by linarith [neg_le_abs b]
  have hblt : -a < b := by
    by_contra hge
    have hbe : b = -a := by omega
    have habs : |b| = a := by rw [hbe, abs_neg, abs_of_pos (by omega : 0 < a)]
    have hb0 : 0 ≤ b := hbd (Or.inl habs)
    omega
  have hbsq : b ^ 2 ≤ a ^ 2 := by nlinarith
  have h3a : 3 * a ^ 2 ≤ (D : ℤ) := by nlinarith
  have hodd : (b - 1) % 2 = 0 := by
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb2 with hev | hodd'
    · let b' : ℤ := b / 2
      have hb' : b = 2 * b' := by omega
      rw [hb'] at hdisc
      have : 4 * (b' ^ 2 - a * c) = -(D : ℤ) := by linarith
      omega
    · omega
  exact ⟨ha1, hac, hblt, hble, h3a, hodd⟩

private lemma pp_primitive_of_disc (hsq : Squarefree D) {a b c : ℤ}
    (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ)) : Int.gcd (Int.gcd a b) c = 1 := by
  set g : ℕ := Int.gcd (Int.gcd a b) c
  have hga : (g : ℤ) ∣ a := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans
    (Int.gcd_dvd_left a b)
  have hgb : (g : ℤ) ∣ b := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans
    (Int.gcd_dvd_right a b)
  have hgc : (g : ℤ) ∣ c := Int.gcd_dvd_right _ c
  rcases hga with ⟨a', ha'⟩; rcases hgb with ⟨b', hb'⟩; rcases hgc with ⟨c', hc'⟩
  have hgdvd : ((g * g : ℕ) : ℤ) ∣ (D : ℤ) := by
    refine ⟨4 * a' * c' - b' ^ 2, ?_⟩
    push_cast
    rw [ha', hb', hc'] at hdisc
    linarith
  exact Nat.isUnit_iff.mp (hsq g (Int.natCast_dvd_natCast.mp hgdvd))

private lemma pp_reduced_finite (h3 : D % 4 = 3) :
    {⟨a, b, c⟩ : ℤ × ℤ × ℤ | IsReducedForm D a b c}.Finite := by
  let B : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc 0 (D : ℤ) ×ˢ (Finset.Icc (-(D : ℤ)) (D : ℤ) ×ˢ Finset.Icc 0 ((D : ℤ) ^ 2 + D))
  refine B.finite_toSet.subset ?_
  rintro ⟨a, b, c⟩ h
  simp only [Set.mem_ofPred_eq] at h
  obtain ⟨ha1, hac, hblt, hble, h3a, _⟩ := pp_reduced_bounds D h3 h
  have hdisc : b ^ 2 - 4 * a * c = -(D : ℤ) := h.1
  have haD : a ≤ (D : ℤ) := by nlinarith
  have hc0 : 0 ≤ c := by omega
  have hcD : c ≤ (D : ℤ) ^ 2 + D := by nlinarith
  simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, haD⟩, ⟨by omega, by omega⟩, ⟨hc0, hcD⟩⟩

private noncomputable def ppFormIdeal (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (a b c : ℤ) (h : IsReducedForm D a b c) :
    Ideal (𝓞 (PPK D)) where
  carrier := {z : 𝓞 (PPK D) | ∃ u v : ℤ,
    (z : PPK D) = (u : PPK D) * (a : PPK D) + (v : PPK D) * ppMk D ((b : ℚ) / 2) (1 / 2)}
  add_mem' := by
    rintro z₁ z₂ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩
    refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
    rw [ppO_add, h₁, h₂]; push_cast; ring
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro r z ⟨u, v, hz⟩
    obtain ⟨ru, rv, hru, hrv, hrev⟩ := (pp_isIntegral_iff D hsq h3 (r : PPK D)).mp r.2
    obtain ⟨_, _, _, _, _, hbodd⟩ := pp_reduced_bounds D h3 h
    have hdisc : (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) = -(D : ℚ) := by exact_mod_cast h.1
    have hD_eq : (D : ℚ) = 4 * (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2 := by linarith
    let r₀ : ℤ := (ru - rv) / 2
    let r₁ : ℤ := rv
    have hru_eq : (ru : ℚ) = 2 * (r₀ : ℚ) + (r₁ : ℚ) := by
      have : ru = 2 * r₀ + r₁ := by omega
      exact_mod_cast this
    let m₁ : ℤ := (1 - b) / 2
    let m₂ : ℤ := (b + 1) / 2
    have hm₁ : (m₁ : ℚ) = (1 - (b : ℚ)) / 2 := by
      have : 2 * m₁ = 1 - b := by omega
      have hQ : 2 * (m₁ : ℚ) = 1 - (b : ℚ) := by exact_mod_cast this
      linarith
    have hm₂ : (m₂ : ℚ) = ((b : ℚ) + 1) / 2 := by
      have : 2 * m₂ = b + 1 := by omega
      have hQ : 2 * (m₂ : ℚ) = (b : ℚ) + 1 := by exact_mod_cast this
      linarith
    refine ⟨r₀ * u + r₁ * (m₁ * u - c * v), r₀ * v + r₁ * (a * u + m₂ * v), ?_⟩
    show ((r * z : 𝓞 (PPK D)) : PPK D) = _
    rw [ppO_mul, hz]
    apply pp_ext D
    · simp only [ppRe_add, ppRe_mul, ppIm_add, ppIm_mul, ppRe_intCast, ppIm_intCast,
        ppRe_mk, ppIm_mk, hru, hrv]
      push_cast
      rw [hru_eq, hm₁, hm₂, hD_eq]; ring
    · simp only [ppIm_add, ppIm_mul, ppRe_add, ppRe_mul, ppRe_intCast, ppIm_intCast,
        ppRe_mk, ppIm_mk, hru, hrv]
      push_cast
      rw [hru_eq, hm₂]; ring

private lemma ppFormIdeal_ne_zero (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (a b c : ℤ) (h : IsReducedForm D a b c) :
    ppFormIdeal D hsq h3 a b c h ≠ 0 := by
  obtain ⟨ha1, _, _, _, _, _⟩ := pp_reduced_bounds D h3 h
  intro h0
  have ha_mem : (a : 𝓞 (PPK D)) ∈ ppFormIdeal D hsq h3 a b c h := ⟨1, 0, by simp⟩
  rw [h0, Ideal.zero_eq_bot, Submodule.mem_bot] at ha_mem
  have haK : (a : PPK D) = 0 := congrArg Subtype.val ha_mem
  have haQ : (a : ℚ) = 0 := by rw [← ppRe_intCast D a, haK, ppRe_zero]
  have : a = 0 := by exact_mod_cast haQ
  omega

private lemma pp_mk0_eq_iff (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] (I J : (Ideal (𝓞 (PPK D)))⁰) :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔
      ∃ t : PPK D, t ≠ 0 ∧ ∀ w : PPK D,
        (∃ i ∈ (I : Ideal (𝓞 (PPK D))), t * (i : PPK D) = w) ↔
        (∃ j ∈ (J : Ideal (𝓞 (PPK D))), (j : PPK D) = w) := by
  rw [ClassGroup.mk0_eq_mk0_iff]
  constructor
  · rintro ⟨x, y, hx, hy, heq⟩
    have hxK : (x : PPK D) ≠ 0 := fun h => hx (Subtype.ext h)
    have hyK : (y : PPK D) ≠ 0 := fun h => hy (Subtype.ext h)
    refine ⟨(x : PPK D) / (y : PPK D), div_ne_zero hxK hyK, fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi, rfl⟩
      have hxi : x * i ∈ Ideal.span {y} * (J : Ideal (𝓞 (PPK D))) := by
        rw [← heq]
        exact Ideal.mem_span_singleton_mul.mpr ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hxy⟩ := Ideal.mem_span_singleton_mul.mp hxi
      refine ⟨j, hj, ?_⟩
      have hK : (y : PPK D) * (j : PPK D) = (x : PPK D) * (i : PPK D) := by
        rw [← ppO_mul D y j, ← ppO_mul D x i]
        exact congrArg (fun u : 𝓞 (PPK D) => (u : PPK D)) hxy
      rw [div_mul_eq_mul_div, ← hK, mul_div_cancel_left₀ _ hyK]
    · rintro ⟨j, hj, rfl⟩
      have hyj : y * j ∈ Ideal.span {x} * (I : Ideal (𝓞 (PPK D))) := by
        rw [heq]
        exact Ideal.mem_span_singleton_mul.mpr ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hxy⟩ := Ideal.mem_span_singleton_mul.mp hyj
      refine ⟨i, hi, ?_⟩
      have hK : (x : PPK D) * (i : PPK D) = (y : PPK D) * (j : PPK D) := by
        rw [← ppO_mul D x i, ← ppO_mul D y j]
        exact congrArg (fun u : 𝓞 (PPK D) => (u : PPK D)) hxy
      rw [div_mul_eq_mul_div, hK, mul_div_cancel_left₀ _ hyK]
  · rintro ⟨t, ht0, hiff⟩
    set p : ℚ := ppRe D t
    set q : ℚ := ppIm D t
    let d : ℕ := p.den * q.den
    have hd_pos : 0 < d := Nat.mul_pos p.pos q.pos
    have hdp : (d : ℚ) * p = (p.num : ℚ) * (q.den : ℚ) := by
      have hp_den : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
      have hp_mul : (p.den : ℚ) * p = (p.num : ℚ) := by
        calc (p.den : ℚ) * p = (p.den : ℚ) * ((p.num : ℚ) / (p.den : ℚ)) :=
              congrArg ((p.den : ℚ) * ·) (Rat.num_div_den p).symm
          _ = (p.num : ℚ) := mul_div_cancel₀ _ hp_den
      dsimp only [d]; push_cast
      calc (p.den : ℚ) * (q.den : ℚ) * p = ((p.den : ℚ) * p) * (q.den : ℚ) := by ring
        _ = (p.num : ℚ) * (q.den : ℚ) := by rw [hp_mul]
    have hdq : (d : ℚ) * q = (p.den : ℚ) * (q.num : ℚ) := by
      have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hq_mul : (q.den : ℚ) * q = (q.num : ℚ) := by
        calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
              congrArg ((q.den : ℚ) * ·) (Rat.num_div_den q).symm
          _ = (q.num : ℚ) := mul_div_cancel₀ _ hq_den
      dsimp only [d]; push_cast
      calc (p.den : ℚ) * (q.den : ℚ) * q = (p.den : ℚ) * ((q.den : ℚ) * q) := by ring
        _ = (p.den : ℚ) * (q.num : ℚ) := by rw [hq_mul]
    have hdt_int : IsIntegral ℤ ((d : PPK D) * t) := by
      refine (pp_isIntegral_iff D hsq h3 _).mpr
        ⟨2 * (p.num * (q.den : ℤ)), 2 * ((p.den : ℤ) * q.num), ?_, ?_, by omega⟩
      · rw [ppRe_mul, ppRe_natCast, ppIm_natCast]; push_cast; linarith [hdp]
      · rw [ppIm_mul, ppRe_natCast, ppIm_natCast]; push_cast; linarith [hdq]
    let x : 𝓞 (PPK D) := ⟨(d : PPK D) * t, hdt_int⟩
    let y : 𝓞 (PPK D) := (d : 𝓞 (PPK D))
    have hdK : (d : PPK D) ≠ 0 := by
      intro h0
      have : (d : ℚ) = 0 := by rw [← ppRe_natCast D d, h0, ppRe_zero]
      exact (Nat.cast_pos.mpr hd_pos).ne' this
    have hx0 : x ≠ 0 := fun h => mul_ne_zero hdK ht0 (congrArg Subtype.val h)
    have hy0 : y ≠ 0 := fun h => hdK (congrArg Subtype.val h)
    refine ⟨x, y, hx0, hy0, ?_⟩
    ext z
    simp only [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hjeq⟩ := (hiff (t * (i : PPK D))).mp ⟨i, hi, rfl⟩
      refine ⟨j, hj, Subtype.ext ?_⟩
      show (d : PPK D) * (j : PPK D) = (d : PPK D) * t * (i : PPK D)
      rw [mul_assoc, hjeq]
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hieq⟩ := (hiff (j : PPK D)).mpr ⟨j, hj, rfl⟩
      refine ⟨i, hi, Subtype.ext ?_⟩
      show (d : PPK D) * t * (i : PPK D) = (d : PPK D) * (j : PPK D)
      rw [mul_assoc, hieq]

private lemma pp_reduced_form_ge_a (h3 : D % 4 = 3) {a b c : ℤ} (h : IsReducedForm D a b c)
    (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) : a ≤ a * u ^ 2 + b * u * v + c * v ^ 2 := by
  obtain ⟨ha1, hac, hblt, hble, _, _⟩ := pp_reduced_bounds D h3 h
  have hba : |b| ≤ a := h.2.1
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
    have hu2 : 1 ≤ u ^ 2 := by nlinarith [abs_pos.mpr hu, sq_abs u]
    nlinarith
  · by_cases hu : u = 0
    · subst hu
      have hv2 : 1 ≤ v ^ 2 := by nlinarith [abs_pos.mpr hv, sq_abs v]
      nlinarith
    · have hu1 : 1 ≤ |u| := Int.one_le_abs hu
      have hv1 : 1 ≤ |v| := Int.one_le_abs hv
      have hprod : 1 ≤ |u| * |v| := by nlinarith
      have hbuv : -(|b| * |u| * |v|) ≤ b * u * v := by
        have := neg_abs_le (b * u * v)
        rw [abs_mul, abs_mul] at this
        exact this
      have hid : a * |u| ^ 2 - |b| * |u| * |v| + c * |v| ^ 2 =
          a * (|u| - |v|) ^ 2 + (a - |b|) * (|u| * |v|) + a * (|u| * |v|) + (c - a) * |v| ^ 2 := by
        ring
      rw [← sq_abs u, ← sq_abs v]
      nlinarith [sq_nonneg (|u| - |v|),
        mul_nonneg (sub_nonneg.mpr hba) (by omega : 0 ≤ |u| * |v|),
        mul_nonneg (sub_nonneg.mpr hac) (sq_nonneg |v|)]

private lemma pp_reduced_form_eq_a (h3 : D % 4 = 3) {a b c : ℤ} (h : IsReducedForm D a b c)
    (u v : ℤ) (heq : a * u ^ 2 + b * u * v + c * v ^ 2 = a) :
    (v = 0 ∧ u ^ 2 = 1) ∨ (u = 0 ∧ v ^ 2 = 1 ∧ a = c) ∨ (a = b ∧ a = c) := by
  obtain ⟨ha1, hac, hblt, hble, _, _⟩ := pp_reduced_bounds D h3 h
  have hba : |b| ≤ a := h.2.1
  by_cases hv : v = 0
  · left; refine ⟨hv, ?_⟩; subst hv; nlinarith
  · by_cases hu : u = 0
    · right; left
      subst hu
      have hv2 : 1 ≤ v ^ 2 := by nlinarith [Int.one_le_abs hv, sq_abs v]
      exact ⟨rfl, by nlinarith, by nlinarith⟩
    · right; right
      have hu1 : 1 ≤ |u| := Int.one_le_abs hu
      have hv1 : 1 ≤ |v| := Int.one_le_abs hv
      have hbuv : -(|b| * |u| * |v|) ≤ b * u * v := by
        have := neg_abs_le (b * u * v)
        rw [abs_mul, abs_mul] at this; exact this
      have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      have hprod : 1 ≤ |u| * |v| := by nlinarith
      have hsum : a * (|u| - |v|) ^ 2 + (a - |b|) * (|u| * |v|) + a * (|u| * |v|) +
          (c - a) * |v| ^ 2 ≤ a := by nlinarith
      have habs_eq : |b| = a := by
        nlinarith [sq_nonneg (|u| - |v|), mul_nonneg (sub_nonneg.mpr hac) (sq_nonneg |v|)]
      have hac_eq : c = a := by
        nlinarith [sq_nonneg (|u| - |v|), mul_nonneg (sub_nonneg.mpr hba) (by omega : 0 ≤ |u| * |v|)]
      have hb0 : 0 ≤ b := h.2.2.2.2 (Or.inl habs_eq)
      have hbe : b = a := by rwa [abs_of_nonneg hb0] at habs_eq
      exact ⟨hbe.symm, hac_eq.symm⟩

private lemma pp_lattice_norm {a b c : ℤ} (hdisc : b ^ 2 - 4 * a * c = -(D : ℤ))
    (ha : (a : ℚ) ≠ 0) (u v : ℤ) :
    ppNorm D ((u : PPK D) + (v : PPK D) * ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a))) =
      ((a * u ^ 2 + b * u * v + c * v ^ 2 : ℤ) : ℚ) / (a : ℚ) := by
  have hdQ : (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) = -(D : ℚ) := by exact_mod_cast hdisc
  have hD_eq : (D : ℚ) = 4 * (a : ℚ) * (c : ℚ) - (b : ℚ) ^ 2 := by linarith
  simp only [ppNorm, ppRe_add, ppRe_mul, ppIm_add, ppIm_mul, ppRe_intCast, ppIm_intCast,
    ppRe_mk, ppIm_mk]
  push_cast
  rw [hD_eq]; field_simp [ha]; ring

private noncomputable def ppPhi (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] :
    ↥{⟨a, b, c⟩ : ℤ × ℤ × ℤ | IsReducedForm D a b c} → ClassGroup (𝓞 (PPK D)) :=
  fun ⟨⟨a, b, c⟩, h⟩ =>
    ClassGroup.mk0 ⟨ppFormIdeal D hsq h3 a b c h,
      mem_nonZeroDivisors_iff_ne_zero.mpr (ppFormIdeal_ne_zero D hsq h3 a b c h)⟩

private lemma pp_lat_mem (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))]
    (a b c : ℤ) (h : IsReducedForm D a b c) (w : PPK D) :
    (∃ i ∈ ppFormIdeal D hsq h3 a b c h, (i : PPK D) / (a : PPK D) = w) ↔
    ∃ u v : ℤ, w = (u : PPK D) + (v : PPK D) * ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a)) := by
  obtain ⟨ha1, _, _, _, _, hbodd⟩ := pp_reduced_bounds D h3 h
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have haK : (a : PPK D) ≠ 0 := fun h0 => haQ (by rw [← ppRe_intCast D a, h0, ppRe_zero])
  have htau : ppMk D ((b : ℚ) / 2) (1 / 2) / (a : PPK D) =
      ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a)) := by
    apply (div_eq_iff haK).mpr
    apply pp_ext D
    · rw [ppRe_mul, ppRe_mk, ppIm_mk, ppRe_intCast, ppIm_intCast, ppRe_mk]
      field_simp [haQ]; ring
    · rw [ppIm_mul, ppRe_mk, ppIm_mk, ppRe_intCast, ppIm_intCast, ppIm_mk]
      field_simp [haQ]; ring
  constructor
  · rintro ⟨i, ⟨u, v, hi⟩, rfl⟩
    refine ⟨u, v, ?_⟩
    rw [hi, add_div, mul_div_cancel_right₀ _ haK, mul_div_assoc, htau]
  · rintro ⟨u, v, rfl⟩
    have hβ_int : IsIntegral ℤ (ppMk D ((b : ℚ) / 2) (1 / 2)) :=
      (pp_isIntegral_iff D hsq h3 _).mpr ⟨b, 1, ppRe_mk D _ _, ppIm_mk D _ _, hbodd⟩
    let β : 𝓞 (PPK D) := ⟨ppMk D ((b : ℚ) / 2) (1 / 2), hβ_int⟩
    let z : 𝓞 (PPK D) := (u : 𝓞 (PPK D)) * (a : 𝓞 (PPK D)) + (v : 𝓞 (PPK D)) * β
    have hz_val : (z : PPK D) = (u : PPK D) * (a : PPK D) +
        (v : PPK D) * ppMk D ((b : ℚ) / 2) (1 / 2) := rfl
    refine ⟨z, ⟨u, v, hz_val⟩, ?_⟩
    rw [hz_val, add_div, mul_div_cancel_right₀ _ haK, mul_div_assoc, htau]

private lemma pp_phi_injective (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] :
    Function.Injective (ppPhi D hsq h3) := by
  rintro ⟨⟨a₁, b₁, c₁⟩, h₁⟩ ⟨⟨a₂, b₂, c₂⟩, h₂⟩ heq
  obtain ⟨ha₁_1, _, hb₁_lt, hb₁_le, _, hb₁_odd⟩ := pp_reduced_bounds D h3 h₁
  obtain ⟨ha₂_1, _, hb₂_lt, hb₂_le, _, _⟩ := pp_reduced_bounds D h3 h₂
  have ha₁Q : (a₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have ha₂Q : (a₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have ha₁K : (a₁ : PPK D) ≠ 0 := fun h0 => ha₁Q (by rw [← ppRe_intCast D a₁, h0, ppRe_zero])
  have ha₂K : (a₂ : PPK D) ≠ 0 := fun h0 => ha₂Q (by rw [← ppRe_intCast D a₂, h0, ppRe_zero])
  obtain ⟨t, ht0, htiff⟩ := (pp_mk0_eq_iff D hsq h3 _ _).mp heq
  let τ₁ : PPK D := ppMk D ((b₁ : ℚ) / (2 * a₁)) (1 / (2 * a₁))
  let τ₂ : PPK D := ppMk D ((b₂ : ℚ) / (2 * a₂)) (1 / (2 * a₂))
  let s : PPK D := t * (a₁ : PPK D) / (a₂ : PPK D)
  have hs0 : s ≠ 0 := div_ne_zero (mul_ne_zero ht0 ha₁K) ha₂K
  have hs_iff : ∀ w : PPK D,
      (∃ u v : ℤ, s * ((u : PPK D) + (v : PPK D) * τ₁) = w) ↔
      (∃ u v : ℤ, (u : PPK D) + (v : PPK D) * τ₂ = w) := by
    intro w
    constructor
    · rintro ⟨u, v, rfl⟩
      obtain ⟨i, hi, hieq⟩ := (pp_lat_mem D hsq h3 a₁ b₁ c₁ h₁
        ((u : PPK D) + (v : PPK D) * τ₁)).mpr ⟨u, v, rfl⟩
      obtain ⟨j, hj, hjeq⟩ := (htiff (t * (i : PPK D))).mp ⟨i, hi, rfl⟩
      obtain ⟨u', v', hu'⟩ := (pp_lat_mem D hsq h3 a₂ b₂ c₂ h₂
        ((j : PPK D) / (a₂ : PPK D))).mp ⟨j, hj, rfl⟩
      refine ⟨u', v', ?_⟩
      rw [← hu', hjeq, ← hieq]
      dsimp only [s]
      calc (t * (i : PPK D)) / (a₂ : PPK D)
          = (t * ((a₁ : PPK D) * ((i : PPK D) / (a₁ : PPK D)))) / (a₂ : PPK D) := by
              rw [mul_div_cancel₀ _ ha₁K]
        _ = t * (a₁ : PPK D) / (a₂ : PPK D) * ((i : PPK D) / (a₁ : PPK D)) := by ring
    · rintro ⟨u', v', rfl⟩
      obtain ⟨j, hj, hjeq⟩ := (pp_lat_mem D hsq h3 a₂ b₂ c₂ h₂
        ((u' : PPK D) + (v' : PPK D) * τ₂)).mpr ⟨u', v', rfl⟩
      obtain ⟨i, hi, hieq⟩ := (htiff (j : PPK D)).mpr ⟨j, hj, rfl⟩
      obtain ⟨u, v, hu⟩ := (pp_lat_mem D hsq h3 a₁ b₁ c₁ h₁
        ((i : PPK D) / (a₁ : PPK D))).mp ⟨i, hi, rfl⟩
      refine ⟨u, v, ?_⟩
      rw [← hu, ← hjeq, ← hieq]
      dsimp only [s]
      calc t * (a₁ : PPK D) / (a₂ : PPK D) * ((i : PPK D) / (a₁ : PPK D))
          = (t * ((a₁ : PPK D) * ((i : PPK D) / (a₁ : PPK D)))) / (a₂ : PPK D) := by ring
        _ = (t * (i : PPK D)) / (a₂ : PPK D) := by rw [mul_div_cancel₀ _ ha₁K]
  obtain ⟨u₁, v₁, hs_eq⟩ := (hs_iff s).mp ⟨1, 0, by simp⟩
  obtain ⟨u₂, v₂, hst_eq⟩ := (hs_iff (s * τ₁)).mp ⟨0, 1, by simp⟩
  obtain ⟨u₁', v₁', h1_eq⟩ := (hs_iff 1).mpr ⟨1, 0, by simp⟩
  obtain ⟨u₂', v₂', ht2_eq⟩ := (hs_iff τ₂).mpr ⟨0, 1, by simp⟩
  have hnorm_ge1 : ∀ (a b c : ℤ) (h : IsReducedForm D a b c) (u v : ℤ),
      u ≠ 0 ∨ v ≠ 0 →
      1 ≤ ppNorm D ((u : PPK D) + (v : PPK D) * ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a))) := by
    intro a b c h u v huv
    obtain ⟨ha1, _, _, _, _, _⟩ := pp_reduced_bounds D h3 h
    have haQp : (0 : ℚ) < (a : ℚ) := Int.cast_pos.mpr (by omega)
    rw [pp_lattice_norm D h.1 haQp.ne' u v, one_le_div haQp]
    exact_mod_cast pp_reduced_form_ge_a D h3 h u v huv
  have huv₁ : u₁ ≠ 0 ∨ v₁ ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2] at hs_eq; simp at hs_eq; exact hs0 hs_eq.symm
  have huv₁' : u₁' ≠ 0 ∨ v₁' ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2] at h1_eq; simp at h1_eq
  have hNs_ge : 1 ≤ ppNorm D s := hs_eq ▸ hnorm_ge1 a₂ b₂ c₂ h₂ u₁ v₁ huv₁
  have hNs_le : ppNorm D s ≤ 1 := by
    have h1 := congrArg (ppNorm D) h1_eq
    rw [ppNorm_mul] at h1
    have hN1 : ppNorm D 1 = 1 := by simp [ppNorm, ppRe_one, ppIm_one]
    have hge := hnorm_ge1 a₁ b₁ c₁ h₁ u₁' v₁' huv₁'
    nlinarith [ppNorm_nonneg D s]
  have hNs1 : ppNorm D s = 1 := le_antisymm hNs_le hNs_ge
  have hcov_im : ∀ (a b : ℤ) (ha : (a : ℚ) ≠ 0) (x₁ y₁ x₂ y₂ : ℤ),
      ppIm D (ppConj D ((x₁ : PPK D) + (y₁ : PPK D) * ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a))) *
        ((x₂ : PPK D) + (y₂ : PPK D) * ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a)))) =
        ((x₁ * y₂ - y₁ * x₂ : ℤ) : ℚ) / (2 * (a : ℚ)) := by
    intro a b ha x₁ y₁ x₂ y₂
    simp only [ppIm_mul, ppRe_conj, ppIm_conj, ppRe_add, ppRe_mul, ppIm_add,
      ppRe_intCast, ppIm_intCast, ppRe_mk, ppIm_mk]
    push_cast; field_simp [ha]; ring
  have hdet1 : a₂ = (u₁ * v₂ - v₁ * u₂) * a₁ := by
    have h1 : ppConj D s * (s * τ₁) = τ₁ := by
      rw [← mul_assoc, pp_conj_mul_self, hNs1, map_one, one_mul]
    have him := congrArg (ppIm D) h1
    rw [← hst_eq, ← hs_eq, hcov_im a₂ b₂ ha₂Q u₁ v₁ u₂ v₂] at him
    have hτ₁_im : ppIm D τ₁ = 1 / (2 * (a₁ : ℚ)) := ppIm_mk D _ _
    rw [hτ₁_im] at him
    have hQ : (a₂ : ℚ) = ((u₁ * v₂ - v₁ * u₂ : ℤ) : ℚ) * (a₁ : ℚ) := by
      field_simp [ha₁Q, ha₂Q] at him; linarith
    exact_mod_cast hQ
  have hdet2 : a₁ = (u₁' * v₂' - v₁' * u₂') * a₂ := by
    have h1 : ppConj D (s * ((u₁' : PPK D) + (v₁' : PPK D) * τ₁)) *
        (s * ((u₂' : PPK D) + (v₂' : PPK D) * τ₁)) = τ₂ := by
      rw [h1_eq, ht2_eq]
      have : ppConj D 1 = 1 := pp_ext D (by rw [ppRe_conj, ppRe_one])
        (by rw [ppIm_conj, ppIm_one, neg_zero])
      rw [this, one_mul]
    rw [ppConj_mul] at h1
    have h2 : ppConj D ((u₁' : PPK D) + (v₁' : PPK D) * τ₁) *
        ((u₂' : PPK D) + (v₂' : PPK D) * τ₁) = τ₂ := by
      have : ppConj D s * s = 1 := by rw [pp_conj_mul_self, hNs1, map_one]
      calc ppConj D ((u₁' : PPK D) + (v₁' : PPK D) * τ₁) *
            ((u₂' : PPK D) + (v₂' : PPK D) * τ₁)
          = (ppConj D s * s) * (ppConj D ((u₁' : PPK D) + (v₁' : PPK D) * τ₁) *
              ((u₂' : PPK D) + (v₂' : PPK D) * τ₁)) := by rw [this, one_mul]
        _ = ppConj D s * ppConj D ((u₁' : PPK D) + (v₁' : PPK D) * τ₁) *
              (s * ((u₂' : PPK D) + (v₂' : PPK D) * τ₁)) := by ring
        _ = τ₂ := h1
    have him := congrArg (ppIm D) h2
    rw [hcov_im a₁ b₁ ha₁Q u₁' v₁' u₂' v₂',
      show ppIm D τ₂ = 1 / (2 * (a₂ : ℚ)) from ppIm_mk D _ _] at him
    have hQ : (a₁ : ℚ) = ((u₁' * v₂' - v₁' * u₂' : ℤ) : ℚ) * (a₂ : ℚ) := by
      field_simp [ha₁Q, ha₂Q] at him; linarith
    exact_mod_cast hQ
  have ha_eq : a₁ = a₂ := by
    have hd1 : a₁ ∣ a₂ := ⟨u₁ * v₂ - v₁ * u₂, by linarith⟩
    have hd2 : a₂ ∣ a₁ := ⟨u₁' * v₂' - v₁' * u₂', by linarith⟩
    exact Int.dvd_antisymm (by omega) (by omega) hd1 hd2
  have hdet_one : u₁ * v₂ - v₁ * u₂ = 1 := by nlinarith only [hdet1, ha_eq, ha₁_1]
  have hform_eq : a₂ * u₁ ^ 2 + b₂ * u₁ * v₁ + c₂ * v₁ ^ 2 = a₂ := by
    have h1 : ppNorm D ((u₁ : PPK D) + (v₁ : PPK D) * τ₂) = 1 := hs_eq.symm ▸ hNs1
    rw [pp_lattice_norm D h₂.1 ha₂Q u₁ v₁, div_eq_one_iff_eq ha₂Q] at h1
    exact_mod_cast h1
  have hbc_of_b : b₁ = b₂ → c₁ = c₂ := fun hb => by
    have d1 := h₁.1; have d2 := h₂.1; rw [ha_eq, hb] at d1; nlinarith only [d1, d2, ha₂_1]
  have hcases := pp_reduced_form_eq_a D h3 h₂ u₁ v₁ hform_eq
  rcases hcases with ⟨hv0, hu2⟩ | ⟨hu0, hv2, hac2⟩ | ⟨hab2, hac2⟩
  · have hb_eq : b₁ = b₂ := by
      have hu_cases : u₁ = 1 ∨ u₁ = -1 := sq_eq_one_iff.mp hu2
      have hv2_eq : v₂ = u₁ := by
        rw [hv0] at hdet_one
        rcases hu_cases with rfl | rfl <;> omega
      have hs_u : s = (u₁ : PPK D) := by rw [← hs_eq, hv0]; simp
      have hre := congrArg (ppRe D) hst_eq
      rw [hs_u] at hre
      simp only [ppRe_add, ppRe_mul, ppRe_intCast, ppIm_intCast, ppRe_mk, ppIm_mk, τ₁, τ₂] at hre
      have hQ : (u₁ : ℚ) * (b₁ : ℚ) = 2 * (a₂ : ℚ) * (u₂ : ℚ) + (v₂ : ℚ) * (b₂ : ℚ) := by
        have h2a : (2 : ℚ) * (a₂ : ℚ) ≠ 0 := mul_ne_zero two_ne_zero ha₂Q
        rw [ha_eq] at hre
        apply (div_left_inj' h2a).mp
        have h0 := sub_eq_zero.mpr hre.symm
        apply sub_eq_zero.mp
        rw [← h0]; field_simp [ha₂Q]; ring
      have hZ : u₁ * b₁ = 2 * a₂ * u₂ + v₂ * b₂ := by exact_mod_cast hQ
      have hZ2 : b₁ = b₂ + 2 * a₂ * (u₁ * u₂) := by
        rcases hu_cases with rfl | rfl <;> rw [hv2_eq] at hZ <;> linarith
      have hm_gt : -1 < u₁ * u₂ := by nlinarith only [hZ2, hb₁_lt, hb₂_le, ha_eq, ha₂_1]
      have hm_lt : u₁ * u₂ < 1 := by nlinarith only [hZ2, hb₁_le, hb₂_lt, ha_eq, ha₂_1]
      have hm0 : u₁ * u₂ = 0 := by omega
      rw [hm0, mul_zero, add_zero] at hZ2; exact hZ2
    exact Subtype.ext (Prod.ext ha_eq (Prod.ext hb_eq (hbc_of_b hb_eq)))
  · have hb₂_nn : 0 ≤ b₂ := h₂.2.2.2.2 (Or.inr hac2)
    have hv_cases : v₁ = 1 ∨ v₁ = -1 := sq_eq_one_iff.mp hv2
    have hu2_eq : u₂ = -v₁ := by
      rw [hu0] at hdet_one
      rcases hv_cases with rfl | rfl <;> omega
    have h1 : ppConj D s * (s * τ₁) = τ₁ := by
      rw [← mul_assoc, pp_conj_mul_self, hNs1, map_one, one_mul]
    have hre := congrArg (ppRe D) h1
    rw [← hst_eq, ← hs_eq, hu0, hu2_eq] at hre
    have hd2Q : (b₂ : ℚ) ^ 2 + (D : ℚ) = 4 * (a₂ : ℚ) ^ 2 := by
      have := h₂.1; rw [← hac2] at this
      exact_mod_cast (show b₂ ^ 2 + (D : ℤ) = 4 * a₂ ^ 2 by linarith)
    have hD_eq : (D : ℚ) = 4 * (a₂ : ℚ) ^ 2 - (b₂ : ℚ) ^ 2 := by linarith
    simp only [ppRe_mul, ppRe_conj, ppIm_conj, ppRe_add, ppIm_add, ppIm_mul,
      ppRe_intCast, ppIm_intCast, ppRe_mk, ppIm_mk, τ₁, τ₂] at hre
    push_cast at hre
    rw [ha_eq] at hre
    have hQ : (b₁ : ℚ) = -((v₁ : ℚ) ^ 2) * (b₂ : ℚ) + 2 * (a₂ : ℚ) * ((v₁ : ℚ) * (v₂ : ℚ)) := by
      have h2a : (2 : ℚ) * (a₂ : ℚ) ≠ 0 := mul_ne_zero two_ne_zero ha₂Q
      apply (div_left_inj' h2a).mp
      rw [← hre, hD_eq]; field_simp [ha₂Q]; ring
    have hZ : b₁ = -b₂ + 2 * a₂ * (v₁ * v₂) := by
      have : b₁ = -(v₁ ^ 2) * b₂ + 2 * a₂ * (v₁ * v₂) := by exact_mod_cast hQ
      rw [hv2] at this; linarith
    have hm_cases : v₁ * v₂ = 0 ∨ v₁ * v₂ = 1 := by
      have : -1 < v₁ * v₂ := by nlinarith only [hZ, hb₁_lt, hb₂_nn, ha_eq, ha₂_1]
      have : v₁ * v₂ < 2 := by nlinarith only [hZ, hb₁_le, hb₂_le, ha_eq, ha₂_1]
      omega
    have hb_eq : b₁ = b₂ := by
      rcases hm_cases with hm0 | hm1
      · have hb_neg : b₁ = -b₂ := by rw [hm0] at hZ; linarith
        have hc1_eq : c₁ = a₁ := by
          have d1 := h₁.1; have d2 := h₂.1
          rw [ha_eq, hb_neg] at d1; rw [← hac2] at d2; nlinarith only [d1, d2, ha_eq, ha₂_1]
        have hb₁_nn : 0 ≤ b₁ := h₁.2.2.2.2 (Or.inr hc1_eq.symm)
        omega
      · rw [hm1] at hZ; omega
    exact Subtype.ext (Prod.ext ha_eq (Prod.ext hb_eq (hbc_of_b hb_eq)))
  · have hD3a : (D : ℤ) = 3 * a₂ ^ 2 := by
      have := h₂.1; rw [← hab2, ← hac2] at this; linarith
    have ha2_dvd : a₂.natAbs * a₂.natAbs ∣ D := by
      have : ((a₂.natAbs * a₂.natAbs : ℕ) : ℤ) ∣ (D : ℤ) := by
        refine ⟨3, ?_⟩; push_cast
        rw [← sq, sq_abs]; linarith
      exact Int.natCast_dvd_natCast.mp this
    have ha2_1 : a₂ = 1 := by
      have h1 : a₂.natAbs = 1 := Nat.isUnit_iff.mp (hsq a₂.natAbs ha2_dvd)
      omega
    have hb_eq : b₁ = b₂ := by omega
    exact Subtype.ext (Prod.ext ha_eq (Prod.ext hb_eq (hbc_of_b hb_eq)))

private lemma pp_phi_surjective (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] :
    Function.Surjective (ppPhi D hsq h3) := by
  classical
  have hD_pos : 0 < D := by omega
  intro C
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  have hI_ne : (I : Ideal (𝓞 (PPK D))) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have hNset_ne : {m : ℕ | 0 < m ∧ ∃ z ∈ (I : Ideal (𝓞 (PPK D))),
      ppNorm D (z : PPK D) = (m : ℚ)}.Nonempty := by
    obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ (I : Ideal (𝓞 (PPK D))), z ≠ 0 := by
      by_contra hall; push Not at hall
      apply hI_ne; ext z; simp only [Ideal.zero_eq_bot, Submodule.mem_bot]
      exact ⟨hall z, fun h => h.symm ▸ (I : Ideal (𝓞 (PPK D))).zero_mem⟩
    obtain ⟨m, hm⟩ := pp_norm_int_of_mem_O D hsq h3 z
    have hm0 : 0 < m := by
      by_contra hle; have hm' : m = 0 := by omega
      rw [hm', Nat.cast_zero] at hm
      exact hz0 (Subtype.ext ((ppNorm_eq_zero_iff D hD_pos _).mp hm))
    exact ⟨m, hm0, z, hzI, hm⟩
  let n₁ : ℕ := Nat.find hNset_ne
  obtain ⟨hn₁_pos, z₁, hz₁I, hz₁N⟩ := Nat.find_spec hNset_ne
  have hz₁_min : ∀ z ∈ (I : Ideal (𝓞 (PPK D))), z ≠ 0 → (n₁ : ℚ) ≤ ppNorm D (z : PPK D) := by
    intro z hzI hz0
    obtain ⟨m, hm⟩ := pp_norm_int_of_mem_O D hsq h3 z
    have hm0 : 0 < m := by
      by_contra hle; have hm' : m = 0 := by omega
      rw [hm', Nat.cast_zero] at hm
      exact hz0 (Subtype.ext ((ppNorm_eq_zero_iff D hD_pos _).mp hm))
    have hle : n₁ ≤ m := Nat.find_min' hNset_ne ⟨hm0, z, hzI, hm⟩
    rw [hm]; exact_mod_cast hle
  have hz₁K : (z₁ : PPK D) ≠ 0 := fun h0 => by
    rw [h0, (ppNorm_eq_zero_iff D hD_pos 0).mpr rfl] at hz₁N
    exact (Nat.cast_pos.mpr hn₁_pos).ne hz₁N
  let L : Set (PPK D) :=
    {w : PPK D | ∃ z ∈ (I : Ideal (𝓞 (PPK D))), (z : PPK D) / (z₁ : PPK D) = w}
  have h1L : (1 : PPK D) ∈ L := ⟨z₁, hz₁I, div_self hz₁K⟩
  have hL_add : ∀ w₁ ∈ L, ∀ w₂ ∈ L, w₁ + w₂ ∈ L := by
    rintro w₁ ⟨i₁, hi₁, rfl⟩ w₂ ⟨i₂, hi₂, rfl⟩
    exact ⟨i₁ + i₂, (I : Ideal (𝓞 (PPK D))).add_mem hi₁ hi₂, by rw [ppO_add, add_div]⟩
  have hL_sub : ∀ w₁ ∈ L, ∀ w₂ ∈ L, w₁ - w₂ ∈ L := by
    rintro w₁ ⟨i₁, hi₁, rfl⟩ w₂ ⟨i₂, hi₂, rfl⟩
    exact ⟨i₁ - i₂, (I : Ideal (𝓞 (PPK D))).sub_mem hi₁ hi₂, by rw [ppO_sub, sub_div]⟩
  have hL_zsmul : ∀ (n : ℤ) (w : PPK D), w ∈ L → (n : PPK D) * w ∈ L := by
    rintro n w ⟨i, hi, rfl⟩
    exact ⟨(n : 𝓞 (PPK D)) * i, (I : Ideal (𝓞 (PPK D))).mul_mem_left _ hi, by
      rw [ppO_mul, ppO_intCast, mul_div_assoc]⟩
  have hL_O_mul : ∀ (r : 𝓞 (PPK D)) (w : PPK D), w ∈ L → (r : PPK D) * w ∈ L := by
    rintro r w ⟨i, hi, rfl⟩
    exact ⟨r * i, (I : Ideal _).mul_mem_left r hi, by rw [ppO_mul, mul_div_assoc]⟩
  have hL_norm_ge1 : ∀ w ∈ L, w ≠ 0 → 1 ≤ ppNorm D w := by
    rintro w ⟨i, hi, rfl⟩ hw0
    have hi0 : i ≠ 0 := fun h => hw0 (by
      rw [show (i : PPK D) = 0 from congrArg Subtype.val h, zero_div])
    have hmul := ppNorm_mul D ((i : PPK D) / (z₁ : PPK D)) (z₁ : PPK D)
    rw [div_mul_cancel₀ _ hz₁K, hz₁N] at hmul
    have hmin := hz₁_min i hi hi0
    have hn₁Q : (0 : ℚ) < (n₁ : ℚ) := Nat.cast_pos.mpr hn₁_pos
    nlinarith only [hmul, hmin, hn₁Q]
  have hL_rat : ∀ q : ℚ, algebraMap ℚ (PPK D) q ∈ L → ∃ n : ℤ, q = (n : ℚ) := by
    intro q hqL
    let n : ℤ := ⌈q - 1 / 2⌉
    have hn_ge : q - 1 / 2 ≤ (n : ℚ) := Int.le_ceil _
    have hn_lt : (n : ℚ) < q - 1 / 2 + 1 := Int.ceil_lt_add_one _
    have hnL : (n : PPK D) ∈ L := by simpa using hL_zsmul n 1 h1L
    have hdiffL : algebraMap ℚ (PPK D) q - (n : PPK D) ∈ L := hL_sub _ hqL _ hnL
    have hdiffN : ppNorm D (algebraMap ℚ (PPK D) q - (n : PPK D)) < 1 := by
      simp only [ppNorm, ppRe_sub, ppIm_sub, ppRe_algRat, ppIm_algRat, ppRe_intCast, ppIm_intCast]
      nlinarith only [hn_ge, hn_lt]
    have hdiff0 : algebraMap ℚ (PPK D) q - (n : PPK D) = 0 := by
      by_contra hne
      exact not_le_of_gt hdiffN (hL_norm_ge1 _ hdiffL hne)
    have hre := congrArg (ppRe D) hdiff0
    simp only [ppRe_sub, ppRe_algRat, ppRe_intCast, ppRe_zero] at hre
    exact ⟨n, by linarith⟩
  have hω_int : IsIntegral ℤ (ppMk D (1 / 2) (1 / 2)) :=
    (pp_isIntegral_iff D hsq h3 _).mpr ⟨1, 1, ppRe_mk D _ _, ppIm_mk D _ _, by omega⟩
  let ω : 𝓞 (PPK D) := ⟨ppMk D (1 / 2) (1 / 2), hω_int⟩
  have hω_val : (ω : PPK D) = ppMk D (1 / 2) (1 / 2) := rfl
  have hωL : (ω : PPK D) ∈ L := by simpa using hL_O_mul ω 1 h1L
  have hL_im_int : ∀ w ∈ L, ∃ k : ℤ, 2 * (n₁ : ℚ) * ppIm D w = (k : ℚ) := by
    rintro w ⟨i, _, rfl⟩
    have hcj_int : IsIntegral ℤ (ppConj D (z₁ : PPK D)) := pp_conj_mem_O D hsq h3 z₁
    let prod : 𝓞 (PPK D) := ⟨ppConj D (z₁ : PPK D), hcj_int⟩ * i
    obtain ⟨_, v, _, hv, _⟩ := (pp_isIntegral_iff D hsq h3 (prod : PPK D)).mp prod.2
    refine ⟨v, ?_⟩
    have heq : algebraMap ℚ (PPK D) (n₁ : ℚ) * ((i : PPK D) / (z₁ : PPK D)) = (prod : PPK D) := by
      rw [← hz₁N, ← pp_conj_mul_self D (z₁ : PPK D), mul_assoc, mul_div_cancel₀ _ hz₁K]
      rfl
    have him := congrArg (ppIm D) heq
    simp only [ppIm_mul, ppRe_algRat, ppIm_algRat, zero_mul, add_zero] at him
    rw [mul_assoc, him, hv]; ring
  let Mset : Set ℕ := {m : ℕ | 0 < m ∧ ∃ w ∈ L, 2 * (n₁ : ℚ) * ppIm D w = (m : ℚ)}
  have hM_ne : Mset.Nonempty := ⟨n₁, hn₁_pos, (ω : PPK D), hωL, by
    rw [hω_val, ppIm_mk]; ring⟩
  let m₀ : ℕ := Nat.find hM_ne
  obtain ⟨hm₀_pos, z₂_raw, hz₂_raw_L, hz₂_raw_im⟩ := Nat.find_spec hM_ne
  let t_sh : ℤ := ⌈ppRe D z₂_raw - 1 / 2⌉
  let z₂ : PPK D := z₂_raw - (t_sh : PPK D)
  have hz₂L : z₂ ∈ L := hL_sub _ hz₂_raw_L _ (by simpa using hL_zsmul t_sh 1 h1L)
  have hz₂_im : 2 * (n₁ : ℚ) * ppIm D z₂ = (m₀ : ℚ) := by
    simp only [z₂, ppIm_sub, ppIm_intCast, sub_zero]; exact hz₂_raw_im
  have hz₂_re_lb : -(1 / 2 : ℚ) < ppRe D z₂ := by
    simp only [z₂, ppRe_sub, ppRe_intCast]
    have := Int.ceil_lt_add_one (ppRe D z₂_raw - 1 / 2); linarith
  have hz₂_re_ub : ppRe D z₂ ≤ 1 / 2 := by
    simp only [z₂, ppRe_sub, ppRe_intCast]
    have := Int.le_ceil (ppRe D z₂_raw - 1 / 2); linarith
  have hm₀_dvd : ∀ w ∈ L, ∃ v : ℤ, ppIm D w = (v : ℚ) * ppIm D z₂ := by
    intro w hwL
    obtain ⟨k, hk⟩ := hL_im_int w hwL
    let qv : ℤ := k / (m₀ : ℤ)
    let rv : ℤ := k % (m₀ : ℤ)
    have hrv0 : 0 ≤ rv := Int.emod_nonneg k (by omega)
    have hrv_lt : rv < (m₀ : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hk_eq : k = (m₀ : ℤ) * qv + rv := (Int.mul_ediv_add_emod k m₀).symm
    have hrv_zero : rv = 0 := by
      by_contra hrne
      have hr_pos : 0 < rv.toNat := by omega
      have hr_lt : rv.toNat < m₀ := by omega
      have hw'L : w - (qv : PPK D) * z₂ ∈ L := hL_sub _ hwL _ (hL_zsmul qv z₂ hz₂L)
      have hw'_im : 2 * (n₁ : ℚ) * ppIm D (w - (qv : PPK D) * z₂) = (rv.toNat : ℚ) := by
        simp only [ppIm_sub, ppIm_mul, ppRe_intCast, ppIm_intCast, zero_mul, add_zero]
        have hrvQ : (rv.toNat : ℚ) = (rv : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hrv0
        have hkQ : (k : ℚ) = (m₀ : ℚ) * (qv : ℚ) + (rv : ℚ) := by exact_mod_cast hk_eq
        rw [hrvQ]
        linear_combination hk - (qv : ℚ) * hz₂_im + hkQ
      exact Nat.find_min hM_ne hr_lt ⟨hr_pos, _, hw'L, hw'_im⟩
    refine ⟨qv, ?_⟩
    have hkQ : (k : ℚ) = (m₀ : ℚ) * (qv : ℚ) := by
      rw [hrv_zero, add_zero] at hk_eq; exact_mod_cast hk_eq
    have h2n : (2 : ℚ) * (n₁ : ℚ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Nat.cast_pos.mpr hn₁_pos).ne'
    exact mul_left_cancel₀ h2n (by linear_combination hk + hkQ - (qv : ℚ) * hz₂_im)
  have hL_basis : ∀ w : PPK D, w ∈ L ↔ ∃ u v : ℤ, w = (u : PPK D) + (v : PPK D) * z₂ := by
    intro w; constructor
    · intro hwL
      obtain ⟨v, hv⟩ := hm₀_dvd w hwL
      have hdiffL : w - (v : PPK D) * z₂ ∈ L := hL_sub _ hwL _ (hL_zsmul v z₂ hz₂L)
      have hdiff_im : ppIm D (w - (v : PPK D) * z₂) = 0 := by
        simp only [ppIm_sub, ppIm_mul, ppRe_intCast, ppIm_intCast, zero_mul, add_zero]
        linarith
      have hdiff_rat :
          w - (v : PPK D) * z₂ = algebraMap ℚ (PPK D) (ppRe D (w - (v : PPK D) * z₂)) :=
        pp_ext D (by rw [ppRe_algRat]) (by rw [ppIm_algRat]; exact hdiff_im)
      rw [hdiff_rat] at hdiffL
      obtain ⟨u, hu⟩ := hL_rat _ hdiffL
      refine ⟨u, v, ?_⟩
      have : w - (v : PPK D) * z₂ = (u : PPK D) := by rw [hdiff_rat, hu, map_intCast]
      exact eq_add_of_sub_eq this
    · rintro ⟨u, v, rfl⟩
      exact hL_add _ (by simpa using hL_zsmul u 1 h1L) _ (hL_zsmul v z₂ hz₂L)
  obtain ⟨a0, a, hω_eq⟩ := (hL_basis (ω : PPK D)).mp hωL
  have ha_im : (1 / 2 : ℚ) = (a : ℚ) * ppIm D z₂ := by
    have := congrArg (ppIm D) hω_eq
    rw [hω_val] at this
    simp only [ppIm_add, ppIm_mul, ppRe_intCast, ppIm_intCast, ppIm_mk, zero_mul,
      add_zero, zero_add] at this
    exact this
  have hz₂_im_pos : 0 < ppIm D z₂ := by
    have hn₁Q : (0 : ℚ) < (n₁ : ℚ) := Nat.cast_pos.mpr hn₁_pos
    have hm₀Q : (0 : ℚ) < (m₀ : ℚ) := Nat.cast_pos.mpr hm₀_pos
    nlinarith only [hz₂_im, hn₁Q, hm₀Q]
  have ha_pos : 1 ≤ a := by
    have : (0 : ℚ) < (a : ℚ) := by nlinarith only [ha_im, hz₂_im_pos]
    have : (0 : ℤ) < a := by exact_mod_cast this
    omega
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hz₂_im_eq : ppIm D z₂ = 1 / (2 * (a : ℚ)) := by field_simp [haQ] at ha_im ⊢; linarith
  let b : ℤ := 1 - 2 * a0
  have hz₂_re_eq : ppRe D z₂ = (b : ℚ) / (2 * (a : ℚ)) := by
    have := congrArg (ppRe D) hω_eq
    rw [hω_val] at this
    simp only [ppRe_add, ppRe_mul, ppRe_intCast, ppIm_intCast, ppRe_mk, zero_mul,
      mul_zero, sub_zero] at this
    have hbQ : (b : ℚ) = 1 - 2 * (a0 : ℚ) := by push_cast [b]; ring
    field_simp [haQ]; linarith
  have hz₂_mk : z₂ = ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a)) :=
    pp_ext D (by rw [hz₂_re_eq, ppRe_mk]) (by rw [hz₂_im_eq, ppIm_mk])
  obtain ⟨c0, c1, hωz₂⟩ := (hL_basis ((ω : PPK D) * z₂)).mp (hL_O_mul ω z₂ hz₂L)
  let c : ℤ := -c0
  have hdisc : b ^ 2 - 4 * a * c = -(D : ℤ) := by
    have him := congrArg (ppIm D) hωz₂
    have hre := congrArg (ppRe D) hωz₂
    rw [hω_val] at him hre
    simp only [ppIm_mul, ppIm_add, ppRe_mul, ppRe_add, ppRe_intCast, ppIm_intCast,
      ppRe_mk, ppIm_mk, hz₂_re_eq, hz₂_im_eq] at him hre
    have h4a : (4 : ℚ) * (a : ℚ) ≠ 0 := mul_ne_zero (by norm_num) haQ
    have hc1Q : 2 * (c1 : ℚ) = (b : ℚ) + 1 := by
      have h0 : ((b : ℚ) + 1 - 2 * (c1 : ℚ)) / (4 * (a : ℚ)) = 0 := by
        rw [← sub_eq_zero.mpr him]; field_simp [haQ]; ring
      linarith [(div_eq_zero_iff.mp h0).resolve_right h4a]
    have hre_z : (b : ℚ) - (D : ℚ) = 4 * (a : ℚ) * (c0 : ℚ) + 2 * (c1 : ℚ) * (b : ℚ) := by
      have h0 : ((b : ℚ) - (D : ℚ) - (4 * (a : ℚ) * (c0 : ℚ) + 2 * (c1 : ℚ) * (b : ℚ))) /
          (4 * (a : ℚ)) = 0 := by
        rw [← sub_eq_zero.mpr hre]; field_simp [haQ]; ring
      linarith [(div_eq_zero_iff.mp h0).resolve_right h4a]
    have hQ : (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) = -(D : ℚ) := by
      dsimp only [c]; push_cast; linear_combination -hre_z - (b : ℚ) * hc1Q
    exact_mod_cast hQ
  have haQp : (0 : ℚ) < (a : ℚ) := Int.cast_pos.mpr (by omega)
  have h2a_pos : (0 : ℚ) < 2 * (a : ℚ) := by positivity
  have hba_lt : -a < b := by
    rw [hz₂_re_eq, lt_div_iff₀ h2a_pos] at hz₂_re_lb
    exact_mod_cast (by linarith : -(a : ℚ) < (b : ℚ))
  have hba_le : b ≤ a := by
    rw [hz₂_re_eq, div_le_iff₀ h2a_pos] at hz₂_re_ub
    exact_mod_cast (by linarith : (b : ℚ) ≤ (a : ℚ))
  have habs_le : |b| ≤ a := abs_le.mpr ⟨by omega, hba_le⟩
  have hz₂_ne0 : z₂ ≠ 0 := fun h0 => hz₂_im_pos.ne' (by rw [h0, ppIm_zero])
  have hN2 : ppNorm D (ppMk D ((b : ℚ) / (2 * a)) (1 / (2 * a))) = (c : ℚ) / (a : ℚ) := by
    simpa using pp_lattice_norm D hdisc haQ 0 1
  have hac : a ≤ c := by
    have hN := hL_norm_ge1 z₂ hz₂L hz₂_ne0
    rw [hz₂_mk, hN2, one_le_div haQp] at hN
    exact_mod_cast hN
  have hprim : Int.gcd (Int.gcd a b) c = 1 := pp_primitive_of_disc D hsq hdisc
  have haK : (a : PPK D) ≠ 0 := fun h0 => haQ (by rw [← ppRe_intCast D a, h0, ppRe_zero])
  by_cases hflip : a = c ∧ b < 0
  · rcases hflip with ⟨hac_eq, hb_neg⟩
    have hdisc' : (-b) ^ 2 - 4 * a * a = -(D : ℤ) := by
      rw [neg_sq]
      rw [← hac_eq] at hdisc
      exact hdisc
    have hred' : IsReducedForm D a (-b) a :=
      ⟨hdisc', by rw [abs_neg]; exact habs_le, le_rfl,
        pp_primitive_of_disc D hsq hdisc', fun _ => by omega⟩
    refine ⟨⟨⟨a, -b, a⟩, hred'⟩, ?_⟩
    refine (pp_mk0_eq_iff D hsq h3 _ _).mpr ⟨(z₁ : PPK D) * z₂ / (a : PPK D),
      div_ne_zero (mul_ne_zero hz₁K hz₂_ne0) haK, fun w => ?_⟩
    have hNz₂ : ppNorm D z₂ = 1 := by rw [hz₂_mk, hN2, ← hac_eq, div_self haQ]
    let τ' : PPK D := ppMk D (((-b : ℤ) : ℚ) / (2 * a)) (1 / (2 * a))
    have hmul_τ : z₂ * τ' = -1 := by
      have : τ' = -ppConj D z₂ := by
        apply pp_ext D
        · rw [ppRe_neg, ppRe_conj, hz₂_re_eq, ppRe_mk]; push_cast; ring
        · rw [ppIm_neg, ppIm_conj, hz₂_im_eq, ppIm_mk]; ring
      rw [this, mul_neg, pp_self_mul_conj, hNz₂, map_one]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨u, v, huv⟩ :=
        (pp_lat_mem D hsq h3 a (-b) a hred' ((j : PPK D) / (a : PPK D))).mp ⟨j, hj, rfl⟩
      have hwL : z₂ * ((u : PPK D) + (v : PPK D) * τ') ∈ L := by
        refine (hL_basis _).mpr ⟨-v, u, ?_⟩
        push_cast
        calc z₂ * ((u : PPK D) + (v : PPK D) * τ')
            = (v : PPK D) * (z₂ * τ') + (u : PPK D) * z₂ := by ring
          _ = -(v : PPK D) + (u : PPK D) * z₂ := by rw [hmul_τ]; ring
      obtain ⟨i, hi, hieq⟩ := hwL
      refine ⟨i, hi, ?_⟩
      have h1 : (i : PPK D) = (z₁ : PPK D) * (z₂ * ((u : PPK D) + (v : PPK D) * τ')) :=
        (div_eq_iff hz₁K).mp hieq |>.trans (mul_comm _ _)
      rw [h1, ← huv]; ring
    · rintro ⟨i, hi, rfl⟩
      have hiL : (i : PPK D) / (z₁ : PPK D) ∈ L := ⟨i, hi, rfl⟩
      obtain ⟨u, v, huv⟩ := (hL_basis _).mp hiL
      obtain ⟨j, hj, hjeq⟩ :=
        (pp_lat_mem D hsq h3 a (-b) a hred' ((v : PPK D) + ((-u : ℤ) : PPK D) * τ')).mpr
          ⟨v, -u, rfl⟩
      refine ⟨j, hj, ?_⟩
      have hprod : z₂ * ((v : PPK D) + ((-u : ℤ) : PPK D) * τ') =
          (u : PPK D) + (v : PPK D) * z₂ := by
        push_cast
        calc z₂ * ((v : PPK D) + -(u : PPK D) * τ')
            = -(u : PPK D) * (z₂ * τ') + (v : PPK D) * z₂ := by ring
          _ = (u : PPK D) + (v : PPK D) * z₂ := by rw [hmul_τ]; ring
      have h1 : (j : PPK D) = (a : PPK D) * ((v : PPK D) + ((-u : ℤ) : PPK D) * τ') :=
        (div_eq_iff haK).mp hjeq |>.trans (mul_comm _ _)
      have h2 : (i : PPK D) = (z₁ : PPK D) * ((u : PPK D) + (v : PPK D) * z₂) :=
        (div_eq_iff hz₁K).mp huv |>.trans (mul_comm _ _)
      rw [h1, h2, ← hprod, ← mul_assoc, div_mul_cancel₀ _ haK, mul_assoc]
  · have hred : IsReducedForm D a b c := by
      refine ⟨hdisc, habs_le, hac, hprim, fun hor => ?_⟩
      rcases hor with habs_eq | hac_eq
      · by_contra hlt; push Not at hlt
        rw [abs_of_neg hlt] at habs_eq; omega
      · by_contra hlt; push Not at hlt
        exact hflip ⟨hac_eq, hlt⟩
    refine ⟨⟨⟨a, b, c⟩, hred⟩, ?_⟩
    refine (pp_mk0_eq_iff D hsq h3 _ _).mpr ⟨(z₁ : PPK D) / (a : PPK D),
      div_ne_zero hz₁K haK, fun w => ?_⟩
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨u, v, huv⟩ :=
        (pp_lat_mem D hsq h3 a b c hred ((j : PPK D) / (a : PPK D))).mp ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hieq⟩ :=
        (hL_basis ((u : PPK D) + (v : PPK D) * z₂)).mpr ⟨u, v, rfl⟩
      refine ⟨i, hi, ?_⟩
      have h1 : (i : PPK D) = (z₁ : PPK D) * ((u : PPK D) + (v : PPK D) * z₂) :=
        (div_eq_iff hz₁K).mp hieq |>.trans (mul_comm _ _)
      rw [h1, hz₂_mk, ← huv]; ring
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, v, huv⟩ := (hL_basis _).mp ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hjeq⟩ :=
        (pp_lat_mem D hsq h3 a b c hred ((u : PPK D) + (v : PPK D) * z₂)).mpr
          ⟨u, v, by rw [hz₂_mk]⟩
      refine ⟨j, hj, ?_⟩
      have h1 : (j : PPK D) = (a : PPK D) * ((u : PPK D) + (v : PPK D) * z₂) :=
        (div_eq_iff haK).mp hjeq |>.trans (mul_comm _ _)
      have h2 : (i : PPK D) = (z₁ : PPK D) * ((u : PPK D) + (v : PPK D) * z₂) :=
        (div_eq_iff hz₁K).mp huv |>.trans (mul_comm _ _)
      rw [h1, h2, ← mul_assoc, div_mul_cancel₀ _ haK]

private lemma pp_main (hsq : Squarefree D) (h3 : D % 4 = 3)
    [Fact (Irreducible (X ^ 2 + C (D : ℚ)))] :
    NumberField.classNumber (PPK D) =
      {⟨a, b, c⟩ : ℤ × ℤ × ℤ | IsReducedForm D a b c}.ncard := by
  let S : Set (ℤ × ℤ × ℤ) := {⟨a, b, c⟩ : ℤ × ℤ × ℤ | IsReducedForm D a b c}
  have hS_fin : S.Finite := pp_reduced_finite D h3
  let F : Finset (ℤ × ℤ × ℤ) := hS_fin.toFinset
  have hFS : (F : Set (ℤ × ℤ × ℤ)) = S := hS_fin.coe_toFinset
  let e : ↥F ≃ ↥S := Equiv.subtypeEquivRight (fun _ => hS_fin.mem_toFinset)
  have hbij : Function.Bijective (ppPhi D hsq h3 ∘ e) :=
    Function.Bijective.comp ⟨pp_phi_injective D hsq h3, pp_phi_surjective D hsq h3⟩ e.bijective
  rw [NumberField.classNumber, ← Fintype.card_of_bijective hbij, Fintype.card_coe]
  symm
  dsimp only [S] at hFS
  rw [← hFS, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]

end Aux

theorem classNumber_eq_ncard_reducedForms (D : ℕ) (hsq : Squarefree D) (h3 : D % 4 = 3) :
    haveI : Fact (Irreducible (X ^ 2 + C (D : ℚ))) :=
      ⟨irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 (by lia))⟩
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (D : ℚ))) =
      {⟨a, b, c⟩ : ℤ × ℤ × ℤ | IsReducedForm D a b c}.ncard := by
  exact @pp_main D hsq h3 ⟨irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 (by omega))⟩

end OpenProofs.PartitionParity
