import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.ZMod.QuotientRing

/-!
# Siegel's Theorem (Estermann 1948) for Jacobi Characters

We prove Siegel's lower bound for `L(1, χ_m)` at exponent `1 / 10` for the quadratic Jacobi
Dirichlet character `χ_m(n) = J(n | m)` attached to odd square-free integers `m > 1`,
following Estermann's 1948 power-series proof around `s = 2`.
-/

open Complex Filter MeasureTheory Set Finset
open scoped Real Topology ComplexOrder

namespace OpenProofs.Lib

/-! ### Section 1: Jacobi Dirichlet character -/

lemma jacobiSym_eq_zero_of_not_coprime {a m : ℕ} (hm : Odd m) (h : ¬ Nat.Coprime a m) :
    jacobiSym (a : ℤ) m = 0 := by
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hm; exact Nat.not_odd_zero hm
  have hgcd_ne1 : Nat.gcd a m ≠ 1 := h
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
  have hpa : p ∣ a := hpdvd.trans (Nat.gcd_dvd_left a m)
  have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_right a m)
  have hpmem : p ∈ m.primeFactorsList := (Nat.mem_primeFactorsList hm0).mpr ⟨hp, hpm⟩
  rw [jacobiSym]
  apply List.prod_eq_zero
  refine List.mem_pmap.mpr ⟨p, hpmem, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [legendreSym.eq_zero_iff]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd.mpr hpa)

/-- The quadratic Dirichlet character modulo an odd positive integer `m` given by the Jacobi
symbol `n ↦ J(n | m)`. -/
noncomputable def jacobiChar (m : ℕ) [NeZero m] (hm : Odd m) : DirichletCharacter ℂ m where
  toFun x := (jacobiSym (x.val : ℤ) m : ℂ)
  map_one' := by
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [jacobiSym]
    · have : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
      simp [ZMod.val_one]
  map_mul' x y := by
    rw [ZMod.val_mul, Int.natCast_emod, ← jacobiSym.mod_left, Int.natCast_mul, jacobiSym.mul_left,
      Int.cast_mul]
  map_nonunit' x hx := by
    have hx' : ¬ IsUnit (x.val : ZMod m) := by simpa [ZMod.natCast_zmod_val] using hx
    rw [ZMod.isUnit_iff_coprime] at hx'
    rw [jacobiSym_eq_zero_of_not_coprime hm hx', Int.cast_zero]

lemma jacobiChar_apply_nat (m : ℕ) [NeZero m] (hm : Odd m) (n : ℕ) :
    jacobiChar m hm (n : ZMod m) = (jacobiSym (n : ℤ) m : ℂ) := by
  change (jacobiSym (((n : ZMod m).val : ℤ)) m : ℂ) = (jacobiSym (n : ℤ) m : ℂ)
  rw [ZMod.val_natCast, Int.natCast_emod, ← jacobiSym.mod_left]

lemma jacobiChar_sq_eq_one (m : ℕ) [NeZero m] (hm : Odd m) :
    (jacobiChar m hm) ^ 2 = 1 := by
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply_coe]
  have hx' : IsUnit ((x : ZMod m).val : ZMod m) := by
    rw [ZMod.natCast_zmod_val]; exact x.isUnit
  rw [ZMod.isUnit_iff_coprime] at hx'
  change (jacobiSym ((x : ZMod m).val : ℤ) m : ℂ) * (jacobiSym ((x : ZMod m).val : ℤ) m : ℂ) = 1
  rw [← sq, ← Int.cast_pow, jacobiSym.sq_one]
  · simp
  · rw [Int.gcd_natCast_natCast]; exact hx'

lemma exists_legendreSym_eq_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r : ℕ, Nat.Coprime r p ∧ jacobiSym (r : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu ⟨0, by simp⟩
  refine ⟨u.val, ?_, ?_⟩
  · exact (ZMod.isUnit_iff_coprime u.val p).mp (by simpa using isUnit_iff_ne_zero.mpr hu0)
  · have hjp : jacobiSym (u.val : ℤ) p = legendreSym p (u.val : ℤ) := by
      simp [jacobiSym, Nat.primeFactorsList_prime hp]
    rw [hjp, legendreSym.eq_neg_one_iff]
    intro hsq
    apply hu
    rcases hsq with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simpa [sq] using hy

lemma jacobiChar_ne_one {m : ℕ} [NeZero m] (hm : Odd m) (hsf : Squarefree m) (h1 : 1 < m) :
    jacobiChar m hm ≠ 1 := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpm; have ho := Nat.odd_iff.mp hm; omega
  obtain ⟨r, hrp, hleg⟩ := exists_legendreSym_eq_neg_one hp hp2
  let q := m / p
  have hmq : m = p * q := (Nat.mul_div_cancel' hpm).symm
  have hqne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hmq; exact NeZero.ne m hmq
  have : NeZero q := ⟨hqne⟩
  have hcop_pq : Nat.Coprime p q := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hpdvd
    exact hp.not_isUnit (hsf p (by rw [hmq]; exact mul_dvd_mul_left p hpdvd))
  let crt := Nat.chineseRemainder hcop_pq r 1
  let x : ℕ := crt.val
  have hx_p : x ≡ r [MOD p] := crt.property.1
  have hx_q : x ≡ 1 [MOD q] := crt.property.2
  have hcop_xp : Nat.Coprime x p := by
    show x.gcd p = 1; rw [hx_p.gcd_eq]; exact hrp
  have hcop_xq : Nat.Coprime x q := by
    show x.gcd q = 1; rw [hx_q.gcd_eq]; exact Nat.coprime_one_left q
  have hcop_xm : Nat.Coprime x m := by rw [hmq]; exact hcop_xp.mul_right hcop_xq
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval : jacobiSym (x : ℤ) m = -1 := by
    rw [hmq, jacobiSym.mul_right]
    have h1' : jacobiSym (x : ℤ) p = -1 := by
      rw [jacobiSym.mod_left, ← Int.natCast_emod, hx_p, Int.natCast_emod, ← jacobiSym.mod_left, hleg]
    have h2' : jacobiSym (x : ℤ) q = 1 := by
      rw [jacobiSym.mod_left, ← Int.natCast_emod, hx_q, Int.natCast_emod, ← jacobiSym.mod_left]
      exact jacobiSym.one_left q
    rw [h1', h2', mul_one]
  intro heq
  have hEval := congrFun (congrArg DFunLike.coe heq) (x : ZMod m)
  rw [jacobiChar_apply_nat, hval,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop_xm)] at hEval
  norm_num at hEval

/-- Product of two Dirichlet characters of levels `m₁` and `m₂`, viewed at level `m₁ * m₂`. -/
noncomputable def prodChar {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) :
    DirichletCharacter ℂ (m₁ * m₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right m₁ m₂) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left m₂ m₁) χ₂

lemma prodChar_apply_nat {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) (n : ℕ) :
    prodChar χ₁ χ₂ (n : ZMod (m₁ * m₂)) = χ₁ (n : ZMod m₁) * χ₂ (n : ZMod m₂) := by
  by_cases hu : IsUnit (n : ZMod (m₁ * m₂))
  · have hcop : Nat.Coprime n (m₁ * m₂) := (ZMod.isUnit_iff_coprime n (m₁ * m₂)).mp hu
    have hiscop : IsCoprime (n : ℤ) ((m₁ * m₂ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rw [prodChar, MulChar.mul_apply]
    congr 1
    · simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (dvd_mul_right m₁ m₂) hiscop
    · simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (dvd_mul_left m₂ m₁) hiscop
  · rw [MulChar.map_nonunit _ hu]
    rw [ZMod.isUnit_iff_coprime] at hu
    have hnot : ¬ Nat.Coprime n m₁ ∨ ¬ Nat.Coprime n m₂ := by
      by_contra h
      push Not at h
      exact hu (h.1.mul_right h.2)
    rcases hnot with h1 | h2
    · rw [MulChar.map_nonunit χ₁ ((ZMod.isUnit_iff_coprime n m₁).not.mpr h1), zero_mul]
    · rw [MulChar.map_nonunit χ₂ ((ZMod.isUnit_iff_coprime n m₂).not.mpr h2), mul_zero]

lemma prodChar_sq_eq_one {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {χ₁ : DirichletCharacter ℂ m₁} {χ₂ : DirichletCharacter ℂ m₂}
    (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) :
    (prodChar χ₁ χ₂) ^ 2 = 1 := by
  rw [prodChar, mul_pow]
  have h1' : (DirichletCharacter.changeLevel (dvd_mul_right m₁ m₂) χ₁) ^ 2 = 1 := by
    rw [← map_pow, h1, map_one]
  have h2' : (DirichletCharacter.changeLevel (dvd_mul_left m₂ m₁) χ₂) ^ 2 = 1 := by
    rw [← map_pow, h2, map_one]
  rw [h1', h2', mul_one]

lemma prodChar_jacobiChar_ne_one {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hm₁ : Odd m₁) (hm₂ : Odd m₂) (hsf₁ : Squarefree m₁) (hsf₂ : Squarefree m₂)
    (hne : m₁ ≠ m₂) :
    prodChar (jacobiChar m₁ hm₁) (jacobiChar m₂ hm₂) ≠ 1 := by
  have hex : ∃ p : ℕ, p.Prime ∧ ((p ∣ m₁ ∧ ¬ p ∣ m₂) ∨ (p ∣ m₂ ∧ ¬ p ∣ m₁)) := by
    by_contra hall
    push Not at hall
    apply hne
    have hpos1 : m₁ ≠ 0 := NeZero.ne m₁
    have hpos2 : m₂ ≠ 0 := NeZero.ne m₂
    apply Nat.eq_of_factorization_eq hpos1 hpos2
    intro p
    by_cases hp : p.Prime
    · have h1le : m₁.factorization p ≤ 1 := hsf₁.natFactorization_le_one p
      have h2le : m₂.factorization p ≤ 1 := hsf₂.natFactorization_le_one p
      have h1iff : p ∣ m₁ ↔ m₁.factorization p ≠ 0 :=
        (hp.dvd_iff_one_le_factorization hpos1).trans (by omega)
      have h2iff : p ∣ m₂ ↔ m₂.factorization p ≠ 0 :=
        (hp.dvd_iff_one_le_factorization hpos2).trans (by omega)
      have heq_dvd : p ∣ m₁ ↔ p ∣ m₂ := ⟨(hall p hp).1, (hall p hp).2⟩
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  suffices hsym : ∀ {a b : ℕ} [NeZero a] [NeZero b] (ha : Odd a) (hb : Odd b)
      (hsfb : Squarefree b) (p : ℕ), p.Prime → p ∣ b → ¬ p ∣ a →
      prodChar (jacobiChar a ha) (jacobiChar b hb) ≠ 1 by
    rcases hex with ⟨p, hp, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · intro hEq
      apply hsym hm₂ hm₁ hsf₁ p hp h1 h2
      ext x
      let k : ℕ := (x : ZMod (m₂ * m₁)).val
      have hk_eq : (k : ZMod (m₂ * m₁)) = (x : ZMod (m₂ * m₁)) := ZMod.natCast_zmod_val _
      have hcop : Nat.Coprime k (m₁ * m₂) := by
        rw [mul_comm]
        exact (ZMod.isUnit_iff_coprime k (m₂ * m₁)).mp (hk_eq.symm ▸ x.isUnit)
      have hEval := congrFun (congrArg DFunLike.coe hEq) (k : ZMod (m₁ * m₂))
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop)] at hEval
      rw [← hk_eq, prodChar_apply_nat, mul_comm, ← prodChar_apply_nat, hEval]
      rw [hk_eq, MulChar.one_apply_coe]
    · exact hsym hm₁ hm₂ hsf₂ p hp h2 h1
  intro a b _ _ ha hb hsfb p hp hpb hpa
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpb; have ho := Nat.odd_iff.mp hb; omega
  obtain ⟨r, hrp, hleg⟩ := exists_legendreSym_eq_neg_one hp hp2
  let b' := b / p
  have hbb' : b = p * b' := (Nat.mul_div_cancel' hpb).symm
  have hb'ne : b' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hbb'; exact NeZero.ne b hbb'
  have : NeZero b' := ⟨hb'ne⟩
  have hpb' : ¬ p ∣ b' := by
    intro h
    exact hp.not_isUnit (hsfb p (by rw [hbb']; exact mul_dvd_mul_left p h))
  let Q := Nat.lcm a b'
  have hcop_pQ : Nat.Coprime p Q := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    rw [Nat.Prime.dvd_iff_one_le_factorization hp (Nat.lcm_ne_zero (NeZero.ne a) hb'ne),
      Nat.factorization_lcm (NeZero.ne a) hb'ne] at h
    simp only [Finsupp.sup_apply] at h
    have ha0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
    have hb0 : b'.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb'
    omega
  let crt := Nat.chineseRemainder hcop_pQ r 1
  let x : ℕ := crt.val
  have hx_p : x ≡ r [MOD p] := crt.property.1
  have hx_Q : x ≡ 1 [MOD Q] := crt.property.2
  have hx_a : x ≡ 1 [MOD a] := hx_Q.of_dvd (Nat.dvd_lcm_left a b')
  have hx_b' : x ≡ 1 [MOD b'] := hx_Q.of_dvd (Nat.dvd_lcm_right a b')
  have hcop_xp : Nat.Coprime x p := by show x.gcd p = 1; rw [hx_p.gcd_eq]; exact hrp
  have hcop_xa : Nat.Coprime x a := by show x.gcd a = 1; rw [hx_a.gcd_eq]; exact Nat.coprime_one_left a
  have hcop_xb' : Nat.Coprime x b' := by show x.gcd b' = 1; rw [hx_b'.gcd_eq]; exact Nat.coprime_one_left b'
  have hcop_xab : Nat.Coprime x (a * b) := by
    rw [hbb']; exact hcop_xa.mul_right (hcop_xp.mul_right hcop_xb')
  have hj_a : jacobiSym (x : ℤ) a = 1 := by
    rw [jacobiSym.mod_left, ← Int.natCast_emod, hx_a, Int.natCast_emod, ← jacobiSym.mod_left]
    exact jacobiSym.one_left a
  have : NeZero p := ⟨hp.ne_zero⟩
  have hj_b : jacobiSym (x : ℤ) b = -1 := by
    rw [hbb', jacobiSym.mul_right]
    have h1' : jacobiSym (x : ℤ) p = -1 := by
      rw [jacobiSym.mod_left, ← Int.natCast_emod, hx_p, Int.natCast_emod, ← jacobiSym.mod_left, hleg]
    have h2' : jacobiSym (x : ℤ) b' = 1 := by
      rw [jacobiSym.mod_left, ← Int.natCast_emod, hx_b', Int.natCast_emod, ← jacobiSym.mod_left]
      exact jacobiSym.one_left b'
    rw [h1', h2', mul_one]
  intro heq
  have hEval := congrFun (congrArg DFunLike.coe heq) (x : ZMod (a * b))
  rw [prodChar_apply_nat, jacobiChar_apply_nat, jacobiChar_apply_nat, hj_a, hj_b,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop_xab)] at hEval
  norm_num at hEval

/-! ### Section 2: Non-negativity of Dirichlet coefficients for biquadratic product -/

/-- The arithmetic function `1 * χ₁ * χ₂ * (χ₁χ₂)`. -/
noncomputable def biquadArith {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) :
    ArithmeticFunction ℂ :=
  (.zeta * toArithmeticFunction (χ₁ ·)) *
    (toArithmeticFunction (χ₂ ·) * toArithmeticFunction (prodChar χ₁ χ₂ ·))

lemma isMultiplicative_biquadArith {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) :
    (biquadArith χ₁ χ₂).IsMultiplicative := by
  unfold biquadArith
  exact (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction χ₁)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ₂).mul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction (prodChar χ₁ χ₂)))

lemma biquadArith_one {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) :
    biquadArith χ₁ χ₂ 1 = 1 :=
  (isMultiplicative_biquadArith χ₁ χ₂).map_one

private lemma sum_divisorsAntidiagonal_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ)
    (g : ℕ × ℕ → ℂ) :
    ∑ d ∈ Nat.divisorsAntidiagonal (p ^ k), g d =
      ∑ i ∈ range (k + 1), g (p ^ i, p ^ (k - i)) := by
  refine (Finset.sum_bij (fun i _ => (p ^ i, p ^ (k - i))) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by rw [← pow_add, Nat.add_sub_of_le hik], pow_ne_zero k hp.ne_zero⟩
  · intro i₁ _ i₂ _ heq
    have hf : p ^ i₁ = p ^ i₂ := congrArg Prod.fst heq
    exact Nat.pow_right_injective hp.two_le hf
  · intro d hd
    rw [Nat.mem_divisorsAntidiagonal] at hd
    have h1 : d.1 ∣ p ^ k := ⟨d.2, hd.1.symm⟩
    obtain ⟨i, hik, hi⟩ := (Nat.dvd_prime_pow hp).mp h1
    refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hik), ?_⟩
    have h2 : d.2 = p ^ (k - i) := by
      have hmul : p ^ i * d.2 = p ^ i * p ^ (k - i) := by
        rw [← hi, hd.1, hi, ← pow_add, Nat.add_sub_of_le hik]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hmul
    exact Prod.ext hi.symm h2.symm

private lemma geom_quad_nonneg (a : ℂ) (ha : a = 0 ∨ a = 1 ∨ a = -1) (n : ℕ) :
    0 ≤ ∑ j ∈ range (n + 1), a ^ j := by
  rcases ha with rfl | rfl | rfl
  · refine Finset.sum_nonneg fun j _ => by cases j <;> simp
  · refine Finset.sum_nonneg fun _ _ => by simp
  · rw [neg_one_geom_sum]; split_ifs <;> simp

set_option backward.isDefEq.respectTransparency.types false in
lemma biquadArith_prime_pow_nonneg {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {χ₁ : DirichletCharacter ℂ m₁} {χ₂ : DirichletCharacter ℂ m₂}
    (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ biquadArith χ₁ χ₂ (p ^ k) := by
  have hprod_p : prodChar χ₁ χ₂ (p : ZMod (m₁ * m₂)) = χ₁ p * χ₂ p := prodChar_apply_nat χ₁ χ₂ p
  have hval : biquadArith χ₁ χ₂ (p ^ k) =
      ∑ i ∈ range (k + 1),
        (∑ j ∈ range (i + 1), (χ₁ p) ^ j) *
        (∑ l ∈ range (k - i + 1), (χ₂ p) ^ l * (χ₁ p * χ₂ p) ^ (k - i - l)) := by
    unfold biquadArith
    rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_prime_pow hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [toArithmeticFunction, hp.ne_zero]
    · rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_prime_pow hp]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, pow_ne_zero _ hp.ne_zero,
        ↓reduceIte, Nat.cast_pow, map_pow, hprod_p]
  have hval_swap : biquadArith χ₁ χ₂ (p ^ k) =
      ∑ i ∈ range (k + 1),
        (∑ j ∈ range (i + 1), (χ₂ p) ^ j) *
        (∑ l ∈ range (k - i + 1), (χ₁ p) ^ l * (χ₁ p * χ₂ p) ^ (k - i - l)) := by
    have hcomm : biquadArith χ₁ χ₂ =
        (.zeta * toArithmeticFunction (χ₂ ·)) *
          (toArithmeticFunction (χ₁ ·) * toArithmeticFunction (prodChar χ₁ χ₂ ·)) := by
      unfold biquadArith; ring
    rw [hcomm, ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_prime_pow hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [toArithmeticFunction, hp.ne_zero]
    · rw [ArithmeticFunction.mul_apply, sum_divisorsAntidiagonal_prime_pow hp]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, pow_ne_zero _ hp.ne_zero,
        ↓reduceIte, Nat.cast_pow, map_pow, hprod_p]
  have hv_tri : χ₂ p = 0 ∨ χ₂ p = 1 ∨ χ₂ p = -1 := MulChar.isQuadratic_iff_sq_eq_one.mpr h2 p
  have hu_tri : χ₁ p = 0 ∨ χ₁ p = 1 ∨ χ₁ p = -1 := MulChar.isQuadratic_iff_sq_eq_one.mpr h1 p
  rcases hu_tri with hu | hu | hu
  · rw [hval]
    have hsimp : ∀ i ∈ range (k + 1),
        (∑ j ∈ range (i + 1), (χ₁ p) ^ j) *
        (∑ l ∈ range (k - i + 1), (χ₂ p) ^ l * (χ₁ p * χ₂ p) ^ (k - i - l)) =
        (χ₂ p) ^ (k - i) := by
      intro i _
      rw [hu, zero_mul]
      have ha : ∑ j ∈ range (i + 1), (0 : ℂ) ^ j = 1 := by
        rw [Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]
      have hb : ∑ l ∈ range (k - i + 1), (χ₂ p) ^ l * (0 : ℂ) ^ (k - i - l) =
          (χ₂ p) ^ (k - i) := by
        rw [Finset.sum_eq_single (k - i)]
        · simp
        · intro l hl hne
          have hlt : l < k - i := by have := Finset.mem_range.mp hl; omega
          simp [zero_pow (by omega : k - i - l ≠ 0)]
        · simp
      rw [ha, hb, one_mul]
    rw [Finset.sum_congr rfl hsimp]
    have href : ∑ i ∈ range (k + 1), (χ₂ p) ^ (k - i) = ∑ i ∈ range (k + 1), (χ₂ p) ^ i := by
      rw [← Finset.sum_range_reflect (fun i => (χ₂ p) ^ i) (k + 1)]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [href]
    exact geom_quad_nonneg (χ₂ p) hv_tri k
  · rw [hval_swap]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (geom_quad_nonneg (χ₂ p) hv_tri i) ?_
    rw [hu, one_mul]
    have hsimp : ∑ l ∈ range (k - i + 1), (1 : ℂ) ^ l * (χ₂ p) ^ (k - i - l) =
        ∑ l ∈ range (k - i + 1), (χ₂ p) ^ l := by
      simp only [one_pow, one_mul]
      rw [← Finset.sum_range_reflect (fun l => (χ₂ p) ^ l) (k - i + 1)]
      refine Finset.sum_congr rfl fun l _ => rfl
    rw [hsimp]
    exact geom_quad_nonneg (χ₂ p) hv_tri (k - i)
  · rw [hval]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (geom_quad_nonneg (χ₁ p) (Or.inr (Or.inr hu)) i) ?_
    rw [hu]
    rcases hv_tri with hv | hv | hv
    · rw [hv, mul_zero]
      refine Finset.sum_nonneg fun l _ => by
        by_cases h0 : l = 0 <;> by_cases h1' : k - i - l = 0 <;> simp [h0, h1']
    · rw [hv, mul_one]
      have hsimp : ∑ l ∈ range (k - i + 1), (1 : ℂ) ^ l * (-1 : ℂ) ^ (k - i - l) =
          ∑ l ∈ range (k - i + 1), (-1 : ℂ) ^ l := by
        simp only [one_pow, one_mul]
        rw [← Finset.sum_range_reflect (fun l => (-1 : ℂ) ^ l) (k - i + 1)]
        refine Finset.sum_congr rfl fun l _ => rfl
      rw [hsimp]
      exact geom_quad_nonneg (-1) (Or.inr (Or.inr rfl)) (k - i)
    · rw [hv]
      have hmul : (-1 : ℂ) * (-1 : ℂ) = 1 := by ring
      simp only [hmul, one_pow, mul_one]
      exact geom_quad_nonneg (-1) (Or.inr (Or.inr rfl)) (k - i)

lemma biquadArith_nonneg {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {χ₁ : DirichletCharacter ℂ m₁} {χ₂ : DirichletCharacter ℂ m₂}
    (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ biquadArith χ₁ χ₂ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simpa only [(isMultiplicative_biquadArith χ₁ χ₂).multiplicative_factorization _ hn] using!
      Finset.prod_nonneg fun p hp =>
        biquadArith_prime_pow_nonneg h1 h2 (Nat.prime_of_mem_primeFactors hp) _

lemma LSeriesSummable_dirichletChar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (toArithmeticFunction (χ ·) : ℕ → ℂ) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
  simpa only [toArithmeticFunction, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
    using DirichletCharacter.norm_le_one χ _

private lemma LSeriesSummable_zeta_coe {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (⇑(↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) s := by
  refine (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).congr' s ?_
  filter_upwards with n
  simp [ArithmeticFunction.natCoe_apply]

private lemma LSeries_zeta_coe_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (⇑(↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) s =
      riemannZeta s := by
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_congr (fun _ => by simp [ArithmeticFunction.natCoe_apply]) s

lemma LSeriesSummable_biquadArith {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (biquadArith χ₁ χ₂ : ℕ → ℂ) s := by
  unfold biquadArith
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_zeta_coe hs)
      (LSeriesSummable_dirichletChar χ₁ hs))
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_dirichletChar χ₂ hs)
      (LSeriesSummable_dirichletChar (prodChar χ₁ χ₂) hs))

lemma LSeries_biquadArith_eq {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (χ₁ : DirichletCharacter ℂ m₁) (χ₂ : DirichletCharacter ℂ m₂) {s : ℂ} (hs : 1 < s.re) :
    LSeries (biquadArith χ₁ χ₂ : ℕ → ℂ) s =
      riemannZeta s * DirichletCharacter.LFunction χ₁ s *
        DirichletCharacter.LFunction χ₂ s * DirichletCharacter.LFunction (prodChar χ₁ χ₂) s := by
  unfold biquadArith
  have h1 := LSeriesSummable_zeta_coe hs
  have h2 := LSeriesSummable_dirichletChar χ₁ hs
  have h3 := LSeriesSummable_dirichletChar χ₂ hs
  have h4 := LSeriesSummable_dirichletChar (prodChar χ₁ χ₂) hs
  have h12 : LSeriesSummable (⇑((↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      toArithmeticFunction (χ₁ ·))) s := ArithmeticFunction.LSeriesSummable_mul h1 h2
  have h34 : LSeriesSummable (⇑(toArithmeticFunction (χ₂ ·) *
      toArithmeticFunction (prodChar χ₁ χ₂ ·))) s := ArithmeticFunction.LSeriesSummable_mul h3 h4
  have e0 : LSeries (⇑(((↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) * toArithmeticFunction (χ₁ ·)) *
      (toArithmeticFunction (χ₂ ·) * toArithmeticFunction (prodChar χ₁ χ₂ ·)))) s =
      LSeries (⇑((↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) * toArithmeticFunction (χ₁ ·))) s *
      LSeries (⇑(toArithmeticFunction (χ₂ ·) * toArithmeticFunction (prodChar χ₁ χ₂ ·))) s :=
    ArithmeticFunction.LSeries_mul' h12 h34
  have e1 : LSeries (⇑((↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) * toArithmeticFunction (χ₁ ·))) s =
      LSeries (⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ)) s *
      LSeries (⇑(toArithmeticFunction (χ₁ ·))) s :=
    ArithmeticFunction.LSeries_mul' h1 h2
  have e2 : LSeries (⇑(toArithmeticFunction (χ₂ ·) * toArithmeticFunction (prodChar χ₁ χ₂ ·))) s =
      LSeries (⇑(toArithmeticFunction (χ₂ ·))) s *
      LSeries (⇑(toArithmeticFunction (prodChar χ₁ χ₂ ·))) s :=
    ArithmeticFunction.LSeries_mul' h3 h4
  have hc : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      LSeries (⇑(toArithmeticFunction (χ ·))) s = DirichletCharacter.LFunction χ s := by
    intro N _ χ
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact LSeries_congr (fun hn => by simp [toArithmeticFunction, hn]) s
  rw [e0, e1, e2, LSeries_zeta_coe_eq hs, hc χ₁, hc χ₂, hc (prodChar χ₁ χ₂)]
  ring

/-! ### Section 3: Integral representations and explicit bounds for ζ and L(s, χ) -/

private lemma continuousAt_ofReal_cpow_const {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ContinuousAt (fun x : ℝ => (x : ℂ) ^ c) t :=
  (continuousAt_cpow_const (Or.inl (by simp [ht]))).comp continuous_ofReal.continuousAt

/-- Bounded-coefficient integral transform `s ↦ ∫_{1}^∞ g(t) t^{-(s+1)} dt`, holomorphic on `Re s > 0`. -/
private lemma hasDerivAt_mellin_Ioi {g : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (1 : ℝ))))
    (hg_bound : ∀ t ∈ Ioi (1 : ℝ), ‖g t‖ ≤ B) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt (fun s : ℂ => ∫ t in Ioi (1 : ℝ), g t * (t : ℂ) ^ (-(s + 1)))
      (∫ t in Ioi (1 : ℝ), g t * (-(Complex.log (t : ℂ)) * (t : ℂ) ^ (-(s₀ + 1)))) s₀ := by
  let δ := s₀.re / 2
  have hδ : 0 < δ := half_pos hs₀
  have hball : Metric.ball s₀ δ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hbound_fun : IntegrableOn (fun t : ℝ => B * (2 / δ) * t ^ (-(1 + δ / 2))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + δ / 2) < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => g t * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => g t * (-(Complex.log (t : ℂ)) * (t : ℂ) ^ (-(s + 1))))
    (bound := fun t => B * (2 / δ) * t ^ (-(1 + δ / 2)))
    hball ?_ ?_ ?_ ?_ hbound_fun ?_).2
  · refine Eventually.of_forall fun s => ?_
    refine hg_meas.mul (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi)
    exact (continuousAt_ofReal_cpow_const (zero_lt_one.trans ht) _).continuousWithinAt
  · have hint : IntegrableOn (fun t : ℝ => B * t ^ (-(s₀.re + 1))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
    refine hint.mono' ?_ ?_
    · refine hg_meas.mul (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi)
      exact (continuousAt_ofReal_cpow_const (zero_lt_one.trans ht) _).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-(s₀ + 1)).re = -(s₀.re + 1) := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hg_bound t ht) (Real.rpow_nonneg ht_pos.le _)
  · refine hg_meas.mul (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi)
    have ht_pos : 0 < t := zero_lt_one.trans ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (ContinuousAt.neg ?_).mul (continuousAt_ofReal_cpow_const ht_pos _)
    exact (continuousAt_clog (Or.inl (by simp [ht_pos]))).comp continuous_ofReal.continuousAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have ht1 : 1 ≤ t := ht.le
    have hsre : δ ≤ s.re := by
      have hd : ‖s - s₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have hre_le : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      have h1 : -(s.re - s₀.re) ≤ ‖s - s₀‖ := (abs_le.mp (le_trans hre_le le_rfl)).1 |> fun h => by linarith
      dsimp only [δ] at *; linarith
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hlog : ‖Complex.log (t : ℂ)‖ = Real.log t := by
      rw [← Complex.ofReal_log ht_pos.le, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1)]
    rw [hlog]
    have hlog_le : Real.log t ≤ (2 / δ) * t ^ (δ / 2) := by
      have h1 : Real.log (t ^ (δ / 2)) ≤ t ^ (δ / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos _)
      rw [Real.log_rpow ht_pos] at h1
      have h2 : (δ / 2) * Real.log t ≤ t ^ (δ / 2) := by linarith
      calc
        Real.log t = (2 / δ) * ((δ / 2) * Real.log t) := by field_simp
        _ ≤ (2 / δ) * t ^ (δ / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hrpow_le : t ^ (-(s.re + 1)) ≤ t ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    calc
      ‖g t‖ * (Real.log t * t ^ (-(s.re + 1)))
          ≤ B * ((2 / δ) * t ^ (δ / 2) * t ^ (-(δ + 1))) := by
            refine mul_le_mul (hg_bound t ht)
              (mul_le_mul hlog_le hrpow_le (Real.rpow_nonneg ht_pos.le _) (by positivity))
              (mul_nonneg (Real.log_nonneg ht1) (Real.rpow_nonneg ht_pos.le _)) hB
      _ = B * (2 / δ) * (t ^ (δ / 2) * t ^ (-(δ + 1))) := by ring
      _ = B * (2 / δ) * t ^ (-(1 + δ / 2)) := by
            rw [← Real.rpow_add ht_pos]; congr 2; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have h1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const 1).neg
    have h2 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
      h1.const_cpow (Or.inl (ofReal_ne_zero.mpr ht_pos.ne'))
    have h3 : HasDerivAt (fun z : ℂ => g t * (t : ℂ) ^ (-(z + 1)))
        (g t * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1))) s := h2.const_mul (g t)
    have hEq : g t * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) =
        g t * (-(Complex.log (t : ℂ)) * (t : ℂ) ^ (-(s + 1))) := by ring
    rwa [hEq] at h3

/-- The regularized Riemann zeta function `ζ(s) - 1/(s - 1)` via Euler-Maclaurin on `Re s > 0`. -/
noncomputable def zetaReg (s : ℂ) : ℂ :=
  1 - s * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

private lemma aestronglyMeasurable_fract_Ioi :
    AEStronglyMeasurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) (volume.restrict (Ioi (1 : ℝ))) := by
  have hm : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    continuous_ofReal.measurable.comp (measurable_id.sub
      (measurable_from_top.comp Nat.measurable_floor))
  exact hm.aestronglyMeasurable

private lemma norm_fract_le_one {t : ℝ} (ht : 0 ≤ t) :
    ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
  have := Nat.lt_floor_add_one t
  linarith

lemma differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {s : ℂ | 0 < s.re} := by
  intro s hs
  have hd := hasDerivAt_mellin_Ioi (B := 1) zero_le_one aestronglyMeasurable_fract_Ioi
    (fun t ht => norm_fract_le_one (zero_lt_one.trans ht).le) hs
  exact ((hasDerivAt_const s (1 : ℂ)).sub ((hasDerivAt_id s).mul hd)).differentiableAt.differentiableWithinAt

lemma zetaReg_eq_riemannZeta_sub {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaReg s = riemannZeta s - (s - 1)⁻¹ := by
  let LHS : ℂ → ℂ := fun z => (z - 1) * zetaReg z + 1
  let RHS : ℂ → ℂ := Function.update (fun z => (z - 1) * riemannZeta z) 1 1
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have hLHS_an : AnalyticOnNhd ℂ LHS {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
    exact (((differentiableAt_id.sub_const 1).differentiableWithinAt.mul
      (differentiableOn_zetaReg z hz)).add_const 1)
  have hRHS_an : AnalyticOnNhd ℂ RHS {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) hopen
    rcases eq_or_ne z 1 with rfl | hz1
    · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt.differentiableWithinAt
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hEq : RHS =ᶠ[𝓝 w] fun u => (u - 1) * riemannZeta u := by
          filter_upwards [eventually_ne_nhds hw] with u hu using Function.update_of_ne hu ..
        exact (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq hEq)
      · simpa only [RHS, continuousAt_update_same] using riemannZeta_residue_one
    · have hEq : RHS =ᶠ[𝓝 z] fun u => (u - 1) * riemannZeta u := by
        filter_upwards [eventually_ne_nhds hz1] with u hu using Function.update_of_ne hu ..
      exact (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1)).congr_of_eventuallyEq hEq).differentiableWithinAt
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → zetaReg z = riemannZeta z - (z - 1)⁻¹ := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by simp [h] at hz
    have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.isBigO_of_le atTop fun n => ?_
      simp [Nat.card_Icc]
    have hS1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z :=
      (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz).congr' z (by
        filter_upwards [eventually_ne_atTop 0] with n hn; simp [hn])
    have hLS : LSeries (fun _ : ℕ => (1 : ℂ)) z =
        z * ∫ t in Ioi (1 : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1)) :=
      LSeries_eq_mul_integral (fun _ => (1 : ℂ)) zero_le_one hz hS1 hO
    have hrz : riemannZeta z =
        z * ∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz]
      have hcon : LSeries (fun n : ℕ => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℂ)) z =
          LSeries (fun _ : ℕ => (1 : ℂ)) z :=
        LSeries_congr (fun hn => by simp [hn]) z
      rw [hcon, hLS]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp [Nat.card_Icc]
    have hint_t : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (z - 1)⁻¹ := by
      have hfun : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) := by
        intro t ht
        have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        calc
          (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [cpow_one]
          _ = (t : ℂ) ^ (-z) := by rw [← cpow_add _ _ ht0]; congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hfun,
        integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
      simp only [ofReal_one, one_cpow]
      have hne : -z + 1 ≠ 0 := by intro h; apply hz1; linear_combination -h
      field_simp [hne, sub_ne_zero.mpr hz1]
      ring
    have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      calc
        (t : ℂ) ^ (-z) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [← cpow_add _ _ ht0]; congr 1; ring
        _ = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [cpow_one]
    have hint2 : IntegrableOn (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ (-z.re)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine h1.mono' ?_ ?_
      · refine (continuous_ofReal.measurable.comp (measurable_from_top.comp
          Nat.measurable_floor)).aestronglyMeasurable.mul
          (ContinuousOn.aestronglyMeasurable (fun t ht =>
            (continuousAt_ofReal_cpow_const (zero_lt_one.trans ht) _).continuousWithinAt) measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
          norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(z + 1)).re = -(z.re + 1) := by simp
        rw [hre]
        calc
          (⌊t⌋₊ : ℝ) * t ^ (-(z.re + 1)) ≤ t * t ^ (-(z.re + 1)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ (1 : ℝ) * t ^ (-(z.re + 1)) := by rw [Real.rpow_one]
          _ = t ^ (-z.re) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
    unfold zetaReg
    have hsub : ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1))) -
        (∫ t in Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      push_cast; ring
    rw [hsub, mul_sub, hint_t, ← hrz]
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hne]
    ring
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hnhds] with z hz
    have hz1 : z ≠ 1 := fun h => by simp [h] at hz
    simp only [LHS, RHS, Function.update_of_ne hz1, heq_gt1 z hz]
    have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hne]
    ring
  have hEq := hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hconv.isPreconnected h2mem hev hs
  simp only [LHS, RHS, Function.update_of_ne hs1] at hEq
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hne
  rw [mul_sub, mul_inv_cancel₀ hne]
  linear_combination hEq

lemma norm_zetaReg_le {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re) (hnorm : ‖s‖ ≤ 7 / 2) :
    ‖zetaReg s‖ ≤ 8 := by
  unfold zetaReg
  have hint_le : ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
    have hbound : ∫ t in Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) = 2 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    rw [← hbound]
    refine norm_integral_le_of_norm_le
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre' : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre']
    calc
      ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * t ^ (-(s.re + 1))
          ≤ 1 * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right (norm_fract_le_one ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
      _ = t ^ (-(s.re + 1)) := one_mul _
      _ ≤ t ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
  calc
    ‖1 - s * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖(1 : ℂ)‖ + ‖s * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_sub_le _ _
    _ = 1 + ‖s‖ * ‖∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by
          rw [norm_one, norm_mul]
    _ ≤ 1 + (7 / 2) * 2 := by gcongr
    _ = 8 := by norm_num

lemma re_riemannZeta_neg_at_near_one :
    (riemannZeta ((199 / 200 : ℝ) : ℂ)).re < 0 := by
  have hs_pos : 0 < ((199 / 200 : ℝ) : ℂ).re := by norm_num
  have hs_ne1 : ((199 / 200 : ℝ) : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hreg := zetaReg_eq_riemannZeta_sub hs_pos hs_ne1
  have hnorm : ‖zetaReg ((199 / 200 : ℝ) : ℂ)‖ ≤ 8 :=
    norm_zetaReg_le (by norm_num) (by simp; norm_num)
  have hre_le : (zetaReg ((199 / 200 : ℝ) : ℂ)).re ≤ 8 :=
    (Complex.re_le_norm _).trans hnorm
  have hinv : (((((199 / 200 : ℝ) : ℂ) - 1)⁻¹)).re = -200 := by
    have : (((199 / 200 : ℝ) : ℂ) - 1)⁻¹ = ((-200 : ℝ) : ℂ) := by push_cast; norm_num
    rw [this]; norm_num
  have hrz : riemannZeta ((199 / 200 : ℝ) : ℂ) =
      zetaReg ((199 / 200 : ℝ) : ℂ) + (((199 / 200 : ℝ) : ℂ) - 1)⁻¹ := by
    linear_combination -hreg
  rw [hrz, Complex.add_re, hinv]
  linarith

/-- Partial sum of a Dirichlet character `∑_{k=1}^N χ(k)`. -/
noncomputable def charPartialSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, χ k

lemma norm_charPartialSum_le_nat {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖charPartialSum χ n‖ ≤ n := by
  unfold charPartialSum
  calc
    ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
    _ = n := by simp

lemma norm_charPartialSum_le_mod {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (n : ℕ) :
    ‖charPartialSum χ n‖ ≤ N := by
  have hNpos : 0 < N := NeZero.pos N
  have hperiod : ∀ a : ℕ, ∑ k ∈ Finset.Ico a (a + N), χ k = 0 := by
    intro a
    have hsum0 : ∑ x : ZMod N, χ x = 0 := χ.sum_eq_zero_of_ne_one hχ
    have hbij : ∑ k ∈ Finset.Ico a (a + N), χ k = ∑ x : ZMod N, χ x := by
      refine Finset.sum_bij (fun k _ => (k : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Ico] at hk₁ hk₂
        have h1 : k₁ - a < N := by omega
        have h2 : k₂ - a < N := by omega
        have hsub : ((k₁ - a : ℕ) : ZMod N) = ((k₂ - a : ℕ) : ZMod N) := by
          have : ((k₁ - a : ℕ) : ZMod N) + (a : ZMod N) = ((k₂ - a : ℕ) : ZMod N) + (a : ZMod N) := by
            rw [← Nat.cast_add, ← Nat.cast_add, Nat.sub_add_cancel hk₁.1, Nat.sub_add_cancel hk₂.1]
            exact heq
          exact add_right_cancel this
        have hmod' : (k₁ - a) % N = (k₂ - a) % N := (ZMod.natCast_eq_natCast_iff' _ _ N).mp hsub
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
        omega
      · intro x _
        let r := (x - (a : ZMod N)).val
        refine ⟨a + r, Finset.mem_Ico.mpr ⟨Nat.le_add_right a r, by
          have : r < N := ZMod.val_lt _; omega⟩, ?_⟩
        simp [r]
    rw [hbij, hsum0]
  have hq : ∀ q r : ℕ, r < N → ∑ k ∈ Finset.Icc 1 (q * N + r), χ k = ∑ k ∈ Finset.Icc 1 r, χ k := by
    intro q
    induction q with
    | zero => intro r _; simp
    | succ q ih =>
      intro r hr
      have hsplit : Finset.Icc 1 ((q + 1) * N + r) =
          Finset.Icc 1 (q * N + r) ∪ Finset.Ico (q * N + r + 1) (q * N + r + 1 + N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
        have : (q + 1) * N + r = q * N + r + N := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * N + r))
          (Finset.Ico (q * N + r + 1) (q * N + r + 1 + N)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2
        omega
      rw [hsplit, Finset.sum_union hdisj, hperiod, add_zero, ih r hr]
  unfold charPartialSum
  have hdiv : n = (n / N) * N + (n % N) := by have := Nat.div_add_mod n N; linarith
  rw [hdiv, hq (n / N) (n % N) (Nat.mod_lt n hNpos)]
  calc
    ‖∑ k ∈ Finset.Icc 1 (n % N), χ k‖ ≤ ((n % N : ℕ) : ℝ) := norm_charPartialSum_le_nat χ (n % N)
    _ ≤ N := by exact_mod_cast (Nat.mod_lt n hNpos).le

lemma LFunction_eq_mul_integral {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) := by
  let LInt : ℂ → ℂ := fun z => z * ∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(z + 1))
  have hmeas : AEStronglyMeasurable (fun t : ℝ => charPartialSum χ ⌊t⌋₊) (volume.restrict (Ioi (1 : ℝ))) :=
    ((measurable_from_top : Measurable (charPartialSum χ)).comp Nat.measurable_floor).aestronglyMeasurable
  have hLInt_diff : DifferentiableOn ℂ LInt {z : ℂ | 0 < z.re} := by
    intro z hz
    have hd := hasDerivAt_mellin_Ioi (B := (N : ℝ)) (Nat.cast_nonneg N) hmeas
      (fun t _ => norm_charPartialSum_le_mod hχ ⌊t⌋₊) hz
    exact ((hasDerivAt_id z).mul hd).differentiableAt.differentiableWithinAt
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hopen
  have hLInt_an : AnalyticOnNhd ℂ LInt {z : ℂ | 0 < z.re} :=
    hLInt_diff.analyticOnNhd hopen
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] LInt := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hnhds] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (N : ℝ) (Eventually.of_forall fun n => ?_)
      simpa [charPartialSum] using norm_charPartialSum_le_mod hχ n
    have hS : LSeriesSummable (fun n : ℕ => χ n) z :=
      ZMod.LSeriesSummable_of_one_lt_re χ hz
    simpa [LInt, charPartialSum] using LSeries_eq_mul_integral (fun n : ℕ => χ n) le_rfl (by linarith) hS hO
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hLInt_an hconv.isPreconnected (by simp) hev hs

lemma norm_LFunction_le_of_re_ge_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re) (hnorm : ‖s‖ ≤ 7 / 2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 14 * Real.sqrt N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  rw [LFunction_eq_mul_integral hχ (by linarith), norm_mul]
  let B : ℝ → ℝ := fun t => (if t ≤ (N : ℝ) then t else (N : ℝ)) * t ^ (-(3 / 2 : ℝ))
  have hB1 : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc (1 : ℝ) (N : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc (fun t ht => ?_) |>.mono_set Ioc_subset_Icc_self
    exact (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  have hB2 : IntegrableOn (fun t : ℝ => (N : ℝ) * t ^ (-(3 / 2 : ℝ))) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hNpos).const_mul _
  have hB_int : IntegrableOn B (Ioi (1 : ℝ)) := by
    have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) (N : ℝ) ∪ Ioi (N : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi hN1).symm
    rw [hunion, integrableOn_union]
    constructor
    · refine hB1.congr_fun (fun t ht => ?_) measurableSet_Ioc
      have htpos : 0 < t := zero_lt_one.trans ht.1
      simp only [B, if_pos ht.2]
      calc
        t ^ (-(1 / 2 : ℝ)) = t ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by congr 1; norm_num
        _ = t ^ (1 : ℝ) * t ^ (-(3 / 2 : ℝ)) := Real.rpow_add htpos _ _
        _ = t * t ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
    · refine hB2.congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp only [B, if_neg (not_le.mpr (Set.mem_Ioi.mp ht))]
  have hInt_B : ∫ t in Ioi (1 : ℝ), B t ≤ 4 * Real.sqrt N := by
    have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) (N : ℝ) ∪ Ioi (N : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi hN1).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hB_int.mono_set (by rw [hunion]; exact subset_union_left))
      (hB_int.mono_set (by rw [hunion]; exact subset_union_right))]
    have h1 : ∫ t in Ioc (1 : ℝ) (N : ℝ), B t = 2 * (Real.sqrt N - 1) := by
      have hcon : ∫ t in Ioc (1 : ℝ) (N : ℝ), B t = ∫ t in (1 : ℝ)..(N : ℝ), t ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le hN1]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have htpos : 0 < t := zero_lt_one.trans ht.1
        simp only [B, if_pos ht.2]
        calc
          t * t ^ (-(3 / 2 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add htpos _ _).symm
          _ = t ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
      rw [hcon, integral_rpow (Or.inl (by norm_num))]
      have hhalf : (N : ℝ) ^ (-(1 / 2 : ℝ) + 1) = Real.sqrt N := by
        rw [Real.sqrt_eq_rpow]; congr 1; norm_num
      rw [hhalf, Real.one_rpow]
      ring
    have h2 : ∫ t in Ioi (N : ℝ), B t = 2 * Real.sqrt N := by
      have hcon : ∫ t in Ioi (N : ℝ), B t = (N : ℝ) * ∫ t in Ioi (N : ℝ), t ^ (-(3 / 2 : ℝ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [B, if_neg (not_le.mpr (Set.mem_Ioi.mp ht))]
      rw [hcon, integral_Ioi_rpow_of_lt (by norm_num) hNpos]
      have hpow : (N : ℝ) * (-(N : ℝ) ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1)) =
          2 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have h1' : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
        rw [h1']; ring
      rw [hpow]
      have hsq : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt N := by
        rw [Real.sqrt_eq_rpow]
        calc
          (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hNpos _ _).symm
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by congr 1; norm_num
      rw [hsq]
    rw [h1, h2]
    linarith
  have hle : ‖∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Ioi (1 : ℝ), B t := by
    refine norm_integral_le_of_norm_le hB_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre' : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre']
    have hcoef : ‖charPartialSum χ ⌊t⌋₊‖ ≤ if t ≤ (N : ℝ) then t else (N : ℝ) := by
      split_ifs
      · exact (norm_charPartialSum_le_nat χ ⌊t⌋₊).trans (Nat.floor_le ht_pos.le)
      · exact norm_charPartialSum_le_mod hχ ⌊t⌋₊
    have hrpow : t ^ (-(s.re + 1)) ≤ t ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    exact mul_le_mul hcoef hrpow (Real.rpow_nonneg ht_pos.le _) (by split_ifs <;> positivity)
  calc
    ‖s‖ * ‖∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖
        ≤ (7 / 2) * (4 * Real.sqrt N) :=
          mul_le_mul hnorm (hle.trans hInt_B) (norm_nonneg _) (by norm_num)
    _ = 14 * Real.sqrt N := by ring

lemma norm_LFunction_one_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ Real.log N + 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  rw [LFunction_eq_mul_integral hχ (by simp), one_mul]
  let B : ℝ → ℝ := fun t => (if t ≤ (N : ℝ) then t else (N : ℝ)) * t ^ (-(2 : ℝ))
  have hB1 : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc (1 : ℝ) (N : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc (fun t ht => ?_) |>.mono_set Ioc_subset_Icc_self
    exact (continuousAt_inv₀ (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  have hB2 : IntegrableOn (fun t : ℝ => (N : ℝ) * t ^ (-(2 : ℝ))) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hNpos).const_mul _
  have hB_int : IntegrableOn B (Ioi (1 : ℝ)) := by
    have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) (N : ℝ) ∪ Ioi (N : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi hN1).symm
    rw [hunion, integrableOn_union]
    constructor
    · refine hB1.congr_fun (fun t ht => ?_) measurableSet_Ioc
      have htpos : 0 < t := zero_lt_one.trans ht.1
      simp only [B, if_pos ht.2]
      rw [Real.rpow_neg htpos.le, Real.rpow_two]; field_simp
    · refine hB2.congr_fun (fun t ht => ?_) measurableSet_Ioi
      simp only [B, if_neg (not_le.mpr (Set.mem_Ioi.mp ht))]
  have hInt_B : ∫ t in Ioi (1 : ℝ), B t = Real.log N + 1 := by
    have hunion : Ioi (1 : ℝ) = Ioc (1 : ℝ) (N : ℝ) ∪ Ioi (N : ℝ) :=
      (Ioc_union_Ioi_eq_Ioi hN1).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hB_int.mono_set (by rw [hunion]; exact subset_union_left))
      (hB_int.mono_set (by rw [hunion]; exact subset_union_right))]
    have h1 : ∫ t in Ioc (1 : ℝ) (N : ℝ), B t = Real.log N := by
      have hcon : ∫ t in Ioc (1 : ℝ) (N : ℝ), B t = ∫ t in (1 : ℝ)..(N : ℝ), t⁻¹ := by
        rw [intervalIntegral.integral_of_le hN1]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have htpos : 0 < t := zero_lt_one.trans ht.1
        simp only [B, if_pos ht.2]
        rw [Real.rpow_neg htpos.le, Real.rpow_two]; field_simp
      rw [hcon, integral_inv_of_pos zero_lt_one hNpos, div_one]
    have h2 : ∫ t in Ioi (N : ℝ), B t = 1 := by
      have hcon : ∫ t in Ioi (N : ℝ), B t = (N : ℝ) * ∫ t in Ioi (N : ℝ), t ^ (-(2 : ℝ)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [B, if_neg (not_le.mpr (Set.mem_Ioi.mp ht))]
      rw [hcon, integral_Ioi_rpow_of_lt (by norm_num) hNpos]
      have : (-(2 : ℝ) + 1) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
      field_simp [hNpos.ne']
    rw [h1, h2]
  rw [← hInt_B]
  refine norm_integral_le_of_norm_le hB_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht_pos]
  have hre' : (-((1 : ℂ) + 1)).re = -(2 : ℝ) := by norm_num
  rw [hre']
  have hcoef : ‖charPartialSum χ ⌊t⌋₊‖ ≤ if t ≤ (N : ℝ) then t else (N : ℝ) := by
    split_ifs
    · exact (norm_charPartialSum_le_nat χ ⌊t⌋₊).trans (Nat.floor_le ht_pos.le)
    · exact norm_charPartialSum_le_mod hχ ⌊t⌋₊
  exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ht_pos.le _)

/-- For a quadratic Dirichlet character `χ ≠ 1`, `L(σ, χ)` is real for real `σ > 0`. -/
lemma LFunction_im_eq_zero_of_quadratic {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ ^ 2 = 1) (hχ : χ ≠ 1) {σ : ℝ} (hσ : 0 < σ) :
    (DirichletCharacter.LFunction χ (σ : ℂ)).im = 0 := by
  rw [LFunction_eq_mul_integral hχ (by simpa using hσ)]
  have hreal_sum : ∀ n : ℕ, (charPartialSum χ n).im = 0 := by
    intro n
    unfold charPartialSum
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsq (k : ZMod N) with h | h | h <;> simp [h]
  let I : ℝ := ∫ t in Ioi (1 : ℝ), (charPartialSum χ ⌊t⌋₊).re * t ^ (-(σ + 1))
  have hval : ∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * ((t : ℂ) ^ (-((σ : ℂ) + 1))) = (I : ℂ) := by
    have hcon : ∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * ((t : ℂ) ^ (-((σ : ℂ) + 1))) =
        ∫ t in Ioi (1 : ℝ), (((charPartialSum χ ⌊t⌋₊).re * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hpow : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
        have hexp : (-((σ : ℂ) + 1)) = ((-(σ + 1) : ℝ) : ℂ) := by push_cast; ring
        rw [hexp, Complex.ofReal_cpow ht_pos.le]
      have hcs : charPartialSum χ ⌊t⌋₊ = ((charPartialSum χ ⌊t⌋₊).re : ℂ) :=
        Complex.ext rfl (by simp [hreal_sum])
      rw [Complex.ofReal_mul, ← hcs, ← hpow]
    rw [hcon]
    exact integral_ofReal
  rw [hval, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- For a nontrivial quadratic Dirichlet character `χ`, `L(1, χ).re > 0`. -/
lemma LFunction_one_re_pos_of_quadratic {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hsq : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    0 < (DirichletCharacter.LFunction χ 1).re := by
  have hne : DirichletCharacter.LFunction χ 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have him : (DirichletCharacter.LFunction χ 1).im = 0 := by
    simpa using LFunction_im_eq_zero_of_quadratic hsq hχ zero_lt_one
  have hre_ne : (DirichletCharacter.LFunction χ 1).re ≠ 0 := fun h0 => hne (Complex.ext h0 him)
  have hge : 0 ≤ (DirichletCharacter.LFunction χ 1).re := by
    have hcont : ContinuousAt (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).re) 1 :=
      (Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
        Complex.continuous_ofReal)).continuousAt
    have htend : Tendsto (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).re) (𝓝[>] (1 : ℝ))
        (𝓝 (DirichletCharacter.LFunction χ 1).re) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hxC : 1 < (x : ℂ).re := by simpa using hx
    have hprod : 0 < (riemannZeta (x : ℂ) * DirichletCharacter.LFunction χ (x : ℂ)) := by
      have hconv : riemannZeta (x : ℂ) * DirichletCharacter.LFunction χ (x : ℂ) =
          LSeries (χ.zetaMul : ℕ → ℂ) (x : ℂ) := by
        rw [DirichletCharacter.zetaMul,
          ArithmeticFunction.LSeries_mul' (LSeriesSummable_zeta_coe hxC)
            (LSeriesSummable_dirichletChar χ hxC),
          LSeries_zeta_coe_eq hxC, DirichletCharacter.LFunction_eq_LSeries χ hxC]
        congr 1
        exact (LSeries_congr (fun hn => by simp [toArithmeticFunction, hn]) _).symm
      rw [hconv]
      refine LSeries.positive (DirichletCharacter.zetaMul_nonneg hsq)
        (by rw [χ.isMultiplicative_zetaMul.map_one]; exact zero_lt_one) ?_
      have habs : LSeries.abscissaOfAbsConv (χ.zetaMul : ℕ → ℂ) ≤ 1 :=
        LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h =>
          χ.LSeriesSummable_zetaMul h
      exact habs.trans_lt (by exact_mod_cast hx)
    have hz_pos : 0 < riemannZeta (x : ℂ) := by
      rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hxC]
      refine LSeries.positive (fun n => by cases n <;> simp) (by simp) ?_
      have habs : LSeries.abscissaOfAbsConv
          (fun n : ℕ => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℂ)) ≤ 1 :=
        LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h =>
          ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h
      exact habs.trans_lt (by exact_mod_cast hx)
    have hL_im : (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 :=
      LFunction_im_eq_zero_of_quadratic hsq hχ (zero_lt_one.trans hx)
    have hz_re : 0 < (riemannZeta (x : ℂ)).re := (Complex.lt_def.mp hz_pos).1
    have hz_im : (riemannZeta (x : ℂ)).im = 0 := (Complex.lt_def.mp hz_pos).2.symm
    have hp_re : 0 < (riemannZeta (x : ℂ) * DirichletCharacter.LFunction χ (x : ℂ)).re :=
      (Complex.lt_def.mp hprod).1
    rw [Complex.mul_re, hz_im, hL_im, mul_zero, sub_zero] at hp_re
    exact (pos_of_mul_pos_right hp_re hz_re.le).le
  exact lt_of_le_of_ne hge hre_ne.symm

/-- Integrability of `t ↦ charPartialSum χ ⌊t⌋₊ * t^(-2)` on `Ioi 1`. -/
private lemma integrableOn_charPartialSum_sq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) :
    IntegrableOn (fun t : ℝ => charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1))) (Ioi (1 : ℝ)) := by
  have hB : IntegrableOn (fun t : ℝ => (N : ℝ) * t ^ (-(2 : ℝ))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  refine hB.mono' ?_ ?_
  · exact ((measurable_from_top : Measurable (charPartialSum χ)).comp
      Nat.measurable_floor).aestronglyMeasurable.mul
      (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (continuousAt_ofReal_cpow_const (zero_lt_one.trans ht) _).continuousWithinAt) measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre' : (-((1 : ℂ) + 1)).re = -(2 : ℝ) := by norm_num
    rw [hre']
    exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le_mod hχ ⌊t⌋₊)
      (Real.rpow_nonneg ht_pos.le _)

/-- For `χ ≠ 1`, the prefix sums `∑_{k=1}^N χ(k) / k` converge to `L(1, χ)`. -/
lemma tendsto_partialSum_div_LFunction_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k / (k : ℂ)) atTop
      (𝓝 (DirichletCharacter.LFunction χ 1)) := by
  rw [LFunction_eq_mul_integral hχ (by simp), one_mul]
  have hint_all := integrableOn_charPartialSum_sq hχ
  have hpiece : ∀ m : ℕ, 1 ≤ m →
      ∫ t in Ioc (1 : ℝ) (m : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1)) =
        (∑ k ∈ Finset.Icc 1 (m - 1), χ k / (k : ℂ)) - charPartialSum χ (m - 1) / (m : ℂ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [charPartialSum]
    | succ m hm ih =>
      have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hunion : Ioc (1 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Ioc (1 : ℝ) (m : ℝ) ∪ Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (Ioc_union_Ioc_eq_Ioc h1m hmm1).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_all.mono_set Ioc_subset_Ioi_self)
        (hint_all.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h1m)))]
      rw [ih]
      have hstep : ∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1)) =
          charPartialSum χ m * ((m : ℂ)⁻¹ - ((m + 1 : ℕ) : ℂ)⁻¹) := by
        have hcon : ∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
            charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1)) =
            charPartialSum χ m * ∫ t in Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
              ((t ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
          rw [integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hfl : ⌊t⌋₊ = m := by
            rw [Nat.floor_eq_iff (by linarith [h1m, ht.1])]
            exact ⟨ht.1.le, by simpa using ht.2⟩
          rw [hfl]
          congr 1
          have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1.le
          have hexp : (-((1 : ℂ) + 1)) = ((-(2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hexp, Complex.ofReal_cpow ht_pos.le]
        let J : ℝ := ∫ t in Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ), t ^ (-(2 : ℝ))
        have hint_real : ∫ t in Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ), ((t ^ (-(2 : ℝ)) : ℝ) : ℂ) = (J : ℂ) :=
          integral_ofReal
        have hJ : J = (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
          dsimp only [J]
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hmm1,
            integral_rpow (Or.inr ⟨by norm_num, by
              intro h0
              rw [Set.uIcc_of_le hmm1] at h0
              linarith [h0.1]⟩)]
          have : (-(2 : ℝ) + 1) = -1 := by norm_num
          rw [this, Real.rpow_neg_one, Real.rpow_neg_one]
          ring
        rw [hcon, hint_real, hJ]
        push_cast
        ring
      rw [hstep]
      have hm1sub : m + 1 - 1 = m := by omega
      rw [hm1sub]
      have hsum_step : ∑ k ∈ Finset.Icc 1 m, χ k / (k : ℂ) =
          (∑ k ∈ Finset.Icc 1 (m - 1), χ k / (k : ℂ)) + χ m / (m : ℂ) := by
        have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have hps_step : charPartialSum χ m = charPartialSum χ (m - 1) + χ m := by
        unfold charPartialSum
        have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      rw [hsum_step, hps_step]
      ring
  have htend_int : Tendsto (fun n : ℕ => ∫ t in Ioc (1 : ℝ) ((n + 1 : ℕ) : ℝ),
      charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1))) atTop
      (𝓝 (∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1)))) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ)) hint_all
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine h1.congr' ?_
    filter_upwards with n
    have h1le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact intervalIntegral.integral_of_le h1le
  have htend_err : Tendsto (fun n : ℕ => charPartialSum χ n / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ => (N : ℝ) / ((n + 1 : ℕ) : ℝ))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_charPartialSum_le_mod hχ n) (Nat.cast_nonneg _)
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsum_tend : Tendsto (fun n : ℕ =>
      (∫ t in Ioc (1 : ℝ) ((n + 1 : ℕ) : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1))) +
      charPartialSum χ n / ((n + 1 : ℕ) : ℂ)) atTop
      (𝓝 (∫ t in Ioi (1 : ℝ), charPartialSum χ ⌊t⌋₊ * (t : ℂ) ^ (-((1 : ℂ) + 1)))) := by
    simpa using htend_int.add htend_err
  refine hsum_tend.congr fun n => ?_
  rw [hpiece (n + 1) (Nat.succ_pos n)]
  simp

lemma LFunction_jacobiChar_one_pos (m : ℕ) [NeZero m] (hm : Odd m) (hsf : Squarefree m)
    (h1 : 1 < m) :
    0 < (DirichletCharacter.LFunction (jacobiChar m hm) 1).re :=
  LFunction_one_re_pos_of_quadratic (jacobiChar_sq_eq_one m hm) (jacobiChar_ne_one hm hsf h1)

lemma LFunction_jacobiChar_one_eq_tsum_limit (m : ℕ) [NeZero m] (hm : Odd m) (hsf : Squarefree m)
    (h1 : 1 < m) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (jacobiSym (n : ℤ) m : ℝ) / (n : ℝ))
      atTop (𝓝 (DirichletCharacter.LFunction (jacobiChar m hm) 1).re) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (tendsto_partialSum_div_LFunction_one (jacobiChar_ne_one hm hsf h1))
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [jacobiChar_apply_nat]
  let q : ℝ := (jacobiSym (n : ℤ) m : ℝ) / (n : ℝ)
  have hcast : ((jacobiSym (n : ℤ) m : ℂ) / (n : ℂ)) = (q : ℂ) := by
    dsimp only [q]
    rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  rw [hcast, Complex.ofReal_re]

/-! ### Section 4: Estermann's Master Inequality -/

private lemma iteratedDeriv_sub_one_inv (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    iteratedDeriv n (fun z : ℂ => (z - 1)⁻¹) s =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((s - 1) ^ (n + 1))⁻¹ := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hEq : iteratedDeriv n (fun z : ℂ => (z - 1)⁻¹) =ᶠ[𝓝 s]
        fun z => (-1 : ℂ) ^ n * (n.factorial : ℂ) * ((z - 1) ^ (n + 1))⁻¹ := by
      filter_upwards [eventually_ne_nhds hs] with z hz using ih hz
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    have hbase : HasDerivAt (fun z : ℂ => (z - 1) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (s - 1) ^ n * 1) s :=
      ((hasDerivAt_id s).sub_const 1).pow (n + 1)
    have hne : (s - 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
    have hinv : HasDerivAt (fun z : ℂ => ((z - 1) ^ (n + 1))⁻¹)
        (-(((n + 1 : ℕ) : ℂ) * (s - 1) ^ n * 1) / ((s - 1) ^ (n + 1)) ^ 2) s :=
      hbase.inv hne
    rw [(hinv.const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ))).deriv]
    rw [Nat.factorial_succ]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hp1 : (s - 1) ^ (n + 2) ≠ 0 := pow_ne_zero _ hs1
    push_cast
    field_simp [hs1, hne, hp1]
    ring

private lemma log_six_fifths_gt_one_sixth : (1 / 6 : ℝ) < Real.log (6 / 5 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (1 / 6 : ℝ) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have h2 : Real.exp 1 < (6 / 5 : ℝ) ^ 6 :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : Real.exp (1 / 6 : ℝ) ^ 6 < (6 / 5 : ℝ) ^ 6 := h1.trans_lt h2
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow

/-- **Estermann's Master Inequality (1948):**
Suppose `a : ℕ → ℂ` has nonnegative real entries with `a 1 = 1` and `abscissaOfAbsConv a ≤ 1`,
and `G` is holomorphic on the closed disk `‖s - 2‖ ≤ 3/2` with `‖G s‖ ≤ M` on the circle
`‖s - 2‖ = 3/2`, such that `G s + λ / (s - 1) = LSeries a s` for `Re s > 1`.
Then for any real `σ ∈ [3/4, 1)` with `(G σ + λ / (σ - 1)).re ≤ 0`, we have
`λ ≥ (1 - σ) / (4 * (12 * M) ^ (6 * (1 - σ)))`. -/
theorem estermann_master_ineq
    {a : ℕ → ℂ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 1 = 1)
    (habs : LSeries.abscissaOfAbsConv a ≤ 1)
    {G : ℂ → ℂ} {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 1 ≤ M)
    (hG_diff : DifferentiableOn ℂ G (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)))
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s + (lam : ℂ) / (s - 1) = LSeries a s)
    (hG_bound : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖G s‖ ≤ M)
    {σ : ℝ} (hσ_lo : 3 / 4 ≤ σ) (hσ_hi : σ < 1)
    (hF_le : (G (σ : ℂ) + (lam : ℂ) / ((σ : ℂ) - 1)).re ≤ 0) :
    (1 - σ) / (4 * (12 * M) ^ (6 * (1 - σ))) ≤ lam := by
  let R : NNReal := ⟨3 / 2, by norm_num⟩
  have hR_coe : (R : ℝ) = 3 / 2 := rfl
  have hR_pos : (0 : ℝ) < (R : ℝ) := by rw [hR_coe]; norm_num
  let c : ℕ → ℂ := fun n => iteratedDeriv n G 2 / (n.factorial : ℂ)
  let b : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * c n
  have hDiffCont : DiffContOnCl ℂ G (Metric.ball (2 : ℂ) (R : ℝ)) :=
    (hG_diff.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hb_norm : ∀ n : ℕ, ‖b n‖ ≤ M / (R : ℝ) ^ n := by
    intro n
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hDiffCont hG_bound
    simp only [b, c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
      Complex.norm_natCast]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_iff₀ hfac]
    calc
      ‖iteratedDeriv n G 2‖ ≤ (n.factorial : ℝ) * M / (R : ℝ) ^ n := hC
      _ = M / (R : ℝ) ^ n * (n.factorial : ℝ) := by ring
  have hball_mem : (σ : ℂ) ∈ Metric.eball (2 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr ?_
    rw [Complex.dist_eq]
    have hsub : (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    rw [hR_coe]; linarith
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp_rad : (R : ENNReal) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p M fun n => ?_
    have hnorm_p : ‖p n‖ = ‖c n‖ := by simp [p]
    have hc_eq : ‖c n‖ = ‖b n‖ := by simp [b]
    rw [hnorm_p, hc_eq]
    have h1 := hb_norm n
    have hRp : 0 < (R : ℝ) ^ n := pow_pos hR_pos n
    calc
      ‖b n‖ * (R : ℝ) ^ n ≤ (M / (R : ℝ) ^ n) * (R : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right h1 hRp.le
      _ = M := div_mul_cancel₀ M hRp.ne'
  have hG_an : AnalyticOn ℂ G (Metric.eball (2 : ℂ) (R : ENNReal)) := by
    have hsub : Metric.eball (2 : ℂ) (R : ENNReal) ⊆ Metric.closedBall (2 : ℂ) (R : ℝ) := by
      intro z hz
      rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal] at hz
      rw [Metric.mem_closedBall]
      exact ((ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hz).le
    exact ((hG_diff.mono hsub).analyticOnNhd Metric.isOpen_eball).analyticOn
  have hFPS := hG_an.hasFPowerSeriesOnSubball (ENNReal.coe_pos.mpr (by exact_mod_cast hR_pos)) hp_rad
  have hHasSum_G : HasSum (fun n : ℕ => b n * ((2 - σ : ℝ) : ℂ) ^ n) (G (σ : ℂ)) := by
    have hs := hFPS.hasSum_sub hball_mem
    refine hs.congr_fun fun n => ?_
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, b]
    have hsub : ((σ : ℂ) - 2) = (-1 : ℂ) * ((2 - σ : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, mul_pow]
    ring
  have h1lt2E : (1 : EReal) < ((2 : ℝ) : EReal) := by
    exact_mod_cast (by norm_num : (1 : ℝ) < 2)
  have hb_pos : ∀ n : ℕ, 0 ≤ (b n).re + lam := by
    intro n
    have hEq_nhds : G =ᶠ[𝓝 (2 : ℂ)] (LSeries a - fun z => (lam : ℂ) * (z - 1)⁻¹) := by
      have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
      filter_upwards [hnhds] with z hz
      have := hG_eq z hz
      rw [div_eq_mul_inv] at this
      simp only [Pi.sub_apply]
      linear_combination this
    have hderiv_eq : iteratedDeriv n G 2 =
        iteratedDeriv n (LSeries a) 2 - (lam : ℂ) * iteratedDeriv n (fun z : ℂ => (z - 1)⁻¹) 2 := by
      rw [hEq_nhds.iteratedDeriv_eq]
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
      have h2m : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
      have h1 : ContDiffAt ℂ n (LSeries a) 2 := by
        have hdiff : DifferentiableOn ℂ (LSeries a) {z : ℂ | 1 < z.re} := by
          intro z hz
          exact (LSeries_differentiableOn a z (habs.trans_lt (by exact_mod_cast hz))).mono
            (fun w hw => habs.trans_lt (by exact_mod_cast hw))
        exact (hdiff.contDiffOn hopen).contDiffAt (hopen.mem_nhds h2m)
      have h2 : ContDiffAt ℂ n (fun z : ℂ => (z - 1)⁻¹) 2 := by
        have hdiff : DifferentiableOn ℂ (fun z : ℂ => (z - 1)⁻¹) {z : ℂ | 1 < z.re} := by
          intro z hz
          have hzre : 1 < z.re := hz
          have hz1 : z - 1 ≠ 0 := by
            intro h0
            have := congrArg Complex.re h0
            simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
            linarith
          exact ((differentiableAt_id.sub_const (1 : ℂ)).inv hz1).differentiableWithinAt
        exact (hdiff.contDiffOn hopen).contDiffAt (hopen.mem_nhds h2m)
      have h2' : ContDiffAt ℂ n (fun z : ℂ => (lam : ℂ) * (z - 1)⁻¹) 2 :=
        contDiffAt_const.mul h2
      rw [iteratedDeriv_sub h1 h2', iteratedDeriv_const_mul_field]
    have hinv2 := iteratedDeriv_sub_one_inv n (s := (2 : ℂ)) (by norm_num)
    have h2sub1 : (((2 : ℂ) - 1) ^ (n + 1))⁻¹ = 1 := by norm_num
    rw [h2sub1, mul_one] at hinv2
    have hb_eq : b n + (lam : ℂ) =
        (-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2 / (n.factorial : ℂ) := by
      simp only [b, c, hderiv_eq, hinv2]
      have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← pow_add, Even.neg_one_pow ⟨n, rfl⟩]
      rw [← mul_div_assoc, mul_sub, sub_div]
      have hcancel : (-1 : ℂ) ^ n * ((lam : ℂ) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))) / (n.factorial : ℂ) =
          (lam : ℂ) := by
        calc
          (-1 : ℂ) ^ n * ((lam : ℂ) * ((-1 : ℂ) ^ n * (n.factorial : ℂ))) / (n.factorial : ℂ)
              = ((lam : ℂ) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n)) * (n.factorial : ℂ) / (n.factorial : ℂ) := by ring
          _ = (lam : ℂ) := by rw [hsign, mul_one, mul_div_cancel_right₀ _ hfac0]
      rw [hcancel]
      ring
    have halt : 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) ((2 : ℝ) : ℂ) :=
      LSeries.iteratedDeriv_alternating ha0 (habs.trans_lt h1lt2E) n
    have hre_alt : 0 ≤ ((-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2).re := by
      simpa using (Complex.le_def.mp halt).1
    have hre_b : (b n).re + lam =
        ((-1 : ℂ) ^ n * iteratedDeriv n (LSeries a) 2).re / (n.factorial : ℝ) := by
      have := congrArg Complex.re hb_eq
      simp only [Complex.add_re, Complex.ofReal_re] at this
      rw [this, div_eq_mul_inv, Complex.mul_re]
      have hinv_re : ((n.factorial : ℂ)⁻¹).re = (n.factorial : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      have hinv_im : ((n.factorial : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      rw [hinv_re, hinv_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hre_b]
    exact div_nonneg hre_alt (Nat.cast_nonneg _)
  have hb0_ge : 1 ≤ (b 0).re + lam := by
    have h0 : b 0 + (lam : ℂ) = LSeries a 2 := by
      have h := hG_eq 2 (by simp)
      simp only [b, c, pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
        div_one]
      have : (2 : ℂ) - 1 = 1 := by norm_num
      rw [this, div_one] at h
      exact h
    have hsum : Summable (LSeries.term a 2) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt h1lt2E)
    have hterm1 : LSeries.term a 2 1 = 1 := by simp [LSeries.term_of_ne_zero, ha1]
    have hle_tsum : (1 : ℝ) ≤ (LSeries a 2).re := by
      rw [LSeries, Complex.re_tsum hsum]
      have hnonneg : ∀ k : ℕ, 0 ≤ (LSeries.term a 2 k).re := fun k => by
        have h := LSeries.term_nonneg (ha0 k) 2
        exact (Complex.le_def.mp (by simpa using h)).1
      have h1 : (LSeries.term a 2 1).re ≤ ∑' k : ℕ, (LSeries.term a 2 k).re :=
        Summable.le_tsum (Complex.reCLM.summable hsum) 1 (fun k _ => hnonneg k)
      rw [hterm1, Complex.one_re] at h1
      exact h1
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  let x : ℝ := 2 - σ
  have hx_gt1 : 1 < x := by dsimp [x]; linarith
  have hx_le : x ≤ 5 / 4 := by dsimp [x]; linarith
  have hratio_le : x / (R : ℝ) ≤ 5 / 6 := by
    rw [hR_coe]; dsimp [x]; linarith
  have hratio_pos : 0 < x / (R : ℝ) := div_pos (by linarith) hR_pos
  let N : ℕ := Nat.floor (Real.log (12 * M) / Real.log (6 / 5 : ℝ)) + 1
  have hSum_re : HasSum (fun n : ℕ => (b n).re * x ^ n) (G (σ : ℂ)).re := by
    have h := (Complex.reCLM.hasSum hHasSum_G)
    refine h.congr_fun fun n => ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, x]
  have hsplit : (G (σ : ℂ)).re =
      (∑ n ∈ range N, (b n).re * x ^ n) + ∑' n : ℕ, (b (n + N)).re * x ^ (n + N) := by
    rw [← hSum_re.tsum_eq]
    exact (hSum_re.summable.sum_add_tsum_nat_add N).symm
  have hfin_ge : 1 - lam * ((x ^ N - 1) / (1 - σ)) ≤ ∑ n ∈ range N, (b n).re * x ^ n := by
    have hrew : ∑ n ∈ range N, (b n).re * x ^ n =
        (∑ n ∈ range N, ((b n).re + lam) * x ^ n) - lam * ∑ n ∈ range N, x ^ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew]
    have hpos_ge : 1 ≤ ∑ n ∈ range N, ((b n).re + lam) * x ^ n := by
      have h0mem : 0 ∈ range N := Finset.mem_range.mpr (Nat.succ_pos _)
      calc
        1 ≤ ((b 0).re + lam) * x ^ 0 := by simpa using hb0_ge
        _ ≤ ∑ n ∈ range N, ((b n).re + lam) * x ^ n :=
          Finset.single_le_sum (fun n _ => mul_nonneg (hb_pos n) (pow_nonneg (by linarith) n)) h0mem
    have hgeom : ∑ n ∈ range N, x ^ n = (x ^ N - 1) / (1 - σ) := by
      rw [geom_sum_eq (ne_of_gt hx_gt1)]
      congr 1; dsimp [x]; ring
    rw [hgeom]
    linarith
  have htail_le : |∑' n : ℕ, (b (n + N)).re * x ^ (n + N)| ≤ 1 / 2 := by
    have hgeom_eq : (fun n : ℕ => M * (5 / 6 : ℝ) ^ (n + N)) =
        fun n => (M * (5 / 6 : ℝ) ^ N) * (5 / 6 : ℝ) ^ n := by
      ext n; rw [pow_add]; ring
    have hgeom_sum : Summable (fun n : ℕ => M * (5 / 6 : ℝ) ^ (n + N)) := by
      rw [hgeom_eq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm_le : ∀ n : ℕ, |(b (n + N)).re * x ^ (n + N)| ≤ M * (5 / 6 : ℝ) ^ (n + N) := by
      intro n
      have hxnn : 0 ≤ x := by linarith
      rw [abs_mul, abs_of_nonneg (pow_nonneg hxnn _)]
      calc
        |(b (n + N)).re| * x ^ (n + N) ≤ ‖b (n + N)‖ * x ^ (n + N) :=
          mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg hxnn _)
        _ ≤ (M / (R : ℝ) ^ (n + N)) * x ^ (n + N) :=
          mul_le_mul_of_nonneg_right (hb_norm (n + N)) (pow_nonneg hxnn _)
        _ = M * (x / (R : ℝ)) ^ (n + N) := by rw [div_pow]; ring
        _ ≤ M * (5 / 6 : ℝ) ^ (n + N) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hratio_pos.le hratio_le _) (by linarith)
    have hs1 : Summable (fun n : ℕ => |(b (n + N)).re * x ^ (n + N)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hgeom_sum
    have hs1_norm : Summable (fun n : ℕ => ‖(b (n + N)).re * x ^ (n + N)‖) := by
      simpa only [Real.norm_eq_abs] using hs1
    have habs_le : |∑' n : ℕ, (b (n + N)).re * x ^ (n + N)| ≤ ∑' n : ℕ, M * (5 / 6 : ℝ) ^ (n + N) := by
      calc
        |∑' n : ℕ, (b (n + N)).re * x ^ (n + N)|
            = ‖∑' n : ℕ, (b (n + N)).re * x ^ (n + N)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' n : ℕ, ‖(b (n + N)).re * x ^ (n + N)‖ := norm_tsum_le_tsum_norm hs1_norm
        _ = ∑' n : ℕ, |(b (n + N)).re * x ^ (n + N)| := by simp only [Real.norm_eq_abs]
        _ ≤ ∑' n : ℕ, M * (5 / 6 : ℝ) ^ (n + N) := hs1.tsum_le_tsum hterm_le hgeom_sum
    have hgeom_val : ∑' n : ℕ, M * (5 / 6 : ℝ) ^ (n + N) = 6 * M * (5 / 6 : ℝ) ^ N := by
      rw [hgeom_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have h65_gt : 12 * M < (6 / 5 : ℝ) ^ N := by
      have hlog_pos : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
      have hN_gt : Real.log (12 * M) / Real.log (6 / 5 : ℝ) < (N : ℝ) := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (Real.log (12 * M) / Real.log (6 / 5 : ℝ))
      have hmul : Real.log (12 * M) < (N : ℝ) * Real.log (6 / 5 : ℝ) :=
        (div_lt_iff₀ hlog_pos).mp hN_gt
      rw [← Real.log_pow] at hmul
      exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp hmul
    have hpow_le : 6 * M * (5 / 6 : ℝ) ^ N ≤ 1 / 2 := by
      have hinv : (5 / 6 : ℝ) ^ N = ((6 / 5 : ℝ) ^ N)⁻¹ := by
        rw [← inv_pow]; norm_num
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    exact habs_le.trans (hgeom_val.le.trans hpow_le)
  have hinv_re : ((lam : ℂ) / ((σ : ℂ) - 1)).re = -(lam / (1 - σ)) := by
    have hne : (1 - σ : ℝ) ≠ 0 := by linarith
    have : (lam : ℂ) / ((σ : ℂ) - 1) = ((-(lam / (1 - σ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      have hneC : (σ : ℂ) - 1 ≠ 0 := by
        intro h; apply hne; have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at this
        linarith
      have hneC' : (1 : ℂ) - (σ : ℂ) ≠ 0 := by intro h; apply hneC; linear_combination -h
      field_simp [hneC, hneC']; ring
    rw [this, Complex.ofReal_re]
  rw [Complex.add_re, hinv_re] at hF_le
  have hkey : 1 / 2 ≤ lam * x ^ N / (1 - σ) := by
    have htail_ge : -(1 / 2 : ℝ) ≤ ∑' n : ℕ, (b (n + N)).re * x ^ (n + N) :=
      neg_le_of_abs_le htail_le
    have h1 : 1 - lam * ((x ^ N - 1) / (1 - σ)) - 1 / 2 ≤ (G (σ : ℂ)).re := by linarith
    have halg : lam * ((x ^ N - 1) / (1 - σ)) + lam / (1 - σ) = lam * x ^ N / (1 - σ) := by
      have hne : (1 - σ) ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have hxN_le : x ^ N ≤ 2 * (12 * M) ^ (6 * (1 - σ)) := by
    have h12M : 1 < 12 * M := by linarith
    have hlog12M : 0 < Real.log (12 * M) := Real.log_pos h12M
    have hN_le : (N : ℝ) ≤ 6 * Real.log (12 * M) + 1 := by
      have hfl : (Nat.floor (Real.log (12 * M) / Real.log (6 / 5 : ℝ)) : ℝ) ≤
          Real.log (12 * M) / Real.log (6 / 5 : ℝ) :=
        Nat.floor_le (div_nonneg hlog12M.le (Real.log_pos (by norm_num)).le)
      have hdiv : Real.log (12 * M) / Real.log (6 / 5 : ℝ) ≤ 6 * Real.log (12 * M) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have := log_six_fifths_gt_one_sixth
        nlinarith
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    have hlogx : Real.log x ≤ 1 - σ := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
      dsimp [x] at this ⊢; linarith
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_gt1.le
    have hlog_lhs : Real.log (x ^ N) ≤ 6 * (1 - σ) * Real.log (12 * M) + (1 - σ) := by
      rw [Real.log_pow]
      calc
        (N : ℝ) * Real.log x ≤ (6 * Real.log (12 * M) + 1) * (1 - σ) :=
          mul_le_mul hN_le hlogx hlogx_nonneg (by positivity)
        _ = 6 * (1 - σ) * Real.log (12 * M) + (1 - σ) := by ring
    have hexp_1ms : Real.exp (1 - σ) ≤ 2 := by
      have h1 : Real.exp (1 - σ) ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have hpow : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have he : Real.exp 1 ≤ (2 : ℝ) ^ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
        exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp (hpow.le.trans he)
      exact h1.trans h2
    calc
      x ^ N = Real.exp (Real.log (x ^ N)) := (Real.exp_log (pow_pos (by linarith) N)).symm
      _ ≤ Real.exp (6 * (1 - σ) * Real.log (12 * M) + (1 - σ)) := Real.exp_le_exp.mpr hlog_lhs
      _ = Real.exp (1 - σ) * Real.exp (Real.log (12 * M) * (6 * (1 - σ))) := by
            rw [Real.exp_add]; ring_nf
      _ = Real.exp (1 - σ) * (12 * M) ^ (6 * (1 - σ)) := by
            rw [Real.rpow_def_of_pos (by linarith)]
      _ ≤ 2 * (12 * M) ^ (6 * (1 - σ)) :=
            mul_le_mul_of_nonneg_right hexp_1ms (Real.rpow_nonneg (by linarith) _)
  have h1ms_pos : 0 < 1 - σ := by linarith
  have hden_pos : 0 < 4 * (12 * M) ^ (6 * (1 - σ)) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hkey' : (1 - σ) / 2 ≤ lam * x ^ N := by
    have := (le_div_iff₀ h1ms_pos).mp hkey; linarith
  have hkey'' : (1 - σ) / 2 ≤ lam * (2 * (12 * M) ^ (6 * (1 - σ))) :=
    hkey'.trans (mul_le_mul_of_nonneg_left hxN_le hlam)
  linarith

/-! ### Section 5: Siegel's Theorem at exponent `1 / 10` for Jacobi characters -/

private lemma siegel_case_no_zero {m : ℕ} [NeZero m] (hm : Odd m) (hsf : Squarefree m) (h1 : 1 < m)
    (hpos_val : 0 < (DirichletCharacter.LFunction (jacobiChar m hm) ((199 / 200 : ℝ) : ℂ)).re) :
    (1 / 800 : ℝ) * (12 * (140 * Real.sqrt m + 2 * (Real.log m + 1) + 1)) ^ (-(3 / 100 : ℝ)) ≤
      (DirichletCharacter.LFunction (jacobiChar m hm) 1).re := by
  let χ := jacobiChar m hm
  have hχ : χ ≠ 1 := jacobiChar_ne_one hm hsf h1
  have hsq : χ ^ 2 = 1 := jacobiChar_sq_eq_one m hm
  let H : ℂ → ℂ := DirichletCharacter.LFunction χ
  have hH_diff : Differentiable ℂ H := DirichletCharacter.differentiable_LFunction hχ
  let G : ℂ → ℂ := fun s => zetaReg s * H s + dslope H 1 s
  let lam : ℝ := (H 1).re
  have hlam_pos : 0 < lam := LFunction_one_re_pos_of_quadratic hsq hχ
  have hH1_eq : H 1 = (lam : ℂ) :=
    Complex.ext rfl (by simpa [H, χ] using LFunction_im_eq_zero_of_quadratic hsq hχ zero_lt_one)
  have hG_diff : DifferentiableOn ℂ G (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)) := by
    have hsub : Metric.closedBall (2 : ℂ) (3 / 2 : ℝ) ⊆ {s : ℂ | 0 < s.re} := by
      intro s hs
      rw [Metric.mem_closedBall, Complex.dist_eq] at hs
      have hre := (abs_sub_le_iff.mp ((Complex.abs_re_le_norm (s - 2)).trans hs)).2
      simp only [Complex.re_ofNat] at hre
      show 0 < s.re; linarith
    have hd1 : DifferentiableOn ℂ (fun s => zetaReg s * H s) (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)) :=
      (differentiableOn_zetaReg.mono hsub).mul hH_diff.differentiableOn
    have hd2 : DifferentiableOn ℂ (dslope H 1) (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)) := by
      have hmem : Metric.closedBall (2 : ℂ) (3 / 2 : ℝ) ∈ 𝓝 (1 : ℂ) :=
        Metric.closedBall_mem_nhds_of_mem (by rw [Metric.mem_ball, Complex.dist_eq]; norm_num)
      exact (Complex.differentiableOn_dslope hmem).mpr hH_diff.differentiableOn
    exact hd1.add hd2
  have hG_eq_ne1 : ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      G s + (lam : ℂ) / (s - 1) = riemannZeta s * H s := by
    intro s hs hs1
    simp only [G, dslope_of_ne H hs1, slope_def_field, hH1_eq, zetaReg_eq_riemannZeta_sub hs hs1]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]; ring
  have hG_eq : ∀ s : ℂ, 1 < s.re → G s + (lam : ℂ) / (s - 1) = LSeries (χ.zetaMul : ℕ → ℂ) s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    rw [hG_eq_ne1 s (by linarith) hs1, DirichletCharacter.zetaMul,
      ArithmeticFunction.LSeries_mul' (LSeriesSummable_zeta_coe hs)
        (LSeriesSummable_dirichletChar χ hs),
      LSeries_zeta_coe_eq hs]
    simp only [H, DirichletCharacter.LFunction_eq_LSeries χ hs]
    congr 1
    exact (LSeries_congr (fun hn => by simp [toArithmeticFunction, hn]) s).symm
  let M : ℝ := 140 * Real.sqrt m + 2 * (Real.log m + 1) + 1
  have hM1 : 1 ≤ M := by
    have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hsq' : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    dsimp [M]; linarith
  have hG_bound : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖G s‖ ≤ M := by
    intro s hs
    rw [Metric.mem_sphere, Complex.dist_eq] at hs
    have hre : (1 / 2 : ℝ) ≤ s.re := by
      have := (abs_sub_le_iff.mp ((Complex.abs_re_le_norm (s - 2)).trans hs.le)).2
      simp only [Complex.re_ofNat] at this; linarith
    have hnorm : ‖s‖ ≤ 7 / 2 := by
      calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
        _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 + 2 := by rw [hs]; norm_num
        _ = 7 / 2 := by norm_num
    have hs1_ge : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
      have : ‖s - 2‖ ≤ ‖s - 1‖ + ‖(-1 : ℂ)‖ := by
        have : s - 2 = (s - 1) + (-1 : ℂ) := by ring
        rw [this]; exact norm_add_le _ _
      rw [hs, norm_neg, norm_one] at this
      linarith
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs1_ge; norm_num at hs1_ge
    have hz := norm_zetaReg_le hre hnorm
    have hH := norm_LFunction_le_of_re_ge_half hχ hre hnorm
    have hH1 := norm_LFunction_one_le hχ
    have hds : ‖dslope H 1 s‖ ≤ 2 * (‖H s‖ + ‖H 1‖) := by
      rw [dslope_of_ne H hs1, slope_def_field, norm_div]
      calc
        ‖H s - H 1‖ / ‖s - 1‖ ≤ (‖H s‖ + ‖H 1‖) / (1 / 2) :=
          div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hs1_ge
        _ = 2 * (‖H s‖ + ‖H 1‖) := by ring
    calc
      ‖G s‖ ≤ ‖zetaReg s * H s‖ + ‖dslope H 1 s‖ := norm_add_le _ _
      _ ≤ 8 * (14 * Real.sqrt m) + 2 * (14 * Real.sqrt m + (Real.log m + 1)) := by
            rw [norm_mul]
            have h1' : ‖zetaReg s‖ * ‖H s‖ ≤ 8 * (14 * Real.sqrt m) :=
              mul_le_mul hz hH (norm_nonneg _) (by norm_num)
            have h2' : ‖dslope H 1 s‖ ≤ 2 * (14 * Real.sqrt m + (Real.log m + 1)) :=
              hds.trans (by linarith)
            linarith
      _ ≤ M := by dsimp [M]; linarith
  have hF_le : (G ((199 / 200 : ℝ) : ℂ) + (lam : ℂ) / (((199 / 200 : ℝ) : ℂ) - 1)).re ≤ 0 := by
    have hsne1 : ((199 / 200 : ℝ) : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    rw [hG_eq_ne1 _ (by norm_num) hsne1, Complex.mul_re]
    have himH : (H ((199 / 200 : ℝ) : ℂ)).im = 0 :=
      LFunction_im_eq_zero_of_quadratic hsq hχ (by norm_num)
    have hrz := re_riemannZeta_neg_at_near_one
    rw [himH, mul_zero, sub_zero]
    exact (mul_neg_of_neg_of_pos hrz hpos_val).le
  have habs : LSeries.abscissaOfAbsConv (χ.zetaMul : ℕ → ℂ) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h => χ.LSeriesSummable_zetaMul h
  have hEst := estermann_master_ineq (DirichletCharacter.zetaMul_nonneg hsq)
    χ.isMultiplicative_zetaMul.map_one habs hlam_pos.le hM1 hG_diff hG_eq hG_bound
    (by norm_num : (3 / 4 : ℝ) ≤ 199 / 200) (by norm_num : (199 / 200 : ℝ) < 1) hF_le
  have hnum : (1 - (199 / 200 : ℝ)) / (4 * (12 * M) ^ (6 * (1 - (199 / 200 : ℝ)))) =
      (1 / 800 : ℝ) * (12 * M) ^ (-(3 / 100 : ℝ)) := by
    rw [Real.rpow_neg (by linarith : 0 ≤ 12 * M)]
    have : 6 * (1 - (199 / 200 : ℝ)) = 3 / 100 := by norm_num
    rw [this]; ring
  rw [hnum] at hEst
  exact hEst

private lemma siegel_case_with_zero {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hm₁ : Odd m₁) (hm₂ : Odd m₂) (hsf₁ : Squarefree m₁) (hsf₂ : Squarefree m₂)
    (h1 : 1 < m₁) (h2 : 1 < m₂) (hne : m₁ ≠ m₂)
    {β : ℝ} (hβ_lo : 99 / 100 ≤ β) (hβ_hi : β < 1)
    (hzero : DirichletCharacter.LFunction (jacobiChar m₁ hm₁) (β : ℂ) = 0) :
    let lam₁ := (DirichletCharacter.LFunction (jacobiChar m₁ hm₁) 1).re
    let lam₂ := (DirichletCharacter.LFunction (jacobiChar m₂ hm₂) 1).re
    let lam₁₂ := (DirichletCharacter.LFunction (prodChar (jacobiChar m₁ hm₁) (jacobiChar m₂ hm₂)) 1).re
    let M : ℝ := 10 * (14 ^ 3 * (m₁ : ℝ) * (m₂ : ℝ)) +
      2 * ((Real.log m₁ + 1) * (Real.log m₂ + 1) * (Real.log (m₁ * m₂ : ℕ) + 1)) + 1
    (1 - β) / (4 * (12 * M) ^ (6 * (1 - β))) ≤ lam₁ * lam₂ * lam₁₂ := by
  intro lam₁ lam₂ lam₁₂ M
  let χ₁ := jacobiChar m₁ hm₁
  let χ₂ := jacobiChar m₂ hm₂
  let χ₁₂ := prodChar χ₁ χ₂
  have hχ₁ : χ₁ ≠ 1 := jacobiChar_ne_one hm₁ hsf₁ h1
  have hχ₂ : χ₂ ≠ 1 := jacobiChar_ne_one hm₂ hsf₂ h2
  have hχ₁₂ : χ₁₂ ≠ 1 := prodChar_jacobiChar_ne_one hm₁ hm₂ hsf₁ hsf₂ hne
  have hsq₁ : χ₁ ^ 2 = 1 := jacobiChar_sq_eq_one m₁ hm₁
  have hsq₂ : χ₂ ^ 2 = 1 := jacobiChar_sq_eq_one m₂ hm₂
  have hsq₁₂ : χ₁₂ ^ 2 = 1 := prodChar_sq_eq_one hsq₁ hsq₂
  let H : ℂ → ℂ := fun s =>
    DirichletCharacter.LFunction χ₁ s * DirichletCharacter.LFunction χ₂ s *
      DirichletCharacter.LFunction χ₁₂ s
  have hH_diff : Differentiable ℂ H :=
    ((DirichletCharacter.differentiable_LFunction hχ₁).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hχ₁₂)
  let G : ℂ → ℂ := fun s => zetaReg s * H s + dslope H 1 s
  have hlam₁_pos : 0 < lam₁ := LFunction_one_re_pos_of_quadratic hsq₁ hχ₁
  have hlam₂_pos : 0 < lam₂ := LFunction_one_re_pos_of_quadratic hsq₂ hχ₂
  have hlam₁₂_pos : 0 < lam₁₂ := LFunction_one_re_pos_of_quadratic hsq₁₂ hχ₁₂
  let lam : ℝ := lam₁ * lam₂ * lam₁₂
  have hlam_pos : 0 < lam := mul_pos (mul_pos hlam₁_pos hlam₂_pos) hlam₁₂_pos
  have hH1_eq : H 1 = (lam : ℂ) := by
    have e1 : DirichletCharacter.LFunction χ₁ 1 = (lam₁ : ℂ) :=
      Complex.ext rfl (by simpa using LFunction_im_eq_zero_of_quadratic hsq₁ hχ₁ zero_lt_one)
    have e2 : DirichletCharacter.LFunction χ₂ 1 = (lam₂ : ℂ) :=
      Complex.ext rfl (by simpa using LFunction_im_eq_zero_of_quadratic hsq₂ hχ₂ zero_lt_one)
    have e12 : DirichletCharacter.LFunction χ₁₂ 1 = (lam₁₂ : ℂ) :=
      Complex.ext rfl (by simpa using LFunction_im_eq_zero_of_quadratic hsq₁₂ hχ₁₂ zero_lt_one)
    simp only [H, e1, e2, e12, lam]; push_cast; rfl
  have hG_diff : DifferentiableOn ℂ G (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)) := by
    have hsub : Metric.closedBall (2 : ℂ) (3 / 2 : ℝ) ⊆ {s : ℂ | 0 < s.re} := by
      intro s hs
      rw [Metric.mem_closedBall, Complex.dist_eq] at hs
      have hre := (abs_sub_le_iff.mp ((Complex.abs_re_le_norm (s - 2)).trans hs)).2
      simp only [Complex.re_ofNat] at hre
      show 0 < s.re; linarith
    have hd1 : DifferentiableOn ℂ (fun s => zetaReg s * H s) (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)) :=
      (differentiableOn_zetaReg.mono hsub).mul hH_diff.differentiableOn
    have hd2 : DifferentiableOn ℂ (dslope H 1) (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)) := by
      have hmem : Metric.closedBall (2 : ℂ) (3 / 2 : ℝ) ∈ 𝓝 (1 : ℂ) :=
        Metric.closedBall_mem_nhds_of_mem (by rw [Metric.mem_ball, Complex.dist_eq]; norm_num)
      exact (Complex.differentiableOn_dslope hmem).mpr hH_diff.differentiableOn
    exact hd1.add hd2
  have hG_eq_ne1 : ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      G s + (lam : ℂ) / (s - 1) = riemannZeta s * H s := by
    intro s hs hs1
    simp only [G, dslope_of_ne H hs1, slope_def_field, hH1_eq, zetaReg_eq_riemannZeta_sub hs hs1]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hne]; ring
  have hG_eq : ∀ s : ℂ, 1 < s.re →
      G s + (lam : ℂ) / (s - 1) = LSeries (biquadArith χ₁ χ₂ : ℕ → ℂ) s := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by simp [h] at hs
    rw [hG_eq_ne1 s (by linarith) hs1, LSeries_biquadArith_eq χ₁ χ₂ hs]
    simp only [H, χ₁₂]; ring
  have hM1 : 1 ≤ M := by
    have hl1 : 0 ≤ Real.log m₁ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₁))
    have hl2 : 0 ≤ Real.log m₂ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₂))
    have hl12 : 0 ≤ Real.log (m₁ * m₂ : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ m₁ * m₂))
    have hnn : 0 ≤ 10 * (14 ^ 3 * (m₁ : ℝ) * (m₂ : ℝ)) +
        2 * ((Real.log m₁ + 1) * (Real.log m₂ + 1) * (Real.log (m₁ * m₂ : ℕ) + 1)) := by positivity
    dsimp [M]; linarith
  have hG_bound : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖G s‖ ≤ M := by
    intro s hs
    rw [Metric.mem_sphere, Complex.dist_eq] at hs
    have hre : (1 / 2 : ℝ) ≤ s.re := by
      have := (abs_sub_le_iff.mp ((Complex.abs_re_le_norm (s - 2)).trans hs.le)).2
      simp only [Complex.re_ofNat] at this; linarith
    have hnorm : ‖s‖ ≤ 7 / 2 := by
      calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
        _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 + 2 := by rw [hs]; norm_num
        _ = 7 / 2 := by norm_num
    have hs1_ge : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
      have : ‖s - 2‖ ≤ ‖s - 1‖ + ‖(-1 : ℂ)‖ := by
        have : s - 2 = (s - 1) + (-1 : ℂ) := by ring
        rw [this]; exact norm_add_le _ _
      rw [hs, norm_neg, norm_one] at this; linarith
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs1_ge; norm_num at hs1_ge
    have hz := norm_zetaReg_le hre hnorm
    have h1b := norm_LFunction_le_of_re_ge_half hχ₁ hre hnorm
    have h2b := norm_LFunction_le_of_re_ge_half hχ₂ hre hnorm
    have h12b := norm_LFunction_le_of_re_ge_half hχ₁₂ hre hnorm
    have hHb : ‖H s‖ ≤ 14 ^ 3 * (m₁ : ℝ) * (m₂ : ℝ) := by
      simp only [H, norm_mul]
      have hsqprod : Real.sqrt m₁ * Real.sqrt m₂ * Real.sqrt ((m₁ * m₂ : ℕ) : ℝ) =
          (m₁ : ℝ) * (m₂ : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
        calc
          Real.sqrt m₁ * Real.sqrt m₂ * Real.sqrt m₁ * Real.sqrt m₂
              = (Real.sqrt m₁ * Real.sqrt m₁) * (Real.sqrt m₂ * Real.sqrt m₂) := by ring
          _ = (m₁ : ℝ) * (m₂ : ℝ) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg _), Real.mul_self_sqrt (Nat.cast_nonneg _)]
      calc
        ‖DirichletCharacter.LFunction χ₁ s‖ * ‖DirichletCharacter.LFunction χ₂ s‖ *
            ‖DirichletCharacter.LFunction χ₁₂ s‖
            ≤ (14 * Real.sqrt m₁) * (14 * Real.sqrt m₂) * (14 * Real.sqrt (m₁ * m₂ : ℕ)) :=
              mul_le_mul (mul_le_mul h1b h2b (norm_nonneg _) (by positivity)) h12b
                (norm_nonneg _) (by positivity)
        _ = 14 ^ 3 * (Real.sqrt m₁ * Real.sqrt m₂ * Real.sqrt ((m₁ * m₂ : ℕ) : ℝ)) := by ring
        _ = 14 ^ 3 * (m₁ : ℝ) * (m₂ : ℝ) := by rw [hsqprod]; ring
    have hH1b : ‖H 1‖ ≤ (Real.log m₁ + 1) * (Real.log m₂ + 1) * (Real.log (m₁ * m₂ : ℕ) + 1) := by
      simp only [H, norm_mul]
      have b1 := norm_LFunction_one_le hχ₁
      have b2 := norm_LFunction_one_le hχ₂
      have b12 := norm_LFunction_one_le hχ₁₂
      have hl1 : 0 ≤ Real.log m₁ + 1 := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₁) : (1 : ℝ) ≤ m₁); linarith
      have hl2 : 0 ≤ Real.log m₂ + 1 := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₂) : (1 : ℝ) ≤ m₂); linarith
      exact mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) hl1) b12 (norm_nonneg _) (mul_nonneg hl1 hl2)
    have hds : ‖dslope H 1 s‖ ≤ 2 * (‖H s‖ + ‖H 1‖) := by
      rw [dslope_of_ne H hs1, slope_def_field, norm_div]
      calc
        ‖H s - H 1‖ / ‖s - 1‖ ≤ (‖H s‖ + ‖H 1‖) / (1 / 2) :=
          div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hs1_ge
        _ = 2 * (‖H s‖ + ‖H 1‖) := by ring
    calc
      ‖G s‖ ≤ ‖zetaReg s‖ * ‖H s‖ + ‖dslope H 1 s‖ := by
            simpa [norm_mul] using norm_add_le (zetaReg s * H s) (dslope H 1 s)
      _ ≤ 8 * ‖H s‖ + 2 * (‖H s‖ + ‖H 1‖) := by
            have := mul_le_mul_of_nonneg_right hz (norm_nonneg (H s)); linarith
      _ = 10 * ‖H s‖ + 2 * ‖H 1‖ := by ring
      _ ≤ M := by dsimp [M]; linarith
  have hF_le : (G (β : ℂ) + (lam : ℂ) / ((β : ℂ) - 1)).re ≤ 0 := by
    have hβne1 : (β : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hβpos : 0 < (β : ℂ).re := by simp only [Complex.ofReal_re]; linarith
    rw [hG_eq_ne1 (β : ℂ) hβpos hβne1]
    simp only [H, χ₁, hzero, zero_mul, mul_zero, Complex.zero_re, le_refl]
  have habs : LSeries.abscissaOfAbsConv (biquadArith χ₁ χ₂ : ℕ → ℂ) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h =>
      LSeriesSummable_biquadArith χ₁ χ₂ h
  exact estermann_master_ineq (biquadArith_nonneg hsq₁ hsq₂) (biquadArith_one χ₁ χ₂) habs
    hlam_pos.le hM1 hG_diff hG_eq hG_bound (by linarith) hβ_hi hF_le

private lemma log_add_one_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x + 1 ≤ 26 * x ^ (1 / 25 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 25 : ℝ)) ≤ x ^ (1 / 25 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
  rw [Real.log_rpow hx_pos] at h1
  have h2 : Real.log x ≤ 25 * x ^ (1 / 25 : ℝ) := by linarith
  have h3 : (1 : ℝ) ≤ x ^ (1 / 25 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith

/-- **Siegel's Theorem (exponent `1/10`)** for odd square-free Jacobi characters `χ_m`. -/
theorem siegel_jacobiChar_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m] (hm : Odd m), Squarefree m → 1 < m →
      c * (m : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (DirichletCharacter.LFunction (jacobiChar m hm) 1).re := by
  by_cases hex : ∃ (m₁ : ℕ) (hm₁ : Odd m₁), Squarefree m₁ ∧ 1 < m₁ ∧
      ∃ σ : ℝ, 99 / 100 ≤ σ ∧ σ < 1 ∧
        letI : NeZero m₁ := ⟨hm₁.pos.ne'⟩
        (DirichletCharacter.LFunction (jacobiChar m₁ hm₁) (σ : ℂ)).re ≤ 0
  · rcases hex with ⟨m₁, hm₁, hsf₁, h1, σ₁, hσ₁_lo, hσ₁_hi, hle0⟩
    have : NeZero m₁ := ⟨hm₁.pos.ne'⟩
    let χ₁ := jacobiChar m₁ hm₁
    have hχ₁ : χ₁ ≠ 1 := jacobiChar_ne_one hm₁ hsf₁ h1
    have hsq₁ : χ₁ ^ 2 = 1 := jacobiChar_sq_eq_one m₁ hm₁
    have hpos1 : 0 < (DirichletCharacter.LFunction χ₁ 1).re :=
      LFunction_one_re_pos_of_quadratic hsq₁ hχ₁
    let f : ℝ → ℝ := fun x => (DirichletCharacter.LFunction χ₁ (x : ℂ)).re
    have hf_cont : ContinuousOn f (Set.Icc σ₁ 1) :=
      (Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ₁).continuous.comp
        Complex.continuous_ofReal)).continuousOn
    have h0mem : (0 : ℝ) ∈ Set.Icc (f σ₁) (f 1) := ⟨hle0, by simpa [f] using hpos1.le⟩
    obtain ⟨β, hβ_mem, hβ_re⟩ := intermediate_value_Icc hσ₁_hi.le hf_cont h0mem
    have hβ_lo : 99 / 100 ≤ β := hσ₁_lo.trans hβ_mem.1
    have hβ_hi : β < 1 := lt_of_le_of_ne hβ_mem.2 (fun h => by
      rw [h] at hβ_re; simp only [f, Complex.ofReal_one] at hβ_re; linarith)
    have hzero : DirichletCharacter.LFunction χ₁ (β : ℂ) = 0 :=
      Complex.ext hβ_re (LFunction_im_eq_zero_of_quadratic hsq₁ hχ₁ (by linarith))
    let lam₁ : ℝ := (DirichletCharacter.LFunction χ₁ 1).re
    let A : ℝ := 12 * (10 * 14 ^ 3 * (m₁ : ℝ) +
      2 * (Real.log m₁ + 1) * 26 * 26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) + 1)
    have hA_pos : 0 < A := by
      have hl1 : 0 ≤ Real.log m₁ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₁))
      have hm1p : 0 < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
      dsimp [A]; positivity
    let c₂ : ℝ := (1 - β) / (4 * A ^ (6 * (1 - β)) * lam₁ * (26 * (m₁ : ℝ) ^ (1 / 25 : ℝ)))
    let c : ℝ := min c₂ (lam₁ * (m₁ : ℝ) ^ (1 / 10 : ℝ))
    have hc_pos : 0 < c := by
      refine lt_min ?_ ?_
      · have h1mb : 0 < 1 - β := by linarith
        have hm1p : 0 < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
        positivity
      · have hm1p : 0 < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
        positivity
    refine ⟨c, hc_pos, fun m₂ _ hm₂ hsf₂ h2 => ?_⟩
    by_cases heq : m₁ = m₂
    · subst heq
      have hle : c ≤ lam₁ * (m₁ : ℝ) ^ (1 / 10 : ℝ) := min_le_right _ _
      have hm1p : 0 < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
      calc
        c * (m₁ : ℝ) ^ (-(1 / 10 : ℝ))
            ≤ (lam₁ * (m₁ : ℝ) ^ (1 / 10 : ℝ)) * (m₁ : ℝ) ^ (-(1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hm1p.le _)
        _ = lam₁ * ((m₁ : ℝ) ^ (1 / 10 : ℝ) * (m₁ : ℝ) ^ (-(1 / 10 : ℝ))) := by ring
        _ = lam₁ := by rw [← Real.rpow_add hm1p]; norm_num
    · have hEst := siegel_case_with_zero hm₁ hm₂ hsf₁ hsf₂ h1 h2 heq hβ_lo hβ_hi hzero
      dsimp only at hEst
      set lam₂ := (DirichletCharacter.LFunction (jacobiChar m₂ hm₂) 1).re
      set lam₁₂ := (DirichletCharacter.LFunction (prodChar χ₁ (jacobiChar m₂ hm₂)) 1).re
      set M : ℝ := 10 * (14 ^ 3 * (m₁ : ℝ) * (m₂ : ℝ)) +
        2 * ((Real.log m₁ + 1) * (Real.log m₂ + 1) * (Real.log (m₁ * m₂ : ℕ) + 1)) + 1
      have hm1_ge1 : (1 : ℝ) ≤ m₁ := by exact_mod_cast (by omega : 1 ≤ m₁)
      have hm2_ge1 : (1 : ℝ) ≤ m₂ := by exact_mod_cast (by omega : 1 ≤ m₂)
      have hm1_pos : (0 : ℝ) < m₁ := by linarith
      have hm2_pos : (0 : ℝ) < m₂ := by linarith
      have hl12 : Real.log (m₁ * m₂ : ℕ) + 1 ≤
          26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ) := by
        have h' := log_add_one_le_rpow (x := ((m₁ * m₂ : ℕ) : ℝ))
          (by exact_mod_cast (by nlinarith : 1 ≤ m₁ * m₂))
        rw [Nat.cast_mul, Real.mul_rpow hm1_pos.le hm2_pos.le] at h'
        rw [Nat.cast_mul]
        linarith
      have h12M_le : 12 * M ≤ A * (m₂ : ℝ) := by
        have hl2 := log_add_one_le_rpow hm2_ge1
        have hpow_le : (m₂ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ) ≤ (m₂ : ℝ) := by
          rw [← Real.rpow_add hm2_pos]
          calc
            (m₂ : ℝ) ^ ((1 / 25 : ℝ) + 1 / 25) ≤ (m₂ : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm2_ge1 (by norm_num)
            _ = m₂ := Real.rpow_one _
        have hlog1_nn : 0 ≤ Real.log m₁ + 1 := by
          have := Real.log_nonneg hm1_ge1; linarith
        have hterm2 : (Real.log m₁ + 1) * (Real.log m₂ + 1) * (Real.log (m₁ * m₂ : ℕ) + 1) ≤
            (Real.log m₁ + 1) * 26 * 26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) := by
          have hlog12_nn : 0 ≤ Real.log (m₁ * m₂ : ℕ) + 1 := by
            have := Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ m₁ * m₂) : (1 : ℝ) ≤ (m₁ * m₂ : ℕ))
            linarith
          calc
            (Real.log m₁ + 1) * (Real.log m₂ + 1) * (Real.log (m₁ * m₂ : ℕ) + 1)
                ≤ (Real.log m₁ + 1) * (26 * (m₂ : ℝ) ^ (1 / 25 : ℝ)) *
                    (26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hl2 hlog1_nn) hl12 hlog12_nn (by positivity)
            _ = (Real.log m₁ + 1) * 26 * 26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) *
                  ((m₂ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ)) := by ring
            _ ≤ (Real.log m₁ + 1) * 26 * 26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
        dsimp [M, A]
        nlinarith
      have hlam₁₂_le : lam₁₂ ≤ 26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ) := by
        have h1' : lam₁₂ ≤ ‖DirichletCharacter.LFunction (prodChar χ₁ (jacobiChar m₂ hm₂)) 1‖ :=
          Complex.re_le_norm _
        have h2' := norm_LFunction_one_le (prodChar_jacobiChar_ne_one hm₁ hm₂ hsf₁ hsf₂ heq)
        exact (h1'.trans h2').trans hl12
      have hlam₁₂_pos : 0 < lam₁₂ :=
        LFunction_one_re_pos_of_quadratic
          (prodChar_sq_eq_one hsq₁ (jacobiChar_sq_eq_one m₂ hm₂))
          (prodChar_jacobiChar_ne_one hm₁ hm₂ hsf₁ hsf₂ heq)
      have hlam₂_pos : 0 < lam₂ :=
        LFunction_one_re_pos_of_quadratic (jacobiChar_sq_eq_one m₂ hm₂)
          (jacobiChar_ne_one hm₂ hsf₂ h2)
      have h6_pos : 0 < 6 * (1 - β) := by linarith
      have h6_le : 6 * (1 - β) ≤ 3 / 50 := by linarith
      have hM_nn : 0 ≤ 12 * M := by
        have hl1 : 0 ≤ Real.log m₁ := Real.log_nonneg hm1_ge1
        have hl2 : 0 ≤ Real.log m₂ := Real.log_nonneg hm2_ge1
        have hl12 : 0 ≤ Real.log (m₁ * m₂ : ℕ) :=
          Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ m₁ * m₂))
        dsimp [M]; positivity
      have hMpow : (12 * M) ^ (6 * (1 - β)) ≤ A ^ (6 * (1 - β)) * (m₂ : ℝ) ^ (3 / 50 : ℝ) := by
        calc
          (12 * M) ^ (6 * (1 - β)) ≤ (A * (m₂ : ℝ)) ^ (6 * (1 - β)) :=
            Real.rpow_le_rpow hM_nn h12M_le h6_pos.le
          _ = A ^ (6 * (1 - β)) * (m₂ : ℝ) ^ (6 * (1 - β)) :=
            Real.mul_rpow hA_pos.le hm2_pos.le
          _ ≤ A ^ (6 * (1 - β)) * (m₂ : ℝ) ^ (3 / 50 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm2_ge1 h6_le)
              (Real.rpow_nonneg hA_pos.le _)
      have hc_le : c ≤ c₂ := min_le_left _ _
      have hden_le : 4 * (12 * M) ^ (6 * (1 - β)) * lam₁ * lam₁₂ ≤
          4 * A ^ (6 * (1 - β)) * lam₁ * (26 * (m₁ : ℝ) ^ (1 / 25 : ℝ)) * (m₂ : ℝ) ^ (1 / 10 : ℝ) := by
        have hpow_add : (m₂ : ℝ) ^ (3 / 50 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ) = (m₂ : ℝ) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_add hm2_pos]; congr 1; norm_num
        calc
          4 * (12 * M) ^ (6 * (1 - β)) * lam₁ * lam₁₂
              ≤ 4 * (A ^ (6 * (1 - β)) * (m₂ : ℝ) ^ (3 / 50 : ℝ)) * lam₁ *
                  (26 * (m₁ : ℝ) ^ (1 / 25 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hpos1.le) hlam₁₂_le
                  hlam₁₂_pos.le (by positivity)
          _ = 4 * A ^ (6 * (1 - β)) * lam₁ * (26 * (m₁ : ℝ) ^ (1 / 25 : ℝ)) *
                ((m₂ : ℝ) ^ (3 / 50 : ℝ) * (m₂ : ℝ) ^ (1 / 25 : ℝ)) := by ring
          _ = 4 * A ^ (6 * (1 - β)) * lam₁ * (26 * (m₁ : ℝ) ^ (1 / 25 : ℝ)) *
                (m₂ : ℝ) ^ (1 / 10 : ℝ) := by rw [hpow_add]
      have hlam₂_ge : c₂ * (m₂ : ℝ) ^ (-(1 / 10 : ℝ)) ≤ lam₂ := by
        dsimp [c₂]
        rw [Real.rpow_neg hm2_pos.le, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
        have hM_pos : 0 < 12 * M := by
          have hl1 : 0 ≤ Real.log m₁ := Real.log_nonneg hm1_ge1
          have hl2 : 0 ≤ Real.log m₂ := Real.log_nonneg hm2_ge1
          have hl12 : 0 ≤ Real.log (m₁ * m₂ : ℕ) :=
            Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ m₁ * m₂))
          dsimp [M]; positivity
        have hEst' : 1 - β ≤ lam₁ * lam₂ * lam₁₂ * (4 * (12 * M) ^ (6 * (1 - β))) :=
          (div_le_iff₀ (by positivity)).mp hEst
        calc
          1 - β ≤ lam₂ * (4 * (12 * M) ^ (6 * (1 - β)) * lam₁ * lam₁₂) := by linarith
          _ ≤ lam₂ * (4 * A ^ (6 * (1 - β)) * lam₁ * (26 * (m₁ : ℝ) ^ (1 / 25 : ℝ)) *
                (m₂ : ℝ) ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hden_le hlam₂_pos.le
      exact (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hm2_pos.le _)).trans hlam₂_ge
  · push Not at hex
    let B : ℝ := 12 * (140 + 52 + 1)
    let c : ℝ := (1 / 800 : ℝ) * B ^ (-(3 / 100 : ℝ))
    have hc_pos : 0 < c := by dsimp [c, B]; positivity
    refine ⟨c, hc_pos, fun m _ hm hsf h1 => ?_⟩
    have hpos_val : 0 < (DirichletCharacter.LFunction (jacobiChar m hm) ((199 / 200 : ℝ) : ℂ)).re :=
      hex m hm hsf h1 (199 / 200) (by norm_num) (by norm_num)
    have hEst := siegel_case_no_zero hm hsf h1 hpos_val
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_pos : (0 : ℝ) < m := by linarith
    have hM_le : 12 * (140 * Real.sqrt m + 2 * (Real.log m + 1) + 1) ≤ B * (m : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : Real.sqrt m = (m : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hl : Real.log m + 1 ≤ 26 * (m : ℝ) ^ (1 / 2 : ℝ) :=
        (log_add_one_le_rpow hm_ge1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)) (by norm_num))
      have h1le : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm_ge1 (by norm_num)
      rw [hsq]; dsimp [B]; linarith
    have hM_pos : 0 < 12 * (140 * Real.sqrt m + 2 * (Real.log m + 1) + 1) := by
      have := Real.log_nonneg hm_ge1; positivity
    have hpow_ge : (B * (m : ℝ) ^ (1 / 2 : ℝ)) ^ (-(3 / 100 : ℝ)) ≤
        (12 * (140 * Real.sqrt m + 2 * (Real.log m + 1) + 1)) ^ (-(3 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hM_le (by norm_num)
    have hpow_eq : (B * (m : ℝ) ^ (1 / 2 : ℝ)) ^ (-(3 / 100 : ℝ)) =
        B ^ (-(3 / 100 : ℝ)) * (m : ℝ) ^ (-(3 / 200 : ℝ)) := by
      rw [Real.mul_rpow (by dsimp [B]; positivity) (Real.rpow_nonneg hm_pos.le _),
        ← Real.rpow_mul hm_pos.le]
      congr 2; norm_num
    have hexp_ge : (m : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (m : ℝ) ^ (-(3 / 200 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    calc
      c * (m : ℝ) ^ (-(1 / 10 : ℝ))
          ≤ c * (m : ℝ) ^ (-(3 / 200 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
      _ = (1 / 800 : ℝ) * (B ^ (-(3 / 100 : ℝ)) * (m : ℝ) ^ (-(3 / 200 : ℝ))) := by dsimp [c]; ring
      _ = (1 / 800 : ℝ) * (B * (m : ℝ) ^ (1 / 2 : ℝ)) ^ (-(3 / 100 : ℝ)) := by rw [hpow_eq]
      _ ≤ (1 / 800 : ℝ) * (12 * (140 * Real.sqrt m + 2 * (Real.log m + 1) + 1)) ^ (-(3 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
      _ ≤ (DirichletCharacter.LFunction (jacobiChar m hm) 1).re := hEst

end OpenProofs.Lib
