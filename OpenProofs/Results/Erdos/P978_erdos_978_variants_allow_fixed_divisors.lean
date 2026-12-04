import FormalConjectures.ErdosProblems.«978»

/-!
# `Erdos978.erdos_978.variants.allow_fixed_divisors`

Upstream: `Erdos978.erdos_978.variants.allow_fixed_divisors` (category research solved), `FormalConjectures/ErdosProblems/978.lean` line 76.
Proof idea: Consider the monic degree-5 polynomial
`f(X) = X(X - 1)(X - 2)(X - 3)(X - 4) + 16 X + 40 = X^5 - 10 X^4 + 35 X^3 - 50 X^2 + 40 X + 40`.
It is Eisenstein at the prime ideal `(5)` (all lower coefficients are divisible by `5` while
`25 ∤ 40`), hence irreducible of degree `5 > 3` (not a power of `2`) with leading coefficient
`1 > 0`. No prime `p` satisfies `p^4 ∣ f(n)` for all `n`, since `f(0) = 40` is not divisible by
`p^4` for any prime `p` (`2^4 = 16 ∤ 40` and `p^4 ≥ 81 > 40` for `p ≥ 3`). On the other hand,
`f(n) ≡ 0 (mod 8)` for every `n`, so `2^3 ∣ f(n)` and thus `f(n)` is never `3`-powerfree.
-/

open Polynomial Set
open Erdos978

namespace OpenProofs.Erdos978

private noncomputable def erdos978Poly : ℤ[X] :=
  X ^ 5 + C (-10) * X ^ 4 + C 35 * X ^ 3 + C (-50) * X ^ 2 + C 40 * X + C 40

private lemma erdos978Poly_natDegree : erdos978Poly.natDegree = 5 := by
  unfold erdos978Poly
  compute_degree!

private lemma erdos978Poly_monic : erdos978Poly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, erdos978Poly_natDegree]
  simp [erdos978Poly, coeff_C, coeff_X]

private lemma erdos978Poly_irreducible : Irreducible erdos978Poly := by
  have h5_nat : Nat.Prime 5 := by norm_num
  have h5_int : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp h5_nat
  have hP : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).mpr h5_int
  have hEis : erdos978Poly.IsEisensteinAt (Ideal.span {(5 : ℤ)}) := by
    refine erdos978Poly_monic.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_
    · intro n hn
      rw [erdos978Poly_natDegree] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [erdos978Poly, coeff_C, coeff_X] <;> norm_num
    · have h0 : erdos978Poly.coeff 0 = 40 := by
        simp [erdos978Poly, coeff_C, coeff_X]
      rw [h0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
  exact hEis.irreducible hP erdos978Poly_monic.isPrimitive (by rw [erdos978Poly_natDegree]; omega)

private lemma erdos978Poly_eval (x : ℤ) :
    erdos978Poly.eval x = x * (x - 1) * (x - 2) * (x - 3) * (x - 4) + 16 * x + 40 := by
  simp [erdos978Poly]
  ring

private lemma erdos978_zmod8_zero :
    ∀ x : ZMod 8, x * (x - 1) * (x - 2) * (x - 3) * (x - 4) + 16 * x + 40 = 0 := by
  decide

private lemma erdos978Poly_eight_dvd (n : ℕ) : (2 : ℤ) ^ 3 ∣ erdos978Poly.eval (n : ℤ) := by
  have h8 : (2 : ℤ) ^ 3 = ((8 : ℕ) : ℤ) := by norm_num
  rw [h8, ← ZMod.intCast_zmod_eq_zero_iff_dvd, erdos978Poly_eval]
  push_cast
  exact erdos978_zmod8_zero (n : ZMod 8)

theorem erdos_978.variants.allow_fixed_divisors :
    ¬ ∀ {f : ℤ[X]}, Irreducible f → f.natDegree > 3 →
    (¬ ∃ l : ℕ, f.natDegree = 2 ^ l) → 0 < f.leadingCoeff →
    (¬ ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, (p : ℤ) ^ (f.natDegree - 1) ∣ f.eval (n : ℤ)) →
    {n : ℕ | Powerfree (f.natDegree - 2) (f.eval (n : ℤ))}.Infinite := by
  intro hAll
  have hInf :
      {n : ℕ | Powerfree (erdos978Poly.natDegree - 2) (erdos978Poly.eval (n : ℤ))}.Infinite := by
    refine @hAll erdos978Poly erdos978Poly_irreducible ?_ ?_ ?_ ?_
    · rw [erdos978Poly_natDegree]
      omega
    · rintro ⟨l, hl⟩
      rw [erdos978Poly_natDegree] at hl
      match l with
      | 0 | 1 | 2 => norm_num at hl
      | l + 3 =>
        have h8 : ∀ m : ℕ, 8 ≤ 2 ^ (m + 3) := fun m => by
          induction m with
          | zero => decide
          | succ m ih =>
            rw [Nat.add_right_comm, pow_succ]
            omega
        have := h8 l
        omega
    · rw [erdos978Poly_monic.leadingCoeff]
      norm_num
    · rintro ⟨p, hp, hdiv⟩
      have h0 := hdiv 0
      rw [erdos978Poly_natDegree] at h0
      have heval0 : erdos978Poly.eval ((0 : ℕ) : ℤ) = 40 := by
        rw [erdos978Poly_eval]
        norm_num
      rw [heval0] at h0
      have hp4 : p ^ 4 ∣ 40 := by
        have hcast : ((p ^ 4 : ℕ) : ℤ) ∣ ((40 : ℕ) : ℤ) := by
          simpa using h0
        exact Int.natCast_dvd_natCast.mp hcast
      have hle : p ^ 4 ≤ 40 := Nat.le_of_dvd (by decide) hp4
      have hp2 : 2 ≤ p := hp.two_le
      have hplt3 : p < 3 := by
        by_contra h3
        have hp3 : 3 ≤ p := by omega
        have hsq : 9 ≤ p * p := by nlinarith
        have hq : 81 ≤ (p * p) * (p * p) := by nlinarith
        have hp4_eq : p ^ 4 = (p * p) * (p * p) := by ring
        omega
      have hp_eq : p = 2 := by omega
      subst hp_eq
      norm_num at hp4
  obtain ⟨n, hn⟩ := hInf.nonempty
  simp only [Set.mem_setOf_eq, erdos978Poly_natDegree] at hn
  have hunit : IsUnit (2 : ℤ) := hn (erdos978Poly_eight_dvd n)
  rw [Int.isUnit_iff] at hunit
  omega

end OpenProofs.Erdos978
