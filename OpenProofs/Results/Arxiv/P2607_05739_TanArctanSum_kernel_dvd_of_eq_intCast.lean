import FormalConjectures.Arxiv.«2607.05739».TanArctanSum

/-!
# `Arxiv.«2607.05739».kernel_dvd_of_eq_intCast`

Upstream: `Arxiv.«2607.05739».kernel_dvd_of_eq_intCast` (category research solved), `FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean` line 105.
Proof idea: From `x n = B n / A n = m` with `A n ≠ 0` we get `B n = m * A n`, hence
`omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2)`. For every prime `p` dividing `omega n` to an
odd power, `v_p((A n).natAbs ^ 2)` is even, so `v_p(1 + m.natAbs ^ 2)` must be odd and hence
positive, giving `p ∣ (1 + m.natAbs ^ 2)`. Taking the product over these distinct primes yields
`kernel n ∣ (1 + m.natAbs ^ 2)`, so `(kernel n : ℤ) ∣ (1 + m ^ 2)` and `kernel n ≤ 1 + m.natAbs ^ 2`,
which implies `√(kernel n - 1) ≤ |m|`.
-/

open Finset
open Arxiv.«2607.05739»

namespace OpenProofs.Arxiv.«2607.05739»

private lemma prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (M : ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ M) :
    (∏ p ∈ S, p) ∣ M := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_d : a ∣ M := hdvd a (Finset.mem_insert_self a s)
    have hs_d : (∏ p ∈ s, p) ∣ M :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.coprime_prod_right_iff.2 (fun p hp => ?_)
      have hp_p : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_p hp_p).2 hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

theorem kernel_dvd_of_eq_intCast {n : ℕ} (hn : 1 ≤ n) (hA : A n ≠ 0) {m : ℤ}
    (hx : x n = (m : ℚ)) :
    ((kernel n : ℤ) ∣ (1 + m ^ 2)) ∧
      (1 < kernel n → Real.sqrt ((kernel n : ℝ) - 1) ≤ |(m : ℝ)|) := by
  have _ := hn
  have hB : B n = m * A n := by
    have hq : (B n : ℚ) / (A n : ℚ) = (m : ℚ) := hx
    have hAq : (A n : ℚ) ≠ 0 := Int.cast_ne_zero.2 hA
    have hmul : (B n : ℚ) = (m : ℚ) * (A n : ℚ) := (div_eq_iff hAq).1 hq
    exact_mod_cast hmul
  have homega : omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    have hz : ((omega n : ℕ) : ℤ) = (((A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) : ℕ) : ℤ) := by
      change (((A n).natAbs ^ 2 + (B n).natAbs ^ 2 : ℕ) : ℤ) = _
      push_cast
      rw [sq_abs, sq_abs, sq_abs, hB]
      ring
    exact_mod_cast hz
  have hA2_ne : (A n).natAbs ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.2 hA)
  have hm2_ne : 1 + m.natAbs ^ 2 ≠ 0 := by omega
  have hkern_dvd_nat : kernel n ∣ 1 + m.natAbs ^ 2 := by
    change (∏ p ∈ (omega n).primeFactors.filter (fun p => Odd ((omega n).factorization p)), p) ∣
      1 + m.natAbs ^ 2
    apply prod_primes_dvd_of_forall_dvd
    · intro p hp
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    · intro p hp
      have hp_mem : p ∈ (omega n).primeFactors := (Finset.mem_filter.1 hp).1
      have hp_odd : Odd ((omega n).factorization p) := (Finset.mem_filter.1 hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hfac : (omega n).factorization p =
          2 * (A n).natAbs.factorization p + (1 + m.natAbs ^ 2).factorization p := by
        rw [homega, Nat.factorization_mul hA2_ne hm2_ne, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hm_ne0 : (1 + m.natAbs ^ 2).factorization p ≠ 0 := by
        intro h0
        rw [h0, add_zero] at hfac
        rcases hp_odd with ⟨t, ht⟩
        omega
      exact (hp_prime.dvd_iff_one_le_factorization hm2_ne).2 (by omega)
  constructor
  · have hcast : ((kernel n : ℕ) : ℤ) ∣ ((1 + m.natAbs ^ 2 : ℕ) : ℤ) :=
      Int.ofNat_dvd.2 hkern_dvd_nat
    simpa [Int.natAbs_sq] using hcast
  · intro _
    have hle_nat : kernel n ≤ 1 + m.natAbs ^ 2 := Nat.le_of_dvd (by omega) hkern_dvd_nat
    have hle_real : (kernel n : ℝ) - 1 ≤ |(m : ℝ)| ^ 2 := by
      have hle_z : ((kernel n : ℕ) : ℤ) ≤ ((1 + m.natAbs ^ 2 : ℕ) : ℤ) := by exact_mod_cast hle_nat
      have hle_z' : (kernel n : ℤ) ≤ 1 + m ^ 2 := by simpa [Int.natAbs_sq] using hle_z
      have hle_r : (kernel n : ℝ) ≤ 1 + (m : ℝ) ^ 2 := by exact_mod_cast hle_z'
      rw [sq_abs]
      linarith
    calc Real.sqrt ((kernel n : ℝ) - 1)
        ≤ Real.sqrt (|(m : ℝ)| ^ 2) := Real.sqrt_le_sqrt hle_real
      _ = |(m : ℝ)| := Real.sqrt_sq (abs_nonneg _)

end OpenProofs.Arxiv.«2607.05739»
