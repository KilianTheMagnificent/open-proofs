import FormalConjectures.ErdosProblems.«888»
import Mathlib.NumberTheory.Chebyshev

/-!
# `Erdos888.erdos_888.variants.primes`

Upstream: `Erdos888.erdos_888.variants.primes` (category research solved), `FormalConjectures/ErdosProblems/888.lean` line 78.
Proof idea: Take `A = Nat.primesLE n ⊆ {1, ..., n}`. If `a ≤ b ≤ c ≤ d` are primes whose product
`a * b * c * d` is a square, then every prime divides `a * b * c * d` to an even exponent.
Applying this to `a` forces one of `b, c, d` to equal `a`, hence `b = a` by monotonicity; applying
it to `d` (when `d ≠ a`) forces `c = d`. In either case `a * d = b * c`. Thus
`Nat.primeCounting n = |A| ≤ Nat.findGreatest (p n) n`, and Chebyshev's lower bound
`Chebyshev.pi_ge` gives `(1 / 4) * (n / log n) ≤ Nat.primeCounting n` for all `n ≥ 16`.
-/

open Filter
open Erdos888

namespace OpenProofs.Erdos888

private lemma e888p_even_fact_of_isSquare {m q : ℕ} (hm : m ≠ 0) (hsq : IsSquare m) :
    Even (m.factorization q) := by
  obtain ⟨k, rfl⟩ := hsq
  have hk : k ≠ 0 := fun h => hm (by simp [h])
  rw [Nat.factorization_mul hk hk, Finsupp.add_apply]
  exact ⟨k.factorization q, rfl⟩

private lemma e888p_primes_cond (n : ℕ) : RequiredCondition (Nat.primesLE n) n := by
  refine ⟨fun q hq => Finset.mem_Ioc.mpr
    ⟨(Nat.prime_of_mem_primesLE hq).pos, Nat.le_of_mem_primesLE hq⟩, ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd hsq
  have hpa := Nat.prime_of_mem_primesLE ha
  have hpb := Nat.prime_of_mem_primesLE hb
  have hpc := Nat.prime_of_mem_primesLE hc
  have hpd := Nat.prime_of_mem_primesLE hd
  have hne : a * b * c * d ≠ 0 := by positivity [hpa.pos, hpb.pos, hpc.pos, hpd.pos]
  have hfact : ∀ q : ℕ, (a * b * c * d).factorization q =
      (if a = q then 1 else 0) + (if b = q then 1 else 0) +
        (if c = q then 1 else 0) + (if d = q then 1 else 0) := by
    intro q
    rw [Nat.factorization_mul (by positivity [hpa.pos, hpb.pos, hpc.pos]) hpd.ne_zero,
      Nat.factorization_mul (by positivity [hpa.pos, hpb.pos]) hpc.ne_zero,
      Nat.factorization_mul hpa.ne_zero hpb.ne_zero]
    simp only [Finsupp.add_apply, hpa.factorization, hpb.factorization, hpc.factorization,
      hpd.factorization, Finsupp.single_apply]
  have hev_a := e888p_even_fact_of_isSquare (q := a) hne hsq
  rw [hfact a] at hev_a
  obtain ⟨ka, hka⟩ := hev_a
  have hba : a = b := by
    split_ifs at hka <;> omega
  subst hba
  have hev_d := e888p_even_fact_of_isSquare (q := d) hne hsq
  rw [hfact d] at hev_d
  obtain ⟨kd, hkd⟩ := hev_d
  have hcd_eq : c = d := by
    split_ifs at hkd <;> omega
  subst hcd_eq
  ring

open scoped Classical in
theorem erdos_888.variants.primes :
    (fun n : ℕ ↦ (Nat.findGreatest (p n) n : ℝ)) ≫ (fun n : ℕ ↦ (n : ℝ) / Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨32, fun n hn => ?_⟩⟩
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hcard_le : (Nat.primesLE n).card ≤ n := by
    calc (Nat.primesLE n).card ≤ (Finset.Ioc 0 n).card :=
          Finset.card_le_card (e888p_primes_cond n).1
      _ = n := by rw [Nat.card_Ioc, Nat.sub_zero]
  have hfg : Nat.primeCounting n ≤ Nat.findGreatest (p n) n := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.le_findGreatest hcard_le ⟨Nat.primesLE n, e888p_primes_cond n, rfl⟩
  have hpi : ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) ≤
      (Nat.primeCounting n : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Chebyshev.pi_ge n
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 8 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith
    have hnr : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnum : (n : ℝ) / 4 ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
    have hnr : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hdiv : (n : ℝ) / Real.log (n : ℝ) ≤ 4 * (Nat.primeCounting n : ℝ) := by
    have hle := (div_le_div_iff_of_pos_right hlog_pos).mpr hnum |>.trans hpi
    rw [div_right_comm] at hle
    linarith
  have hfg_r : (Nat.primeCounting n : ℝ) ≤ (Nat.findGreatest (p n) n : ℝ) := by exact_mod_cast hfg
  linarith

end OpenProofs.Erdos888
