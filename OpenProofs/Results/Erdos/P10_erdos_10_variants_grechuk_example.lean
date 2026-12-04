import FormalConjectures.ErdosProblems.«10»

/-!
# `Erdos10.erdos_10.variants.grechuk_example`

Upstream: `Erdos10.erdos_10.variants.grechuk_example` (category research solved), `FormalConjectures/ErdosProblems/10.lean` line 97.

Proof idea: write `n = 1117175146 = p + 2^a₁ + … + 2^aₖ` with `k ≤ 3`. Every exponent is
at most `30` because `2^31 > n`. For each of the finitely many exponent tuples the number
`n - (2^a₁ + … + 2^aₖ)` is below `2`, or is divisible by a prime from a fixed list of 38
primes (all at most `19391`) that is smaller than it; so it is not prime. This finite check
is a Boolean computation over `List.range 31`, verified by the kernel (`decide +kernel`).
-/

open Filter
open Erdos10

namespace OpenProofs.Erdos10

/-- Candidate small factors for the numbers `n - s`. -/
def grechukExFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 47, 59, 61, 73, 79, 89, 97, 101, 103, 107, 131,
    163, 199, 211, 229, 257, 379, 547, 659, 877, 1381, 1481, 1699, 2099, 7283, 7703, 19391]

/-- A Boolean certificate that `m` is not prime. -/
def grechukExGood (m : ℕ) : Bool :=
  decide (m < 2) || grechukExFactors.any (fun q => decide (m % q = 0 ∧ 1 < q ∧ q < m))

theorem grechukEx_not_prime_of_good {m : ℕ} (h : grechukExGood m = true) : ¬ m.Prime := by
  intro hp
  unfold grechukExGood at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨q, -, hq⟩
  · exact absurd hp.two_le (by omega)
  · obtain ⟨hmod, h1, h2⟩ := hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h3 | h3 <;> omega

theorem grechukEx_check0 : grechukExGood 1117175146 = true := by decide +kernel

theorem grechukEx_check1 :
    (List.range 31).all (fun a => grechukExGood (1117175146 - 2 ^ a)) = true := by
  decide +kernel

theorem grechukEx_check2 :
    (List.range 31).all (fun a => (List.range 31).all (fun b =>
      grechukExGood (1117175146 - (2 ^ a + 2 ^ b)))) = true := by
  decide +kernel

theorem grechukEx_check3 :
    (List.range 31).all (fun a => (List.range 31).all (fun b => (List.range 31).all (fun c =>
      grechukExGood (1117175146 - (2 ^ a + 2 ^ b + 2 ^ c))))) = true := by
  decide +kernel

theorem grechukEx_exp_lt {a : ℕ} (h : 2 ^ a ≤ 1117175146) : a < 31 := by
  by_contra hc
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hc)
  omega

theorem erdos_10.variants.grechuk_example :
    1117175146 ∉ sumPrimeAndTwoPows 3 := by
  rintro ⟨p, pows, hp, hcard, h⟩
  rcases pows with ⟨l⟩
  simp only [Multiset.quot_mk_to_coe'', Multiset.coe_card, Multiset.map_coe,
    Multiset.sum_coe] at hcard h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp only [List.map_nil, List.sum_nil, add_zero] at h
    subst h
    exact grechukEx_not_prime_of_good grechukEx_check0 hp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have ha := grechukEx_exp_lt (a := a) (by omega)
    have hc := grechukEx_check1
    simp only [List.all_eq_true, List.mem_range] at hc
    have hpe : p = 1117175146 - 2 ^ a := by omega
    exact grechukEx_not_prime_of_good (hpe ▸ hc a ha) hp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have := Nat.two_pow_pos a
    have := Nat.two_pow_pos b
    have ha := grechukEx_exp_lt (a := a) (by omega)
    have hb := grechukEx_exp_lt (a := b) (by omega)
    have hc := grechukEx_check2
    simp only [List.all_eq_true, List.mem_range] at hc
    have hpe : p = 1117175146 - (2 ^ a + 2 ^ b) := by omega
    exact grechukEx_not_prime_of_good (hpe ▸ hc a ha b hb) hp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have := Nat.two_pow_pos a
    have := Nat.two_pow_pos b
    have := Nat.two_pow_pos c
    have ha := grechukEx_exp_lt (a := a) (by omega)
    have hb := grechukEx_exp_lt (a := b) (by omega)
    have hc' := grechukEx_exp_lt (a := c) (by omega)
    have hc := grechukEx_check3
    simp only [List.all_eq_true, List.mem_range] at hc
    have hpe : p = 1117175146 - (2 ^ a + 2 ^ b + 2 ^ c) := by omega
    exact grechukEx_not_prime_of_good (hpe ▸ hc a ha b hb c hc') hp
  · simp at hcard
    omega

end OpenProofs.Erdos10
