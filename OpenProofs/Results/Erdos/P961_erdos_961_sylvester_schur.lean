import FormalConjectures.ErdosProblems.«961»
import OpenProofs.Results.Erdos.P699_sylvester_schur

/-!
# `Erdos961.erdos_961.sylvester_schur`

Upstream: `Erdos961.erdos_961.sylvester_schur` (category research solved), `FormalConjectures/ErdosProblems/961.lean` line 43.
Proof idea: Direct corollary of `OpenProofs.Erdos699.sylvester_schur`. Given `k > 0` and `m ≥ k + 1`,
set `n = m + k - 1`, so `1 ≤ k ≤ n / 2`. Sylvester–Schur produces a prime `p > k` dividing
`Nat.choose n k`, hence dividing `n.descFactorial k = ∏_{j < k} (n - j)`. By primality, `p` divides
some `i = n - j ∈ [m, m + k)`, so `i` has a prime factor `p ≥ k + 1` and is not `(k + 1)`-smooth.
-/

open Filter Real
open Erdos961

namespace OpenProofs.Erdos961

private lemma erdos961_exists_dvd_of_dvd_descFactorial {p n : ℕ} (hp : p.Prime) :
    ∀ k, p ∣ n.descFactorial k → ∃ j < k, p ∣ n - j := by
  intro k
  induction k with
  | zero =>
    intro h
    rw [Nat.descFactorial_zero] at h
    have hp2 := hp.two_le
    have hle := Nat.le_of_dvd Nat.one_pos h
    omega
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨k, Nat.lt_succ_self k, h1⟩
    · obtain ⟨j, hj, hjd⟩ := ih h2
      exact ⟨j, Nat.lt_succ_of_lt hj, hjd⟩

theorem erdos_961.sylvester_schur (k : ℕ) (hk : 0 < k) : Erdos961Prop k k := by
  intro m hm
  set n := m + k - 1
  obtain ⟨p, hp_prime, hkp, hp_dvd⟩ :=
    OpenProofs.Erdos699.sylvester_schur n k (by omega) (by omega)
  have hp_desc : p ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hp_dvd _
  obtain ⟨j, hj, hpdvd⟩ := erdos961_exists_dvd_of_dvd_descFactorial hp_prime k hp_desc
  refine ⟨n - j, ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.mem_smoothNumbers]
  push Not
  intro hi0
  exact ⟨p, (Nat.mem_primeFactorsList hi0).mpr ⟨hp_prime, hpdvd⟩, by omega⟩

end OpenProofs.Erdos961
