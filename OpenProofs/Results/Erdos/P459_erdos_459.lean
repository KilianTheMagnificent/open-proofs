import FormalConjectures.ErdosProblems.«459»

/-!
# `Erdos459.erdos_459`

Upstream: `Erdos459.erdos_459` (category research solved), `FormalConjectures/ErdosProblems/459.lean` line 50.
Proof idea: For `u ≥ 2`, `u ^ 2` satisfies `u < u ^ 2` and `(u ^ 2).primeFactors = u.primeFactors`,
giving `f u ≤ u ^ 2`. Conversely, `u + 1` is coprime to `u` and `> 1`, so any prime divisor of
`u + 1` lies outside `u.primeFactors`, hence every element `v` of the infimum set has `v ≥ u + 2`.
-/

open Erdos459

namespace OpenProofs.Erdos459

theorem erdos_459 {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u ∧ f u ≤ u ^ 2 := by
  have hu2 : u ^ 2 ∈ {v | u < v ∧ v.primeFactors ⊆ u.primeFactors} := by
    refine ⟨by nlinarith, ?_⟩
    rw [Nat.primeFactors_pow u (by norm_num)]
  constructor
  · refine le_csInf ⟨u ^ 2, hu2⟩ ?_
    rintro v ⟨huv, hvpf⟩
    by_contra hlt
    have hv_eq : v = u + 1 := by omega
    subst hv_eq
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : u + 1 ≠ 1)
    have hq_mem : q ∈ (u + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqdvd, by omega⟩
    have hqu : q ∣ u := Nat.dvd_of_mem_primeFactors (hvpf hq_mem)
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hqu).mp hqdvd
    exact hq.not_dvd_one hq1
  · exact Nat.sInf_le hu2

end OpenProofs.Erdos459
