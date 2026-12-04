import FormalConjectures.ErdosProblems.«459»

/-!
# `Erdos459.erdos_459.variants.upper_tight`

Upstream: `Erdos459.erdos_459.variants.upper_tight` (category research solved), `FormalConjectures/ErdosProblems/459.lean` line 57.
Proof idea: For a prime `p`, `p ^ 2` lies in the set defining `f p`, so `f p ≤ p ^ 2`. Conversely,
any `v > p` with `v.primeFactors ⊆ p.primeFactors = {p}` must equal `p ^ k` for some `k ≥ 2`,
giving `p ^ 2 ≤ v`, hence `f p = p ^ 2`.
-/

open Erdos459

namespace OpenProofs.Erdos459

theorem erdos_459.variants.upper_tight {p : ℕ} (hp : p.Prime) : f p = p ^ 2 := by
  have hp2 : p ^ 2 ∈ {v | p < v ∧ v.primeFactors ⊆ p.primeFactors} := by
    refine ⟨by nlinarith [hp.two_le], ?_⟩
    rw [Nat.primeFactors_pow p (by norm_num)]
  refine le_antisymm (Nat.sInf_le hp2) (le_csInf ⟨p ^ 2, hp2⟩ ?_)
  rintro v ⟨hpv, hvpf⟩
  have hv0 : v ≠ 0 := by have := hp.two_le; omega
  have hv1 : v ≠ 1 := by have := hp.two_le; omega
  have hsub : v.primeFactors ⊆ {p} := by
    rwa [hp.primeFactors] at hvpf
  have hmem : p ∈ v.primeFactors := by
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hv1
    have hq_mem : q ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hv0⟩
    have hqp : q = p := Finset.mem_singleton.mp (hsub hq_mem)
    rwa [← hqp]
  have hpf_eq : v.primeFactors = {p} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
  have hveq : v = p ^ (v.factorization p) := by
    have hprod := Nat.factorization_prod_pow_eq_self hv0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hk2 : 2 ≤ v.factorization p := by
    by_contra hk
    have hle1 : v.factorization p ≤ 1 := by omega
    have hvle : v ≤ p ^ 1 := by
      rw [hveq]
      exact Nat.pow_le_pow_right hp.pos hle1
    rw [pow_one] at hvle
    omega
  rw [hveq]
  exact Nat.pow_le_pow_right hp.pos hk2

end OpenProofs.Erdos459
