import FormalConjectures.ErdosProblems.«683»
import OpenProofs.Results.Erdos.P699_sylvester_schur

/-!
# `Erdos683.erdos_683.variant.sylvester_schur`

Upstream: `Erdos683.erdos_683.variant.sylvester_schur` (category research solved), `FormalConjectures/ErdosProblems/683.lean` line 63.
Proof idea: Immediate corollary of `OpenProofs.Erdos699.sylvester_schur`. Given `0 < k` and
`k ≤ n / 2`, we obtain a prime `p > k` dividing `n.choose k`. Since `k ≤ n`, `n.choose k ≠ 0`,
so `p ∈ (n.choose k).primeFactors`, and therefore `k < p ≤ (n.choose k).primeFactors.sup id = P n k`.
-/

open Filter Real Erdos961
open Erdos683

namespace OpenProofs.Erdos683

theorem erdos_683.variant.sylvester_schur :
    ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 → P n k > k := by
  rintro n k ⟨hk_pos, hk_half⟩
  obtain ⟨p, hp_prime, hkp, hp_dvd⟩ :=
    OpenProofs.Erdos699.sylvester_schur n k (by omega) hk_half
  have hne : Nat.choose n k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmem : p ∈ (Nat.choose n k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hne⟩
  have hle : p ≤ P n k := by
    change p ≤ (n.choose k).primeFactors.sup id
    exact Finset.le_sup (f := id) hmem
  omega

end OpenProofs.Erdos683
