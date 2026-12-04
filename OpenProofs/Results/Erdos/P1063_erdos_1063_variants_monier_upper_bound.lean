import FormalConjectures.ErdosProblems.«1063»
import OpenProofs.Results.Erdos.P1063_erdos_1063_variants_cambie_upper_bound

/-!
# `Erdos1063.erdos_1063.variants.monier_upper_bound`

Upstream: `Erdos1063.erdos_1063.variants.monier_upper_bound` (category research solved), `FormalConjectures/ErdosProblems/1063.lean` line 143.
Proof idea: Direct corollary of `OpenProofs.Erdos1063.erdos_1063.variants.cambie_upper_bound`,
since every `j ∈ Finset.Icc 1 (k - 1)` divides `(k - 1)!`, so their least common multiple divides
and hence is at most `(k - 1)!`, giving `n k ≤ k * (k - 1)! = k!`.
-/

open Filter Real
open scoped Nat Topology
open Erdos1063

namespace OpenProofs.Erdos1063

theorem erdos_1063.variants.monier_upper_bound {k : ℕ} (hk : 3 ≤ k) :
    n k ≤ k ! := by
  have hcambie := OpenProofs.Erdos1063.erdos_1063.variants.cambie_upper_bound hk
  have hlcm_dvd : (Finset.Icc 1 (k - 1)).lcm id ∣ (k - 1)! := by
    apply Finset.lcm_dvd
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hjk : j ≤ k - 1 := (Finset.mem_Icc.1 hj).2
    simpa using Nat.dvd_factorial (by omega : 0 < j) hjk
  have hlcm_le : (Finset.Icc 1 (k - 1)).lcm id ≤ (k - 1)! :=
    Nat.le_of_dvd (Nat.factorial_pos _) hlcm_dvd
  have hfact : k * (k - 1)! = k ! := by
    have : k = (k - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.factorial_succ]
    rw [← this]
  calc n k ≤ k * (Finset.Icc 1 (k - 1)).lcm id := hcambie
    _ ≤ k * (k - 1)! := Nat.mul_le_mul_left k hlcm_le
    _ = k ! := hfact

end OpenProofs.Erdos1063
