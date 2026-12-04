import FormalConjectures.ErdosProblems.«434»
import OpenProofs.Results.Erdos.P434_erdos_434_parts_i

/-!
# `Erdos434.erdos_434.parts.ii`

Upstream: `Erdos434.erdos_434.parts.ii` (category research solved), `FormalConjectures/ErdosProblems/434.lean` line 77.
Proof idea: Immediate corollary of `OpenProofs.Erdos434.erdos_434.parts.i`, since
`Erdos434.erdos_434.parts.i.answer n k` is definitionally `Set.Icc (n - k + 1 : ℕ) n`.
-/

open Erdos434 Finset

namespace OpenProofs.Erdos434

theorem erdos_434.parts.ii : ∀ᵉ (n ≥ 1) (k ≥ 2), k ≤ n →
    IsGreatest
      { Nat.NcardUnrepresentable S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 n)
        (_ : #S = k) (_ : S.gcd id = 1)}
      (Nat.NcardUnrepresentable <| Set.Icc (n - k + 1 : ℕ) n) := by
  intro n hn k hk hkn
  exact OpenProofs.Erdos434.erdos_434.parts.i n k hn hk hkn

end OpenProofs.Erdos434
